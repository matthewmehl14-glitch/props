#!/usr/bin/env python3
"""Grade the website's hot + big cards (site_log.csv) and the alerts (alerts_log.csv). Run it any time.

Each play is graded once and saved (site_grades.csv, grades.csv), so every run adds to the same totals.
Results come from the exchange the alert was on. If the exchange no longer lists the market,
the final ESPN score or box score is used instead.
"""
import csv, json, os, re, time, urllib.error, urllib.request
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

from flow import (ET, GAME_STATS, KALSHI, NOVIG, POLY_MARKETS, fetch, hot_and_big, is_a, norm_name,
                  play_id, same_team, star_plays, team_name, team_of, teams, with_day)

UNIT_DOLLARS = 15       # 1 unit. Every play is graded as risking exactly 1 unit
HOURS_AFTER_START = 2   # don't look for a result sooner than this

ROOT = Path(__file__).resolve().parent
LOG_FILE, GRADES_FILE = ROOT / "alerts_log.csv", ROOT / "grades.csv"
SITE_FILE, SITE_GRADES_FILE = ROOT / "site_log.csv", ROOT / "site_grades.csv"
FIELDS = ["key", "game_date", "alert_time", "type", "exchange", "league", "player", "stat", "side", "line",
          "price", "match", "result", "units", "clv_cents", "source", "graded_at"]
SITE_FIELDS = [f for f in FIELDS if f != "clv_cents"] + ["main", "start", "last_seen", "last_price"]
LATE_MINUTES = 45       # "still showing before the game" means it was on the page this close to the start
ESPN = "https://site.api.espn.com/apis/site/v2/sports/"
ESPN_LEAGUES = {"NBA": "basketball/nba", "NHL": "hockey/nhl", "NFL": "football/nfl",
                "NCAAM": "basketball/mens-college-basketball", "NCAAW": "basketball/womens-college-basketball"}
# ESPN field names. In hockey, shots on goal is "shotsTotal": the column labeled SOG is shootout goals.
BASKETBALL = {"Points": ["points"], "Rebounds": ["rebounds"], "Assists": ["assists"], "Steals": ["steals"],
              "Blocks": ["blocks"], "Threes": ["threePointFieldGoalsMade-threePointFieldGoalsAttempted"],
              "Pts+Reb+Ast": ["points", "rebounds", "assists"], "Pts+Reb": ["points", "rebounds"],
              "Pts+Ast": ["points", "assists"], "Reb+Ast": ["rebounds", "assists"]}
HOCKEY = {"Goals": ["goals"], "Assists": ["assists"], "Points": ["goals", "assists"],
          "Shots on goal": ["shotsTotal"], "Saves": ["saves"]}
# Football players show up once per stat group, so each field names its group.
FOOTBALL = {"Pass yards": ["passing.passingYards"], "Pass TDs": ["passing.passingTouchdowns"],
            "Completions": ["passing.completions/passingAttempts"],
            "Pass attempts": ["passing.completions/passingAttempts"],
            "Interceptions": ["passing.interceptions"], "Rush yards": ["rushing.rushingYards"],
            "Rush attempts": ["rushing.rushingAttempts"], "Rec yards": ["receiving.receivingYards"],
            "Receptions": ["receiving.receptions"],
            "Rush+Rec yards": ["rushing.rushingYards", "receiving.receivingYards"],
            "Pass+Rush yards": ["passing.passingYards", "rushing.rushingYards"],
            "Longest reception": ["receiving.longReception"], "Longest rush": ["rushing.longRushing"],
            "Kicking points": ["kicking.totalKickingPoints"],
            "Field goals": ["kicking.fieldGoalsMade/fieldGoalAttempts"],
            "Touchdowns": ["rushing.rushingTouchdowns", "receiving.receivingTouchdowns",
                           "kickReturns.kickReturnTouchdowns", "puntReturns.puntReturnTouchdowns"]}


class Missing(Exception):
    """The exchange no longer lists this market."""


def read_csv(path):
    if not path.exists():
        return []
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def start_of(row):
    return datetime.fromisoformat(row["start"]) if row["start"] else None


# ---------------- results ----------------
# Each returns None if not settled yet, "PUSH"/"VOID", or what our side paid per $1 contract (0 to 1).
def kalshi_result(row):
    ref = row["key"].split("|")[0][2:]
    if row["stat"] == "Moneyline":           # one market per team: read our team's
        found = fetch(f"{KALSHI}/markets", {"event_ticker": ref, "limit": 100}).get("markets") or []
        if not found:
            raise Missing
        ours = [m for m in found if team_name(row["league"], m.get("yes_sub_title", "")) == team_of(row)]
        if len(ours) != 1:
            raise Missing
        market, yes = ours[0], True
    else:
        found = fetch(f"{KALSHI}/markets", {"tickers": ref}).get("markets") or []
        if not found:
            raise Missing
        market, yes = found[0], is_a(row)
        # A spread market is always "<team> wins by over X", so a positive line means it's the second team's.
        if row["stat"] == "Spread" and float(row["line"]) > 0:
            yes = not yes
    if market["status"] != "finalized":
        return None
    if market["result"] in ("yes", "no"):
        return 1.0 if (market["result"] == "yes") == yes else 0.0
    paid = market.get("settlement_value_dollars")
    if paid in (None, ""):
        return None
    return float(paid) if yes else 1 - float(paid)


def novig_result(row):
    ref = row["key"].split("|")[0][2:]
    try:
        market = fetch(f"{NOVIG}/catalog/markets/{ref}")
    except urllib.error.HTTPError as e:
        if e.code in (400, 404, 410):
            raise Missing
        raise
    want = ("OVER", "AWAY") if is_a(row) else ("UNDER", "HOME")
    status = next((o["status"] for o in market["outcomes"] if o.get("side") in want), "TBD")
    if market["status"] != "SETTLED" or status == "TBD":
        return None
    return {"WIN": 1.0, "LOSS": 0.0, "PUSH": "PUSH"}[status] if status in ("WIN", "LOSS", "PUSH") else float(status)


def poly_result(row):
    ref = row["key"].split("|")[0][2:]
    found = fetch(POLY_MARKETS, {"condition_ids": ref, "closed": "true"})
    if not found:                            # not closed yet, or not listed at all
        if fetch(POLY_MARKETS, {"condition_ids": ref, "closed": "false"}):
            return None
        raise Missing
    market = found[0]
    names, prices = (json.loads(x) if isinstance(x, str) else x
                     for x in (market["outcomes"], market["outcomePrices"]))
    prices = [float(p) for p in prices]
    if any(p not in (0, 0.5, 1) for p in prices):
        return None
    for name, price in zip(names, prices):
        if row["stat"] in ("Moneyline", "Spread"):
            hit = team_name(row["league"], name) == team_of(row)
        else:
            hit = name.lower() in (("yes", "over") if is_a(row) else ("no", "under"))
        if hit:
            return price
    raise Missing


def number(text, part=0):
    """'18/34' and '5-17' are made-attempted. A leading minus, as in -3 rushing yards, is a real negative."""
    return int(re.findall(r"(?:^-)?\d+", str(text))[part])


def football_total(box, player, stat):
    """None if the player isn't in the box score at all. No catches is a real zero."""
    found = {}
    for team in box.get("players", []):
        for group in team.get("statistics", []):
            for athlete in group.get("athletes", []):
                if norm_name(athlete["athlete"]["displayName"]) == norm_name(player) and athlete.get("stats"):
                    found.update({f"{group['name']}.{k}": v for k, v in zip(group["keys"], athlete["stats"])})
    if not found:
        return None
    part = 1 if stat == "Pass attempts" else 0
    return sum(number(found[f], part) for f in FOOTBALL[stat] if f in found)


_cache = {}


def espn(path, params):
    key = path + json.dumps(params)
    if key not in _cache:
        _cache[key] = fetch(ESPN + path, params)
    return _cache[key]


def compare(total, line):
    return "PUSH" if total == line else 1.0 if total > line else 0.0


def espn_result(row):
    """Returns (result, note). A result of None with a note means it needs a look."""
    path, start = ESPN_LEAGUES[row["league"]], start_of(row)
    params = {"dates": start.astimezone(ET).strftime("%Y%m%d"), "limit": 500}
    if row["league"].startswith("NCAA"):
        params["groups"] = 50
    events = espn(path + "/scoreboard", params).get("events", [])
    line = float(row["line"])

    if row["stat"] in GAME_STATS:
        a, b = teams(row)
        found = []
        for e in events:
            comp = e["competitions"][0]
            sides = comp["competitors"]
            for x, y in (sides, sides[::-1]):
                if all(any(same_team(t, team_name(row["league"], s["team"].get(k) or ""))
                           for k in ("displayName", "location") if s["team"].get(k))
                       for t, s in ((a, x), (b, y))):
                    found.append((comp, float(x["score"]), float(y["score"])))
        if len(found) != 1:
            return None, "game not found on ESPN"
        comp, score_a, score_b = found[0]
        if not comp["status"]["type"]["completed"]:
            return None, ""
        value = compare(score_a + score_b, line) if row["stat"] == "Total" else compare(score_a + line, score_b)
        return (value if value == "PUSH" or is_a(row) else 1 - value), ""

    fields = [] if row["league"] == "NFL" else (HOCKEY if row["league"] == "NHL" else BASKETBALL)[row["stat"]]
    waiting = False
    for e in events:
        done = e["competitions"][0]["status"]["type"]["completed"]
        waiting |= not done
        if not done:
            continue
        box = espn(path + "/summary", {"event": e["id"]}).get("boxscore", {})
        if row["league"] == "NFL":
            total = football_total(box, row["player"], row["stat"])
            if total is None:
                continue
            value = compare(total, line)
            return (value if value == "PUSH" or is_a(row) else 1 - value), ""
        for team in box.get("players", []):
            for group in team.get("statistics", []):
                for athlete in group.get("athletes", []):
                    if norm_name(athlete["athlete"]["displayName"]) != norm_name(row["player"]):
                        continue
                    if athlete.get("didNotPlay") or not athlete.get("stats"):
                        return "VOID", ""
                    stats = dict(zip(group["keys"], athlete["stats"]))
                    if not all(f in stats for f in fields):
                        continue
                    value = compare(sum(number(stats[f]) for f in fields), line)
                    return (value if value == "PUSH" or is_a(row) else 1 - value), ""
    return None, "" if waiting else "not in the ESPN box score (scratched, or a name mismatch)"


_paid = {}


def grade(row):
    """Returns (result, units, source, note)."""
    reader = {"Kalshi": kalshi_result, "Novig": novig_result, "Polymarket": poly_result}[row["exchange"]]
    same = (row["key"].split("|")[0], is_a(row))     # the alert log and website log share many markets
    if same not in _paid:
        try:
            _paid[same] = reader(row), row["exchange"], ""
        except Missing:
            paid, note = espn_result(row)
            _paid[same] = paid, "ESPN", note
    paid, source, note = _paid[same]
    if paid is None:
        return None, None, source, note
    if paid in ("PUSH", "VOID"):
        return paid, 0.0, source, ""
    price = float(row["price"])
    return ("WIN" if paid == 1 else "LOSS" if paid == 0 else "SPLIT"), round(paid / price - 1, 4), source, ""


# ---------------- report ----------------
def unique(rows):
    """Each bet counts once, at the first price logged."""
    first = {}
    for r in sorted(rows, key=lambda r: r["alert_time"]):
        first.setdefault(play_id(r), r)
    return list(first.values())


def summary(rows):
    plays = unique(rows)
    count = Counter(r["result"] for r in plays)
    risked = [r for r in plays if r["result"] not in ("PUSH", "VOID")]
    if not plays:
        return "no graded plays"
    units = sum(float(r["units"]) for r in plays)
    text = f"{count['WIN']}-{count['LOSS']}"
    if count["PUSH"]:
        text += f"-{count['PUSH']}"
    if risked:
        text += f", {units:+.2f}u (${abs(units) * UNIT_DOLLARS:,.0f} {'up' if units >= 0 else 'down'}), " \
                f"{units / len(risked):+.1%} ROI"
    extra = [f"{count[k]} {word}" for k, word in (("VOID", "void"), ("SPLIT", "partial payout")) if count[k]]
    return text + (f" ({', '.join(extra)})" if extra else "")


def breakdown(rows):
    is_game = lambda r: r["stat"] in GAME_STATS
    both = hot_and_big(rows)                 # priced at the moment it became both
    rest = [r for r in rows if play_id(r) not in both]
    both = list(both.values())
    team = lambda r: r["stat"] in ("Moneyline", "Spread")
    parts = [("🔥🐋 **Hot + big**", both),
             ("      Overs", [r for r in both if not team(r) and is_a(r)]),
             ("      Unders", [r for r in both if not team(r) and not is_a(r)]),
             ("      Moneylines + spreads", [r for r in both if team(r)]),
             ("      NFL", [r for r in both if r["league"] == "NFL"]),
             ("🔥 Hot only", [r for r in rest if r["type"] == "LEAN"]),
             ("🐋 Big bet only", [r for r in rest if r["type"] == "BIG"]),
             ("🤝 Exchanges agreed", [r for r in rows if r.get("match") == "agree-v2"]),
             ("Player props", [r for r in rows if not is_game(r)]),
             ("Game lines", [r for r in rows if is_game(r)])]
    out = [f"{name}: {summary(part)}" for name, part in parts if part]
    clv = [float(r["clv_cents"]) for r in unique(rows) if r.get("clv_cents") not in (None, "")]
    if clv:
        out.append(f"Beat the last pregame price: {sum(c > 0 for c in clv)} of {len(clv)}, "
                   f"average {sum(clv) / len(clv):+.1f}¢")
    return out


def late_price(row):
    """The same play, priced at the last check before the game. None if it had already left the page."""
    last, seen = float(row["last_price"] or 0), datetime.fromisoformat(row["last_seen"])
    if not 0 < last < 1 or (start_of(row) - seen).total_seconds() > LATE_MINUTES * 60:
        return None
    if row["result"] in ("PUSH", "VOID"):
        return {**row, "alert_time": row["last_seen"]}
    paid = (float(row["units"]) + 1) * float(row["price"])
    return {**row, "units": paid / last - 1, "alert_time": row["last_seen"]}


def site_lines(rows):
    props = lambda main: [r for r in rows if r["stat"] not in GAME_STATS and (r["main"] == "True") == main]
    parts = [("Moneylines + spreads", [r for r in rows if r["stat"] in ("Moneyline", "Spread")]),
             ("Player props, main lines", props(True)), ("Player props, alternate lines", props(False)),
             ("Game totals", [r for r in rows if r["stat"] == "Total"]),
             ("NFL", [r for r in rows if r["league"] == "NFL"]),
             ("🤝 Exchanges agreed", [r for r in rows if r["match"] == "agree-v2"]),
             ("↔️ Exchanges opposite", [r for r in rows if r["match"] == "split-v2"])]
    out = [f"{name}: {summary(part)}" for name, part in parts if part]
    late = [x for x in map(late_price, rows) if x]
    if late:
        out.append(f"Still showing just before the game, at that price: {summary(late)}")
    return out


def star_report(grades, log, new):
    """The plan's picks, worked out from the log so they match the website's stars exactly."""
    picks = star_plays(with_day(log))
    mine = [g for g in grades if g["key"] in picks]
    if not mine:
        return ""

    def lines(rows):
        props = [r for r in rows if r["stat"] not in GAME_STATS]
        parts = [("Props, +150 to -149", [r for r in props if float(r["price"]) >= 0.40]),
                 ("Props, longer than +150", [r for r in props if float(r["price"]) < 0.40]),
                 ("Moneylines + spreads", [r for r in rows if r["stat"] in GAME_STATS])]
        return [f"{name}: {summary(part)}" for name, part in parts if part]

    out = ["**⭐ Starred plays**"]
    for day in sorted({g["game_date"] for g in new if g["key"] in picks})[-3:] or [max(g["game_date"] for g in mine)]:
        rows = [g for g in mine if g["game_date"] == day]
        out += ["", f"**{datetime.fromisoformat(day).strftime('%a %b %-d')}: {summary(rows)}**", *lines(rows)]
    return "\n".join(out + ["", f"**All time: {summary(mine)}**", *lines(mine), "", ""])


def site_report(grades, new, pending):
    days = defaultdict(list)
    for g in grades:
        days[g["game_date"]].append(g)
    out = [f"**🌐 Website hot + big** · {len(new)} newly graded"]
    for day in sorted({g["game_date"] for g in new})[-3:] or sorted(days)[-1:]:
        out += ["", f"**{datetime.fromisoformat(day).strftime('%a %b %-d')}: {summary(days[day])}**",
                *site_lines(days[day])]
        waiting = len({play_id(p) for p in pending if p["game_date"] == day})
        if waiting:
            out.append(f"Still waiting on {waiting} plays")
    if grades:
        out += ["", f"**All time: {summary(grades)}**", *site_lines(grades)]
    return "\n".join(out + ["", ""])


def build_report(grades, new, pending, notes):
    days = defaultdict(list)
    for g in grades:
        days[g["game_date"]].append(g)
    show = sorted({g["game_date"] for g in new})[-3:] or sorted(days)[-1:]
    out = [f"**📋 Discord and logged alerts** · {len(new)} newly graded"]
    for day in show:
        label = datetime.fromisoformat(day).strftime("%a %b %-d")
        waiting = len({play_id(p) for p in pending if p["game_date"] == day})
        out += ["", f"**{label} total: {summary(days[day])}**", *breakdown(days[day])]
        if waiting:
            out.append(f"Still waiting on {waiting} plays")
    if grades:
        out += ["", f"**All time: {summary(grades)}**", *breakdown(grades)]
    else:
        out += ["", "Nothing has been graded yet."]
    if notes:
        out += ["", f"⚠️ {len(notes)} need a look:", *notes[:5]]
    return "\n".join(out)


def send_discord(text):
    hook = os.environ.get("DISCORD_WEBHOOK_URL")
    if not hook:
        return
    chunk = ""
    for line in text.split("\n") + [None]:
        if line is None or len(chunk) + len(line) > 1900:
            if chunk.strip():
                req = urllib.request.Request(
                    hook, json.dumps({"content": chunk, "allowed_mentions": {"parse": []}}).encode(),
                    {"Content-Type": "application/json", "User-Agent": "prop-flow/1.0"})
                urllib.request.urlopen(req, timeout=30).close()
            chunk = ""
        if line is not None:
            chunk += line + "\n"


def grade_file(log_file, grades_file, fields):
    """Grade whatever is new in one log. Returns (all grades, new, pending, notes, errors)."""
    grades = read_csv(grades_file)
    done, new, pending, notes, errors = {g["key"] for g in grades}, [], [], [], 0
    for row in read_csv(log_file):
        start = start_of(row)
        if row["key"] in done or not start:
            continue
        row["game_date"] = start.astimezone(ET).date().isoformat()
        result = units = None
        source = note = ""
        if time.time() > start.timestamp() + HOURS_AFTER_START * 3600:
            try:
                result, units, source, note = grade(row)
            except Exception as e:            # one bad market must not stop the rest
                errors += 1
                print(f"  ! {row['key']}: {type(e).__name__} {e}")
        if result is None:
            pending.append(row)
            if note:
                notes.append(f"{row['player']} {row['side']} {row['stat']}: {note}")
            continue
        done.add(row["key"])
        new.append({**{f: row.get(f, "") for f in fields}, "result": result, "units": units, "source": source,
                    "graded_at": datetime.now(timezone.utc).isoformat(timespec="seconds")})
    grades += new
    if new:
        with grades_file.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fields, extrasaction="ignore")
            w.writeheader()
            w.writerows(grades)
    return grades, new, pending, notes, errors


def main():
    site, site_new, site_pending, site_notes, site_errors = grade_file(SITE_FILE, SITE_GRADES_FILE, SITE_FIELDS)
    grades, new, pending, notes, errors = grade_file(LOG_FILE, GRADES_FILE, FIELDS)
    notes, errors = notes + site_notes, errors + site_errors
    text = star_report(grades, read_csv(LOG_FILE), new)
    text += site_report(site, site_new, site_pending) if site or site_pending else ""
    text += build_report(grades, new, pending, sorted(set(notes)))
    if errors:
        text += f"\n⚠️ {errors} lookups failed. Run the grader again to retry them."
    print(text)
    print("Sources:", dict(Counter(g["source"] for g in new)))
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text.replace("\n", "  \n"))
    send_discord(text)


if __name__ == "__main__":
    main()
