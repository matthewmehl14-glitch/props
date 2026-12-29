#!/usr/bin/env python3
"""NBA + NHL player prop money flow from Kalshi, Novig and Polymarket public feeds.

No API keys needed. Standard library only.
    python flow.py              pull data, write site/data.json, send Discord alerts
    python flow.py --no-alerts  same, without Discord or the alert log

"Money" always means TAKER dollars: what was risked by whoever crossed the spread.
Trades after game start are ignored.
"""
import csv, io, json, os, re, sys, time, unicodedata
import urllib.error, urllib.parse, urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

# ---------------- settings ----------------
BIG_TRADE = 250          # one order risking at least this many dollars
LEAN_MIN_DOLLARS = 500   # total taker dollars needed before a lean counts
LEAN_SHARE = 0.75        # share of taker dollars on one side
LEAN_MOVE = 0.02         # price must also have moved this far toward that side
PRICE_RANGE = (0.10, 0.90)   # ignore extreme prices for alerts
MIN_CONTRACTS = 50       # skip markets with fewer $1 contracts traded
FRESH_MINUTES = 60       # never alert on a big trade older than this
MAX_ALERTS = 10          # per run
AGREE_MIN_DOLLARS = 50   # exchanges need this much taker money to count as agreeing
MAX_HOURS_AHEAD = 12     # only games starting within this many hours
WORKERS = 4

KALSHI = "https://api.elections.kalshi.com/trade-api/v2"
NOVIG = "https://api.novig.com/v3/public"
POLY_MARKETS = "https://gamma-api.polymarket.com/markets"
POLY_TRADES = "https://data-api.polymarket.com/v2/trades"
NOVIG_FILES = "https://data.novig.com/reporting/trade-data"

# Series with no open markets are simply skipped.
KALSHI_SERIES = {
    "KXNBAPTS": ("NBA", "Points"), "KXNBAREB": ("NBA", "Rebounds"),
    "KXNBAAST": ("NBA", "Assists"), "KXNBA3PT": ("NBA", "Threes"),
    "KXNBASTL": ("NBA", "Steals"), "KXNBABLK": ("NBA", "Blocks"),
    "KXNBAPRA": ("NBA", "Pts+Reb+Ast"),
    "KXNHLGOAL": ("NHL", "Goals"), "KXNHLPTS": ("NHL", "Points"),
    "KXNHLAST": ("NHL", "Assists"), "KXNHLSAVE": ("NHL", "Saves"),
}
NOVIG_TYPES = {
    "NBA": {"POINTS": "Points", "REBOUNDS": "Rebounds", "ASSISTS": "Assists",
            "THREE_POINTERS_MADE": "Threes", "STEALS": "Steals", "BLOCKS": "Blocks",
            "POINTS_REBOUNDS_ASSISTS": "Pts+Reb+Ast", "POINTS_REBOUNDS": "Pts+Reb",
            "POINTS_ASSISTS": "Pts+Ast", "REBOUNDS_ASSISTS": "Reb+Ast"},
    "NHL": {"PLAYER_GOALS": "Goals", "POINTS": "Points", "ASSISTS": "Assists",
            "SHOTS_ON_GOAL": "Shots on goal", "SAVES": "Saves"},
}
POLY_TYPES = {
    "nba": {"points": "Points", "rebounds": "Rebounds", "assists": "Assists", "threes": "Threes",
            "steals": "Steals", "blocks": "Blocks", "assists_points_rebounds": "Pts+Reb+Ast"},
    "nhl": {"hockey_player_goals": "Goals", "hockey_player_points": "Points",
            "hockey_player_assists": "Assists", "hockey_player_saves": "Saves",
            "hockey_player_shots_on_goal": "Shots on goal"},
}

ROOT = Path(__file__).resolve().parent
STATE_FILE = ROOT / "state" / "state.json"
DATA_FILE = ROOT / "site" / "data.json"
LOG_FILE = ROOT / "alerts_log.csv"
LOG_FIELDS = ["alert_time", "type", "exchange", "league", "player", "stat", "side", "line",
              "price", "dollars", "start", "latest_price", "latest_time", "clv_cents", "key"]
ET = ZoneInfo("America/New_York")
CT = ZoneInfo("America/Chicago")


# ---------------- helpers ----------------
def fetch(url, params=None, raw=False, tries=5):
    if params:
        url += "?" + urllib.parse.urlencode(params, safe=",")
    for attempt in range(tries):
        req = urllib.request.Request(url, headers={"User-Agent": "prop-flow/1.0"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                body = r.read()
            return body if raw else json.loads(body)
        except urllib.error.HTTPError as e:
            if e.code != 429 and e.code < 500 or attempt == tries - 1:
                raise
            retry = e.headers.get("Retry-After", "")
            time.sleep(min(int(retry), 60) if retry.isdigit() else 2 ** attempt)
        except (urllib.error.URLError, TimeoutError, ConnectionError):
            if attempt == tries - 1:
                raise
            time.sleep(2 ** attempt)


def pages(url, params, items_key, next_key, cursor_param):
    params = dict(params)
    while True:
        page = fetch(url, params)
        yield from page.get(items_key) or []
        cursor = page.get(next_key)
        if not cursor or cursor == params.get(cursor_param):
            return
        params[cursor_param] = cursor


def parse_ts(s):
    """ISO time -> unix seconds."""
    d = datetime.fromisoformat(s.replace("Z", "+00:00"))
    return (d if d.tzinfo else d.replace(tzinfo=timezone.utc)).timestamp()


def norm_name(name):
    s = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    s = re.sub(r"[^a-z ]", "", s.replace("-", " "))
    return " ".join(w for w in s.split() if w not in {"jr", "sr", "ii", "iii", "iv"})


def american(p):
    if not 0 < p < 1:
        return "n/a"
    return f"-{round(100 * p / (1 - p))}" if p >= 0.5 else f"+{round(100 * (1 - p) / p)}"


def mid_price(bid, ask, last):
    """Over price: midpoint when the market is tight, otherwise the last trade."""
    if bid and ask and 0 < ask - bid <= 0.10:
        return round((bid + ask) / 2, 4)
    return last


# ---------------- Kalshi ----------------
def kalshi_markets():
    out = []
    for series, (league, stat) in KALSHI_SERIES.items():
        n = 0
        for m in pages(f"{KALSHI}/markets", {"series_ticker": series, "status": "open", "limit": 1000},
                       "markets", "cursor", "cursor"):
            d = re.search(r"-(\d{2}[A-Z]{3}\d{2})", m["event_ticker"])
            if not d or m.get("floor_strike") is None or ":" not in m.get("title", ""):
                continue
            n += 1
            finish = m.get("occurrence_datetime") or m.get("expected_expiration_time")
            out.append({
                "id": "K:" + m["ticker"], "ref": m["ticker"], "exchange": "Kalshi",
                "league": league, "stat": stat, "player": m["title"].split(":")[0].strip(),
                "line": float(m["floor_strike"]),
                "date": datetime.strptime(d.group(1).title(), "%y%b%d").date().isoformat(),
                # Kalshi lists the expected finish, not tip-off. Replaced by Novig's start if known.
                "start": parse_ts(finish) - 3 * 3600 if finish else None, "start_est": True,
                "volume": float(m.get("volume_fp") or 0),
                "bid": float(m.get("yes_bid_dollars") or 0), "ask": float(m.get("yes_ask_dollars") or 0),
            })
        print(f"  Kalshi {series}: {n} open markets")
    return out


def kalshi_orders(m):
    """Fills in the same second on the same side are treated as one order."""
    groups = {}
    for t in pages(f"{KALSHI}/markets/trades", {"ticker": m["ref"], "limit": 1000},
                   "trades", "cursor", "cursor"):
        side = "over" if (t.get("taker_outcome_side") or t.get("taker_side")) == "yes" else "under"
        price = float(t["yes_price_dollars"] if side == "over" else t["no_price_dollars"])
        qty, ts = float(t["count_fp"]), parse_ts(t["created_time"])
        g = groups.setdefault((int(ts), side), {"ts": int(ts), "side": side, "qty": 0, "cost": 0})
        g["qty"] += qty
        g["cost"] += qty * price
    return list(groups.values())


# ---------------- Novig ----------------
def novig_markets():
    out = []
    for league, types in NOVIG_TYPES.items():
        n = 0
        for m in pages(f"{NOVIG}/catalog/markets",
                       {"league": league, "marketType": ",".join(types),
                        "eventStatus": "OPEN_PREGAME", "limit": 5000}, "items", "next", "after"):
            sides = {o.get("side"): o for o in m.get("outcomes", [])}
            name = re.match(r"^(.+?)\s+\d+(?:\.\d+)?\s+[A-Z_]+$", m.get("description", ""))
            if m.get("strike") is None or not name or not {"OVER", "UNDER"} <= sides.keys():
                continue
            n += 1
            start = m["startsTs"] / 1000
            under_bid = float((sides["UNDER"].get("bid") or {}).get("price") or 0)
            out.append({
                "id": "N:" + m["marketId"], "ref": m["marketId"], "exchange": "Novig",
                "league": league, "stat": types[m["marketType"]], "player": name.group(1),
                "line": float(m["strike"]),
                "date": datetime.fromtimestamp(start, ET).date().isoformat(),
                "start": start, "start_est": False,
                "volume": (m.get("volume") or 0) / 100,      # Novig API contracts pay 1 cent
                "bid": float((sides["OVER"].get("bid") or {}).get("price") or 0),
                "ask": 1 - under_bid if under_bid else 0,
                "over_id": sides["OVER"]["outcomeId"],
            })
        print(f"  Novig {league}: {n} open prop markets")
    return out


def novig_takes(market_id):
    """API fills grouped into taker orders, keeping the outcome exactly as reported."""
    takes = {}
    for t in pages(f"{NOVIG}/catalog/markets/{market_id}/trades", {"limit": 5000},
                   "items", "next", "after"):
        g = takes.setdefault((t["takeId"], t["outcomeId"]),
                             {"ts": t["ts"] / 1000, "outcome": t["outcomeId"], "qty": 0, "cost": 0})
        g["qty"] += t["qty"] / 100
        g["cost"] += t["qty"] / 100 * float(t["price"])
    return list(takes.values())


def novig_orders(m, basis):
    out = []
    for t in novig_takes(m["ref"]):
        over, cost = t["outcome"] == m["over_id"], t["cost"]
        if basis == "maker":           # reported outcome is the resting order's side: flip it
            over, cost = not over, t["qty"] - cost
        out.append({"ts": t["ts"], "side": "over" if over else "under", "qty": t["qty"], "cost": cost})
    return out


def novig_side_basis():
    """Is outcomeId in Novig's trade feed the taker's side or the maker's?

    The API docs don't say outright. Novig's daily CSV labels TAKER rows explicitly, so match the
    same trades in both and see. Returns 'taker', 'maker', or None if it can't be proven.
    """
    dates = [str(d) for d in fetch(f"{NOVIG_FILES}/index.json")["dates"]]
    day = max(dates)
    req = urllib.request.Request(f"{NOVIG_FILES}/{day}/trades.csv", headers={"User-Agent": "prop-flow/1.0"})
    by_market = defaultdict(list)
    with urllib.request.urlopen(req, timeout=120) as r:
        for row in csv.DictReader(io.TextIOWrapper(r, "utf-8-sig")):
            if row["side"] == "TAKER" and row["tradeType"] == "STRAIGHT" and row["league"] in NOVIG_TYPES:
                by_market[row["marketId"]].append(row)
    votes = Counter()
    # Mid-sized markets: enough trades to match, few enough to stay unambiguous.
    for mid in sorted(by_market, key=lambda k: abs(len(by_market[k]) - 10))[:15]:
        try:
            takes = novig_takes(mid)
        except urllib.error.HTTPError:
            continue
        for row in by_market[mid]:
            ts, qty = parse_ts(row["timestamp"]), float(row["qty"])
            hits = {t["outcome"] for t in takes
                    if abs(t["ts"] - ts) <= 1 and abs(t["qty"] - qty) <= max(0.011, qty * 0.001)}
            if len(hits) == 1:
                votes["taker" if row["outcomeId"] in hits else "maker"] += 1
    total = sum(votes.values())
    print(f"  Novig side check against {day} file: {dict(votes)}")
    if total >= 10:
        side, n = votes.most_common(1)[0]
        if n / total >= 0.95:
            return side
    return None


# ---------------- Polymarket ----------------
def poly_markets():
    out = []
    for league, types in POLY_TYPES.items():
        n = 0
        for kind, stat in types.items():
            offset = 0
            while True:
                page = fetch(POLY_MARKETS, {"closed": "false", "sports_market_types": kind,
                                            "volume_num_min": MIN_CONTRACTS, "order": "id",
                                            "ascending": "false", "limit": 100, "offset": offset})
                if not page:
                    break
                offset += len(page)
                for m in page:
                    # The slug prefix separates the NBA from other leagues using the same types.
                    if (not m.get("slug", "").startswith(league + "-") or m.get("line") is None
                            or not m.get("gameStartTime") or ":" not in m.get("question", "")):
                        continue
                    n += 1
                    start = parse_ts(m["gameStartTime"])
                    out.append({
                        "id": "P:" + m["conditionId"], "ref": m["conditionId"], "exchange": "Polymarket",
                        "league": league.upper(), "stat": stat,
                        "player": m["question"].split(":")[0].strip(), "line": float(m["line"]),
                        "date": datetime.fromtimestamp(start, ET).date().isoformat(),
                        "start": start, "start_est": False, "volume": float(m.get("volume") or 0),
                        "bid": float(m.get("bestBid") or 0), "ask": float(m.get("bestAsk") or 0),
                    })
        print(f"  Polymarket {league.upper()}: {n} traded prop markets")
    return out


def poly_orders(m):
    """The feed defaults to one row per fill, on the taker's side. Selling Yes counts as the under."""
    groups, params = {}, {"condition": m["ref"], "limit": 1000}
    while True:
        page = fetch(POLY_TRADES, params)
        for t in page.get("data") or []:
            outcome = str(t["outcome"]).lower()
            if outcome not in ("yes", "no", "over", "under"):
                continue
            over, price, qty = outcome in ("yes", "over"), float(t["price"]), float(t["size"])
            if t["side"] == "SELL":
                over, price = not over, 1 - price
            side = "over" if over else "under"
            g = groups.setdefault((t["timestamp"], side, t.get("proxy_wallet")),
                                  {"ts": t["timestamp"], "side": side, "qty": 0, "cost": 0})
            g["qty"] += qty
            g["cost"] += qty * price
        cursor = (page.get("pagination") or {}).get("next_cursor")
        if not cursor:
            return list(groups.values())
        params = {"cursor": cursor}      # the cursor carries the filters and page size


# ---------------- analysis ----------------
def summarize(orders, start):
    orders = sorted((o for o in orders if o["qty"] > 0 and (not start or o["ts"] < start)),
                    key=lambda o: o["ts"])
    if not orders:
        return None
    for o in orders:
        o["price"] = o["cost"] / o["qty"]
        o["over_price"] = o["price"] if o["side"] == "over" else 1 - o["price"]
    big = [o for o in orders if o["cost"] >= BIG_TRADE and PRICE_RANGE[0] <= o["price"] <= PRICE_RANGE[1]]
    return {
        "over": round(sum(o["cost"] for o in orders if o["side"] == "over"), 2),
        "under": round(sum(o["cost"] for o in orders if o["side"] == "under"), 2),
        "orders": len(orders),
        "first": round(orders[0]["over_price"], 4), "last": round(orders[-1]["over_price"], 4),
        "last_ts": int(orders[-1]["ts"]),
        "big": [{"ts": int(o["ts"]), "side": o["side"], "price": round(o["price"], 4),
                 "dollars": round(o["cost"], 2)} for o in big[-20:]],
    }


def lean(row):
    """Heavy one-sided taker money that also moved the price its way."""
    total = row["over"] + row["under"]
    if total < LEAN_MIN_DOLLARS:
        return None
    side = "over" if row["over"] >= row["under"] else "under"
    move = row["now"] - row["first"]
    if side == "under":
        move = -move
    price = row["now"] if side == "over" else 1 - row["now"]
    if row[side] / total >= LEAN_SHARE and move >= LEAN_MOVE and PRICE_RANGE[0] <= price <= PRICE_RANGE[1]:
        return side
    return None


def build_rows(markets, state, basis):
    # Use the other exchanges' real start times for the same player's Kalshi markets.
    starts = {(m["league"], m["date"], norm_name(m["player"])): m["start"]
              for m in markets if not m["start_est"]}
    for m in markets:
        if m["start_est"]:
            real = starts.get((m["league"], m["date"], norm_name(m["player"])))
            if real:
                m["start"], m["start_est"] = real, False
    now = time.time()
    latest = now + MAX_HOURS_AHEAD * 3600
    active = [m for m in markets if m["volume"] >= MIN_CONTRACTS and m["start"] and now < m["start"] <= latest
              and (m["exchange"] != "Novig" or basis)]
    old, cache = state.get("cache", {}), {}

    def work(m):
        stamp = [m["volume"], m["start"], basis]
        hit = old.get(m["id"])
        if hit and hit["stamp"] == stamp:       # nothing traded since last run
            return m, stamp, hit["sum"]
        try:
            orders = (kalshi_orders(m) if m["exchange"] == "Kalshi" else
                      poly_orders(m) if m["exchange"] == "Polymarket" else novig_orders(m, basis))
            return m, stamp, summarize(orders, m["start"])
        except Exception as e:
            print(f"  ! trades failed for {m['ref']}: {e}")
            return m, None, hit["sum"] if hit else None

    rows = []
    with ThreadPoolExecutor(WORKERS) as pool:
        for m, stamp, s in pool.map(work, active):
            if stamp:
                cache[m["id"]] = {"stamp": stamp, "sum": s}
            if not s:
                continue
            row = {k: m[k] for k in ("id", "exchange", "league", "stat", "player", "line", "date",
                                     "start", "start_est")}
            row.update(s)
            row["now"] = mid_price(m["bid"], m["ask"], s["last"])
            row["lean"] = lean(row)
            rows.append(row)
    state["cache"] = cache

    # Same player, stat, line and date on two or more exchanges, leaning the same way.
    groups = defaultdict(list)
    for r in rows:
        r["match"] = None
        if r["over"] + r["under"] < AGREE_MIN_DOLLARS:
            continue
        groups[(r["league"], r["date"], norm_name(r["player"]), r["stat"], r["line"])].append(r)
    for g in groups.values():
        tops = {("over" if r["over"] >= r["under"] else "under") for r in g}
        both = len({r["exchange"] for r in g}) >= 2
        for r in g:
            r["match"] = ("agree" if len(tops) == 1 else "split") if both else None
    rows.sort(key=lambda r: (r["lean"] is None, -(r["over"] + r["under"])))
    return rows


# ---------------- alerts ----------------
def find_alerts(rows, sent):
    now, out = time.time(), []
    for r in rows:
        base = {"exchange": r["exchange"], "league": r["league"], "player": r["player"],
                "stat": r["stat"], "line": r["line"], "start": r["start"], "id": r["id"],
                "match": r["match"]}
        if r["lean"]:
            side = r["lean"]
            price = r["now"] if side == "over" else 1 - r["now"]
            out.append({**base, "type": "LEAN", "side": side, "price": price, "dollars": r[side],
                        "share": r[side] / (r["over"] + r["under"]), "key": f"{r['id']}|lean|{side}"})
        for b in r["big"]:
            if now - b["ts"] <= FRESH_MINUTES * 60:
                out.append({**base, "type": "BIG", "side": b["side"], "price": b["price"],
                            "dollars": b["dollars"], "share": None,
                            "key": f"{r['id']}|big|{b['ts']}|{b['side']}"})
    out = [a for a in out if a["key"] not in sent]
    return sorted(out, key=lambda a: -a["dollars"])[:MAX_ALERTS]


def send_discord(alerts):
    hook = os.environ.get("DISCORD_WEBHOOK_URL")
    if not hook or not alerts:
        return
    lines = []
    for a in alerts:
        head = "🐋 Big trade" if a["type"] == "BIG" else "📈 One-sided money"
        extra = f", {a['share']:.0%} of taker money" if a["share"] else ""
        both = " · exchanges agree" if a["match"] == "agree" else ""
        when = datetime.fromtimestamp(a["start"], CT).strftime("%a %-I:%M %p CT") if a["start"] else ""
        lines.append(f"**{head}** · {a['league']} · {a['exchange']}{both}\n"
                     f"{a['player']} {a['side'].title()} {a['line']:g} {a['stat']} at "
                     f"{a['price'] * 100:.0f}¢ ({american(a['price'])})\n"
                     f"${a['dollars']:,.0f}{extra} · {when}")
    # Discord's limit is 2,000 characters a message.
    chunk = ""
    for line in lines + [None]:
        if line is None or len(chunk) + len(line) > 1800:
            if chunk:
                req = urllib.request.Request(
                    hook, json.dumps({"content": chunk, "allowed_mentions": {"parse": []}}).encode(),
                    {"Content-Type": "application/json", "User-Agent": "prop-flow/1.0"})
                urllib.request.urlopen(req, timeout=30).close()
            chunk = ""
        if line:
            chunk += line + "\n\n"


def update_log(alerts, rows):
    """Append new alerts, and refresh the pregame price on open ones so CLV can be measured."""
    log = []
    if LOG_FILE.exists():
        with LOG_FILE.open(newline="", encoding="utf-8") as f:
            log = list(csv.DictReader(f))
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    for a in alerts:
        log.append({"alert_time": now, "type": a["type"], "exchange": a["exchange"], "league": a["league"],
                    "player": a["player"], "stat": a["stat"], "side": a["side"], "line": a["line"],
                    "price": round(a["price"], 4), "dollars": round(a["dollars"], 2),
                    "start": datetime.fromtimestamp(a["start"], timezone.utc).isoformat() if a["start"] else "",
                    "key": a["key"]})
    live = {r["id"]: r for r in rows}
    for e in log:
        r = live.get(e["key"].split("|")[0])
        if r:
            p = r["now"] if e["side"] == "over" else 1 - r["now"]
            e["latest_price"], e["latest_time"] = round(p, 4), now
            e["clv_cents"] = round((p - float(e["price"])) * 100, 1)
    if log:
        with LOG_FILE.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, LOG_FIELDS)
            w.writeheader()
            w.writerows(log)


# ---------------- main ----------------
def main():
    alerts_on = "--no-alerts" not in sys.argv
    state = json.loads(STATE_FILE.read_text()) if STATE_FILE.exists() else {}
    markets, errors = [], []
    for name, fn in (("Kalshi", kalshi_markets), ("Novig", novig_markets),
                     ("Polymarket", poly_markets)):
        try:
            markets += fn()
        except Exception as e:
            errors.append(f"{name} unavailable: {e}")
            print(f"  ! {errors[-1]}")
    if len(errors) == 3:
        sys.exit("All exchanges failed; keeping the last published page.")

    check = state.get("novig_side", {})
    if time.time() - check.get("ts", 0) > 7 * 86400:
        try:
            basis = novig_side_basis()
        except Exception as e:
            print(f"  ! Novig side check failed: {e}")
            basis = None
        if basis:
            check = state["novig_side"] = {"basis": basis, "ts": time.time()}
    basis = check.get("basis")
    if not basis and any(m["exchange"] == "Novig" for m in markets):
        errors.append("Novig left out: couldn't confirm which side its takers were on")

    rows = build_rows(markets, state, basis)
    if alerts_on:
        cutoff = time.time() - 4 * 86400
        sent = {k: t for k, t in state.get("sent", {}).items() if t > cutoff}
        alerts = find_alerts(rows, sent)
        send_discord(alerts)
        update_log(alerts, rows)
        sent.update({a["key"]: time.time() for a in alerts})
        state["sent"] = sent
        print(f"  {len(alerts)} new alerts")

    DATA_FILE.parent.mkdir(exist_ok=True)
    DATA_FILE.write_text(json.dumps({"updated": int(time.time()), "errors": errors, "rows": rows}))
    STATE_FILE.parent.mkdir(exist_ok=True)
    STATE_FILE.write_text(json.dumps(state))
    print(f"  {len(rows)} props with pregame trades")


if __name__ == "__main__":
    main()
