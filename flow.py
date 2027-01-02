#!/usr/bin/env python3
"""Player prop and game line money flow from Kalshi, Novig and Polymarket public feeds.

No API keys needed. Standard library only.
    python flow.py              pull data, write site/data.json, send Discord alerts
    python flow.py --no-alerts  same, without Discord or the alert log

"Money" always means TAKER dollars: what was risked by whoever crossed the spread.
Trades after game start are ignored.
"""
import csv, io, json, os, re, sys, threading, time, unicodedata
import urllib.error, urllib.parse, urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

# ---------------- settings ----------------
# Player props and game lines trade at very different sizes, so each has its own cutoffs (dollars).
#   big:   one order risking at least this much
#   lean:  total taker dollars needed before a lean counts
#   agree: taker dollars an exchange needs to count as agreeing
#   min:   skip markets with fewer $1 contracts traded than this
LIMITS = {
    "prop": {"big": 250, "lean": 500, "agree": 50, "min": 50},
    "game": {"big": 5000, "lean": 10000, "agree": 500, "min": 500},
}
LEAN_SHARE = 0.75        # share of taker dollars on one side
AGREE_SHARE = 0.60       # an exchange leans when this much of its money is on one side
NEAR_PRICE = 0.07        # lines priced this close are treated as the same bet when comparing exchanges
LEAN_MOVE = 0.02         # price must also have moved this far toward that side
PRICE_RANGE = (0.10, 0.90)   # ignore extreme prices for alerts
FRESH_MINUTES = 60       # never alert on a big trade older than this
MAX_ALERTS = 10          # per run, for props and game lines separately. The NFL gets its own
MAX_HOURS_AHEAD = 12     # only games starting within this many hours
RUN_SECONDS = 180        # stop loading trades this long after starting; the next run picks up the rest
STAR_PROP_MAX = 0.60     # starred props must be cheaper than this (longer than -150)
GAME_LINE_RANGE = (0.15, 0.85)   # skip spreads and totals priced outside this (far-off alternate lines)
REQUESTS_PER_SECOND = 15 # per exchange. Kalshi's basic limit works out to about 20
WORKERS = 8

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
    "KXNFLPASSYDS": ("NFL", "Pass yards"), "KXNFLPASSTDS": ("NFL", "Pass TDs"),
    "KXNFLRSHYDS": ("NFL", "Rush yards"), "KXNFLRECYDS": ("NFL", "Rec yards"),
    "KXNFLREC": ("NFL", "Receptions"), "KXNFLANYTD": ("NFL", "Touchdowns"),
}
NOVIG_TYPES = {
    "NBA": {"POINTS": "Points", "REBOUNDS": "Rebounds", "ASSISTS": "Assists",
            "THREE_POINTERS_MADE": "Threes", "STEALS": "Steals", "BLOCKS": "Blocks",
            "POINTS_REBOUNDS_ASSISTS": "Pts+Reb+Ast", "POINTS_REBOUNDS": "Pts+Reb",
            "POINTS_ASSISTS": "Pts+Ast", "REBOUNDS_ASSISTS": "Reb+Ast"},
    "NHL": {"PLAYER_GOALS": "Goals", "POINTS": "Points", "ASSISTS": "Assists",
            "SHOTS_ON_GOAL": "Shots on goal", "SAVES": "Saves"},
    "NFL": {"PASSING_YARDS": "Pass yards", "PASSING_TOUCHDOWNS": "Pass TDs",
            "PASSING_COMPLETIONS": "Completions", "PASSING_ATTEMPTS": "Pass attempts",
            "INTERCEPTIONS_THROWN": "Interceptions", "RUSHING_YARDS": "Rush yards",
            "RUSHING_ATTEMPTS": "Rush attempts", "RECEIVING_YARDS": "Rec yards", "RECEPTIONS": "Receptions",
            "RUSHING_AND_RECEIVING_YARDS": "Rush+Rec yards", "PASSING_AND_RUSHING_YARDS": "Pass+Rush yards",
            "TOUCHDOWNS": "Touchdowns", "LONGEST_RECEPTION": "Longest reception", "LONGEST_RUSH": "Longest rush",
            "KICKING_POINTS": "Kicking points", "FIELD_GOALS_MADE": "Field goals"},
}
POLY_TYPES = {
    "nba": {"points": "Points", "rebounds": "Rebounds", "assists": "Assists", "threes": "Threes",
            "steals": "Steals", "blocks": "Blocks", "assists_points_rebounds": "Pts+Reb+Ast"},
    "nhl": {"hockey_player_goals": "Goals", "hockey_player_points": "Points",
            "hockey_player_assists": "Assists", "hockey_player_saves": "Saves",
            "hockey_player_shots_on_goal": "Shots on goal"},
    "nfl": {"passing_yards": "Pass yards", "passing_touchdowns": "Pass TDs",
            "passing_completions": "Completions", "passing_attempts": "Pass attempts",
            "rushing_yards": "Rush yards", "receiving_yards": "Rec yards", "receptions": "Receptions",
            "anytime_touchdowns": "Touchdowns", "longest_reception": "Longest reception",
            "longest_rush": "Longest rush"},
}

# Game lines: our league name -> each exchange's code for it.
GAME_LEAGUES = {
    "NBA": {"kalshi": "KXNBA", "novig": "NBA", "poly": "nba", "tag": 745},
    "NHL": {"kalshi": "KXNHL", "novig": "NHL", "poly": "nhl", "tag": 899},
    "NFL": {"kalshi": "KXNFL", "novig": "NFL", "poly": "nfl", "tag": 450},
    "NCAAM": {"kalshi": "KXNCAAMB", "novig": "NCAAB", "poly": "cbb", "tag": 101954},
    "NCAAW": {"kalshi": "KXNCAAWB", "novig": "NCAAWB", "poly": "cwbb", "tag": 102003},
}
# nickname: place names the exchanges use (Kalshi writes "Los Angeles L", "New York R")
PRO_TEAMS = {
    "NBA": {"Hawks": "atlanta", "Celtics": "boston", "Nets": "brooklyn", "Hornets": "charlotte",
            "Bulls": "chicago", "Cavaliers": "cleveland", "Mavericks": "dallas", "Nuggets": "denver",
            "Pistons": "detroit", "Warriors": "golden state", "Rockets": "houston", "Pacers": "indiana",
            "Clippers": "los angeles c", "Lakers": "los angeles l", "Grizzlies": "memphis",
            "Heat": "miami", "Bucks": "milwaukee", "Timberwolves": "minnesota",
            "Pelicans": "new orleans", "Knicks": "new york", "Thunder": "oklahoma city",
            "Magic": "orlando", "76ers": "philadelphia", "Suns": "phoenix", "Trail Blazers": "portland",
            "Kings": "sacramento", "Spurs": "san antonio", "Raptors": "toronto", "Jazz": "utah",
            "Wizards": "washington"},
    "NHL": {"Ducks": "anaheim", "Bruins": "boston", "Sabres": "buffalo", "Flames": "calgary",
            "Hurricanes": "carolina", "Blackhawks": "chicago", "Avalanche": "colorado",
            "Blue Jackets": "columbus", "Stars": "dallas", "Red Wings": "detroit", "Oilers": "edmonton",
            "Panthers": "florida", "Kings": "los angeles", "Wild": "minnesota", "Canadiens": "montreal",
            "Predators": "nashville", "Devils": "new jersey", "Islanders": "new york i",
            "Rangers": "new york r", "Senators": "ottawa", "Flyers": "philadelphia",
            "Penguins": "pittsburgh", "Sharks": "san jose", "Kraken": "seattle", "Blues": "st louis",
            "Lightning": "tampa bay", "Maple Leafs": "toronto", "Mammoth": "utah",
            "Canucks": "vancouver", "Golden Knights": "vegas", "Capitals": "washington",
            "Jets": "winnipeg"},
    "NFL": {"Cardinals": "arizona", "Falcons": "atlanta", "Ravens": "baltimore", "Bills": "buffalo",
            "Panthers": "carolina", "Bears": "chicago", "Bengals": "cincinnati", "Browns": "cleveland",
            "Cowboys": "dallas", "Broncos": "denver", "Lions": "detroit", "Packers": "green bay",
            "Texans": "houston", "Colts": "indianapolis", "Jaguars": "jacksonville", "Chiefs": "kansas city",
            "Raiders": "las vegas", "Chargers": "los angeles c", "Rams": "los angeles r",
            "Dolphins": "miami", "Vikings": "minnesota", "Patriots": "new england", "Saints": "new orleans",
            "Giants": "new york g", "Jets": "new york j", "Eagles": "philadelphia", "Steelers": "pittsburgh",
            "49ers": "san francisco", "Seahawks": "seattle", "Buccaneers": "tampa bay", "Titans": "tennessee",
            "Commanders": "washington"},
}

ROOT = Path(__file__).resolve().parent
STATE_FILE = ROOT / "state" / "state.json"
DATA_FILE = ROOT / "site" / "data.json"
LOG_FILE = ROOT / "alerts_log.csv"
SITE_FILE = ROOT / "site_log.csv"
SITE_FIELDS = ["key", "alert_time", "type", "exchange", "league", "player", "stat", "side", "line", "price",
               "dollars", "start", "match", "main", "last_seen", "last_price"]
LOG_FIELDS = ["alert_time", "type", "exchange", "league", "player", "stat", "side", "line",
              "price", "dollars", "start", "latest_price", "latest_time", "clv_cents", "key", "match", "main"]
ET = ZoneInfo("America/New_York")
CT = ZoneInfo("America/Chicago")


# ---------------- helpers ----------------
_lock, _next_slot = threading.Lock(), {}


def pace(url):
    """Space out requests so an exchange doesn't start refusing them."""
    host = urllib.parse.urlsplit(url).netloc
    with _lock:
        slot = max(time.time(), _next_slot.get(host, 0))
        _next_slot[host] = slot + 1 / REQUESTS_PER_SECOND
    time.sleep(max(0, slot - time.time()))


def fetch(url, params=None, raw=False, tries=5):
    if params:
        url += "?" + urllib.parse.urlencode(params, safe=",")
    for attempt in range(tries):
        req = urllib.request.Request(url, headers={"User-Agent": "prop-flow/1.0"})
        pace(url)
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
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


def norm_team(name):
    s = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    s = re.sub(r"[^a-z0-9 ]", "", s.replace("-", " "))
    words = s.split()
    if len(words) > 1:           # "St. John's" is Saint, "Ohio St." is State
        words = ["saint" if w == "st" and i == 0 else "state" if w == "st" else w
                 for i, w in enumerate(words)]
    s = " ".join(words)
    for short, full in (("uconn", "connecticut"), ("ole miss", "mississippi"),
                        ("nc state", "north carolina state"), ("umass", "massachusetts")):
        if s == short or s.startswith(short + " "):
            s = full + s[len(short):]
    return s


def team_name(league, name):
    """Pro teams become their nickname, so 'Los Angeles L' and 'Los Angeles Lakers' match."""
    if league in PRO_TEAMS:
        n = re.sub(r"[^a-z0-9 ]", "", unicodedata.normalize("NFKD", name)
                   .encode("ascii", "ignore").decode().lower()).strip()
        for nick, place in PRO_TEAMS[league].items():
            if n == place or n == nick.lower() or n.endswith(" " + nick.lower()):
                return nick
    return name.strip()


def same_team(a, b):
    """Equal, or one is the other plus a mascot ('Villanova' / 'Villanova Wildcats')."""
    a, b = norm_team(a), norm_team(b)
    return a == b or a.startswith(b + " ") or b.startswith(a + " ")


def game_market(exchange, league, stat, a, b, line, **rest):
    """Side A is stored as 'over' and side B as 'under', so props and games share the same math.
    For spreads, line is side A's number."""
    sides = {"Moneyline": [a, b], "Total": ["Over", "Under"]}.get(stat) or \
        [f"{a} {line:+g}", f"{b} {-line:+g}"]
    return {"kind": "game", "exchange": exchange, "league": league, "stat": stat, "a": a, "b": b,
            "player": f"{a} vs {b}", "line": line, "sides": sides, **rest}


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
                "id": "K:" + m["ticker"], "legs": [(m["ticker"], False)], "exchange": "Kalshi",
                "kind": "prop", "sides": ["Over", "Under"],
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


def kalshi_games():
    out = []
    for league, code in GAME_LEAGUES.items():
        prefix, teams, n = code["kalshi"], {}, 0
        for part in ("GAME", "SPREAD", "TOTAL"):
            for e in pages(f"{KALSHI}/events", {"series_ticker": prefix + part, "status": "open",
                                                "limit": 200}, "events", "cursor", "cursor"):
                names = re.split(r" (?:vs\.?|at) ", e["title"].split(": ")[0])
                abbrs = re.split(r" (?:vs\.?|at) ", e.get("sub_title", "").split(" (")[0])
                if len(names) == 2 and len(abbrs) == 2:
                    teams.setdefault(e["event_ticker"].split("-", 1)[1],
                                     ([team_name(league, x) for x in names], abbrs))
        money = {}
        for part, stat in (("GAME", "Moneyline"), ("SPREAD", "Spread"), ("TOTAL", "Total")):
            for m in pages(f"{KALSHI}/markets", {"series_ticker": prefix + part, "status": "open",
                                                 "limit": 1000}, "markets", "cursor", "cursor"):
                key = m["event_ticker"].split("-", 1)[1]
                d = re.match(r"\d{2}[A-Z]{3}\d{2}", key)
                if key not in teams or not d:
                    continue
                (a, b), abbrs = teams[key]
                finish = m.get("occurrence_datetime") or m.get("expected_expiration_time")
                base = {"date": datetime.strptime(d.group().title(), "%y%b%d").date().isoformat(),
                        "start": parse_ts(finish) - 3 * 3600 if finish else None, "start_est": True}
                bid, ask = float(m.get("yes_bid_dollars") or 0), float(m.get("yes_ask_dollars") or 0)
                volume, strike = float(m.get("volume_fp") or 0), m.get("floor_strike")
                flip = False
                if stat != "Total":
                    team = re.sub(r"\d+$", "", m["ticker"].rsplit("-", 1)[1])
                    if team not in abbrs:
                        continue
                    flip = team == abbrs[1]            # Yes on team B is No on team A
                    if flip:
                        bid, ask = (1 - ask if ask else 0), (1 - bid if bid else 0)
                if stat == "Moneyline":
                    # Kalshi has one market per team. Both are the same bet, so combine them.
                    g = money.get(key)
                    if not g:
                        n += 1
                        g = money[key] = game_market("Kalshi", league, stat, a, b, 0, id="K:" + m["event_ticker"],
                                                     legs=[], volume=0, bid=bid, ask=ask, **base)
                        out.append(g)
                    g["legs"].append((m["ticker"], flip))
                    g["volume"] += volume
                    g["bid"] = max(g["bid"], bid)
                    g["ask"] = min(x for x in (g["ask"], ask) if x) if g["ask"] or ask else 0
                elif strike is not None:
                    n += 1
                    line = float(strike) if stat == "Total" or flip else -float(strike)
                    out.append(game_market("Kalshi", league, stat, a, b, line, id="K:" + m["ticker"],
                                           legs=[(m["ticker"], flip)], volume=volume, bid=bid, ask=ask, **base))
        print(f"  Kalshi {league}: {n} game lines")
    return out


def kalshi_orders(m, since):
    """One order can fill in pieces. Those pieces share the exact same timestamp and side."""
    groups = {}
    for ticker, flip in m["legs"]:
        params = {"ticker": ticker, "limit": 1000}
        if since:
            params["min_ts"] = int(since) - 1
        for t in pages(f"{KALSHI}/markets/trades", params, "trades", "cursor", "cursor"):
            yes = (t.get("taker_outcome_side") or t.get("taker_side")) == "yes"
            side = "over" if yes != flip else "under"
            price = float(t["yes_price_dollars"] if yes else t["no_price_dollars"])
            qty = float(t["count_fp"])
            g = groups.setdefault((ticker, t["created_time"], side),
                                  {"ts": parse_ts(t["created_time"]), "side": side, "qty": 0, "cost": 0})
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
                "kind": "prop", "sides": ["Over", "Under"],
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


def novig_games():
    out = []
    for league, code in GAME_LEAGUES.items():
        where, n = {"league": code["novig"]}, 0
        names = {}
        for e in pages(f"{NOVIG}/catalog/events", {**where, "status": "OPEN_PREGAME", "limit": 500},
                       "items", "next", "after"):
            pair = e.get("description", "").split(" @ ")
            if len(pair) == 2:
                names[e["eventId"]] = [team_name(league, x) for x in pair]
        kinds = {"MONEY": "Moneyline", "SPREAD": "Spread", "TOTAL": "Total"}
        for m in pages(f"{NOVIG}/catalog/markets", {**where, "marketType": ",".join(kinds),
                                                    "eventStatus": "OPEN_PREGAME", "limit": 5000},
                       "items", "next", "after"):
            stat, sides = kinds.get(m["marketType"]), {o.get("side"): o for o in m.get("outcomes", [])}
            one, two = ("OVER", "UNDER") if stat == "Total" else ("AWAY", "HOME")
            if not stat or m["eventId"] not in names or not {one, two} <= sides.keys():
                continue
            line = 0
            if stat == "Total":
                line = float(m["strike"])
            elif stat == "Spread":           # the away team's number, as in "HOU -23.5"
                num = re.search(r"([+-]\d+(?:\.\d+)?)$", sides[one].get("name", ""))
                if not num:
                    continue
                line = float(num.group(1))
            n += 1
            start, (a, b) = m["startsTs"] / 1000, names[m["eventId"]]
            other = float((sides[two].get("bid") or {}).get("price") or 0)
            g = game_market("Novig", league, stat, a, b, line, id="N:" + m["marketId"], ref=m["marketId"],
                            date=datetime.fromtimestamp(start, ET).date().isoformat(), start=start,
                            start_est=False, volume=(m.get("volume") or 0) / 100,
                            bid=float((sides[one].get("bid") or {}).get("price") or 0),
                            ask=1 - other if other else 0, over_id=sides[one]["outcomeId"])
            g["player"] = f"{a} @ {b}"
            out.append(g)
        print(f"  Novig {league}: {n} game lines")
    return out


def novig_takes(market_id, since=0):
    """API fills grouped into taker orders, keeping the outcome exactly as reported."""
    takes = {}
    for t in pages(f"{NOVIG}/catalog/markets/{market_id}/trades", {"limit": 5000},
                   "items", "next", "after"):
        if t["ts"] / 1000 < since - 60:      # newest first, so the rest is already counted
            break
        g = takes.setdefault((t["takeId"], t["outcomeId"]),
                             {"ts": t["ts"] / 1000, "outcome": t["outcomeId"], "qty": 0, "cost": 0})
        g["qty"] += t["qty"] / 100
        g["cost"] += t["qty"] / 100 * float(t["price"])
    return list(takes.values())


def novig_orders(m, basis, since):
    out = []
    for t in novig_takes(m["ref"], since):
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
                                            "volume_num_min": LIMITS["prop"]["min"], "order": "id",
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
                    # Anytime touchdown is Yes/No, and its "line" is only a display number
                    line = 0.5 if kind == "anytime_touchdowns" else float(m["line"])
                    out.append({
                        "id": "P:" + m["conditionId"], "ref": m["conditionId"], "exchange": "Polymarket",
                        "kind": "prop", "sides": ["Over", "Under"],
                        "league": league.upper(), "stat": stat,
                        "player": m["question"].split(":")[0].strip(), "line": line,
                        "date": datetime.fromtimestamp(start, ET).date().isoformat(),
                        "start": start, "start_est": False, "volume": float(m.get("volume") or 0),
                        "bid": float(m.get("bestBid") or 0), "ask": float(m.get("bestAsk") or 0),
                    })
        print(f"  Polymarket {league.upper()}: {n} traded prop markets")
    return out


def poly_games():
    out = []
    for league, code in GAME_LEAGUES.items():
        n = 0
        for kind, stat in (("moneyline", "Moneyline"), ("spreads", "Spread"), ("totals", "Total")):
            offset = 0
            while True:
                page = fetch(POLY_MARKETS, {"closed": "false", "sports_market_types": kind, "tag_id": code["tag"],
                                            "volume_num_min": LIMITS["game"]["min"], "order": "id",
                                            "ascending": "false", "limit": 100, "offset": offset})
                if not page:
                    break
                offset += len(page)
                for m in page:
                    title = ((m.get("events") or [{}])[0].get("title") or "").split(" - ")[0]
                    pair = re.split(r" vs\.? ", title)
                    outs = m.get("outcomes") or []
                    outs = json.loads(outs) if isinstance(outs, str) else outs
                    if (not m.get("slug", "").startswith(code["poly"] + "-") or not m.get("gameStartTime")
                            or len(pair) != 2 or len(outs) != 2):
                        continue
                    bid, ask, line, flip = float(m.get("bestBid") or 0), float(m.get("bestAsk") or 0), 0, False
                    if stat != "Moneyline":
                        if m.get("line") is None:
                            continue
                        line = float(m["line"])
                    if stat == "Total":
                        if [o.lower() for o in outs] != ["over", "under"]:
                            continue
                    elif sorted(outs) != sorted(pair):
                        continue
                    elif outs[0] == pair[1]:     # prices and line belong to the first outcome
                        flip, line = True, -line
                        bid, ask = (1 - ask if ask else 0), (1 - bid if bid else 0)
                    n += 1
                    a, b = (team_name(league, x) for x in pair)
                    start = parse_ts(m["gameStartTime"])
                    out.append(game_market(
                        "Polymarket", league, stat, a, b, line, id="P:" + m["conditionId"], ref=m["conditionId"],
                        date=datetime.fromtimestamp(start, ET).date().isoformat(), start=start, start_est=False,
                        volume=float(m.get("volume") or 0), bid=bid, ask=ask,
                        first_side=outs[1 if flip else 0].lower()))
        print(f"  Polymarket {league}: {n} traded game lines")
    return out


def poly_orders(m, since):
    """The feed defaults to one row per fill, on the taker's side. Selling Yes counts as the under."""
    groups, params = {}, {"condition": m["ref"], "limit": 1000}
    while True:
        page = fetch(POLY_TRADES, params)
        for t in page.get("data") or []:
            outcome = str(t["outcome"]).lower()
            if m["kind"] == "prop" and outcome not in ("yes", "no", "over", "under"):
                continue
            over = outcome == m["first_side"] if m["kind"] == "game" else outcome in ("yes", "over")
            price, qty = float(t["price"]), float(t["size"])
            if t["side"] == "SELL":
                over, price = not over, 1 - price
            side = "over" if over else "under"
            g = groups.setdefault((t["timestamp"], side, t.get("proxy_wallet")),
                                  {"ts": t["timestamp"], "side": side, "qty": 0, "cost": 0})
            g["qty"] += qty
            g["cost"] += qty * price
        cursor = (page.get("pagination") or {}).get("next_cursor")
        rows = page.get("data") or []        # newest first, so stop once the rest is already counted
        if not cursor or (rows and rows[-1]["timestamp"] < since - 60):
            return list(groups.values())
        params = {"cursor": cursor}      # the cursor carries the filters and page size


# ---------------- analysis ----------------
def add_orders(total, orders, limit):
    """Fold new orders into a market's running totals."""
    for o in sorted(orders, key=lambda o: o["ts"]):
        price = o["cost"] / o["qty"]
        over_price = round(price if o["side"] == "over" else 1 - price, 4)
        total[o["side"]] = round(total[o["side"]] + o["cost"], 2)
        total["orders"] += 1
        total[o["side"] + "_n"] += 1
        if total["first"] is None:
            total["first"] = over_price
        total["last"], total["last_ts"] = over_price, int(o["ts"])
        if o["cost"] >= limit and PRICE_RANGE[0] <= price <= PRICE_RANGE[1]:
            total["big"].append({"ts": int(o["ts"]), "side": o["side"], "price": round(price, 4),
                                 "dollars": round(o["cost"], 2)})
    total["big"] = total["big"][-20:]


def link_games(markets):
    """Give the same game on different exchanges one id. 'swap' marks reversed team order."""
    games, seen = [], {}
    rank = {"Novig": 0, "Polymarket": 1, "Kalshi": 2}
    for m in sorted((m for m in markets if m["kind"] == "game"), key=lambda m: rank[m["exchange"]]):
        key = (m["exchange"], m["league"], m["date"], m["a"], m["b"])
        if key not in seen:
            for i, g in enumerate(games):
                if (g["league"], g["date"]) != (m["league"], m["date"]):
                    continue
                if any(same_team(m["a"], a) and same_team(m["b"], b) for a, b in g["pairs"]):
                    seen[key] = i, False
                    g["pairs"].append((m["a"], m["b"]))
                    break
                if any(same_team(m["a"], b) and same_team(m["b"], a) for a, b in g["pairs"]):
                    seen[key] = i, True
                    g["pairs"].append((m["b"], m["a"]))
                    break
            else:
                games.append({"league": m["league"], "date": m["date"], "pairs": [(m["a"], m["b"])],
                              "start": None if m["start_est"] else m["start"]})
                seen[key] = len(games) - 1, False
        m["gid"], m["swap"] = seen[key]
        m["game_key"] = "|".join((m["league"], m["date"], *games[m["gid"]]["pairs"][0]))
        real = games[m["gid"]]["start"]
        if m["start_est"] and real:
            m["start"], m["start_est"] = real, False


def lean(row):
    """Heavy one-sided taker money that also moved the price its way."""
    total = row["over"] + row["under"]
    if total < LIMITS[row["kind"]]["lean"]:
        return None
    side = "over" if row["over"] >= row["under"] else "under"
    move = row["now"] - row["first"]
    if side == "under":
        move = -move
    price = row["now"] if side == "over" else 1 - row["now"]
    if row[side] / total >= LEAN_SHARE and move >= LEAN_MOVE and PRICE_RANGE[0] <= price <= PRICE_RANGE[1]:
        return side
    return None


def mark_main_lines(markets, rows):
    """The main line is the one priced closest to 50¢, for each bet on each exchange.

    Untraded lines count too. Otherwise a busy alternate could pass for the main line.
    """
    shown, best = {r["id"]: r for r in rows}, {}
    for m in markets:
        row = shown.get(m["id"])
        price = row["now"] if row else mid_price(m["bid"], m["ask"], None)
        if price is None:
            continue
        bet = ("game", m["gid"]) if m["kind"] == "game" else (m["league"], m["date"], norm_name(m["player"]))
        key, rank = (m["exchange"], m["stat"], *bet), (round(abs(price - 0.5), 4), -m["volume"])
        if key not in best or rank < best[key][0]:
            best[key] = rank, m["id"]
    main = {market_id for _, market_id in best.values()}
    for r in rows:
        r["main"] = r["id"] in main


def label_agreement(rows, links):
    """Does any other exchange lean the same way on this bet, and none the other way?

    Lines that are nearly the same bet are compared too, so an over at 221.5 and an under at 222.5 count as
    opposite, not as two separate agreements. "Nearly the same" means the prices are within NEAR_PRICE: one
    point on a total is, but 1.5 and 2.5 threes are not. An exchange only counts as leaning when it has
    enough money and at least AGREE_SHARE of it is on one side.
    """
    bets = defaultdict(list)
    for r in rows:
        (*bet, line), flip = links[r["id"]]      # flip: this exchange lists the teams in the other order
        over, under = (r["under"], r["over"]) if flip else (r["over"], r["under"])
        bets[tuple(bet)].append((r, line, 1 - r["now"] if flip else r["now"], over, under))

    def leans(over, under, kind):
        total = over + under
        if total < LIMITS[kind]["agree"] or max(over, under) < AGREE_SHARE * total:
            return None
        return "over" if over > under else "under"

    for group in bets.values():
        for r, line, price, over, under in group:
            r["match"], mine = None, leans(over, under, r["kind"])
            if not mine:
                continue
            others = defaultdict(lambda: [0, 0])
            for o, o_line, o_price, o_over, o_under in group:
                near = o_line == line or round(abs(o_price - price), 4) <= NEAR_PRICE
                if o["exchange"] != r["exchange"] and near:
                    others[o["exchange"]][0] += o_over
                    others[o["exchange"]][1] += o_under
            found = {leans(*money, r["kind"]) for money in others.values()} - {None}
            if found:
                r["match"] = "agree" if found == {mine} else "split"


def worth_loading(m, old):
    """Skip far-off alternate lines, unless they were already being followed."""
    if m["kind"] == "prop" or m["stat"] == "Moneyline" or m["id"] in old:
        return True
    low, high = GAME_LINE_RANGE
    return m["bid"] <= high and (not m["ask"] or m["ask"] >= low)


def build_rows(markets, state, basis, errors, deadline):
    # Use the other exchanges' real start times for the same player's Kalshi markets.
    starts = {(m["league"], m["date"], norm_name(m["player"])): m["start"]
              for m in markets if m["kind"] == "prop" and not m["start_est"]}
    for m in markets:
        if m["kind"] == "prop" and m["start_est"]:
            real = starts.get((m["league"], m["date"], norm_name(m["player"])))
            if real:
                m["start"], m["start_est"] = real, False
    link_games(markets)
    now = time.time()
    latest = now + MAX_HOURS_AHEAD * 3600
    active = [m for m in markets if m["volume"] >= LIMITS[m["kind"]]["min"] and m["start"] and now < m["start"] <= latest
              and (m["exchange"] != "Novig" or basis)]
    old, cache = state.get("cache", {}), {}
    active = [m for m in active if worth_loading(m, old)]
    # Most new trading first, so the time limit only ever delays the quiet markets.
    def unread(m):
        hit = old.get(m["id"])
        return m["volume"] - (hit["volume"] if hit and "over_n" in hit.get("sum", {}) else 0)
    active.sort(key=unread, reverse=True)

    def work(m):
        """Only trades since the last run are read. Everything earlier is already in the totals."""
        key = [basis if m["exchange"] == "Novig" else None, m["start"]]
        hit = old.get(m["id"])
        if hit and hit.get("key") != key:
            hit = None
        if hit and "over_n" in hit["sum"] and hit["volume"] == m["volume"] and hit["through"] >= hit["seen"]:
            return m, hit                        # nothing traded since last run
        if time.time() > deadline:
            return m, hit                        # out of time: keep the last totals for now
        if hit and "over_n" not in hit["sum"]:   # saved before bets were counted by side: re-read it
            hit = None
        since = hit["through"] if hit else 0
        through = int(time.time()) - 5           # leave a moment for trades to reach the feed
        try:
            orders = (kalshi_orders(m, since) if m["exchange"] == "Kalshi" else
                      poly_orders(m, since) if m["exchange"] == "Polymarket" else
                      novig_orders(m, basis, since))
        except Exception as e:
            print(f"  ! trades failed for {m['id']}: {e}")
            return m, old.get(m["id"]) if (old.get(m["id"]) or {}).get("key") == key else None
        total = dict(hit["sum"], big=list(hit["sum"]["big"])) if hit else \
            {"over": 0, "under": 0, "over_n": 0, "under_n": 0, "orders": 0, "first": None, "last": None, "last_ts": 0, "big": []}
        add_orders(total, [o for o in orders if o["qty"] > 0 and since <= o["ts"] < min(through, m["start"])],
                   LIMITS[m["kind"]]["big"])
        return m, {"key": key, "volume": m["volume"], "seen": now, "through": through, "sum": total}

    rows, links, waiting = [], {}, 0
    with ThreadPoolExecutor(WORKERS) as pool:
        for m, saved in pool.map(work, active):
            if not saved:
                waiting += 1
                continue
            cache[m["id"]] = saved
            if not saved["sum"]["orders"]:
                continue
            row = {k: m[k] for k in ("id", "kind", "exchange", "league", "stat", "player", "line", "sides",
                                     "date", "start", "start_est")}
            row.update(saved["sum"])
            row["now"] = mid_price(m["bid"], m["ask"], row["last"])
            row["lean"] = lean(row)
            rows.append(row)
            # Same "bet" on different exchanges = one line on board.html. "flip": teams listed the other way round.
            who = m["game_key"] if m["kind"] == "game" else f"{m['league']}|{m['date']}|{norm_name(m['player'])}"
            row["flip"] = bool(m["kind"] == "game" and m["swap"] and m["stat"] != "Total")
            row["bet"] = f"{who}|{m['stat']}|{-m['line'] if row['flip'] and m['stat'] == 'Spread' else m['line']}"
            if m["kind"] == "game":
                line = -m["line"] if m["swap"] and m["stat"] == "Spread" else m["line"]
                links[m["id"]] = (m["gid"], m["stat"], line), m["swap"] and m["stat"] != "Total"
            else:
                links[m["id"]] = (m["league"], m["date"], norm_name(m["player"]), m["stat"], m["line"]), False
    state["cache"] = cache
    print(f"  {len(active)} markets in the window, {waiting} not loaded yet")
    if waiting:
        errors.append(f"Still loading {waiting:,} quieter markets. They'll fill in over the next few runs")

    mark_main_lines(markets, rows)

    # When each market first turned hot. Kept if it cools off and comes back, so it can't keep jumping
    # to the top of the page's live list. On the very first run, the last trade is the best estimate.
    first_run, was = "hot" not in state, state.get("hot", {})
    state["hot"] = {k: t for k, t in was.items() if k.rsplit("|", 1)[0] in cache}
    for r in rows:
        r["hot_ts"] = None
        if r["lean"]:
            r["hot_ts"] = state["hot"].setdefault(f"{r['id']}|{r['lean']}", r["last_ts"] if first_run else int(now))

    label_agreement(rows, links)
    rows.sort(key=lambda r: (r["lean"] is None, -(r["over"] + r["under"])))
    return rows


# ---------------- alerts ----------------
def find_alerts(rows, sent):
    now, out = time.time(), []
    for r in rows:
        base = {"exchange": r["exchange"], "league": r["league"], "player": r["player"],
                "stat": r["stat"], "line": r["line"], "start": r["start"], "id": r["id"],
                "kind": r["kind"], "sides": r["sides"],
                "match": r["match"], "main": r["main"]}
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
    out.sort(key=lambda a: -a["dollars"])
    return [a for nfl in (False, True) for kind in LIMITS
            for a in [x for x in out if x["kind"] == kind and (x["league"] == "NFL") == nfl][:MAX_ALERTS]]


def bet_label(a):
    side = a["sides"][a["side"] == "under"]
    if a["kind"] == "prop":
        return f"{a['player']} {side} {a['line']:g} {a['stat']}"
    if a["stat"] == "Total":
        return f"{a['player']}: {side} {a['line']:g}"
    return f"{a['player']}: {side}" + (" moneyline" if a["stat"] == "Moneyline" else "")


GAME_STATS = {"Moneyline", "Spread", "Total"}


def is_a(row):
    """The log stores the first side (over, or the first team) as 'over'."""
    return row["key"].split("|")[-1] == "over"


def teams(row):
    return re.split(r" (?:vs|@) ", row["player"], maxsplit=1)


def team_of(row):
    return teams(row)[0 if is_a(row) else 1]


def play_id(row):
    """The same bet can be logged many times. This is what makes two alerts the same bet:
    same day, league, stat, player or team, line and side, on any exchange."""
    if row["stat"] in ("Moneyline", "Spread"):
        return row["game_date"], row["league"], row["stat"], norm_team(team_of(row)), \
            abs(float(row["line"])), (float(row["line"]) > 0) == is_a(row)
    who = tuple(sorted(map(norm_team, teams(row)))) if row["stat"] == "Total" else norm_name(row["player"])
    return row["game_date"], row["league"], row["stat"], who, float(row["line"]), is_a(row)


def hot_and_big(log):
    """Bets logged as both hot and big, on any exchange: {play: the alert that made it both}."""
    first = {}
    for r in sorted(log, key=lambda r: r["alert_time"]):
        first.setdefault(play_id(r), {}).setdefault(r["type"], r)
    # If both came in the same run, use the hot alert
    return {p: max((t["LEAN"], t["BIG"]), key=lambda r: r["alert_time"])
            for p, t in first.items() if len(t) == 2}


def with_day(log):
    """Alerts with a start time, each given its game date (Eastern)."""
    return [{**r, "game_date": datetime.fromtimestamp(parse_ts(r["start"]), ET).date().isoformat()}
            for r in log if r["start"]]


def star_plays(log):
    """The plays that fit the plan: {alert key: that alert}. The NFL is left out until it has a track record.

    Props: hot + big, completed by a Kalshi alert, under STAR_PROP_MAX, first one per player each day.
    Moneylines and spreads: hot + big on any exchange, first two per game, always on the first team picked.
    Picks never change later in the day, because only earlier alerts can rule one out.
    """
    order = {id(r): i for i, r in enumerate(log)}
    picks, players, games = {}, set(), []
    for r in sorted(hot_and_big(log).values(), key=lambda r: (r["alert_time"], order[id(r)])):
        if r["league"] == "NFL" or r["stat"] == "Total":
            continue
        if r["stat"] not in GAME_STATS:
            who = r["game_date"], r["league"], norm_name(r["player"])
            if r["exchange"] == "Kalshi" and float(r["price"]) < STAR_PROP_MAX and who not in players:
                players.add(who)
                picks[r["key"]] = r
            continue
        pair, team = teams(r), team_of(r)
        game = next((g for g in games if g["day"] == (r["game_date"], r["league"])
                     and any(all(same_team(x, y) for x, y in zip(pair, p)) for p in (g["pair"], g["pair"][::-1]))), None)
        if not game:
            game = {"day": (r["game_date"], r["league"]), "pair": pair, "team": team, "n": 0}
            games.append(game)
        if game["n"] < 2 and same_team(team, game["team"]):
            game["n"] += 1
            picks[r["key"]] = r
    return picks


def mark_stars(log, rows):
    """Star the matching cards, with the time and price when each became a pick. They keep it until the game."""
    live = {r["id"]: r for r in rows}
    recent = [r for r in with_day(log) if parse_ts(r["start"]) > time.time() - 86400]
    picks = star_plays(recent)
    for key, r in picks.items():
        market_id, side = key.split("|")[0], key.split("|")[-1]
        if market_id in live:
            live[market_id]["star"] = {"ts": int(parse_ts(r["alert_time"])), "price": float(r["price"]), "side": side}
    return picks


def newly_both(log, new_keys, rows, stars=()):
    """Bets that became hot + big in this run, described for Discord."""
    recent = [r for r in with_day(log) if parse_ts(r["start"]) > time.time() - 86400]
    before = hot_and_big([r for r in recent if r["key"] not in new_keys])
    after, live, out = hot_and_big(recent), {r["id"]: r for r in rows}, []
    for play, alert in after.items():
        if play in before:
            continue
        same = [r for r in recent if play_id(r) == play]
        hot = next(r for r in same if r["type"] == "LEAN")
        market, hot_market = (live.get(r["key"].split("|")[0]) for r in (alert, hot))
        if not market:
            continue
        side = alert["key"].split("|")[-1]
        hot_side = hot["key"].split("|")[-1]
        out.append({
            "kind": market["kind"], "sides": market["sides"], "side": side, "league": alert["league"],
            "star": alert["key"] in stars,
            "player": alert["player"], "line": float(alert["line"]), "stat": alert["stat"],
            "exchange": " + ".join(sorted({r["exchange"] for r in same})), "start": market["start"],
            "price": market["now"] if side == "over" else 1 - market["now"], "match": market["match"],
            "hot": hot_market[hot_side] if hot_market else float(hot["dollars"]),
            "share": hot_market[hot_side] / (hot_market["over"] + hot_market["under"]) if hot_market else None,
            "big": max((r for r in same if r["type"] == "BIG"), key=lambda r: float(r["dollars"]))})
    return sorted(out, key=lambda a: -a["hot"])


def send_discord(alerts):
    hook = os.environ.get("DISCORD_WEBHOOK_URL")
    if not hook or not alerts:
        return
    lines = []
    for a in alerts:
        share = f", {a['share']:.0%} of the money" if a["share"] else ""
        note = {"agree": "\n🤝 Exchanges agree", "split": "\n↔️ Another exchange leans the other way"}.get(a["match"], "")
        when = datetime.fromtimestamp(a["start"], CT).strftime("%a %-I:%M %p CT") if a["start"] else ""
        lines.append(f"**{'⭐ ' if a['star'] else ''}🔥🐋 Hot + big bet** · {a['league']} · {a['exchange']} · {when}\n"
                     f"**{bet_label(a)}**, now "
                     f"{a['price'] * 100:.0f}¢ ({american(a['price'])})\n"
                     f"🔥 ${a['hot']:,.0f}{share} · 🐋 ${float(a['big']['dollars']):,.0f} at "
                     f"{float(a['big']['price']) * 100:.0f}¢{note}")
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


def logged_label(match):
    """Marked v2 in the logs, so results under the fixed rule aren't mixed with the old labels."""
    return f"{match}-v2" if match else ""


def update_log(alerts, rows):
    """Append new alerts, and refresh the pregame price on open ones so CLV can be measured."""
    log = []
    if LOG_FILE.exists():
        with LOG_FILE.open(newline="", encoding="utf-8") as f:
            log = list(csv.DictReader(f))
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    for a in alerts:
        log.append({"alert_time": now, "type": a["type"], "exchange": a["exchange"], "league": a["league"],
                    "player": a["player"], "stat": a["stat"],
                    "side": a["side"] if a["kind"] == "prop" else a["sides"][a["side"] == "under"],
                    "line": a["line"], "price": round(a["price"], 4), "dollars": round(a["dollars"], 2),
                    "start": datetime.fromtimestamp(a["start"], timezone.utc).isoformat() if a["start"] else "",
                    "key": a["key"], "match": logged_label(a["match"]), "main": a["main"]})
    live = {r["id"]: r for r in rows}
    for e in log:
        r = live.get(e["key"].split("|")[0])
        if r:
            p = r["now"] if e["key"].split("|")[-1] == "over" else 1 - r["now"]
            e["latest_price"], e["latest_time"] = round(p, 4), now
            e["clv_cents"] = round((p - float(e["price"])) * 100, 1)
    if log:
        with LOG_FILE.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, LOG_FIELDS)
            w.writeheader()
            w.writerows(log)
    return log



def track_site(rows):
    """Record every card the website shows under Hot + Big bets, whether or not it was ever alerted.

    Each card is saved once, with the price when it first showed up. While it stays on the page, the last
    time seen and the price then are kept too, so a late look can be graded as well as an early one.
    """
    log = {}
    if SITE_FILE.exists():
        with SITE_FILE.open(newline="", encoding="utf-8") as f:
            log = {r["key"]: r for r in csv.DictReader(f)}
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    shown = 0
    for r in rows:
        side = r["lean"]
        if not side or not r["start"] or not any(b["side"] == side for b in r["big"]):
            continue                            # same test as the page: hot, with a big bet on the hot side
        shown += 1
        price = round(r["now"] if side == "over" else 1 - r["now"], 4)
        e = log.setdefault(f"{r['id']}|site|{side}", {
            "key": f"{r['id']}|site|{side}", "alert_time": now, "type": "SITE", "exchange": r["exchange"],
            "league": r["league"], "player": r["player"], "stat": r["stat"],
            "side": side if r["kind"] == "prop" else r["sides"][side == "under"], "line": r["line"],
            "price": price, "dollars": r[side]})
        e.update({"start": datetime.fromtimestamp(r["start"], timezone.utc).isoformat(), "match": logged_label(r["match"]),
                  "main": r["main"], "last_seen": now, "last_price": price})
        r["both_ts"], r["both_price"] = int(parse_ts(e["alert_time"])), float(e["price"])
    if log:
        with SITE_FILE.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, SITE_FIELDS)
            w.writeheader()
            w.writerows(log.values())
    return shown


# ---------------- main ----------------
def main():
    began = time.time()
    alerts_on = "--no-alerts" not in sys.argv
    state = json.loads(STATE_FILE.read_text()) if STATE_FILE.exists() else {}
    markets, errors = [], []
    sources = (("Kalshi props", kalshi_markets), ("Kalshi game lines", kalshi_games),
               ("Novig props", novig_markets), ("Novig game lines", novig_games),
               ("Polymarket props", poly_markets), ("Polymarket game lines", poly_games))
    with ThreadPoolExecutor(len(sources)) as pool:
        jobs = [(name, pool.submit(fn)) for name, fn in sources]
    sources_ok = state.setdefault("sources", {})     # when each exchange was last read, for board.html
    for name, job in jobs:
        try:
            markets += job.result()
            sources_ok[name] = int(time.time())
        except Exception as e:
            errors.append(f"{name} unavailable: {e}")
            print(f"  ! {errors[-1]}")
    if len(errors) == len(sources):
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

    print(f"  Market lists took {time.time() - began:.0f}s")
    rows = build_rows(markets, state, basis, errors, max(began + RUN_SECONDS, time.time() + 60))
    if alerts_on:
        cutoff = time.time() - 4 * 86400
        sent = {k: t for k, t in state.get("sent", {}).items() if t > cutoff}
        alerts = find_alerts(rows, sent)
        log = update_log(alerts, rows)       # everything is logged for grading
        stars = mark_stars(log, rows)        # the plan's picks, shown with a star on the website
        both = newly_both(log, {a["key"] for a in alerts}, rows, stars)
        send_discord(both)                   # only hot + big bets go to Discord
        sent.update({a["key"]: time.time() for a in alerts})
        state["sent"] = sent
        print(f"  {track_site(rows)} hot + big cards on the website")
        print(f"  {len(alerts)} new alerts logged, {len(both)} hot + big sent to Discord")

    DATA_FILE.parent.mkdir(exist_ok=True)
    DATA_FILE.write_text(json.dumps({"updated": int(time.time()), "errors": errors, "sources": sources_ok, "rows": rows}))
    STATE_FILE.parent.mkdir(exist_ok=True)
    STATE_FILE.write_text(json.dumps(state))
    print(f"  {len(rows)} markets with pregame trades, {time.time() - began:.0f}s total")


if __name__ == "__main__":
    main()
