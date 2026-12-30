#!/usr/bin/env python3
"""
[CHANGE WATCH - 2026-12-27] NEW FILE. Looks every day, all year, for changes to timetables the app ALREADY has. (tools/check_timetables.py
looks for next year's timetable; this one looks for mid-month changes, monthly timetables and files that are about to run out.)
It only reads: it changes no timetable and sends nothing to the mosques.

Four checks, for every mosque that is switched on in mosques/mosques.json:
  1. TIMES TODAY. The times shown on the mosque's website are compared with the app's times for today. A difference is reported when the
     page clearly shows today's times (at least 4 of the app's 6 start times are on it) and shows iqama times (at least one matches),
     but one or more of the app's iqama times for Fajr, Dhuhr, Asr or Isha is not there. To avoid false alarms:
       - the app's time for yesterday or tomorrow also counts as a match (a page that is updated late or early);
       - start times may differ by up to two minutes; they are only used to recognise that the page shows today;
       - Dhuhr is not compared on Fridays (Jumu'ah), and Maghrib never is (many pages write "+5" or "sunset");
       - it is reported only when the same difference is there on two checks in a row, and then only once.
     Many websites draw their times with JavaScript, so when the page itself has none, it is opened in Chrome (already installed on
     GitHub's machines) and read again. Without Chrome that step is skipped. The report lists what still could not be read.
  2. TIMETABLE FILES. PDFs and pictures that look like timetables are remembered by address and content. A new one, or the same address with
     different content (a corrected timetable), is reported. New files are also saved in the folder given by --save, so that they can be
     read without visiting the website.
  3. RUNNING OUT. The last day the app has times for, when that is less than --days-left days away. Reported once per mosque and last day.

  4. JUMU'AH. [JUMUAH WATCH - 2026-12-30] ADDED. The Jumu'ah times written next to the word Jumu'ah (any spelling) or "Friday prayer" on
     the website are compared with the ones the app shows for the coming Friday. It is reported, after two checks in a row and then once, when
       - one of the app's Jumu'ah times is not there (Greenwich had moved to 12:00 and 1:00; the app still had 12:15 and 1:15),
       - the website speaks of a third Jumu'ah (the app shows two at most), or
       - the times on the website are not the ones that were there before.
     A page may give the start of the khutbah as well as the prayer, so extra times alone are not a difference.

What was seen before is kept in the --state file (GitHub's cache). The first time a mosque's files are seen they are only remembered.

Run by .github/workflows/check-timetables.yml, or locally:  python3 tools/watch_changes.py --state watch-state.json --out changes.md
Needs only Python 3.9+ (no extra packages).
"""
import argparse
import concurrent.futures
import datetime
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import urllib.parse
import urllib.request
import zoneinfo

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_timetables as base  # fetch, parse and the word lists are shared, so both checks read websites the same way

DOCUMENT = re.compile(r"\.(pdf|png|jpe?g|webp)$", re.I)
TIMETABLE_WORDS = re.compile(r"time[\s_-]*table|prayer|salah|salat|namaz|jama|ramadan|ramadhan|ramzan", re.I)
MONTH_NAME = re.compile(r"(?<![a-z])(january|february|march|april|may|june|july|august|september|october|november|december"
                        r"|jan|feb|mar|apr|jun|jul|aug|sept?|oct|nov|dec)(?![a-z])", re.I)
NOT_A_TIMETABLE = re.compile(r"logo|icon|favicon|banner|avatar|placeholder|sprite|qr[_-]?code|donat|appeal|hall|area|internal|interior|sponsor|cropped", re.I)
CLOCK = re.compile(r"(?<![\d:.])(\d{1,2})\s?[:.]\s?(\d{2})(?![\d])")
# [CHECK FIXES - 2026-12-27] These services give every upload its own address and re-save pictures on their own, so the same address with
# different content is never a new timetable there. A new address on them is still reported.
RESAVES_PICTURES = re.compile(r"squarespace-cdn\.com|squarespace\.com|wixstatic\.com|cloudinary\.com|googleusercontent\.com", re.I)
MAX_FILES = 12               # per mosque and day
MAX_BYTES = 12_000_000
SMALL_PICTURE = 40_000       # pictures smaller than this are buttons and logos, not timetables
CHROME = shutil.which("google-chrome") or shutil.which("chromium") or shutil.which("chromium-browser")
CHROME_SLOTS = threading.Semaphore(3)  # browsers open at the same time
STARTS = ("fajr", "sunrise", "dhuhr", "asr", "magrib", "isha")
IQAMAS = (("Fajr", "fajr_jamat"), ("Dhuhr", "dhuhr_jamat"), ("Asr", "asr_jamat"), ("Isha", "isha_jamat"))


def clock_values(text):
    """Every clock time in a text, as minutes in a 12-hour day, so 18:30, 6:30 pm and 06.30 are the same."""
    return {(int(h) % 12) * 60 + int(m) for h, m in CLOCK.findall(text) if int(h) < 24 and int(m) < 60}


def parts(value):
    """'13:15/13:45' -> both times. Anything that is not a time is left out."""
    return [(int(h) % 12) * 60 + int(m) for h, m in re.findall(r"(\d{1,2}):(\d{2})", value or "")]


# [JUMUAH WATCH - 2026-12-30] ADDED, down to jumuah_on_page.
# Jumuah, Jumu'ah, Jummah, Jumma, Jum'a, Jum'ah, Jummuah, Jumah... with any kind of apostrophe. "Friday" only together with "prayer".
APOSTROPHE = "['`\u2018\u2019\u02bb\u02bc\u02be\u02bf]"
JUMUAH_WORD = re.compile(r"\bjum+" + APOSTROPHE + r"?u?" + APOSTROPHE + r"?a+h?\b|\bfriday\s+(?:prayer|salah|salat|khutba)", re.I)
OTHER_PRAYER = re.compile(r"\b(?:fajr|sunrise|shuruq|zuhr|dhuhr|zohr|dhuhur|asr|maghrib|magrib|isha|ishaa)\b", re.I)
THIRD = re.compile(r"\b(?:3rd|third)\b", re.I)
JUMUAH_CLOCK = re.compile(r"(?<![\d:.\-/])(\d{1,2})(?:\s?[:.]\s?(\d{2})(?!\d)(?![./-]\d)|(?=\s?pm\b))", re.I)
JUMUAH_REACH = 260           # letters after the word in which its times are looked for
NOT_ABOUT_JUMUAH = re.compile(r"course|class|event|ramad|ramaz|/20\d\d/", re.I)  # pages that mention Jumu'ah for another reason, or old news
JUMUAH_MOST = 9              # more different times than this is a table of many Fridays, which says nothing about this one


def show(minutes):
    return f"{(minutes // 60) % 12 or 12}:{minutes % 60:02d}"


def app_jumuah(mosque, row, friday):
    """
    The Jumu'ah times the app shows for a Friday, as minutes in a 12-hour day. The same rules, in the same order, as
    Services/JumuaTimes.cs in the app: the timetable's Dhuhr, or its Dhuhr iqama ("12:30/13:15"), or the mosque's own or default
    times for winter or summer. Keep the two the same when the app's rules change.
    """
    def minutes(value):
        h, m = (value or "").strip().split(":")
        return int(h) * 60 + int(m)

    try:
        athan = (row or {}).get("dhuhr") or ""
        iqamas = [t for t in re.split(r"[/|,;]", (row or {}).get("dhuhr_jamat") or "") if t.strip()]
        if mosque.get("UseTimetableZohrAthanJumua") and athan:
            times = [minutes(athan)]
        elif mosque.get("UseTimetableZohrIqamaJumua") and iqamas:
            times = [minutes(t) for t in iqamas[:2]]
        elif athan:
            noon = datetime.datetime(friday.year, friday.month, friday.day, 12, tzinfo=zoneinfo.ZoneInfo("Europe/London"))
            own = "Jumaa" if mosque.get("UseDefinedJumua") else "Default"
            season = "Summer" if noon.dst() else "Winter"
            first, second = (minutes(mosque.get(f"{own}{season}Time{n}")) for n in (1, 2))
            if not mosque.get("AllowJumuaStartBeforeAthan"):
                first = max(first, minutes(athan))
            if mosque.get("UseDefinedJumua") and mosque.get("AutoAdjustSecondJumaaTimeToHour"):
                second = max(second, first + 60)
            times = [first, second]
        else:
            return []
        return list(dict.fromkeys(t % 720 for t in times))
    except (ValueError, AttributeError):
        return []


def jumuah_on_page(text):
    """(times, third, words): the times from 11:45 to 3 pm written after the word Jumu'ah, up to the next prayer's name, whether a third
    is named, and the website's own words, as they show at once whether the times are for summer, for the khutbah or simply old."""
    times, third, words = [], False, ""
    for word in JUMUAH_WORD.finditer(text):
        part = text[word.end():word.end() + JUMUAH_REACH]
        stop = OTHER_PRAYER.search(part)
        part = part[:stop.start()] if stop else part
        here = []
        for clock in JUMUAH_CLOCK.finditer(part):
            hour, minute = int(clock[1]), int(clock[2] or 0)
            if hour in (11, 12, 13, 14, 15, 1, 2, 3) and minute < 60:
                value = (hour % 12) * 60 + minute
                if value <= 180 or value >= 705:
                    here.append(value)
        times += here
        if here and len(words) < 200:
            words += (" ... " if words else "") + text[max(0, word.start() - 30):word.end() + min(len(part), 150)].strip()
        # "3rd" counts only beside a time, so "3rd January" or the third line of an address is not a third Jumu'ah.
        for m in THIRD.finditer(part):
            if here and re.match(r"[^.]{0,60}?\d{1,2}\s?[:.]\s?\d{2}", part[m.end():]) \
                    and not re.match(r"\s+(?:floor|" + MONTH_NAME.pattern.replace("(?<![a-z])", "") + ")", part[m.end():], re.I):
                third = True
    times = list(dict.fromkeys(times))
    return (times, third, words) if len(times) <= JUMUAH_MOST else ([], False, "")


class Timetables:
    """The app's times for a mosque, across year files."""

    def __init__(self, root, location):
        self.root, self.location, self.years = root, location or "", {}

    def day(self, date):
        if date.year not in self.years:
            path = os.path.join(self.root, self.location, f"year{date.year:04d}data.json")
            try:
                with open(path, encoding="utf-8-sig") as f:
                    data = json.load(f)
                # The 2024-04-29 placeholder files do not hold the mosque's own times.
                real = not str(data.get("timestamp", "")).startswith(base.PLACEHOLDER_STAMP)
                self.years[date.year] = (data.get("times") or {}) if real else {}
            except Exception:
                self.years[date.year] = {}
        return self.years[date.year].get(date.isoformat())

    def last_day(self, today):
        """The last day of the unbroken run of days from today, or None when there is nothing for today."""
        d = today
        while self.day(d) and (d - today).days < 400:
            d += datetime.timedelta(1)
        return d - datetime.timedelta(1) if d > today else None


def clock_list(text):
    """Every clock time in a text in the order written, as minutes in a 12-hour day."""
    return [(int(h) % 12) * 60 + int(m) for h, m in CLOCK.findall(text) if int(h) < 24 and int(m) < 60]


# [TODAY'S ROW - 2026-12-28] ADDED. A page with more times than this shows a table of many days, not only today.
TODAY_ONLY = 30
ROW_LENGTH = 13              # six start times, five iqama times, and two more (second Asr, Zawal, a second Jumu'ah...)


def todays_part(times, starts, near):
    """
    [TODAY'S ROW - 2026-12-28] The times that belong to today: everything on a page that only shows today, or today's row of a table.
    Before, a table of the whole year counted as a match when an old iqama time was anywhere in it, on any day: Mayfair's website had
    Fajr iqama 06:35, the app 06:50, and 06:50 was also in the table, in another month.
    The row is the run of ROW_LENGTH times with the most of today's start times in it. The rows for yesterday and tomorrow can have the
    same start times, so of equal runs the one with most of the app's iqama times is taken: a doubt is never reported.
    """
    if len(times) <= TODAY_ONLY:
        return times
    first = [s[0] for s in starts if s]
    iqamas = {t for r in near for _, key in IQAMAS for t in parts(r.get(key))}
    best, row = (0, 0), []
    for at in range(len(times) - 5):
        run = times[at:at + ROW_LENGTH]
        score = (sum(1 for t in first if t in run), sum(1 for t in iqamas if t in run))
        if score > best:
            best, row = score, run
    return row


def compare_times(tables, today, pages):
    """
    Returns (result, differences, page, times_there). result: 'same', 'different', 'starts only', 'other times' or 'no times'.
    [TODAY'S ROW - 2026-12-28] Every page is read, and the one with the fewest times decides: a "today" box is safer than a long table.
    """
    row = tables.day(today)
    if not row:
        return "no timetable", [], "", ""
    near = [r for r in (tables.day(today - datetime.timedelta(1)), row, tables.day(today + datetime.timedelta(1))) if r]
    starts = [parts(row.get(k)) for k in STARTS]
    order = ["no times", "other times", "starts only"]
    fallback, answers = ("no times", [], "", ""), []
    for url, page_html in pages:
        visible, _ = base.parse(page_html)
        # Some websites keep the times in a script on the page, so the whole source is tried when the visible text has none.
        for text in (visible, page_html):
            times = clock_list(text)
            if len(set(times)) < 5:
                continue
            shown = todays_part(times, starts, near)
            # A start time may differ by a minute or two between two tables for the same city.
            found = sum(1 for s in starts if s and any((s[0] + d) % 720 in shown for d in (0, 1, -1, 2, -2)))
            missing, matched = [], 0
            if found >= 4:
                for label, key in IQAMAS:
                    if key == "dhuhr_jamat" and today.weekday() == 4:
                        continue
                    allowed = [t for r in near for t in parts(r.get(key))]
                    # An iqama that equals a start time proves nothing, as the start time is on the page anyway.
                    if not allowed or any(t in [s[0] for s in starts if s] for t in parts(row.get(key))):
                        continue
                    if any(t in shown for t in allowed):
                        matched += 1
                    else:
                        missing.append(f"{label} iqama {row.get(key)}")
            there = " ".join(f"{(t // 60) or 12}:{t % 60:02d}" for t in list(dict.fromkeys(shown))[:16])
            if found >= 4 and matched:
                answers.append((len(times), "different" if missing else "same", missing, url, there))
                break
            result = "starts only" if found >= 4 else "other times"
            if order.index(result) > order.index(fallback[0]):
                fallback = (result, [], url, there)
    return min(answers, key=lambda a: a[0])[1:] if answers else fallback


def drawn(address):
    """The page's HTML after its JavaScript has run, or '' when Chrome is not there or the page does not finish. Tried twice."""
    page_html = drawn_once(address)
    # [CHECK FIXES - 2026-12-27] Chrome gives a very short page when the website did not answer in time.
    return page_html if len(page_html) > 2000 or not CHROME else drawn_once(address)


def drawn_once(address):
    if not CHROME:
        return ""
    with CHROME_SLOTS, tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as profile:
        try:
            done = subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--no-first-run", "--mute-audio", f"--user-data-dir={profile}",
                                   "--window-size=1300,2500", "--virtual-time-budget=15000", "--dump-dom", address],
                                  capture_output=True, timeout=60, env={**os.environ, "TZ": "Europe/London"})
            return done.stdout.decode("utf-8", errors="replace")
        except (subprocess.TimeoutExpired, OSError):
            return ""


def candidate_files(pages):
    """Addresses of PDFs and pictures that look like timetables, without the smaller copies WordPress makes."""
    found = {}
    for url, page_html in pages:
        _, links = base.parse(page_html)
        on_timetable_page = bool(base.PAGE_WORDS.search(urllib.parse.urlparse(url).path))
        for href, label in links:
            address = urllib.parse.urljoin(url, html.unescape(href)).split("#")[0]
            parsed = urllib.parse.urlparse(address)
            path = urllib.parse.unquote(parsed.path)
            if parsed.scheme not in ("http", "https") or not DOCUMENT.search(path):
                continue
            name = path.rsplit("/", 1)[-1]
            words = name + " " + label
            if NOT_A_TIMETABLE.search(words):
                continue
            is_pdf = path.lower().endswith(".pdf")
            if not (TIMETABLE_WORDS.search(words) or MONTH_NAME.search(words) or (on_timetable_page and (is_pdf or "upload" in path.lower()))):
                continue
            key = re.sub(r"-\d{2,4}x\d{2,4}(?=\.\w+$)", "", parsed.scheme + "://" + parsed.netloc + parsed.path)
            found.setdefault(key, address)
    return list(found.items())[:MAX_FILES]


def is_old(key, today):
    """True when the address says the file was uploaded more than two months ago (WordPress keeps files in /<year>/<month>/)."""
    m = re.search(r"/(20\d\d)/(\d\d)/", key)
    return bool(m) and (today.year - int(m[1])) * 12 + today.month - int(m[2]) > 2


def download(address):
    req = urllib.request.Request(urllib.parse.quote(address, safe=":/?&=%#+,;~@!$'()*"), headers={"User-Agent": base.USER_AGENT})
    with urllib.request.urlopen(req, timeout=base.TIMEOUT) as r:
        return r.read(MAX_BYTES)


def look_at(root, today, mosque):
    """Everything the website shows about one mosque today."""
    result = {"opened": False, "error": "", "times": "not opened", "different": [], "page": "", "there": "", "files": {}, "last": None,
              "jumuah": None, "app_jumuah": []}  # [JUMUAH WATCH - 2026-12-30] added "jumuah" and "app_jumuah"
    tables = Timetables(root, mosque.get("DataLocation"))
    result["last"] = tables.last_day(today)
    website = (mosque.get("Website") or "").strip()
    if not website:
        result["error"] = "no website"
        return result
    try:
        home_url, home_html = base.fetch(website)
    except Exception as e:
        result["error"] = type(e).__name__ + (f" {e.code}" if getattr(e, "code", None) else "")
        return result
    result["opened"] = True
    pages, wanted = [(home_url, home_html)], []
    host = urllib.parse.urlparse(home_url).netloc.replace("www.", "")
    for href, label in base.parse(home_html)[1]:
        address = urllib.parse.urljoin(home_url, html.unescape(href)).split("#")[0]
        parsed = urllib.parse.urlparse(address)
        if parsed.netloc.replace("www.", "") == host and base.PAGE_WORDS.search(parsed.path + " " + label) \
                and not DOCUMENT.search(parsed.path) and address not in wanted and address != home_url:
            wanted.append(address)
    for address in wanted[:base.MAX_EXTRA_PAGES]:
        try:
            pages.append(base.fetch(address))
        except Exception:
            pass
    result["times"], result["different"], result["page"], result["there"] = compare_times(tables, today, pages)
    if result["times"] in ("no times", "other times", "starts only"):
        # The home page, then the first timetable page, as a visitor sees them.
        for address, _ in pages[:2]:
            page_html = drawn(address)
            if not page_html:
                continue
            pages.append((address, page_html))
            times, different, page, there = compare_times(tables, today, [(address, page_html)])
            if times in ("same", "different") or (times == "starts only" and result["times"] != "starts only") \
                    or (times == "other times" and result["times"] == "no times"):
                result["times"], result["different"], result["page"], result["there"] = times, different, page, there
                result["drawn"] = True
            if times in ("same", "different"):
                break
    # [JUMUAH WATCH - 2026-12-30] ADDED. The first page with Jumu'ah times decides, so that the same page is compared every day; another page
    # is only used when it has all of the app's times. The home page is opened in Chrome when no page had any and that was not done above.
    friday = today + datetime.timedelta((4 - today.weekday()) % 7)
    result["app_jumuah"] = app_jumuah(mosque, tables.day(friday), friday)
    for attempt in (1, 2):
        for address, page_html in pages:
            if address != home_url and NOT_ABOUT_JUMUAH.search(urllib.parse.urlparse(address).path):
                continue
            times, third, words = jumuah_on_page(base.parse(page_html)[0])
            if times and (result["jumuah"] is None or (set(result["app_jumuah"]) <= set(times)
                                                       and not set(result["app_jumuah"]) <= set(result["jumuah"][0]))):
                result["jumuah"] = (times, third, address, words)
        if result["jumuah"] or attempt == 2 or sum(1 for address, _ in pages if address == home_url) > 1:
            break
        page_html = drawn(home_url)
        if not page_html:
            break
        pages.append((home_url, page_html))
    for key, address in candidate_files(pages):
        try:
            body = download(address)
        except Exception:
            continue
        if not key.lower().endswith(".pdf") and len(body) < SMALL_PICTURE:
            continue
        result["files"][key] = (hashlib.sha256(body).hexdigest(), body)
    return result


def link(address):
    return "<" + urllib.parse.quote(address, safe=":/?&=%#+,;~") + ">"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    ap.add_argument("--state", default="", help="file that remembers what earlier runs saw")
    ap.add_argument("--out", default="")
    ap.add_argument("--alert", default="", help="file to ADD the news to; left alone when there is none")
    ap.add_argument("--save", default="", help="folder for the new timetable files")
    ap.add_argument("--days-left", type=int, default=10)
    args = ap.parse_args()
    today = datetime.datetime.now(zoneinfo.ZoneInfo("Europe/London")).date()

    with open(os.path.join(args.root, "mosques", "mosques.json"), encoding="utf-8-sig") as f:
        mosques = [m for m in json.load(f)["mosques"] if m.get("Active") and m.get("DataLocation")]
    state = {}
    if args.state and os.path.exists(args.state):
        try:
            with open(args.state, encoding="utf-8") as f:
                state = json.load(f)
        except Exception:
            state = {}

    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        results = list(pool.map(lambda m: look_at(args.root, today, m), mosques))

    def name(m):
        return base.plain(m.get("Name", "").split(" - ")[0].split(" – ")[0])

    different, waiting, files, ending, coverage = [], [], [], [], {}
    fridays, friday_waiting, friday_same, friday_none = [], [], [], []  # [JUMUAH WATCH - 2026-12-30]
    for m, r in sorted(zip(mosques, results), key=lambda z: name(z[0])):
        place = m["DataLocation"]
        old = state.setdefault(place, {})
        kind = "no timetable" if r["last"] is None else (r["times"] if r["opened"] else "not opened")
        coverage.setdefault(kind, []).append(name(m) + (f" ({r['error']})" if r["error"] else "") + (" [Chrome]" if r.get("drawn") else ""))

        # 1. Times today: reported on the second check in a row with the same prayers different, then not again until that changes.
        prayers = [d.split(" ")[0] for d in r["different"]]
        if r["times"] == "different":
            text = f"| {name(m)} | {', '.join(r['different'])} | {r['there']} | {link(r['page'])} |"
            if old.get("different") == prayers and old.get("day") != today.isoformat():
                if old.get("told") != prayers:
                    different.append(text)
                    old["told"] = prayers
            elif old.get("told") != prayers:
                waiting.append(text)
            if old.get("different") != prayers:
                old["day"] = today.isoformat()
            old["different"] = prayers
        elif r["times"] == "same":
            for k in ("different", "day", "told"):
                old.pop(k, None)

        # 4. Jumu'ah. [JUMUAH WATCH - 2026-12-30] ADDED. Same idea as 1: two checks (days) in a row, then told once.
        if r["jumuah"] and r["app_jumuah"]:
            times, third, page, words = r["jumuah"]
            absent = [t for t in r["app_jumuah"] if t not in times]
            before = old.get("jumuah")
            why = (["the app's " + " and ".join(show(t) for t in absent) + " not on the page"] if absent else []) \
                + (["a third Jumu'ah"] if third else []) \
                + (["was " + ", ".join(show(t) for t in before)] if before and set(before) != set(times) else [])
            now = [sorted(times), sorted(absent), third]
            text = f"| {name(m)} | {', '.join(show(t) for t in r['app_jumuah'])} | {', '.join(show(t) for t in times)} | {'; '.join(why)} | {base.plain(words)[:360]} | {link(page)} |"
            if not absent:
                friday_same.append(name(m))
            if old.get("jumuah_now") != now:
                old["jumuah_now"], old["jumuah_day"] = now, today.isoformat()
            settled = old["jumuah_day"] != today.isoformat()
            if why and old.get("jumuah_told") != now:
                (fridays if settled else friday_waiting).append(text)
                if settled:
                    old["jumuah_told"] = now
            if settled or before is None:
                old["jumuah"] = sorted(times)
        elif r["opened"]:
            friday_none.append(name(m))

        # 2. Timetable files.
        if r["opened"]:
            known = old.get("files")
            remembered = dict(known or {})
            for key, (digest, body) in r["files"].items():
                resaved = key in remembered and RESAVES_PICTURES.search(urllib.parse.urlparse(key).netloc)
                if known is not None and not resaved and remembered.get(key) != digest and (key in remembered or not is_old(key, today)):
                    what = "changed" if key in remembered else "new"
                    saved = ""
                    if args.save:
                        os.makedirs(os.path.join(args.save, place), exist_ok=True)
                        saved = re.sub(r"[^\w.-]+", "_", urllib.parse.unquote(key.rsplit("/", 1)[-1]))[-90:]
                        with open(os.path.join(args.save, place, saved), "wb") as f:
                            f.write(body)
                    files.append(f"| {name(m)} | {what} | {link(key)} |")
                remembered[key] = digest
            old["files"] = remembered

        # 3. Running out.
        if r["last"] is None:
            ends = "no times for today"
        elif (r["last"] - today).days < args.days_left:
            ends = r["last"].isoformat()
        else:
            ends = ""
        # A mosque without any timetable for today is in the report below, not in the alert: it is not news.
        if ends and r["last"] and old.get("ends") != ends:
            ending.append(f"| {name(m)} | {ends} |")
        old["ends"] = ends

    news = []
    if different:
        news += ["", "### The website shows different times today", "", "The app's iqama time is not on the mosque's page. Seen on two checks in a row.", "",
                 "| Mosque | The app has | Times on the page | Page |", "|---|---|---|---|"] + different
    if fridays:
        news += ["", "### Jumu'ah times to look at", "", "Seen on two checks in a row. The page may also give the start of the khutbah, or both winter and summer.", "",
                 "| Mosque | The app has | On the website | Why | The website's words | Page |", "|---|---|---|---|---|---|"] + fridays
    if files:
        news += ["", "### New or changed timetable files", "", "Some will be posters rather than timetables.", "", "| Mosque | | File |", "|---|---|---|"] + files
    if ending:
        news += ["", "### Timetables about to run out", "", "| Mosque | Last day in the app |", "|---|---|"] + ending

    out = [f"# Changes to timetables in the app - check of {today.isoformat()}", ""] + (news or ["Nothing new."])
    if waiting:
        out += ["", "### Different today, reported if it is still so at the next check", "", "| Mosque | The app has | Times on the page | Page |", "|---|---|---|---|"] + waiting
    if friday_waiting:
        out += ["", "### Jumu'ah times to look at, reported if they are still so at the next check", "",
                "| Mosque | The app has | On the website | Why | The website's words | Page |", "|---|---|---|---|---|---|"] + friday_waiting
    out += ["", "### What could be compared today", ""]
    out += [f"* **Jumu'ah times on the website include the app's: {len(friday_same)}** - {', '.join(friday_same)}",
            f"* **No Jumu'ah times found on the website: {len(friday_none)}** - {', '.join(friday_none)}"]
    for k, label in (("same", "Times on the website match the app"), ("different", "Times differ"), ("starts only", "Only start times on the website"),
                     ("other times", "Times found, but not today's"), ("no times", "No times in the page itself (drawn with JavaScript, or a picture)"),
                     ("no timetable", "No timetable for today in the app"), ("not opened", "Website not opened")):
        if coverage.get(k):
            out.append(f"* **{label}: {len(coverage[k])}** - {', '.join(coverage[k])}")
    watched = sum(1 for r in results if r["files"])
    out += ["", f"Timetable files are being watched for {watched} mosques ({sum(len(r['files']) for r in results)} files).", ""]
    report = "\n".join(out)
    print(report)

    if args.state:
        with open(args.state, "w", encoding="utf-8") as f:
            json.dump(state, f, indent=1)
    if args.alert and news:
        with open(args.alert, "a", encoding="utf-8") as f:
            f.write("\n".join(news) + "\n")
    for path, mode in ((args.out, "w"), (os.environ.get("GITHUB_STEP_SUMMARY"), "a")):
        if path:
            with open(path, mode, encoding="utf-8") as f:
                f.write(report + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
