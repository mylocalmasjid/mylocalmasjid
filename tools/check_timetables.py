#!/usr/bin/env python3
"""
[TIMETABLE WATCH - 2026-12-26] NEW FILE. Lists, for every mosque the app shows, whether the new year's timetable is already in this
repository and whether the mosque's own website mentions that year's timetable yet, so the new timetables can be made as soon
as each mosque publishes. It only reads: it changes nothing in the repository and sends nothing to the mosques.

How it decides
  * In the repository: <DataLocation>/year<YEAR>data.json exists -> "ready"; if its timestamp is 2024-04-29 (the placeholder the
    early files were made with) -> "placeholder"; otherwise "missing".
  * On the mosque's website (the Website in mosques/mosques.json): the home page, plus up to 6 of its own pages whose link
    mentions a timetable, prayer, salah, namaz or calendar, are searched for the year (e.g. "2027"). A link to a PDF or picture
    with the year in its name or text, or the year next to a timetable word ("2027 timetable", "January 2027"), counts as
    "published?" with the links found, for a person to open and check. A timetable service the site uses (Mawaqit, MasjidBox,
    My-Masjid, Masjidal and others) is named too, as those often carry the whole year.
  * Websites that cannot be opened, or mosques without one, are listed so they can be checked by hand.

[DAILY CHECK - 2026-12-27] Three additions, so a daily run is useful:
  * Stand-ins: timetables made from last year's pattern, not from the mosque, are listed in tools/stand-in-timetables.json. Those
    mosques are still checked, so the stand-in can be replaced. Take a mosque off that list once its real timetable is uploaded.
  * Part-year timetables (fewer days than the year has, e.g. January only) are still checked too, for the missing months.
  * "New since the last check": with --seen FILE, links found before are remembered there, and only new ones go in that section.

Run by .github/workflows/check-timetables.yml (by hand, and every day from December to February), or locally:
  python3 tools/check_timetables.py --year 2027 --out report.md
Needs only Python 3.9+ (no extra packages).
"""
import argparse
import calendar
import concurrent.futures
import datetime
import html
import html.parser
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

USER_AGENT = "Mozilla/5.0 (compatible; MyLocalMasjidTimetableCheck/1.0; +https://github.com/mylocalmasjid/mylocalmasjid)"
TIMEOUT = 25
MAX_EXTRA_PAGES = 6
PLACEHOLDER_STAMP = "2024-04-29"
MONTHS = r"\b(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)"
PAGE_WORDS = re.compile(r"time\s*table|timetable|prayer|salah|salat|namaz|calendar|jama", re.I)
PLATFORMS = {
    "mawaqit.net": "Mawaqit",
    "masjidbox.com": "MasjidBox",
    "my-masjid.com": "My-Masjid",
    "masjidal.com": "Masjidal",
    "masjidiapp": "Masjidi",
    "salahtimes": "SalahTimes",
    "prayersconnect": "PrayersConnect",
    "muslimpro": "Muslim Pro",
    "masjidnow": "MasjidNow",
    "my-kiosk.online": "My-Kiosk",
}


class Page(html.parser.HTMLParser):
    """Collects a page's visible text and its links (href, link text), including frames and embedded documents."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.text = []
        self.links = []
        self._skip = 0
        self._href = None
        self._link_text = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("script", "style", "noscript"):
            self._skip += 1
        if tag == "a" and a.get("href"):
            self._href = a["href"]
            self._link_text = []
        for key in ("src", "data", "data-src"):
            if tag in ("iframe", "embed", "object", "img") and a.get(key):
                self.links.append((a[key], a.get("alt", "") or a.get("title", "")))

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript") and self._skip:
            self._skip -= 1
        if tag == "a" and self._href is not None:
            self.links.append((self._href, " ".join(self._link_text).strip()))
            self._href = None

    def handle_data(self, data):
        if self._skip:
            return
        self.text.append(data)
        if self._href is not None:
            self._link_text.append(data.strip())


def fetch(url):
    """
    Returns (final_url, html_text). Raises on failure.
    [CHECK FIXES - 2026-12-27] A website that does not answer is tried twice more, after 5 and 15 seconds: many failures are only
    momentary. An answer such as "not found" or "not allowed" (HTTPError) is the website's own reply and is not tried again.
    """
    for wait in (5, 15, None):
        try:
            return fetch_once(url)
        except urllib.error.HTTPError:
            raise
        except Exception:
            if wait is None:
                raise
            time.sleep(wait)


def fetch_once(url):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "text/html,*/*"})
    with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
        kind = r.headers.get("Content-Type", "")
        body = r.read(3_000_000)
        charset = r.headers.get_content_charset() or "utf-8"
        if "html" not in kind and "text" not in kind:
            return r.geturl(), ""
        return r.geturl(), body.decode(charset, errors="replace")


def parse(text):
    p = Page()
    try:
        p.feed(text)
    except Exception:
        pass
    return re.sub(r"\s+", " ", " ".join(p.text)), p.links


def evidence_for(year, page_url, text, links):
    """Links and sentences that suggest the year's timetable is published."""
    y = str(year)
    found_links, found_text, platforms = [], [], set()
    for href, label in links:
        absolute = urllib.parse.urljoin(page_url, html.unescape(href))
        low = absolute.lower()
        for key, name in PLATFORMS.items():
            if key in low:
                platforms.add(name)
        # The year must be in the file's own name or the link's words: WordPress keeps every picture uploaded that year in
        # /uploads/<year>/, so the folder alone only counts when the name is about a timetable. "Jan-27.pdf" counts too.
        file_name = urllib.parse.unquote(urllib.parse.urlparse(absolute).path.rstrip("/").rsplit("/", 1)[-1])
        words = file_name + " " + label
        is_document = re.search(r"\.(pdf|png|jpe?g|webp|gif)(\?|$)", low)
        if (y in words and (is_document or PAGE_WORDS.search(words))) \
                or (is_document and y in absolute and PAGE_WORDS.search(words)) \
                or re.search(MONTHS + r"\w*[\s_-]*" + y[2:] + r"(?!\d)", words, re.I):
            found_links.append(absolute)
    for m in re.finditer(y, text):
        if re.search(r"(\u00a9|copyright|\(c\))[^.]{0,25}$", text[:m.start()], re.I):
            continue  # a "Copyright 2027" footer
        near = text[max(0, m.start() - 30): m.end() + 30]
        if PAGE_WORDS.search(near):
            found_text.append(text[max(0, m.start() - 70): m.end() + 70].strip())
    for name in PLATFORMS.values():
        if re.search(re.escape(name), text, re.I):
            platforms.add(name)
    return found_links, found_text, platforms


def check_website(year, website):
    """Searches the mosque's website. Returns a dict for the report."""
    result = {"opened": False, "error": "", "links": [], "text": [], "platforms": set()}
    if not website:
        result["error"] = "no website in mosques.json"
        return result
    try:
        home_url, home_html = fetch(website)
    except Exception as e:  # network, HTTP error, refused, timeout
        result["error"] = type(e).__name__ + (": " + str(getattr(e, "code", "")) if getattr(e, "code", None) else "")
        return result
    result["opened"] = True
    pages = [(home_url, home_html)]
    text, links = parse(home_html)
    host = urllib.parse.urlparse(home_url).netloc
    extra = []
    for href, label in links:
        absolute = urllib.parse.urljoin(home_url, html.unescape(href)).split("#")[0]
        if urllib.parse.urlparse(absolute).netloc == host and PAGE_WORDS.search(absolute + " " + label) \
                and not re.search(r"\.(pdf|png|jpe?g|webp|gif)(\?|$)", absolute.lower()) and absolute not in extra and absolute != home_url:
            extra.append(absolute)
    for url in extra[:MAX_EXTRA_PAGES]:
        try:
            pages.append(fetch(url))
        except Exception:
            pass
    for url, page_html in pages:
        t, l = parse(page_html)
        fl, ft, pf = evidence_for(year, url, t, l)
        result["links"] += [x for x in fl if x not in result["links"]]
        result["text"] += [x for x in ft if x not in result["text"]]
        result["platforms"] |= pf
    return result


def plain(text):
    """Website text made safe for the report: no Markdown, HTML or @mentions."""
    return re.sub(r"[<>\[\]`|*_]", " ", text).replace("@", "(at)")


def stand_ins(root, year):
    """[DAILY CHECK - 2026-12-27] The DataLocations whose timetable for the year is only a stand-in (an estimate)."""
    path = os.path.join(root, "tools", "stand-in-timetables.json")
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8-sig") as f:
        return set(json.load(f).get(str(year), []))


def repo_status(root, location, year, estimated=()):
    path = os.path.join(root, location or "", f"year{year:04d}data.json")
    if not location or not os.path.exists(path):
        return "missing", ""
    try:
        with open(path, encoding="utf-8-sig") as f:
            data = json.load(f)
        stamp = str(data.get("timestamp", ""))
        days = len(data.get("times") or {})
    except Exception:
        return "unreadable", ""
    if stamp.startswith(PLACEHOLDER_STAMP):
        return "placeholder", stamp
    # [DAILY CHECK - 2026-12-27] A stand-in or a part-year file is in the app, but the mosque's own timetable is still wanted.
    if location in estimated:
        return "stand-in", stamp
    if days < (366 if calendar.isleap(year) else 365):
        return f"part-year ({days} days)", stamp
    return "ready", stamp


def main():
    today = datetime.date.today()
    ap = argparse.ArgumentParser()
    ap.add_argument("--year", type=int, default=today.year + 1 if today.month >= 10 else today.year)
    ap.add_argument("--root", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    ap.add_argument("--out", default="")
    ap.add_argument("--alert", default="", help="[ALERT - 2026-12-27] file to write the new finds to; not written when nothing is new")
    ap.add_argument("--seen", default="", help="file that remembers the links found by earlier runs")
    args = ap.parse_args()

    with open(os.path.join(args.root, "mosques", "mosques.json"), encoding="utf-8-sig") as f:
        mosques = [m for m in json.load(f)["mosques"] if m.get("Active")]

    estimated = stand_ins(args.root, args.year)
    rows = []
    for m in mosques:
        status, stamp = repo_status(args.root, m.get("DataLocation"), args.year, estimated)
        rows.append({"m": m, "status": status, "stamp": stamp})

    need = [r for r in rows if r["status"] != "ready"]
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        for r, web in zip(need, pool.map(lambda r: check_website(args.year, (r["m"].get("Website") or "").strip()), need)):
            r["web"] = web

    def name(r):
        return r["m"].get("Name", "").split(" - ")[0].split(" – ")[0]

    published = [r for r in need if r["web"]["links"] or r["web"]["text"]]
    not_yet = [r for r in need if r["web"]["opened"] and not (r["web"]["links"] or r["web"]["text"])]
    by_hand = [r for r in need if not r["web"]["opened"]]
    ready = [r for r in rows if r["status"] == "ready"]
    in_app = [r for r in rows if r["status"] == "stand-in" or r["status"].startswith("part-year")]

    # [DAILY CHECK - 2026-12-27] What was not there last time. A mosque whose website failed to open keeps its earlier links.
    seen = {}
    if args.seen and os.path.exists(args.seen):
        try:
            with open(args.seen, encoding="utf-8") as f:
                seen = json.load(f)
        except Exception:
            seen = {}
    before = seen.get(str(args.year))
    now = dict(before or {})
    fresh = []
    for r in published:
        key = r["m"].get("DataLocation") or name(r)
        found = r["web"]["links"] or ["(text only)"]
        new = [u for u in found if u not in now.get(key, [])]
        if new:
            fresh.append((r, new))
        now[key] = now.get(key, []) + new
    if args.seen:
        seen[str(args.year)] = now
        with open(args.seen, "w", encoding="utf-8") as f:
            json.dump(seen, f, indent=1)

    out = [f"# {args.year} timetables - check of {today.isoformat()}", "",
           f"{len(rows)} mosques shown in the app: **{len(ready)} ready**, **{len(published)} may have published {args.year}** "
           f"(check the links), {len(not_yet)} not yet on their website, {len(by_hand)} to check by hand.", ""]

    out += [f"{len(in_app)} of those are in the app already as a stand-in or for part of the year.", ""]
    out += ["## New since the last check", ""]
    if before is None:
        out += ["This is the first check that remembers its results, so everything is listed below. The next one shows only what is new here.", ""]
    elif not fresh:
        out += ["Nothing new.", ""]
    else:
        out += ["| Mosque | In the app | New |", "|---|---|---|"]
        start = len(out)
        for r, new in sorted(fresh, key=lambda z: name(z[0])):
            bits = [f"<{urllib.parse.quote(u, safe=':/?&=%#+,;~')}>" if u.startswith("http") else plain(r["web"]["text"][0])[:140] for u in new[:4]]
            out.append(f"| {name(r)} | {r['status']} | {' '.join(bits)} |")
        # [ALERT - 2026-12-27] The workflow opens an issue with this text, and GitHub emails it.
        if args.alert:
            with open(args.alert, "w", encoding="utf-8") as f:
                f.write("\n".join([f"These websites have something new that mentions {args.year}. Please open the links and check: "
                                   "some will be school calendars or posters rather than timetables.", "",
                                   "| Mosque | In the app | New |", "|---|---|---|"] + out[start:]) + "\n")
        out.append("")

    out += [f"## May have published {args.year} - check these first", "", "| Mosque | In the app | What was found |", "|---|---|---|"]
    for r in sorted(published, key=name):
        bits = [f"<{urllib.parse.quote(u, safe=':/?&=%#+,;~')}>" for u in r["web"]["links"][:4]]
        if r["web"]["text"]:
            bits.append("\u201c" + plain(r["web"]["text"][0])[:140] + "\u201d")
        out.append(f"| {name(r)} | {r['status']} | {' '.join(bits)} |")

    out += ["", f"## Website opened, nothing for {args.year} yet", "", "| Mosque | In the app | Website | Timetable service |", "|---|---|---|---|"]
    for r in sorted(not_yet, key=name):
        out.append(f"| {name(r)} | {r['status']} | {r['m'].get('Website')} | {', '.join(sorted(r['web']['platforms'])) or '-'} |")

    out += ["", "## Check by hand (no website, or it could not be opened)", "", "| Mosque | In the app | Website | Reason |", "|---|---|---|---|"]
    for r in sorted(by_hand, key=name):
        out.append(f"| {name(r)} | {r['status']} | {r['m'].get('Website') or '-'} | {r['web']['error']} |")

    out += ["", f"## Already have a {args.year} timetable", "", ", ".join(sorted(name(r) + f" ({r['stamp'][:10]})" for r in ready)) or "-", ""]
    report = "\n".join(out)
    print(report)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(report)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            f.write(report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
