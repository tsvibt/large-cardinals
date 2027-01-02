#!/usr/bin/env python3
"""Privacy and hygiene gate for this repository. Run it before every push.

    python3 tools/check.py [--root DIR] [--private-phrases FILE]
                           [--private-terms FILE] [--no-history] [--self-test]

This repository is public. The script reads every file under the root, tracked
by git or not (only .git/ is skipped), and the addresses in the git history. It
prints one line per problem:

    path:line: rule: excerpt

Line 0 means the problem is the file itself, not a line in it. A problem in the
history has "commit <short id>" in place of the path.
Exit code: 0 nothing found, 1 problems found, 2 the script could not do its job.
It uses the Python standard library only and changes no file.

Rules
  local-path      a path or address that only works on one computer
  private-repo    a link to a repository of the same owner other than this one
  email           an email address
  credential      something shaped like a key, token or password
  file-name       a file or folder named like a log of private messages
  file-size       a file over 5 MB
  symlink         a symbolic link
  file-type       a type not on the list below, or a text file that is not text
  broken-link     a relative link in a .md or .html file whose target is missing
  private-term    a word from the --private-terms file
  private-phrase  8 or more consecutive words that also occur in the
                  --private-phrases file
  waiver          a line of tools/check-allow.txt that is not a valid waiver
  commit-address  an author or committer address, in any commit on any local or
                  remote-tracking branch, that is not of an accepted kind (see
                  ACCEPTED_ADDRESS below); only its domain is printed

commit-address is checked when the root is a git repository. If it is not (a
built site, say), one note says so. --no-history leaves the check out.

The two private files never enter this repository. A writer who has them runs
the script with them; without them private-term and private-phrase are not
checked, and the summary says so.

This script is public, so it knows no private name. A bare mention of one is
caught only through the --private-terms list, which lives outside the
repository. Never put a private name here, nor a hash or a description of one:
names are quickly guessed back from either.

Waivers, for true false alarms only: tools/check-allow.txt, one per line,
    rule<TAB>path<TAB>exact excerpt<TAB>reason
with the excerpt copied exactly as this script prints it. private-term,
private-phrase and commit-address can never be waived.

Format of the phrase file: plain text. Lines that start with "#!" are not text:
"#! sha256 <hex>" adds one 8-word run by its hash (so that a text can be guarded
against without being copied), and any other "#!" line is a comment that also
ends the message before it.

Limits: images, fonts and PDF files are checked by name, size and type only;
their contents are not read. Nothing shorter than 8 words is caught as a phrase.
Of the git history only the addresses are read: not the earlier versions of files,
the commit messages, the names of authors or the names of branches.

Note for editors: this file is checked too, so patterns are written in a way
that does not match themselves.
"""

import argparse
import bisect
import hashlib
import html
import os
import re
import stat
import subprocess
import sys
import tempfile
import unicodedata
from urllib.parse import unquote

# ------------------------------------------------------------------ settings

TEXT_TYPES = set("md txt lean toml json py js mjs css html svg yml yaml tsv csv tex bib".split())
# The Lean packages are built by shell scripts, and some finite checks are C++ programs.
TEXT_TYPES |= {"sh", "cpp"}
BINARY_TYPES = set("png jpg webp woff2 pdf ico".split())
ALLOWED_NAMES = {"lean-toolchain", ".gitignore", ".gitattributes", "LICENSE", "Makefile"}
# Allowed at this one path only: the checksums of the one library that is not our own.
ALLOWED_PATHS = {"site/vendor/katex/SHA256SUMS"}
MAX_BYTES = 5 * 1000 * 1000
RUN = 8                                   # words in a row that count as a quote
ALLOW_FILE = "tools/check-allow.txt"
NEVER_WAIVED = {"private-term", "private-phrase"}
RULES = ("local-path private-repo email credential file-name file-size symlink "
         "file-type broken-link private-term private-phrase").split()

OWNER, PUBLIC_REPO = "tsvibt", "large-cardinals"

# Author and committer addresses that are plainly not personal. The same list is
# in AGENTS.md, under "First five minutes".
ACCEPTED_ADDRESS = re.compile(r"[^@\s]+@users\.noreply\.github\.com|agent@tandem\.invalid"
                              r"|codex@openai\.com", re.I)
# Accepted for the committer field only: GitHub's own address on merges and edits made on github.com.
GITHUB_COMMITTER = re.compile(r"noreply@github\.com", re.I)

# ------------------------------------------------------------------ patterns

SEP = r"(?:\\?/|%2F)"                     # a slash, also as JSON or a URL writes it
LOCAL_PATH = re.compile("|".join([
    SEP + r"[U]sers" + SEP,
    r"(?<![\w.])" + SEP + r"[h]ome" + SEP + r"[\w.-]+" + SEP,
    SEP + r"[p]rivate" + SEP + r"(?:var|tmp)" + SEP,
    r"(?<![\w/~])[~]/[\w.]",
    r"(?<![\d.])127[.]0[.]0[.]1(?!\d)",
    r"\b[l]ocalhost:\d+",
    r"\b[f]ile:" + SEP + SEP,
]))

# Any "owner/name" where name is not this repository, whatever host is in front.
OTHER_REPO = re.compile(
    r"(?<![\w-])" + OWNER + SEP + r"(?!" + PUBLIC_REPO
    + r"(?:\.git)?(?:[^\w.-]|\.(?!\w)|$))[\w.-]+", re.I | re.M)

CREDENTIAL = re.compile("|".join([
    r"-----BEGIN [A-Z ]*PRIVATE KEY",
    r"(?<![A-Za-z0-9])gh[pousr]_[A-Za-z0-9]{16,}",
    r"(?<![A-Za-z0-9])github_pat_[A-Za-z0-9_]{16,}",
    r"(?<![\w-])sk-(?=[\w-]{0,80}\d)[\w-]{16,}",
    r"(?<![A-Za-z0-9])A[KS]IA[0-9A-Z]{16}",
    r"(?<![A-Za-z0-9])xox[abprs]-[\w-]{10,}",
    r"(?<![A-Za-z0-9])AIza[\w-]{30,}",
    r"(?i:\b(?:password|passwd|pwd|api_?key|secret_?key|access_?token|client_?secret)"
    r"[\"']?\s*(?:=(?![=>])|:(?=\s*[\"']))\s*[\"']?[^\s\"'=]{4,})",
]))

# Email. Lean writes x@h and x@h.symm in patterns and @[simp] for attributes, so
# a match also needs a plausible last part: a well-known one or a country code.
# Country codes that are also Lean field names (h.le, h.ne) need longer words.
EMAIL_LEFT = re.compile(r"[A-Za-z0-9._%+-]+\Z")
EMAIL_RIGHT = re.compile(r"(?:[A-Za-z0-9-]+\.)+([A-Za-z]{2,24})(?![A-Za-z0-9])")
MAIL_ENDINGS = set("com org net edu gov mil info biz app dev page blog site online xyz "
                   "tech cloud email club institute foundation science academy".split())
LEAN_FIELDS = {"le", "lt", "ne", "ge", "gt", "mk", "mp", "id", "eq"}
NOT_COUNTRIES = {"js", "ts", "px"}

PRIVATE_FILE_NAME = re.compile(r"[u]ser[-_ ]?(?:remarks|messages)|[f]eedback", re.I)

# For speed: a pattern is only run on a file that holds one of its hints, looked
# up in lower case. Every branch of a pattern must have a hint here.
LOCAL_HINTS = ("users", "home", "private", "~" + "/", "127.0.", "localhost", "file:")
CREDENTIAL_HINTS = ("private key", "ghp_", "gho_", "ghu_", "ghs_", "ghr_", "github_pat_", "sk-",
                    "akia", "asia", "xox", "aiza", "password", "passwd", "pwd", "apikey", "api_key",
                    "secretkey", "secret_key", "accesstoken", "access_token",
                    "clientsecret", "client_secret")

# ------------------------------------------------------------------ small tools

class Text:
    """A file's text with fast offset -> line number."""
    def __init__(self, s):
        self.s = s
        self.starts = [0] + [m.end() for m in re.finditer("\n", s)]

    def line(self, pos):
        return bisect.bisect_right(self.starts, pos)

    def excerpt(self, a, b):
        """The whole line if short, else the part of it around the match."""
        i = self.line(a) - 1
        lo = self.starts[i]
        hi = self.starts[i + 1] - 1 if i + 1 < len(self.starts) else len(self.s)
        if hi - lo > 160:
            lo, hi = max(lo, a - 50), min(hi, max(b, a + 1) + 50, a + 160)
        return tidy(self.s[lo:hi])


def tidy(s):
    return " ".join(s.split())


def mask(s):
    """Show enough of a credential to find it, never the whole of it."""
    return s[:8] + "...(hidden, sha256 " + hashlib.sha256(s.encode()).hexdigest()[:12] + ")"


def blank(m):
    """Replace a match by spaces, keeping line breaks and so every offset."""
    return re.sub(r"[^\n]", " ", m.group(0))


# ------------------------------------------------------------------ phrases

APOSTROPHE = r"(?:['\u2019\u02bc`]|&#0?39;|&#x27;|&apos;|&rsquo;|&#8217;|\\u2019)"
WORD = re.compile(r"[^\W_]+(?:" + APOSTROPHE + r"[^\W_]+)*")
APOSTROPHE_RE = re.compile(APOSTROPHE)
TAG = re.compile(r"</?[A-Za-z][^<>]*>")
LINK_TARGET = re.compile(r"(?<=\])\([^()\s]*\)")
ESCAPE = re.compile(r"\\u(?!2019)[0-9a-fA-F]{4}|\\[nrt]")


def norm(word):
    word = APOSTROPHE_RE.sub("", word)
    return word if word.isascii() and word.islower() else unicodedata.normalize("NFKC", word).lower()


class Normal(dict):
    """norm() with a memory: a text uses the same few thousand words again."""
    def __missing__(self, word):
        self[word] = out = norm(word)
        return out


NORMAL = Normal()


def words_of(s):
    return list(map(NORMAL.__getitem__, WORD.findall(s)))


def shingles(words):
    return (" ".join(words[i:i + RUN]) for i in range(len(words) - RUN + 1))


class Phrases:
    """The set of 8-word runs of the private phrase file."""
    def __init__(self, text):
        self.plain, self.hashed, part = set(), set(), []
        for line in text.splitlines() + ["#!"]:
            if not line.startswith("#!"):
                part.append(line)
                continue
            self.plain.update(shingles(words_of("\n".join(part))))
            part = []
            f = line[2:].split()
            if len(f) == 2 and f[0] == "sha256":
                self.hashed.add(bytes.fromhex(f[1]))

    def __len__(self):
        return len(self.plain) + len(self.hashed)

    def search(self, s):
        """Yield (start, end, words) for every maximal run that matches."""
        words = words_of(s)
        plain, hashed, sha = self.plain, self.hashed, hashlib.sha256
        hits = [i for i, sh in enumerate(shingles(words))
                if sh in plain or (hashed and sha(sh.encode()).digest() in hashed)]
        if not hits:
            return
        spans = [m.span() for m in WORD.finditer(s)]
        first = last = hits[0]
        for i in hits[1:] + [None]:
            if i is not None and i <= last + RUN:
                last = i
                continue
            end = last + RUN - 1
            yield spans[first][0], spans[end][1], " ".join(words[first:end + 1])
            first = last = i


def phrase_views(ext, s):
    """The text as it lies, and as a reader sees it (no tags, no link targets,
    no escape codes): a quotation must be caught in either."""
    yield s
    t = s
    if ext in ("html", "md", "svg"):
        t = LINK_TARGET.sub(blank, TAG.sub(blank, t))
    if ext in ("json", "js", "mjs", "py"):
        t = ESCAPE.sub(blank, TAG.sub(blank, t))
    if t != s:
        yield t


# ------------------------------------------------------------------ links

FENCE = re.compile(r"^[ \t>]*(`{3,}|~{3,})[^\n]*\n.*?(?:^[ \t>]*\1[`~]*[ \t]*$|\Z)", re.M | re.S)
CODE = re.compile(r"(?<!`)(`+)(?!`)[^\n]*?(?<!`)\1(?!`)")
COMMENT = re.compile(r"<!--.*?-->", re.S)
SCRIPT = re.compile(r"(<script\b[^>]*>)(.*?)(</script>)", re.S | re.I)
MATH = re.compile(r"\$\$.*?\$\$|(?<![\\$])\$(?!\$)[^$\n]+\$", re.S)
MATH_LINK = re.compile(r"\]\([^()\s]*[./#][^()\s]*\)")
MD_LINK = re.compile(r"\]\(\s*(?:<([^<>\n]*)>|((?:[^\s()\\]|\\.|\([^\s()]*\))*))"
                     r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^()]*\)))?\s*\)")
MD_REF = re.compile(r"^ {0,3}\[(?!\^)[^\]\n]+\]:[ \t]*(?:<([^<>\n]*)>|(\S+))", re.M)
ATTR = re.compile(r"<[A-Za-z][^<>]*?\s(?:href|src|poster)\s*=\s*(?:\"([^\"]*)\"|'([^']*)'|([^\s\"'>]+))", re.I)
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:|//")


def links(ext, s):
    """Yield (offset, target) for every link in a Markdown or HTML text."""
    s = COMMENT.sub(blank, s)
    if ext == "md":
        s = CODE.sub(blank, FENCE.sub(blank, s))
        # Mathematics such as $f[A](x)$ is not a link; $ signs around a real
        # link (two prices in one line, say) do not hide it.
        s = MATH.sub(lambda m: m.group(0) if MATH_LINK.search(m.group(0)) else blank(m), s)
        patterns = (MD_LINK, MD_REF, ATTR)
    else:
        s = SCRIPT.sub(lambda m: m.group(1) + re.sub(r"[^\n]", " ", m.group(2)) + m.group(3), s)
        patterns = (ATTR,)
    for p in patterns:
        for m in p.finditer(s):
            yield m.start(), next((g for g in m.groups() if g is not None), "")


def nfc(s):
    return unicodedata.normalize("NFC", s)


def link_problem(path, target, known):
    """None if fine, else why not. `known` holds every file and folder, so the
    check respects upper and lower case even where the disk does not."""
    target = html.unescape(target).strip()
    if not target or target.startswith("#") or SCHEME.match(target):
        return None
    t = unquote(re.split(r"[?#]", target, maxsplit=1)[0])
    if not t:
        return None
    t = re.sub(r"\\([!-/:-@\[-`{-~])", r"\1", t)
    base = "" if t.startswith("/") else os.path.dirname(path)
    full = os.path.normpath(os.path.join(base, t.lstrip("/")))
    if full == ".." or full.startswith("../"):
        return "leads outside the repository"
    return None if nfc(full) in known else "target missing"


# ------------------------------------------------------------------ the check

def emails(s):
    at = s.find("@")
    while at >= 0:
        left = EMAIL_LEFT.search(s[max(0, at - 64):at])
        right = EMAIL_RIGHT.match(s, at + 1)
        if left and right:
            user, host, end = left.group(0), right.group(0).lower(), right.group(1).lower()
            ok = end in MAIL_ENDINGS or (len(end) == 2 and end not in NOT_COUNTRIES)
            if end in LEAN_FIELDS:
                ok = len(user) >= 3 and len(host.split(".")[-2]) >= 4
            # git@github.com is a transport address; example.* is reserved.
            if ok and user != "git" and not re.search(r"(?:^|\.)example\.(?:com|org|net)$", host):
                yield at - len(user), right.end()
        at = s.find("@", at + 1)


def walk(root):
    """Return (files and links, folders), as paths relative to the root."""
    files, dirs = [], []
    def fail(e):
        raise e                           # an unreadable folder is not a pass
    for here, ds, fs in os.walk(root, onerror=fail):
        rel = os.path.relpath(here, root)
        rel = "" if rel == "." else rel + "/"
        if not rel:
            ds[:] = [d for d in ds if d != ".git"]
            fs = [f for f in fs if f != ".git"]
        for d in sorted(ds):
            (files if os.path.islink(os.path.join(here, d)) else dirs).append(rel + d)
        ds[:] = sorted(d for d in ds if d != ".git")
        files += [rel + f for f in fs]
    return sorted(files), dirs


def read_waivers(root):
    """Return ({(rule, path, excerpt): line number}, findings)."""
    waivers, bad = {}, []
    p = os.path.join(root, ALLOW_FILE)
    if os.path.isfile(p) and not os.path.islink(p):
        with open(p, encoding="utf-8", errors="replace") as f:
            for n, line in enumerate(f, 1):
                line = line.rstrip("\r\n")
                if not line.strip() or line.startswith("#"):
                    continue
                part = line.split("\t")
                if len(part) != 4 or not all(x.strip() for x in part):
                    bad.append((ALLOW_FILE, n, "waiver", "needs rule, path, excerpt, reason, separated by tabs"))
                elif part[0] in NEVER_WAIVED or part[0] not in RULES:
                    bad.append((ALLOW_FILE, n, "waiver", "rule " + tidy(part[0]) + " cannot be waived"))
                else:
                    waivers[tuple(part[:3])] = n
    return waivers, bad


def check(root, phrases=None, terms=None):
    """Return (findings, numbers of unused waiver lines, files, bytes)."""
    files, dirs = walk(root)
    known = {nfc(p) for p in files + dirs} | {"."}
    waivers, out = read_waivers(root)
    term_re, lower_terms = None, [t.lower() for t in terms or ()]
    if terms:
        # "Whole word": no letter or digit on either side. Hyphen and underscore
        # end a word, so a term is also found inside a longer compound name.
        term_re = re.compile(r"(?<![^\W_])(?:" + "|".join(
            re.escape(t) for t in sorted(terms, key=len, reverse=True)) + r")(?![^\W_])", re.I)
    total = 0

    for d in dirs:
        if os.path.basename(d) == ".git":
            out.append((d, 0, "file-type", "a second git repository inside this one"))
    for path in files + dirs:
        # Names are published too. A bad folder is reported once, at the folder.
        name = os.path.basename(path)
        # A Lean module may carry the word in a mathematical sense (its text is still read).
        if PRIVATE_FILE_NAME.search(name) and not (name.endswith(".lean") and path in files):
            out.append((path, 0, "file-name", name))
        if term_re and term_re.search(name):
            out.append((path, 0, "private-term", "name: " + name))

    for path in files:
        full = os.path.join(root, path)
        st = os.lstat(full)
        if stat.S_ISLNK(st.st_mode):
            out.append((path, 0, "symlink", "symbolic link"))
            continue
        name = os.path.basename(path)
        ext = name.rsplit(".", 1)[1] if "." in name[1:] else ""
        ext = ext.lower()
        if not stat.S_ISREG(st.st_mode):
            out.append((path, 0, "file-type", "not a regular file"))
            continue
        total += st.st_size
        allowed = name in ALLOWED_NAMES or path in ALLOWED_PATHS or ext in TEXT_TYPES | BINARY_TYPES
        if not allowed:
            out.append((path, 0, "file-type", "type not on the list: " + (("." + ext) if ext else name)))
        if st.st_size > MAX_BYTES:
            out.append((path, 0, "file-size", "%.1f MB, the limit is 5 MB" % (st.st_size / 1e6)))
        if name not in ALLOWED_NAMES and ext in BINARY_TYPES:
            continue
        with open(full, "rb") as f:
            raw = f.read()
        if b"\0" in raw:
            # Would hide its words from every rule below.
            if allowed:
                out.append((path, 0, "file-type", "a text type, but the contents are not plain text"))
            continue
        t = Text(raw.decode("utf-8-sig", errors="replace"))
        s = t.s
        low = s.lower()

        def has(hints):
            return any(h in low for h in hints)

        def add(rule, a, b, excerpt=None):
            out.append((path, t.line(a), rule, excerpt or t.excerpt(a, b)))

        # The waiver file has to repeat the excerpts it waives.
        if path != ALLOW_FILE:
            for m in LOCAL_PATH.finditer(s) if has(LOCAL_HINTS) else ():
                add("local-path", *m.span())
            for m in OTHER_REPO.finditer(s) if OWNER in low else ():
                add("private-repo", *m.span())
            for a, b in emails(s):
                add("email", a, b)
        for m in CREDENTIAL.finditer(s) if has(CREDENTIAL_HINTS) else ():
            add("credential", *m.span(), mask(m.group(0)))
        if ext in ("md", "html"):
            for a, target in links(ext, s):
                why = link_problem(path, target, known)
                if why:
                    add("broken-link", a, a, tidy(target) + " (" + why + ")")
        if term_re and has(lower_terms):
            for m in term_re.finditer(s):
                add("private-term", *m.span())
        if phrases:
            for view in phrase_views(ext, s):
                for a, b, w in phrases.search(view):
                    add("private-phrase", a, b, w)

    used, kept = set(), []
    for f in sorted(set(out)):
        key = (f[2], f[0], f[3])
        if key in waivers and f[2] not in NEVER_WAIVED:
            used.add(key)
        else:
            kept.append(f)
    return kept, sorted(n for k, n in waivers.items() if k not in used), len(files), total


# ------------------------------------------------------------------ history

def git(root, *args, **env):
    """Run git in the root and return what it prints. Variables that point git at
    another repository or set an identity are dropped from the environment."""
    clean = {k: v for k, v in os.environ.items()
             if k != "EMAIL" and (not k.startswith("GIT_") or k.startswith("GIT_CONFIG"))}
    p = subprocess.run(["git", "-C", root] + list(args), env=dict(clean, **env),
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise ValueError("git %s failed: %s" % (args[0], tidy(p.stderr.decode("utf-8", "replace"))))
    return p.stdout.decode("utf-8", "replace")


def check_history(root):
    """Return (findings, number of commits), or None if the root is not a git
    repository. A worktree has a file named .git, not a folder."""
    if not os.path.exists(os.path.join(root, ".git")):
        return None
    out = []
    lines = git(root, "log", "--all", "--no-show-signature", "--format=%h%x00%ae%x00%ce").split("\n")[:-1]
    for line in lines:
        commit, author, committer = line.split("\0")
        for field, address in (("author", author), ("committer", committer)):
            if field == "committer" and GITHUB_COMMITTER.fullmatch(address):
                continue  # merges and edits made on github.com are committed by GitHub itself
            if not ACCEPTED_ADDRESS.fullmatch(address):
                # Never the whole address: this output may be copied into a public place.
                domain = tidy(address.rpartition("@")[2]) if "@" in address else ""
                out.append(("commit " + commit, 0, "commit-address", "%s address is not an accepted one (%s)"
                            % (field, "domain " + domain if domain else "it has no domain")))
    return out, len(lines)


# ------------------------------------------------------------------ self-test

def self_test():
    """Plant one or more violations per rule, each in its own folder, and check
    that exactly that rule fires; then check that a clean folder passes."""
    u, at = "/" + "Users/", "@"
    name = "QWERTY and the seven lamps walked slowly over Alice's green hill at dawn"
    quoted = "the seven lamps, walked *slowly* over Alice\u2019s\ngreen hill"
    hashed = "nine quiet otters were counting every pebble beside the river"
    phrase = Phrases(name + "\n#! next\n" + "\n".join(
        "#! sha256 " + hashlib.sha256(x.encode()).hexdigest() for x in shingles(words_of(hashed))))
    terms = ["zorbleproject"]
    cases = [
        ("local-path", "a.md", "see " + u + "someone/x"),
        ("local-path", "a.json", '{"p": "\\/' + 'Users\\/someone"}'),
        ("local-path", "a.txt", "cd /" + "home/someone/x"),
        ("local-path", "a.txt", "cd ~" + "/work"),
        ("local-path", "a.js", "fetch('http://127.0." + "0.1/x')"),
        ("local-path", "a.md", "http://local" + "host:8000/"),
        ("local-path", "a.md", "fi" + "le:///tmp/x"),
        ("private-repo", "a.md", "https://github.com/" + OWNER + "/other"),
        ("private-repo", "a.md", "https://github.com/" + OWNER + "/" + PUBLIC_REPO + "-notes"),
        ("email", "a.md", "write to some.one" + at + "mail.org today"),
        ("email", "a.lean", "-- someone" + at + "university.edu"),
        ("credential", "a.txt", "-----BEGIN RSA " + "PRIVATE KEY-----"),
        ("credential", "a.txt", "gh" + "p_" + "a1B2" * 9),
        ("credential", "a.txt", "github" + "_pat_" + "a1B2" * 9),
        ("credential", "a.txt", "sk" + "-proj-" + "a1B2" * 9),
        ("credential", "a.txt", "AK" + "IA" + "ABCD" * 4),
        ("credential", "a.py", "pass" + "word = 'hunter22'"),
        ("file-name", "USER-" + "REMARKS.md", "x"),
        ("file-name", "feed" + "back/a.md", "x"),
        ("file-size", "big.txt", "x\n" * (MAX_BYTES // 2 + 1)),
        ("symlink", "link.md", None),
        ("file-type", "a.exe", "x"),
        ("file-type", "site/vendor/other/SHA256SUMS", "x"),
        ("file-type", "a.txt", "x\0y"),
        ("broken-link", "a.md", "[gone](missing.md#part)"),
        ("broken-link", "a.md", "[out](../other.md)"),
        ("broken-link", "a.html", '<a href="gone%20page.html?x=1">x</a>'),
        ("private-term", "a.md", "The Zorbleproject."),
        ("private-term", "zorbleproject-plan.md", "x"),
        ("private-phrase", "a.md", "He said: " + quoted + "."),
        ("private-phrase", "a.html", "<p>the <b>seven</b> lamps walked slowly over Alice&#39;s green</p>"),
        ("private-phrase", "a.json", '["the seven lamps\\nwalked slowly over Alice\\u2019s green"]'),
        ("private-phrase", "a.lean", "-- nine quiet otters were counting\n-- every pebble beside"),
        ("waiver", ALLOW_FILE, "private-term\ta.md\tx\treason"),
        ("waiver", ALLOW_FILE, "email a.md x reason"),
    ]
    clean = {
        "a b.md": "# Title\n[self](#title) [b](sub/b.html?q=1#x) [c](a%20b.md) [up](sub/) "
                  "[web](https://example.com/x) [m](mailto:x) `[code](no.md)` $f[A](x)$\n"
                  "```\n[code](no.md)\n```\nhttps://github.com/" + OWNER + "/" + PUBLIC_REPO + ".git\n"
                  "A risk-free-with-many-words-2026 idea, $a\\sim b$, the seven lamps walked slowly over Alice.\n",
        "sub/b.html": '<a href="../a%20b.md">x</a><script>let h = `<a href="${u}">`;</script>',
        "x.lean": "@[simp] theorem t : p := by\n  rcases h with x@h\n  exact x@h.symm\n  exact x@h.le\n",
        "x.json": '{"pin": "actions/checkout@v4.1.0", "icon": "a@2x.png"}',
        "site/vendor/katex/SHA256SUMS": "0" * 64 + "  x.js\n",
        "lean-toolchain": "leanprover/lean4:v4.0.0\n",
    }

    def run(content, **kw):
        with tempfile.TemporaryDirectory() as root:
            for p, body in content.items():
                full = os.path.join(root, p)
                os.makedirs(os.path.dirname(full), exist_ok=True)
                if body is None:
                    os.symlink("nowhere", full)
                else:
                    with open(full, "w", encoding="utf-8") as f:
                        f.write(body)
            return check(root, phrase, terms, **kw)[0]

    bad = 0
    def report(ok, what):
        nonlocal bad
        bad += not ok
        print(("ok    " if ok else "FAIL  ") + what)

    for rule, path, body in cases:
        got = {f[2] for f in run({path: body})}
        report(got == {rule}, "%s is caught in %s" % (rule, path) + ("" if got == {rule} else ", got %s" % sorted(got)))
    got = run(clean)
    report(not got, "a clean folder passes" + "".join("\n      %s:%d: %s: %s" % f for f in got))

    line = "see " + u + "someone/x"
    w = "local-path\ta.md\t" + line + "\tinvented example"
    report(not run({"a.md": line, ALLOW_FILE: w}), "a waiver silences the exact excerpt")
    report(bool(run({"a.md": line + "y", ALLOW_FILE: w})), "a waiver does not silence a different excerpt")
    got = {f[2] for f in run({"a.md": quoted, ALLOW_FILE: "private-phrase\ta.md\t" + " ".join(words_of(quoted)) + "\tno"})}
    report(got == {"waiver", "private-phrase"}, "a private phrase cannot be waived")

    with tempfile.TemporaryDirectory() as root:
        report(check_history(root) is None, "a folder that is not a git repository has no history to check")
        def commit(email, **env):
            git(root, "-c", "user.name=x", "-c", "user.email=" + email, "-c", "commit.gpgsign=false",
                "-c", "core.hooksPath=" + os.devnull, "commit", "-q", "--allow-empty", "-m", "x", **env)
            return git(root, "log", "-1", "--format=%h").strip()
        good, personal = "x" + at + "users.noreply.github.com", "some.one" + at + "mail.org"
        git(root, "init", "-q", "--template=")
        commit(good)
        commit("agent" + at + "tandem.invalid")
        commit("codex" + at + "openai.com")
        report(check_history(root) == ([], 3), "commits with accepted addresses pass")
        git(root, "checkout", "-q", "-b", "side")
        both = commit(personal)
        one = commit(good, GIT_COMMITTER_EMAIL=good + ".mail.org")
        git(root, "checkout", "-q", "-")
        got = check_history(root)[0]
        report(sorted((f[0], f[2], f[3].split()[0]) for f in got) == sorted(
            ("commit " + c, "commit-address", field)
            for c, field in ((both, "author"), (both, "committer"), (one, "committer"))),
            "commit-address is caught on another branch, with commit and field")
        report("domain mail.org" in str(got) and "some.one" not in str(got), "only the domain of an address is printed")
    print("self-test: " + ("%d failed" % bad if bad else "all passed"))
    return 1 if bad else 0


# ------------------------------------------------------------------ command line

def main():
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    ap = argparse.ArgumentParser(description="Privacy and hygiene gate. See the top of the script.")
    ap.add_argument("--root", default=here, help="folder to check (default: this repository)")
    ap.add_argument("--private-phrases", metavar="FILE", help="private text that must not be quoted")
    ap.add_argument("--private-terms", metavar="FILE", help="private words, one per line")
    ap.add_argument("--no-history", action="store_true",
                    help="do not check the author and committer addresses in the git history")
    ap.add_argument("--self-test", action="store_true", help="test the script itself")
    a = ap.parse_args()
    if a.self_test:
        return self_test()

    phrases = terms = None
    try:
        if not os.path.isdir(a.root):
            raise ValueError("not a folder: " + a.root)
        if a.private_phrases:
            with open(a.private_phrases, encoding="utf-8") as f:
                phrases = Phrases(f.read())
            if not len(phrases):
                raise ValueError("no run of %d words in %s" % (RUN, a.private_phrases))
        if a.private_terms:
            with open(a.private_terms, encoding="utf-8") as f:
                terms = [x.strip() for x in f if x.strip()]
            if not terms:
                raise ValueError("no terms in " + a.private_terms)
        findings, unused, n, size = check(a.root, phrases, terms)
        history = None if a.no_history else check_history(a.root)
    except (OSError, ValueError) as e:
        print("check.py could not run: %s" % e, file=sys.stderr)
        return 2

    if history:
        findings += history[0]
    elif not a.no_history:
        print("note: history not checked, the root is not a git repository", file=sys.stderr)
    for f in findings:
        print("%s:%d: %s: %s" % f)
    for k in unused:
        print("note: %s line %d matches nothing any more; remove it" % (ALLOW_FILE, k), file=sys.stderr)
    skipped = [r for r, x in (("private-phrase", phrases), ("private-term", terms),
                            ("commit-address", not a.no_history)) if not x]
    print("%d files, %.1f MB, %s%d problems%s" % (n, size / 1e6,
          "%d commits, " % history[1] if history else "", len(findings),
          "; not checked: " + ", ".join(skipped) if skipped else ""), file=sys.stderr)
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
