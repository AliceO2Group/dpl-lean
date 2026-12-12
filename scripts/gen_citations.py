#!/usr/bin/env python3
"""Generate citations.json from the C++ citations in the Lean doc comments.

Run once (the manifest is then maintained by hand and by check_drift.py
--update). It reads every comment of DplLean/*.lean and collects

  path:line, path:line-line, path:function, bare :line(-line) after a path,
  Class::function / Class::member / Enum::Value, and bare file names,

resolves each against an O2 checkout at the pinned revision and writes one
manifest entry per distinct piece of cited code, with the Lean module(s) and
declaration(s) whose comments cite it.

Line numbers in older modules refer to the O2 revision that module analysed
(MODULE_REVS below, or a hash written next to the citation). Such a range is
looked up verbatim at the pinned revision; if the code changed before the pin,
the citation is anchored to the enclosing function at the pin instead, and the
manifest says so in "note".

Usage: scripts/gen_citations.py --o2 PATH [--pinned REV] [--out citations.json]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_drift as cd  # noqa: E402

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir))
PIN = "6d11296827de"

# O2 revisions whose line numbers a module cites, most likely first. The
# pinned revision is always tried too (first if listed here, else last).
MODULE_REVS = {
    **{m: ["296e1c06bedb"] for m in ("Model", "Scenarios", "Findings", "Step", "Reach",
                                     "Complete", "Drain", "Fold", "Invariants", "Basic")},
    **{m: ["4d9629c314bc"] for m in ("Multipart", "MultipartViews", "MultipartDevice",
                                     "MultipartFindings", "MultipartStack", "MultipartAgree",
                                     "MultipartAgreeDevice", "IndexFind")},
    **{m: ["10d9842c85ca"] for m in ("DataModel", "Lifetime", "Routing", "Topology", "Matching",
                                     "QueryParse", "RoutingCost", "MultipartFix")},
    "ViewWalk": [PIN, "4d9629c314bc"],
    "Arena": [PIN, "f03b07081aa9"],
    "ArenaFindings": ["f03b07081aa9"],
    "ArenaNull": [PIN, "c91efaa3b49a"],
    **{m: [PIN, "d02b8fc3be05", "c91efaa3b49a", "4d9629c314bc"]
       for m in ("Cost", "CostFix1", "CostFix2", "CostFindings")},
    **{m: [PIN, "11fe3eaa3744"] for m in ("RateLimit", "RateFindings")},
    **{m: [PIN, "4e7653ba9d3a"] for m in ("Quota", "QuotaFindings", "RateStart",
                                          "RateStartFindings")},
    # added with the merge of #16330 (2026-12-12): these cite 0d267ec5d787
    "Current": ["0d267ec5d787", PIN, "4e7653ba9d3a"],
    "ArenaCurrent": ["0d267ec5d787"],
    # added with the merge of #16342 (2026-12-12): cites e0117406d359
    "CurrentComplete": ["e0117406d359"],
}

# where to look for files and classes
SEARCH_DIRS = ("Framework/Core/", "Framework/Foundation/", "Framework/AnalysisSupport/",
               "DataFormats/Headers/", "Framework/Utils/")
EXTERNAL_NS = ("std", "fair", "vector", "gsl", "arrow", "boost", "__vector", "data_matcher", "Parts")
DROP_NS = ("o2", "framework", "header")
ALIASES = {"CQE.cxx": "ComputingQuotaEvaluator.cxx"}

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)"
    r"[ \t]+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class|example|opaque|axiom)"
    r"\b[ \t]*([^\s:({\[]*)", re.M)
NS_RE = re.compile(r"^[ \t]*(namespace|section|end)\b[ \t]*([\w.]*)", re.M)

FILE_RE = re.compile(r"(?<![\w/.~-])((?:[\w.+-]+/)*[\w+-]+\.(?:cxx|cpp|cc|hpp|h))"
                     r"(?::(\d+)(?:-(\d+))?\b|:(~?[A-Za-z_]\w*))?")
QUAL_RE = re.compile(r"(?<![\w:])((?:[A-Za-z_]\w*::)+~?[A-Za-z_]\w*)")
BARE_RE = re.compile(r"(?:(?<=[\s(,`\[])|^):(\d+)(?:-(\d+))?\b|\blines? (\d+)(?:-(\d+))?\b")
HEX_RE = re.compile(r"\b[0-9a-f]{12}\b")
STOP = {"the", "and", "for", "with", "not", "this", "that", "true", "false", "int", "auto",
        "const", "void", "return", "size", "bool", "nullptr", "std", "Nat", "List", "Option",
        "some", "none", "if", "else", "then", "fun", "let", "def", "end"}


# --------------------------------------------------------------------------
# Lean side
# --------------------------------------------------------------------------

def lean_comments(src: str):
    """(start, end, kind, text) of every comment; kind: doc, mod, block, line."""
    out = []
    i, n = 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            d, j = 1, i + 2
            while j < n and d:
                if src.startswith("/-", j):
                    d, j = d + 1, j + 2
                elif src.startswith("-/", j):
                    d, j = d - 1, j + 2
                else:
                    j += 1
            kind = "doc" if src.startswith("/--", i) else "mod" if src.startswith("/-!", i) else "block"
            out.append((i, j, kind, src[i:j]))
            i = j
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append((i, j, "line", src[i:j]))
            i = j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            i = j + 1
        else:
            i += 1
    return out


class LeanModule:
    def __init__(self, path: str):
        self.path = path
        self.name = "DplLean." + os.path.splitext(os.path.basename(path))[0]
        self.short = os.path.splitext(os.path.basename(path))[0]
        with open(path, encoding="utf-8") as f:
            self.src = f.read()
        self.comments = lean_comments(self.src)
        masked = list(self.src)
        for s, e, _, _ in self.comments:
            for k in range(s, e):
                if masked[k] != "\n":
                    masked[k] = " "
        self.masked = "".join(masked)
        # declarations with their namespace-qualified names
        events = []
        for m in NS_RE.finditer(self.masked):
            events.append((m.start(), "ns", m.group(1), m.group(2)))
        for m in DECL_RE.finditer(self.masked):
            events.append((m.start(), "decl", m.group(1), m.group(2)))
        events.sort()
        stack: List[Tuple[str, str]] = []
        self.decls: List[Tuple[int, str]] = []
        for pos, ev, a, b in events:
            if ev == "ns":
                if a in ("namespace", "section"):
                    stack.append((a, b))
                elif stack:
                    stack.pop()
            else:
                ns = ".".join(x for k, x in stack if k == "namespace" and x)
                name = b or "(%s)" % a
                if name.startswith("_root_."):
                    name = name[len("_root_."):]
                elif ns:
                    name = ns + "." + name
                self.decls.append((pos, name))

    def decl_after(self, pos: int) -> str:
        for p, n in self.decls:
            if p >= pos:
                # only if nothing but blank lines/attributes lie between
                gap = self.masked[pos:p]
                if gap.strip() == "" or gap.strip().startswith("@["):
                    return n
                break
        # a field or constructor: `| name` or `name :`
        rest = self.masked[pos:pos + 200].lstrip()
        m = re.match(r"\|?\s*([A-Za-z_][\w.']*)", rest)
        parent = self.decl_before(pos)
        if m and parent != "(module)":
            return parent + "." + m.group(1)
        return parent

    def decl_before(self, pos: int) -> str:
        name = "(module)"
        for p, n in self.decls:
            if p < pos:
                name = n
            else:
                break
        return name

    def user(self, cstart: int, cend: int, kind: str) -> str:
        if kind == "mod":
            return "(module doc)"
        if kind == "doc":
            return self.decl_after(cend)
        return self.decl_before(cstart)


# --------------------------------------------------------------------------
# Resolution against O2
# --------------------------------------------------------------------------

class O2:
    def __init__(self, src: cd.Source, pin: str):
        self.src = src
        self.pin = pin
        self.pin_files = [p for p in src.files(pin) if p.startswith(SEARCH_DIRS)]
        self.by_base: Dict[str, List[str]] = {}
        for p in self.pin_files:
            self.by_base.setdefault(os.path.basename(p), []).append(p)
        self.avail: Dict[str, bool] = {}
        self.has_rev(pin)

    def has_rev(self, rev: str) -> bool:
        if rev not in self.avail:
            self.avail[rev] = self.src.resolve(rev) is not None
            if self.avail[rev]:
                self.src.prefetch(rev, SEARCH_DIRS)
        return self.avail[rev]

    def read(self, rev: str, path: str) -> Optional[str]:
        if not self.has_rev(rev):
            return None
        return self.src.read(rev, path)

    def resolve_path(self, cited: str) -> Optional[str]:
        base = os.path.basename(cited)
        base = ALIASES.get(base, base)
        cands = self.by_base.get(base, [])
        if not cands:
            return None
        if "/" in cited:
            suff = [p for p in cands if p.endswith(cited.lstrip("/")) or
                    p.endswith(cited.split("/src/data/")[-1].split("/", 2)[-1])]
            if suff:
                cands = suff
        if len(cands) > 1:
            pref = [p for p in cands if p.startswith("Framework/Core/")] or cands
            cands = pref
        return cands[0]

    def classes_files(self, cls: str) -> List[str]:
        """Files whose name suggests they define cls (cheap first guess)."""
        out = []
        for p in self.pin_files:
            stem = os.path.splitext(os.path.basename(p))[0]
            if stem == cls or (stem.startswith(cls) and stem[len(cls):] in ("Helpers", "Helper")):
                out.append(p)
        return sorted(out, key=lambda p: (not p.endswith((".cxx", ".cpp")), p))

    def grep_files(self, word: str) -> List[str]:
        out = []
        pat = re.compile(r"\b%s\b" % re.escape(word))
        for p in self.pin_files:
            if not p.endswith((".h", ".cxx", ".cpp", ".hpp", ".inl")):
                continue
            t = self.src.read(self.pin, p)
            if t and pat.search(t):
                out.append(p)
        return out


def find_anchor(o2: O2, rev: str, path: str, anchor: str):
    """(defs, CppFile) of anchor in path at rev; tries members of every type."""
    text = o2.read(rev, path)
    if text is None:
        return [], None
    f = cd.parse(text)
    defs = f.find(anchor)
    if not defs and "::" not in anchor:
        for d in f.defs:
            if d.kind == "type":
                defs = f.find(d.qual + "::" + anchor)
                if defs:
                    anchor = d.qual.split("::")[-1] + "::" + anchor
                    break
    return defs, f, anchor


def idents(s: str) -> set:
    return {w for w in re.findall(r"[A-Za-z_]\w{2,}", s) if w not in STOP}


class Gen:
    def __init__(self, o2: O2, pin: str):
        self.o2 = o2
        self.pin = pin
        self.cits: Dict[tuple, dict] = {}
        self.skipped: List[str] = []
        self.ext = 0

    def add(self, key: tuple, entry: dict, user: dict, cited: str):
        c = self.cits.get(key)
        if c is None:
            c = entry
            c["users"] = []
            c["cited_as"] = []
            self.cits[key] = c
        if user not in c["users"]:
            c["users"].append(user)
        if cited not in c["cited_as"]:
            c["cited_as"].append(cited)

    # -- anchors ---------------------------------------------------------------
    def anchor_citation(self, path: str, anchor: str, user: dict, cited: str,
                        near_lines: Optional[Tuple[int, int, str]] = None) -> bool:
        defs, f, anchor = find_anchor(self.o2, self.pin, path, anchor)
        if not defs:
            return False
        if anchor.split("::")[-1] in ("operator",):
            return False
        chosen = list(range(len(defs)))
        if near_lines is not None:
            a, b, rev = near_lines
            # the overload containing the cited lines (at the pin, after translation)
            hit = [k for k, d in enumerate(defs) if f.span_lines(d)[0] <= a and b <= f.span_lines(d)[1]]
            if hit:
                chosen = hit[:1]
        for k in chosen:
            d = defs[k]
            method = "decl" if d.kind == "decl" else d.kind
            if d.kind == "type" and d.name != anchor.split("::")[-1]:
                method = "decl"  # an enumerator: fingerprint the enum
            a, b = f.span_lines(d)
            key = (path, method, anchor, k)
            entry = {"path": path, "method": method, "anchor": anchor, "lines": [a, b],
                     "fingerprint": cd.fingerprint(f.def_tokens(d))}
            if len(defs) > 1:
                entry["overload"] = k
            self.add(key, entry, user, cited)
        return True

    def resolve_qual(self, qual: str, files: List[str], user: dict, cited: str,
                     near_lines=None) -> bool:
        parts = qual.split("::")
        if parts[0] in EXTERNAL_NS:
            self.ext += 1
            return True
        while len(parts) > 1 and parts[0] in DROP_NS:
            parts = parts[1:]
        if parts[0] in EXTERNAL_NS:
            self.ext += 1
            return True
        anchor = "::".join(parts)
        if len(parts) == 1:
            for p in files:
                if self.anchor_citation(p, anchor, user, cited, near_lines):
                    return True
            return False
        # a definition (function body, type) wins over a declaration in a header
        decl_at = None
        tried = set()
        for group in (files, self.o2.classes_files(parts[-2]), None):
            if group is None:
                group = self.o2.grep_files(parts[-1]) if len(parts[-1]) > 3 else []
                group = [p for p in group if p not in tried]
                group = [p for p in group if re.search(r"\b%s\b" % re.escape(parts[-2]),
                                                       self.o2.read(self.pin, p) or "")]
            for p in group:
                if p in tried:
                    continue
                tried.add(p)
                defs, _, _ = find_anchor(self.o2, self.pin, p, anchor)
                if not defs:
                    continue
                if all(d.kind == "decl" for d in defs) and parts[-1][:1].islower() \
                        and not re.match(r"m[A-Z]", parts[-1]):
                    decl_at = decl_at or p
                    continue
                if self.anchor_citation(p, anchor, user, cited, near_lines):
                    return True
        if decl_at:
            return self.anchor_citation(decl_at, anchor, user, cited, near_lines)
        home = self.o2.classes_files(parts[-2])
        if home:
            self.unpinned(home[0], anchor, user, cited,
                          "%s is not in O2 at the pin (cited from another revision)" % anchor)
            return True
        return False

    # -- line ranges ----------------------------------------------------------------
    def line_citation(self, paths: List[str], a: int, b: int, revs: List[str], ctx: set,
                      user: dict, cited: str, func: Optional[str], phrases=()) -> str:
        """Returns 'ok', 'anchored' or a reason it was not pinned.

        paths: candidate files, most likely first. The first (path, rev) where
        the lines are plausible (inside func, or sharing an identifier with the
        comment) wins; else the first path and revision that has the lines."""
        choice = fallback = None
        A, B = a, b
        for i, path in enumerate(paths):
            for rev in revs:
                text = self.o2.read(rev, path)
                if text is None:
                    continue
                f = cd.parse(text)
                if B > len(f.lines) or A < 1:
                    continue
                body = f.snippet(A, B)
                plaus = None
                if func:
                    defs = f.find(func)
                    plaus = any(f.span_lines(d)[0] <= A and B <= f.span_lines(d)[1] for d in defs)
                if ctx and not plaus:
                    plaus = bool(idents(body) & ctx)
                    if not plaus:
                        enc = f.enclosing(A, B)
                        plaus = bool(enc and enc.name in ctx)
                if not plaus and phrases:
                    plaus = any(ph in body for ph in phrases)
                if plaus or (plaus is None and i == 0):
                    choice = (path, rev, f, plaus)
                    break
                if fallback is None:
                    fallback = (path, rev, f, False)
            if choice is not None:
                break
        if choice is None:
            choice = fallback
        if choice is None:
            return "lines %d-%d not in %s at any of %s" % (a, b, " or ".join(
                os.path.basename(x) for x in paths), ",".join(revs))
        path, rev, f, plaus = choice
        note = []
        if rev != self.pin:
            seq = [t for t, _ in f.line_tokens(a, b)]
            pf_text = self.o2.read(self.pin, path)
            occ = cd.parse(pf_text).find_seq(seq) if (pf_text and seq) else []
            enc = f.enclosing(a, b)
            if occ:
                # several occurrences (short ranges): same enclosing function, then nearest
                pfp = cd.parse(pf_text)

                def rank(o):
                    e2 = pfp.enclosing(o[0], o[1])
                    same = bool(enc and e2 and e2.qual == enc.qual)
                    return (not same, abs(o[0] - a))
                occ.sort(key=rank)
                na, nb = occ[0]
                # keep blank/comment lines at the end of the range
                nb = max(nb, na + (b - a)) if na + (b - a) <= len(pf_text.split("\n")) else nb
                note.append("cited as %s:%d-%d at %s; verbatim at the pin as :%d-%d" % (
                    os.path.basename(path), a, b, rev, na, nb))
                a, b = na, nb
            else:
                if enc is None or enc.kind == "type" and not func:
                    return "lines %d-%d at %s are not verbatim at the pin and have no enclosing function" % (a, b, rev)
                anchor = func or enc.qual
                ok = self.anchor_citation(path, anchor, user, cited + "  [%s:%d-%d at %s, not verbatim at the pin]"
                                          % (os.path.basename(path), a, b, rev))
                return "anchored" if ok else "lines %d-%d at %s: enclosing %s not at the pin" % (a, b, rev, anchor)
        pf = cd.parse(self.o2.read(self.pin, path))
        enc = pf.enclosing(a, b)
        entry = {"path": path, "method": "lines", "lines": [a, b],
                 "fingerprint": cd.fingerprint(pf.line_tokens(a, b))}
        if enc is not None:
            entry["anchor"] = enc.qual
            entry["anchor_method"] = enc.kind
        if func and enc is not None and enc.qual.split("::")[-1] != func.split("::")[-1]:
            note.append("cited next to %s" % func)
        if plaus is False:
            note.append("check by hand: no identifier of the surrounding comment occurs in these lines")
        if note:
            entry["note"] = "; ".join(note)
        self.add((path, "lines", a, b), entry, user, cited)
        return "ok"

    def file_citation(self, path: str, user: dict, cited: str):
        text = self.o2.read(self.pin, path)
        entry = {"path": path, "method": "file", "fingerprint": cd.fingerprint(cd.tokenize(text))}
        self.add((path, "file"), entry, user, cited)

    def unpinned(self, path: str, what: str, user: dict, cited: str, note: str):
        entry = {"path": path, "method": "none", "pinned": False, "anchor": what, "note": note}
        self.add((path, "none", what), entry, user, cited)

    # -- one module -------------------------------------------------------------------
    def module(self, mod: LeanModule):
        mod_files: List[str] = []
        revs0 = MODULE_REVS.get(mod.short, [])
        for cstart, cend, kind, text in mod.comments:
            user = {"module": mod.name, "decl": mod.user(cstart, cend, kind)}
            line0 = mod.src.count("\n", 0, cstart) + 1
            refs = []  # (pos, kind, data)
            for m in FILE_RE.finditer(text):
                refs.append((m.start(), m.end(), "file", m))
            for m in QUAL_RE.finditer(text):
                refs.append((m.start(), m.end(), "qual", m))
            for m in BARE_RE.finditer(text):
                if any(s <= m.start() < e for s, e, k, _ in refs if k == "file"):
                    continue
                refs.append((m.start(), m.end(), "bare", m))
            refs.sort(key=lambda r: r[0])
            if not refs:
                continue
            files_here: List[str] = []
            for _, _, k, m in refs:
                if k == "file":
                    p = self.o2.resolve_path(m.group(1))
                    if p and p not in files_here:
                        files_here.append(p)
            cur_file: Optional[str] = None
            used_files = set()
            last_qual: Optional[Tuple[int, str]] = None
            for s, e, k, m in refs:
                cited = "%s:%d: %s" % (os.path.basename(mod.path), line0 + text.count("\n", 0, s), m.group(0))
                window = text[max(0, s - 160): e + 80]
                hexes = [h for h in HEX_RE.findall(text[max(0, s - 60): e + 40])]
                revs = []
                for r in hexes + revs0 + [self.pin]:
                    if r not in revs and self.o2.has_rev(r):
                        revs.append(r)
                ctx = set()
                for bt in re.findall(r"`([^`]+)`", window):
                    ctx |= idents(bt)
                phrases = [x for x in re.findall(r'"([^"\n]{8,})"', window)]
                if k == "file":
                    raw = m.group(1)
                    if raw.split("/")[-1] in ("vector.h",) or "__vector" in raw:
                        self.ext += 1
                        continue
                    p = self.o2.resolve_path(raw)
                    if p is None:
                        base = os.path.basename(raw)
                        if base[:1].isupper() and len(base) > 6 or base.startswith("test_"):
                            self.unpinned(raw, "file", user, cited,
                                          "%s is not in O2 at the pin (cited from another revision)" % base)
                        else:
                            self.skipped.append("%s  (not an O2 file)" % cited)
                        continue
                    cur_file = p
                    if p not in mod_files:
                        mod_files.append(p)
                    if m.group(2):
                        a = int(m.group(2))
                        b = int(m.group(3) or a)
                        func = None
                        if last_qual and s - last_qual[0] < 12:
                            func = last_qual[1]
                        r = self.line_citation([p], a, b, revs, ctx, user, cited, func, phrases)
                        if r not in ("ok", "anchored"):
                            self.unpinned(p, "%d-%d" % (a, b), user, cited, r)
                        used_files.add(p)
                    elif m.group(4):
                        if not self.resolve_qual(m.group(4), [p], user, cited):
                            self.skipped.append("%s  (anchor not found)" % cited)
                        used_files.add(p)
                elif k == "qual":
                    q = m.group(1)
                    files = files_here + [x for x in mod_files if x not in files_here]
                    before = len(self.cits)
                    ok = self.resolve_qual(q, files, user, cited)
                    if not ok:
                        self.skipped.append("%s  (not found at the pin)" % cited)
                    else:
                        parts = [x for x in q.split("::") if x not in DROP_NS]
                        last_qual = (e, "::".join(parts))
                        for key in list(self.cits)[before:]:
                            used_files.add(key[0])
                        for c in self.cits.values():
                            if user in c["users"] and c.get("anchor") == "::".join(parts):
                                used_files.add(c["path"])
                elif k == "bare":
                    a = int(m.group(1) or m.group(3))
                    b = int(m.group(2) or m.group(4) or a)
                    func = last_qual[1] if (last_qual and s - last_qual[0] < 12) else None
                    paths = []
                    if func:
                        for c in self.cits.values():
                            if c.get("anchor") == func and c["method"] in ("function", "type"):
                                paths.append(c["path"])
                                break
                    for x in [cur_file] + mod_files[::-1]:
                        if x and x not in paths:
                            paths.append(x)
                    if not paths:
                        self.skipped.append("%s  (no file in context)" % cited)
                        continue
                    r = self.line_citation(paths, a, b, revs, ctx, user, cited, func, phrases)
                    p = paths[0]
                    if r not in ("ok", "anchored"):
                        self.unpinned(p, "%d-%d" % (a, b), user, cited, r)
                    used_files.add(p)
            # bare file names that nothing in the comment anchored
            for _, _, k, m in refs:
                if k == "file" and not m.group(2) and not m.group(4):
                    p = self.o2.resolve_path(m.group(1))
                    if p and p not in used_files:
                        self.file_citation(p, user, "%s:%d: %s" % (
                            os.path.basename(mod.path), line0 + text.count("\n", 0, m.start()), m.group(0)))
                        used_files.add(p)


def make_ids(cits: List[dict]):
    seen: Dict[str, int] = {}
    for c in cits:
        stem = os.path.basename(c["path"])
        if c["method"] == "lines":
            base = "%s:%d-%d" % (stem, c["lines"][0], c["lines"][1])
        elif c["method"] == "file":
            base = stem
        elif c["method"] == "none":
            base = "%s:%s" % (stem, c["anchor"])
        else:
            base = "%s:%s" % (stem, c["anchor"])
            if "overload" in c:
                base += "#%d" % c["overload"]
        n = seen.get(base, 0)
        seen[base] = n + 1
        c["id"] = base if n == 0 else "%s~%d" % (base, n)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--o2", required=True)
    ap.add_argument("--pinned", default=PIN)
    ap.add_argument("--out", default=os.path.join(ROOT, "citations.json"))
    ap.add_argument("--log", help="write the skipped references here")
    args = ap.parse_args()
    src = cd.Source(args.o2)
    full = src.resolve(args.pinned)
    if not full:
        sys.exit("pinned revision %s not found" % args.pinned)
    o2 = O2(src, args.pinned)
    g = Gen(o2, args.pinned)
    mods = sorted(os.path.join(ROOT, "DplLean", f) for f in os.listdir(os.path.join(ROOT, "DplLean"))
                  if f.endswith(".lean"))
    for p in mods:
        g.module(LeanModule(p))
    order = {"function": 0, "type": 1, "decl": 2, "lines": 3, "file": 4, "none": 5}
    cits = sorted(g.cits.values(), key=lambda c: (c["path"], order[c["method"]],
                                                  c.get("anchor", ""), c.get("lines", [0])[0]))
    make_ids(cits)
    out = []
    for c in cits:
        e = {"id": c["id"], "path": c["path"], "method": c["method"]}
        for k in ("anchor", "overload", "lines", "anchor_method", "fingerprint", "pinned", "note"):
            if k in c:
                e[k] = c[k]
        e["users"] = sorted(c["users"], key=lambda u: (u["module"], u["decl"]))
        e["cited_as"] = c["cited_as"]
        out.append(e)
    man = {
        "description": "C++ code cited by the Lean model (DplLean/*.lean), with fingerprints at the "
                       "pinned O2 revision. Checked by scripts/check_drift.py.",
        "o2": "https://github.com/AliceO2Group/AliceO2",
        "pinned": {"rev": args.pinned, "full": full},
        "fingerprint": "sha256 (16 hex digits) of the C++ tokens, comments and whitespace removed",
        "citations": out,
    }
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(man, f, indent=1)
        f.write("\n")
    if args.log:
        with open(args.log, "w", encoding="utf-8") as f:
            f.write("external (std/fair/libc++) references ignored: %d\n" % g.ext)
            f.write("\n".join(g.skipped) + "\n")
    by = {}
    for c in out:
        by[c["method"]] = by.get(c["method"], 0) + 1
    print("%d citations %s; %d references skipped, %d external" % (len(out), by, len(g.skipped), g.ext))


if __name__ == "__main__":
    main()
