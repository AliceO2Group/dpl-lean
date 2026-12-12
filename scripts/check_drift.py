#!/usr/bin/env python3
"""Check whether the O2 code cited by the Lean model has changed.

The model in DplLean/ is written by hand from the O2 sources. Its doc comments
cite C++ code (file:line, file:line-line, Class::function, ...). citations.json
lists every citation with an anchor and a fingerprint of the cited code at a
pinned O2 revision. This script recomputes the fingerprints at a target
revision (by default O2 `dev`) and reports, grouped by Lean module and
declaration, which citations are

  unchanged  the cited code is identical (whitespace and comments ignored)
  moved      identical, but at other lines or in another file
  changed    the cited code differs (a unified diff is shown)
  missing    the file or the anchor is gone
  touched    (file-level citations only) the file changed somewhere
  unpinned   the citation is not checked (code not on the pinned revision)

It exits with 1 when something is changed or missing, so that the Lean modules
that rely on it get re-checked by a human. After that review, --update rewrites
the fingerprints and line numbers and moves the pin to the target revision.

The O2 checkout can be a git repository, a Sapling repository, or a plain
directory of files (then only the target can be read; use --pinned-dir to give
the pinned files as a second directory for diffs).

Python >= 3.9, standard library only.
"""

from __future__ import annotations

import argparse
import bisect
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
from typing import Dict, List, Optional, Sequence, Tuple

MANIFEST_DEFAULT = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), os.pardir, "citations.json")

# --------------------------------------------------------------------------
# Reading O2 at a revision
# --------------------------------------------------------------------------

SL_FLAGS = ["--config", "ui.interactive=false", "--pager=never"]


class Source:
    """Files of an O2 checkout at given revisions (git, sl or a directory)."""

    def __init__(self, root: str, kind: Optional[str] = None):
        self.root = os.path.abspath(os.path.expanduser(root))
        self.kind = kind or self._detect()
        self._cache: Dict[Tuple[str, str], Optional[str]] = {}
        self._files: Dict[str, List[str]] = {}
        self._env = dict(os.environ, HGPLAIN="1", GIT_TERMINAL_PROMPT="0")

    def _detect(self) -> str:
        if os.path.exists(os.path.join(self.root, ".git")):
            return "git"
        if os.path.isdir(os.path.join(self.root, ".sl")) or \
                os.path.isdir(os.path.join(self.root, ".hg")):
            return "sl"
        return "dir"

    def _run(self, args: Sequence[str]) -> Optional[str]:
        try:
            p = subprocess.run(list(args), cwd=self.root, env=self._env,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        except OSError:
            return None
        if p.returncode != 0:
            return None
        return p.stdout.decode("utf-8", "replace")

    def resolve(self, rev: str) -> Optional[str]:
        """Full hash of rev, or None if it does not exist."""
        if self.kind == "dir":
            return rev
        if self.kind == "git":
            out = self._run(["git", "rev-parse", "--verify", "-q", rev + "^{commit}"])
        else:
            out = self._run(["sl"] + SL_FLAGS + ["log", "-r", "present(%s)" % _slq(rev),
                                                 "-l", "1", "-T", "{node}"])
        out = (out or "").strip()
        return out or None

    def read(self, rev: str, path: str) -> Optional[str]:
        key = (rev, path)
        if key in self._cache:
            return self._cache[key]
        if self.kind == "dir":
            fn = os.path.join(self.root, path)
            text = None
            if os.path.isfile(fn):
                with open(fn, encoding="utf-8", errors="replace") as f:
                    text = f.read()
        elif self.kind == "git":
            text = self._run(["git", "show", "%s:%s" % (rev, path)])
        else:
            text = self._run(["sl"] + SL_FLAGS + ["cat", "-r", rev, "path:" + path])
        self._cache[key] = text
        return text

    def prefetch(self, rev: str, dirs: Sequence[str]) -> None:
        """Read every file under dirs at rev in one call (sl and git)."""
        import tempfile
        if self.kind == "dir":
            return
        with tempfile.TemporaryDirectory() as tmp:
            if self.kind == "sl":
                pats = ["glob:%s**" % d for d in dirs]
                self._run(["sl"] + SL_FLAGS + ["cat", "-r", rev, "-o", os.path.join(tmp, "%p")] + pats)
            else:
                arch = os.path.join(tmp, "a.tar")
                if self._run(["git", "archive", "-o", arch, rev] + [d.rstrip("/") for d in dirs]) is None:
                    return
                import tarfile
                with tarfile.open(arch) as t:
                    t.extractall(tmp)
                os.unlink(arch)
            for d, _, fs in os.walk(tmp):
                for f in fs:
                    fn = os.path.join(d, f)
                    with open(fn, encoding="utf-8", errors="replace") as fh:
                        self._cache[(rev, os.path.relpath(fn, tmp))] = fh.read()

    def files(self, rev: str) -> List[str]:
        if rev in self._files:
            return self._files[rev]
        if self.kind == "dir":
            out = []
            for d, _, fs in os.walk(self.root):
                if "/." in d:
                    continue
                for f in fs:
                    out.append(os.path.relpath(os.path.join(d, f), self.root))
        elif self.kind == "git":
            out = (self._run(["git", "ls-tree", "-r", "--name-only", rev]) or "").split("\n")
        else:
            out = (self._run(["sl"] + SL_FLAGS + ["files", "-r", rev]) or "").split("\n")
        out = sorted(x for x in out if x)
        self._files[rev] = out
        return out


def _slq(rev: str) -> str:
    return "'%s'" % rev.replace("'", "")


# --------------------------------------------------------------------------
# A small C++ tokenizer: tokens with their line numbers, comments removed
# --------------------------------------------------------------------------

_TOK = re.compile(r"""
    (?P<ws>[ \t\r\f\v]+)
  | (?P<nl>\n)
  | (?P<lc>//[^\n]*)
  | (?P<bc>/\*.*?(?:\*/|\Z))
  | (?P<raw>R"(?P<delim>[^(\s]{0,16})\(.*?\)(?P=delim)")
  | (?P<str>(?:u8|u|U|L)?"(?:\\.|[^"\\\n])*")
  | (?P<chr>(?:u8|u|U|L)?'(?:\\.|[^'\\\n])+')
  | (?P<num>\.?\d(?:[\w.]|'(?=\w)|[eEpP][+-])*)
  | (?P<id>[A-Za-z_]\w*)
  | (?P<op>::|->\*?|\.\.\.|<<=|>>=|<=>|[-+*/%&|^!=<>]=|&&|\|\||\+\+|--|<<|.)
""", re.S | re.X)


def tokenize(text: str) -> List[Tuple[str, int]]:
    """List of (token, line) with comments and whitespace dropped."""
    toks = []
    line = 1
    pos = 0
    n = len(text)
    while pos < n:
        m = _TOK.match(text, pos)
        if m is None:  # cannot happen ('.' matches anything but newline)
            pos += 1
            continue
        kind = m.lastgroup
        s = m.group(0)
        if kind in ("ws", "lc"):
            pass
        elif kind == "nl":
            line += 1
        elif kind == "bc":
            line += s.count("\n")
        else:
            if kind == "delim":
                kind = "raw"
            toks.append((s, line))
            line += s.count("\n")
        pos = m.end()
    return toks


def fingerprint(tokens: Sequence[Tuple[str, int]]) -> str:
    """sha256 (first 16 hex digits) of the normalised token stream."""
    h = hashlib.sha256("\x1f".join(t for t, _ in tokens).encode("utf-8"))
    return h.hexdigest()[:16]


# --------------------------------------------------------------------------
# Finding definitions (heuristic: signature + matched braces)
# --------------------------------------------------------------------------

KEYWORDS = {
    "if", "for", "while", "switch", "catch", "return", "sizeof", "alignof",
    "decltype", "static_assert", "noexcept", "new", "delete", "throw",
    "requires", "co_return", "co_await", "else", "do", "case", "using",
    "typeid", "alignas", "defined", "assert",
}
OPEN = {"(": ")", "[": "]", "{": "}"}


class Def:
    __slots__ = ("kind", "name", "qual", "start", "body", "end")

    def __init__(self, kind, name, qual, start, body, end):
        self.kind = kind      # 'function', 'type', 'decl'
        self.name = name      # last component
        self.qual = qual      # 'A::b' (best effort)
        self.start = start    # token index of the first token of the definition
        self.body = body      # token index of '{' (or of the name, for decl)
        self.end = end        # token index of the closing token (inclusive)


class CppFile:
    """Tokens of one file, matched brackets and the definitions in it."""

    def __init__(self, text: str):
        self.text = text
        self.lines = text.split("\n")
        self.toks = tokenize(text)
        self.tlines = [ln for _, ln in self.toks]
        self.match = self._match()
        self.defs = self._defs()

    def _match(self) -> Dict[int, int]:
        stack: List[int] = []
        match: Dict[int, int] = {}
        for i, (t, _) in enumerate(self.toks):
            if t in OPEN:
                stack.append(i)
            elif t in (")", "]", "}"):
                # tolerate unbalanced preprocessor tricks: pop to the matching kind
                j = len(stack) - 1
                while j >= 0 and OPEN[self.toks[stack[j]][0]] != t:
                    j -= 1
                if j >= 0:
                    o = stack[j]
                    del stack[j:]
                    match[o] = i
                    match[i] = o
        return match

    # -- helpers -----------------------------------------------------------
    def tok(self, i: int) -> str:
        return self.toks[i][0] if 0 <= i < len(self.toks) else ""

    def _stmt_start(self, i: int) -> int:
        """First token of the declaration that contains token i."""
        j = i - 1
        while j >= 0:
            t = self.toks[j][0]
            if t in (";", "{", "}"):
                break
            if t in (")", "]") and j in self.match:
                j = self.match[j] - 1
                continue
            if t == ":" and self.tok(j - 1) in ("public", "private", "protected"):
                break
            if t.startswith("#"):
                break
            j -= 1
        k = j + 1
        # skip preprocessor lines glued in front ('#' tokens)
        while k < i and self.toks[k][0] == "#":
            ln = self.toks[k][1]
            while k < i and self.toks[k][1] == ln:
                k += 1
        return k

    def _after_params(self, close: int) -> Optional[int]:
        """Index of '{' of a function body after the ')' at close, or None."""
        i = close + 1
        n = len(self.toks)
        while i < n:
            t = self.toks[i][0]
            if t == "{":
                return i
            if t in (";", "}", ","):
                return None
            if t == "=":  # = default / = delete / = 0
                return None
            if t == ":":  # constructor initializer list
                i += 1
                while i < n:
                    t = self.toks[i][0]
                    if t in ("(", "{") and self.tok(i - 1) not in (",", ":"):
                        if i not in self.match:
                            return None
                        i = self.match[i] + 1
                        if self.tok(i) == ",":
                            i += 1
                            continue
                        if self.tok(i) == "{":
                            return i
                        if self.tok(i) == "...":
                            i += 1
                            continue
                        return None
                    if t == "<":
                        i = self._skip_template(i)
                        continue
                    if t in (";", "}"):
                        return None
                    i += 1
                return None
            if t in ("(", "[") and i in self.match:  # noexcept(...), attributes
                i = self.match[i] + 1
                continue
            if t == "->":  # trailing return type
                i += 1
                continue
            if t == "<":
                i = self._skip_template(i)
                continue
            i += 1
        return None

    def _skip_template(self, i: int) -> int:
        depth = 0
        n = len(self.toks)
        while i < n:
            t = self.toks[i][0]
            if t == "<":
                depth += 1
            elif t == ">":
                depth -= 1
            elif t == ">>":
                depth -= 2
            elif t in ("(", "[") and i in self.match:
                i = self.match[i]
            elif t in (";", "{", "}"):
                return i
            i += 1
            if depth <= 0:
                return i
        return i

    def _qual_before(self, i: int) -> List[str]:
        """Qualifiers in front of the name at i: A::B::name -> ['A', 'B']."""
        q = []
        j = i - 1
        while self.tok(j) == "::":
            k = j - 1
            if self.tok(k) == ">":  # A<T>::name
                depth = 0
                while k >= 0:
                    if self.tok(k) == ">":
                        depth += 1
                    elif self.tok(k) == "<":
                        depth -= 1
                        if depth == 0:
                            break
                    k -= 1
                k -= 1
            if re.match(r"[A-Za-z_]\w*$", self.tok(k)):
                q.insert(0, self.tok(k))
                j = k - 1
            else:
                break
        return q

    def _defs(self) -> List[Def]:
        defs: List[Def] = []
        scopes: List[Tuple[int, str]] = []  # (close index, class name)
        toks = self.toks
        n = len(toks)
        i = 0
        while i < n:
            while scopes and i > scopes[-1][0]:
                scopes.pop()
            t = toks[i][0]
            # class / struct / union / enum with a body
            if t in ("class", "struct", "union", "enum") and self.tok(i - 1) != "friend":
                j = i + 1
                if self.tok(j) in ("class", "struct"):
                    j += 1
                while self.tok(j) in ("alignas",) or self.tok(j) == "[":
                    j = self.match.get(j + (1 if self.tok(j) == "alignas" else 0), j) + 1
                name = self.tok(j) if re.match(r"[A-Za-z_]\w*$", self.tok(j)) else ""
                k = j + 1
                while k < n and toks[k][0] not in ("{", ";", "(", ")", "=", ">"):
                    if toks[k][0] == "<":
                        k = self._skip_template(k)
                        continue
                    k += 1
                if name and self.tok(k) == "{" and k in self.match:
                    qual = "::".join([s for _, s in scopes] + [name])
                    defs.append(Def("type", name, qual, self._stmt_start(i), k, self.match[k]))
                    if t != "enum":
                        scopes.append((self.match[k], name))
                    i = k + 1
                    continue
            # function definition: name ( ... ) quals {
            if t == "(" and i in self.match:
                nm = i - 1
                name = self.tok(nm)
                if self.tok(nm - 1) == "~":
                    name = "~" + name
                    nm -= 1
                elif self.tok(nm - 1) == "operator":
                    name = "operator" + name
                    nm -= 1
                elif re.match(r"[^\w]", name) and self.tok(nm - 1) == "operator":
                    name = "operator" + name
                    nm -= 1
                ok = bool(re.match(r"~?[A-Za-z_]\w*$", name)) or name.startswith("operator")
                if ok and name not in KEYWORDS:
                    body = self._after_params(self.match[i])
                    if body is not None and body in self.match:
                        q = self._qual_before(nm)
                        cls = [s for _, s in scopes]
                        qual = "::".join((q or cls[-1:]) + [name])
                        defs.append(Def("function", name, qual, self._stmt_start(nm),
                                        body, self.match[body]))
                        i = self.match[body] + 1
                        continue
                # lambda bound to a name: name = [..](..) {..}
            if t == "=" and self.tok(i + 1) == "[" and (i + 1) in self.match:
                name = self.tok(i - 1)
                j = self.match[i + 1] + 1
                if self.tok(j) == "(" and j in self.match:
                    j = self.match[j] + 1
                while j < n and toks[j][0] not in ("{", ";"):
                    j += 1
                if re.match(r"[A-Za-z_]\w*$", name) and self.tok(j) == "{" and j in self.match:
                    defs.append(Def("function", name, name, self._stmt_start(i - 1),
                                    j, self.match[j]))
                    # do not skip: named functions inside are not expected
            i += 1
        return defs

    # -- queries -------------------------------------------------------------
    def find(self, anchor: str) -> List[Def]:
        """Definitions for anchor 'A::b', 'b' or 'A::mMember' / 'Enum::Value'."""
        parts = anchor.split("::")
        name = parts[-1]
        quals = parts[:-1]
        out = []
        for d in self.defs:
            if d.name != name:
                continue
            dq = d.qual.split("::")[:-1]
            if not quals or dq[-len(quals):] == quals:
                out.append(d)
        if out:
            return out
        # a data member or an enumerator inside type quals[-1]
        if quals:
            for d in self.defs:
                if d.kind != "type" or d.name != quals[-1]:
                    continue
                if self.tok(self._stmt_start(d.start)) == "enum" or "enum" in \
                        [t for t, _ in self.toks[d.start:d.body]]:
                    if any(t == name for t, _ in self.toks[d.body:d.end]):
                        out.append(d)
                    continue
                depth = 0
                for k in range(d.body + 1, d.end):
                    t = self.toks[k][0]
                    if t in OPEN:
                        depth += 1
                    elif t in (")", "]", "}"):
                        depth -= 1
                    elif depth == 0 and t == name:
                        s = self._stmt_start(k)
                        e = k
                        while e < d.end and self.toks[e][0] != ";":
                            if self.toks[e][0] in OPEN and e in self.match:
                                e = self.match[e]
                            e += 1
                        out.append(Def("decl", name, d.qual + "::" + name, s, k, e))
                        break
        return out

    def enclosing(self, line: int, end: int) -> Optional[Def]:
        """Innermost named function, else type, whose body contains the lines."""
        best = None
        for d in self.defs:
            if d.kind == "decl":
                continue
            s, e = self.tlines[d.start], self.tlines[d.end]
            if s <= line and end <= e:
                if best is None:
                    best = d
                elif best.kind == "type" and d.kind == "function":
                    best = d
                elif best.kind == d.kind and (e - s) < (self.tlines[best.end] - self.tlines[best.start]):
                    best = d
        return best

    def span_lines(self, d: Def) -> Tuple[int, int]:
        return self.tlines[d.start], self.tlines[d.end]

    def def_tokens(self, d: Def) -> List[Tuple[str, int]]:
        return self.toks[d.start:d.end + 1]

    def line_tokens(self, a: int, b: int) -> List[Tuple[str, int]]:
        lo = bisect.bisect_left(self.tlines, a)
        hi = bisect.bisect_right(self.tlines, b)
        return self.toks[lo:hi]

    def find_seq(self, seq: Sequence[str]) -> List[Tuple[int, int]]:
        """(first line, last line) of each occurrence of the token sequence."""
        if not seq:
            return []
        out = []
        words = [t for t, _ in self.toks]
        k = len(seq)
        first = seq[0]
        for i in range(len(words) - k + 1):
            if words[i] == first and words[i:i + k] == list(seq):
                out.append((self.tlines[i], self.tlines[i + k - 1]))
        return out

    def snippet(self, a: int, b: int) -> str:
        return "\n".join(self.lines[a - 1:b])


_PARSED: Dict[Tuple[int, str], CppFile] = {}


def parse(text: str) -> CppFile:
    key = (hash(text), text[:64])
    f = _PARSED.get(key)
    if f is None or f.text != text:
        f = CppFile(text)
        _PARSED[key] = f
    return f


# --------------------------------------------------------------------------
# Locating one citation
# --------------------------------------------------------------------------


class Loc:
    """Where a citation's code is in one revision."""

    def __init__(self, path, lines, tokens, method, text):
        self.path = path
        self.lines = lines        # (first, last) or None
        self.tokens = tokens
        self.method = method
        self.text = text          # raw text, for diffs
        self.fp = fingerprint(tokens) if tokens is not None else None


def locate(cit: dict, read, path: Optional[str] = None) -> Optional[Loc]:
    """Find the citation's code by its anchor (not by its fingerprint).

    read(path) returns the file text or None. path overrides cit['path']."""
    path = path or cit["path"]
    text = read(path)
    if text is None:
        return None
    method = cit["method"]
    if method == "file":
        toks = tokenize(text)
        return Loc(path, None, toks, method, text)
    f = parse(text)
    if method in ("function", "type", "decl"):
        defs = f.find(cit["anchor"])
        if not defs:
            return None
        idx = cit.get("overload", 0)
        if idx >= len(defs):
            idx = 0
        d = defs[idx]
        if method == "decl" and d.kind == "type":
            pass  # enumerator: the whole enum body
        a, b = f.span_lines(d)
        return Loc(path, (a, b), f.def_tokens(d), method, f.snippet(a, b))
    if method == "lines":
        a, b = cit["lines"]
        if a > len(f.lines):
            return None
        b = min(b, len(f.lines))
        return Loc(path, (a, b), f.line_tokens(a, b), method, f.snippet(a, b))
    raise ValueError("unknown method %r" % method)


def find_moved(cit: dict, pinned: Loc, read, paths: Sequence[str]) -> Optional[Loc]:
    """Look for the pinned code (same tokens) in the target files."""
    seq = [t for t, _ in pinned.tokens]
    for p in paths:
        text = read(p)
        if text is None:
            continue
        if cit["method"] == "lines":
            f = parse(text)
            occ = f.find_seq(seq)
            if occ:
                a, b = occ[0]
                return Loc(p, (a, b), f.line_tokens(a, b), "lines", f.snippet(a, b))
        elif cit["method"] in ("function", "type", "decl"):
            loc = locate(cit, read, p)
            if loc is not None and loc.fp == pinned.fp:
                return loc
    return None


def short_diff(a: str, b: str, name: str, limit: int) -> List[str]:
    d = list(difflib.unified_diff(a.split("\n"), b.split("\n"),
                                  "pinned/" + name, "target/" + name, n=2, lineterm=""))
    if len(d) > limit:
        d = d[:limit] + ["... (%d more diff lines)" % (len(d) - limit)]
    return d


# --------------------------------------------------------------------------
# The check
# --------------------------------------------------------------------------

FAIL = ("changed", "missing")


def check_one(cit: dict, read_t, read_p, all_paths: Sequence[str]) -> dict:
    """Status of one citation. read_t reads the target, read_p the pinned rev
    (or None if the pinned revision is not available)."""
    r = {"id": cit["id"], "status": None, "detail": "", "diff": [], "new": None}
    if cit.get("pinned") is False:
        r["status"] = "unpinned"
        r["detail"] = cit.get("note", "")
        return r
    pinned = locate(cit, read_p) if read_p else None
    if pinned is not None and pinned.fp != cit["fingerprint"]:
        r["detail"] = "warning: the pinned checkout does not match the manifest fingerprint; "
    cur = locate(cit, read_t)
    method = cit["method"]
    if method == "file":
        if cur is None:
            r["status"] = "missing"
            r["detail"] += "file %s not found" % cit["path"]
        elif cur.fp == cit["fingerprint"]:
            r["status"] = "unchanged"
        else:
            r["status"] = "touched"
            r["detail"] += "file changed (file-level citation, not checked in detail)"
        r["new"] = cur
        return r
    if cur is not None and cur.fp == cit["fingerprint"]:
        if tuple(cur.lines) == tuple(cit["lines"]):
            r["status"] = "unchanged"
        else:
            r["status"] = "moved"
            r["detail"] += "now %s:%d-%d (was :%d-%d)" % (
                cur.path, cur.lines[0], cur.lines[1], cit["lines"][0], cit["lines"][1])
        r["new"] = cur
        return r
    # not identical at the anchor: was it moved?
    if pinned is not None:
        others = [cit["path"]] + [p for p in all_paths if p != cit["path"]]
        mv = find_moved(cit, pinned, read_t, others)
        if mv is not None:
            r["status"] = "moved"
            r["detail"] += "now %s:%d-%d (was %s:%d-%d)" % (
                mv.path, mv.lines[0], mv.lines[1], cit["path"], cit["lines"][0], cit["lines"][1])
            r["new"] = mv
            return r
    if cur is None:
        if read_t(cit["path"]) is None:
            r["status"] = "missing"
            r["detail"] += "file %s not found" % cit["path"]
        else:
            r["status"] = "missing"
            r["detail"] += "anchor %s not found in %s" % (cit.get("anchor") or cit["lines"], cit["path"])
        return r
    r["status"] = "changed"
    r["new"] = cur
    if method == "lines":
        r["detail"] += "lines %d-%d differ" % tuple(cit["lines"])
        # With an enclosing anchor, follow it: the lines keep their offset in
        # it, and the diff is the one of the whole enclosing definition.
        if cit.get("anchor"):
            acit = dict(cit, method=cit.get("anchor_method", "function"))
            enc_t = locate(acit, read_t)
            enc_p = locate(acit, read_p) if read_p else None
            if enc_t is not None:
                r["detail"] += "; %s is now :%d-%d" % (cit["anchor"], enc_t.lines[0], enc_t.lines[1])
                if enc_p is not None:
                    off = enc_t.lines[0] - enc_p.lines[0]
                    a = cit["lines"][0] + off
                    b = min(cit["lines"][1] + off, enc_t.lines[1])
                    f = parse(read_t(cit["path"]))
                    r["new"] = Loc(cit["path"], (a, b), f.line_tokens(a, b), "lines", f.snippet(a, b))
                    r["detail"] += " (cited lines now about :%d-%d; diff of the whole %s)" % (
                        a, b, cit["anchor"])
                    r["diff"] = (enc_p.text, enc_t.text)
                    return r
            else:
                r["detail"] += "; %s not found any more" % cit["anchor"]
    else:
        r["detail"] += "%s %s differs (now :%d-%d)" % (method, cit["anchor"], cur.lines[0], cur.lines[1])
    if pinned is not None:
        r["diff"] = (pinned.text, cur.text)
    return r


def users_by_module(cits: Sequence[dict]) -> Dict[str, Dict[str, List[str]]]:
    out: Dict[str, Dict[str, List[str]]] = {}
    for c in cits:
        for u in c["users"]:
            out.setdefault(u["module"], {}).setdefault(c["id"], []).append(u["decl"])
    return out


def describe(c: dict) -> str:
    s = c["path"]
    if c["method"] == "lines":
        s += ":%d-%d" % tuple(c["lines"])
        if c.get("anchor"):
            s += " (in %s)" % c["anchor"]
    elif c["method"] != "file":
        s += " %s" % c["anchor"]
    return s


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 epilog=__doc__.split("\n\n", 1)[1])
    ap.add_argument("--o2", required=True, help="O2 checkout: git or Sapling repository, or a directory")
    ap.add_argument("--kind", choices=["git", "sl", "dir"], help="force the checkout kind")
    ap.add_argument("--manifest", default=MANIFEST_DEFAULT)
    ap.add_argument("--pinned", help="pinned revision (default: the manifest's)")
    ap.add_argument("--target", help="target revision (default: remote/dev, origin/dev, upstream/dev or dev)")
    ap.add_argument("--pinned-dir", help="directory with the pinned files (for diffs with --kind dir)")
    ap.add_argument("--diff-lines", type=int, default=40, help="max diff lines per citation")
    ap.add_argument("--all", action="store_true", help="also list unchanged citations")
    ap.add_argument("--markdown", help="also write the report as markdown to this file")
    ap.add_argument("--update", action="store_true",
                    help="after review: rewrite fingerprints/lines and pin the target revision")
    args = ap.parse_args(argv)

    with open(args.manifest, encoding="utf-8") as f:
        man = json.load(f)
    cits = man["citations"]
    src = Source(args.o2, args.kind)

    pinned = args.pinned or man["pinned"]["rev"]
    if src.kind == "dir":
        target = args.target or "directory %s" % src.root  # --target is only a label here
        target_full = None
        read_t = lambda p: src.read("", p)  # noqa: E731
        psrc = Source(args.pinned_dir, "dir") if args.pinned_dir else None
        read_p = (lambda p: psrc.read("", p)) if psrc else None  # noqa: E731
        pinned_full = pinned
    else:
        target = args.target
        if target is None:
            for cand in ("remote/dev", "origin/dev", "upstream/dev", "dev"):
                if src.resolve(cand):
                    target = cand
                    break
        if target is None:
            print("error: no target revision found; give --target", file=sys.stderr)
            return 2
        target_full = src.resolve(target)
        if target_full is None:
            print("error: cannot resolve target %s" % target, file=sys.stderr)
            return 2
        pinned_full = src.resolve(pinned)
        read_t = lambda p: src.read(target_full, p)  # noqa: E731
        read_p = (lambda p: src.read(pinned_full, p)) if pinned_full else None  # noqa: E731
        if read_p is None:
            print("note: pinned revision %s not in the checkout; no diffs and no move detection"
                  % pinned, file=sys.stderr)

    all_paths = sorted({c["path"] for c in cits})
    if target_full:
        dirs = sorted({os.path.dirname(p) + "/" for p in all_paths})
        src.prefetch(target_full, dirs)
        if pinned_full:
            src.prefetch(pinned_full, dirs)
    results = {}
    for c in cits:
        results[c["id"]] = check_one(c, read_t, read_p, all_paths)

    counts: Dict[str, int] = {}
    for r in results.values():
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    byid = {c["id"]: c for c in cits}

    out: List[str] = []
    out.append("# DPL Lean model: drift of the cited O2 code")
    out.append("")
    out.append("pinned: %s   target: %s%s" % (pinned, target,
                                                 " (%s)" % target_full[:12] if target_full else ""))
    out.append("citations: %d   " % len(cits) + "   ".join(
        "%s: %d" % (k, counts[k]) for k in
        ("unchanged", "moved", "changed", "missing", "touched", "unpinned") if k in counts))
    out.append("")
    mods = users_by_module(cits)
    show = ("changed", "missing", "moved", "touched")
    if args.all:
        show = show + ("unchanged", "unpinned")
    for mod in sorted(mods):
        ids = [i for i in mods[mod] if results[i]["status"] in show]
        if not ids:
            continue
        bad = [i for i in ids if results[i]["status"] in FAIL]
        out.append("## %s%s" % (mod, "   ** re-check **" if bad else ""))
        order = {"changed": 0, "missing": 1, "moved": 2, "touched": 3, "unchanged": 4, "unpinned": 5}
        for i in sorted(ids, key=lambda i: (order[results[i]["status"]], i)):
            r = results[i]
            c = byid[i]
            decls = sorted(set(mods[mod][i]))
            out.append("- [%s] %s  %s" % (r["status"], i, describe(c)))
            out.append("    used by: %s" % ", ".join(decls))
            if r["detail"]:
                out.append("    %s" % r["detail"])
        out.append("")
    diffs = [(i, r) for i, r in sorted(results.items()) if r["diff"]]
    if diffs:
        out.append("## Diffs (pinned -> target, whitespace as in the sources)")
        for i, r in diffs:
            c = byid[i]
            out.append("")
            out.append("### %s  %s" % (i, describe(c)))
            out.extend("    " + x for x in short_diff(r["diff"][0], r["diff"][1], c["path"],
                                                     args.diff_lines))
        out.append("")
    failing = sum(counts.get(k, 0) for k in FAIL)
    if failing:
        out.append("RESULT: %d citation(s) changed or missing: re-check the Lean modules marked "
                   "above, then run with --update." % failing)
    else:
        out.append("RESULT: no cited code changed.")
    report = "\n".join(out)
    print(report)
    if args.markdown:
        with open(args.markdown, "w", encoding="utf-8") as f:
            f.write(report.replace("\n    ", "\n    ") + "\n")

    if args.update:
        if src.kind == "dir":
            print("error: --update needs a git or Sapling checkout (a revision to pin)", file=sys.stderr)
            return 2
        n = 0
        for c in cits:
            r = results[c["id"]]
            loc = r["new"]
            if loc is None:
                continue
            if loc.fp != c["fingerprint"] or (loc.lines and list(loc.lines) != c.get("lines")) \
                    or loc.path != c["path"]:
                c["fingerprint"] = loc.fp
                c["path"] = loc.path
                if loc.lines:
                    c["lines"] = list(loc.lines)
                n += 1
        man["pinned"]["rev"] = target_full[:12]
        man["pinned"]["full"] = target_full
        with open(args.manifest, "w", encoding="utf-8") as f:
            json.dump(man, f, indent=1, sort_keys=False)
            f.write("\n")
        print("updated %d citation(s); pinned %s. Missing ones were left as they are: "
              "fix them in the manifest by hand." % (n, target_full[:12]), file=sys.stderr)
        return 0
    return 1 if failing else 0


if __name__ == "__main__":
    sys.exit(main())
