#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Comment-aware enumeration of the declarations in a Lean 4 source file.

Used by scaffold_writeup.py.  Block comments (nested), line comments and string
literals are masked before declarations are matched, so prose such as "theorem
implies" inside a docstring is never mistaken for a declaration.  A declaration's
docstring is the "/-- ... -/" comment that ends immediately before it (only
whitespace in between).  Each declaration gets a *key* that is unique within its
module: its fully qualified name (current namespace + name) without the
leading "WeakPathwiseIto.", or "instance : <type>" for an anonymous instance,
with "#2", "#3", ... appended to later duplicates.
"""

from __future__ import annotations

import re

KINDS = r"(theorem|lemma|def|structure|class|abbrev|inductive|instance|opaque|irreducible_def|axiom)"
DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|public|scoped|local|unsafe|partial)[ \t]+)*"
    r"(?:@\[[^\]]*\][ \t]*)*" + KINDS + r"\b(?:[ \t]+inductive\b)?[ \t]*"
    r"(?P<name>[^\s:({\[⦃]*)",
    re.M,
)


def mask(text: str) -> tuple[str, dict[int, str]]:
    """Blank out comments and strings; return masked text and {doc end offset: doc body}."""
    out = list(text)
    docs: dict[int, str] = {}
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
            continue
        if text.startswith("/-", i):
            isdoc = text.startswith("/--", i) and not text.startswith("/---", i)
            depth, j = 0, i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                    continue
                if text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                    continue
                j += 1
            if isdoc:
                docs[j] = text[i + 3 : j - 2]
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        i += 1
    return "".join(out), docs


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def decls_of(text: str) -> list[dict]:
    masked, docs = mask(text)
    hits = list(DECL_RE.finditer(masked))
    seen: dict[str, int] = {}
    out: list[dict] = []
    # namespace stack, from "namespace X" / "section [X]" / "end [X]" lines of the masked text
    scopes = [(m.start(), m.group(1), (m.group(2) or "").strip())
              for m in re.finditer(r"^[ \t]*(namespace|section|end|noncomputable section)\b[ \t]*([^\s]*)", masked, re.M)]
    def namespace_at(pos: int) -> str:
        stack: list[tuple[str, str]] = []
        for (p, w, arg) in scopes:
            if p >= pos:
                break
            if w == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((w, arg))
        return ".".join(a for (w, a) in stack if w == "namespace" and a)
    for idx, h in enumerate(hits):
        kind, name = h.group(1), h.group("name")
        ns = namespace_at(h.start())
        full = name[len("_root_."):] if name.startswith("_root_.") else (f"{ns}.{name}" if ns and name else name)
        doc = docs.get(len(text[: h.start()].rstrip()), "")
        end = hits[idx + 1].start() if idx + 1 < len(hits) else len(text)
        seg = masked[h.start() : end]
        stop = re.search(r":=|\bwhere\b|^\s*\|", seg, re.M)
        sig = norm(seg[: stop.start()] if stop else seg)
        sig = re.sub(r"^(@\[[^\]]*\]\s*)*", "", sig)
        if kind == "instance" and name.startswith("("):
            name = ""
        display = full[len("WeakPathwiseIto."):] if full.startswith("WeakPathwiseIto.") else full
        key = display or "instance : " + norm(re.sub(r"^.*?instance\s*", "", sig))[:90]
        if key in seen:
            seen[key] += 1
            key = f"{key}#{seen[key]}"
        else:
            seen[key] = 1
        out.append({
            "kind": kind,
            "name": name,
            "full": full,
            "display": display,
            "key": key,
            "doc": norm(doc),
            "sig": sig,
            "line": text.count("\n", 0, h.start()) + 1,
        })
    return out
