#!/usr/bin/env python3
"""Keep the line anchors of the Lean links in docs/*.md and paper/*.tex up to date.

A link of the form

    [`name`](../lean/CatalanDigit.lean#L10-L20)

(in Markdown) or `\\lean{name}{L10-L20}` (in LaTeX) is rewritten so that the anchor covers the declaration `name` (a top-level
`def`/`lemma`/`theorem`, including its doc comment) or the local `have name`/
`set name` step inside the main theorem.

    python3 tools/update_lean_links.py          # rewrite the links
    python3 tools/update_lean_links.py --check  # exit 1 if a link is stale
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean" / "CatalanDigit.lean"
DOCS = sorted((ROOT / "docs").glob("*.md")) + sorted((ROOT / "paper").glob("*.tex"))

TOP = re.compile(r"^(?:theorem|lemma|def)\s+([A-Za-z_0-9']+)")
LOCAL = re.compile(r"^(\s+)(?:have|set)\s+([A-Za-z_0-9']+)\b")
BOUNDARY = re.compile(r"^(?:/--|/-!|theorem|lemma|def|end|namespace)\b|^/-")
LINK = re.compile(r"\[`([A-Za-z_0-9']+)`\]\(\.\./lean/CatalanDigit\.lean(?:#L\d+(?:-L\d+)?)?\)")
TEX_LINK = re.compile(r"\\lean\{([A-Za-z_0-9']+)\}\{(?:L\d+(?:-L\d+)?)?\}")


def ranges():
    lines = LEAN.read_text(encoding="utf-8").split("\n")
    out = {}
    for i, line in enumerate(lines):
        m = TOP.match(line)
        if m:
            start = i
            # include a doc comment placed directly above
            j = i - 1
            while j >= 0 and lines[j].strip() and not TOP.match(lines[j]):
                if lines[j].startswith("/--"):
                    start = j
                    break
                j -= 1
            end = i
            k = i + 1
            while k < len(lines) and not BOUNDARY.match(lines[k]):
                if lines[k].strip():
                    end = k
                k += 1
            out[m.group(1)] = (start + 1, end + 1)
            continue
        m = LOCAL.match(line)
        if m and m.group(2) not in out:
            indent = len(m.group(1))
            end = i
            k = i + 1
            while k < len(lines):
                s = lines[k]
                if s.strip() and len(s) - len(s.lstrip()) <= indent:
                    break
                if s.strip():
                    end = k
                k += 1
            out[m.group(2)] = (i + 1, end + 1)
    return out


def main():
    check = "--check" in sys.argv
    table = ranges()
    stale = 0
    for doc in DOCS:
        text = doc.read_text(encoding="utf-8")

        def repl(m):
            name = m.group(1)
            if name not in table:
                sys.exit(f"{doc.name}: `{name}` not found in {LEAN.name}")
            a, b = table[name]
            anchor = f"L{a}" if a == b else f"L{a}-L{b}"
            if doc.suffix == ".tex":
                return f"\\lean{{{name}}}{{{anchor}}}"
            return f"[`{name}`](../lean/CatalanDigit.lean#{anchor})"

        new = (TEX_LINK if doc.suffix == ".tex" else LINK).sub(repl, text)
        if new != text:
            stale += 1
            if not check:
                doc.write_text(new, encoding="utf-8")
                print(f"updated {doc.name}")
    if check and stale:
        sys.exit(f"{stale} file(s) have stale Lean links; run tools/update_lean_links.py")
    print("Lean links are up to date" if not stale else "done")


if __name__ == "__main__":
    main()
