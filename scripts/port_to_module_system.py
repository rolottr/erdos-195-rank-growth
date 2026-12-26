#!/usr/bin/env python3
"""Port the Erdos195 proof modules from Lean v4.34.1 (classic headers) to the module system.

One-time, idempotent migration of the sources of rolottr/erdos-195-rank-growth v1.2.0 (8f9b563):

  1. `module` header; every `import` becomes `public import`; the module docstring stays after the imports.
  2. `@[expose] public section` opens right after the module docstring and `end` closes it at the end of the file.
  3. `private` is removed from named declarations (a public theorem may not lean on a private helper).
  4. The compared theorems get `*_thm` backing names, so that Solution.lean can declare the public names.
  5. Toolchain and pin mentions in the module docstrings are updated.

Usage: python3 port_to_module_system.py <repo-root>   (writes the files in place)

This is the one-time migration that produced the v4.37.0 proof modules of version 1.3.0 from the v1.2.0
tree (run it on a checkout of tag v1.2.0). Two edits were made after running it: the doc comments it
rewrites were read once more by hand, and the line
    all_goals first | rfl | exact h | exact h.symm | simp at h
of the proof of BMap.get_eq_of_getEq (Erdos195/MultiScale.lean) became
    all_goals first | exact h | exact h.symm | simp_all
because the v4.37.0 linters report the first form as unused or never executed (the compiled module is
byte-identical either way). Everything else it does is listed in the docstring above.
"""
import pathlib
import re
import sys

FILES = [
    "Erdos195.lean",
    "Erdos195/Definitions.lean",
    "Erdos195/Bounds.lean",
    "Erdos195/PointwiseLemmas.lean",
    "Erdos195/RankGrowth.lean",
    "Erdos195/MultiScale.lean",
    "Erdos195/MultiScaleCertificate.lean",
    "Erdos195/MainTheorem.lean",
]

# short names, renamed everywhere in the proof modules (word-boundary aware)
RENAMES = [
    "hasMonotoneAP_iff_direct",
    "hasMonotoneAP_mono_le",
    "sSup_erdos195Set_le_of_avoiding",
    "eq_sSup_erdos195Set_iff",
    "three_eq_sSup_erdos195Set_iff",
    "four_eq_sSup_erdos195Set_iff",
    "two_mul_le_T_Z",
    "erdos_195_rank_growth_ge_mono",
    "erdos_195_rank_growth_ge_two",
    "erdos_195_rank_growth_ge_iff_frequently",
    "erdos_195_rank_growth_implies_ereal_limsup",
    "erdos_195_rank_growth_of_four_eq_sSup",
    "sSup_le_three_of_not_rank_growth",
    "erdos_195_rank_growth_ge_three",
    "erdos_195_ereal_limsup_ge_three",
    "erdos_195_rank_growth_ge_6903_2000",
    "erdos_195_rank_growth_ge_certZ_uncond",
    "erdos_195_rank_growth_ge_baseline_uncond",
    "erdos_195_ereal_limsup_ge_6903_2000",
    "erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond",
    "erdos_195_rank_growth_ge_36563_10000",
    "erdos_195_ereal_limsup_ge_36563_10000",
]

OLD_PIN = "498eb19b85f394eab719c8fc271bc37ca251569b"
NEW_PIN = "2b49a08b6537b0b59830b21679f9c5a92c06981c"

PRIVATE_DECL = re.compile(r"(?m)^(\s*)private ((?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\b)")
IMPORT = re.compile(r"(?m)^import (\S+)\s*$")


def strip_comments_for_scan(text):
    """Blank out comments so that renaming and `private` stripping can be checked against code only."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth = 1
            j = i + 2
            while j < n and depth:
                if text[j:j + 2] == "/-":
                    depth += 1
                    j += 2
                elif text[j:j + 2] == "-/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append(" " * (j - i))
            i = j
        elif two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def rename_identifiers(text, names):
    """Rename identifiers in code only (docstrings and comments are left alone)."""
    code = strip_comments_for_scan(text)
    pieces = []
    pos = 0
    pattern = re.compile(r"(?<![\w.])(" + "|".join(re.escape(n) for n in names) + r")(?![\w])")
    for m in pattern.finditer(code):
        # a dotted reference `RankGrowth.erdos_195_...` must be renamed too: allow a preceding dot
        pieces.append(text[pos:m.start()])
        pieces.append(m.group(1) + "_thm")
        pos = m.end()
    pieces.append(text[pos:])
    return "".join(pieces)


def rename_dotted(text, names):
    """Second pass for `Namespace.name` references (the lookbehind above excludes a preceding dot)."""
    code = strip_comments_for_scan(text)
    pattern = re.compile(r"(\.)(" + "|".join(re.escape(n) for n in names) + r")(?![\w])")
    out = []
    pos = 0
    for m in pattern.finditer(code):
        # skip if this occurrence was already renamed (it ends with _thm, so it cannot match twice)
        out.append(text[pos:m.start()])
        out.append(m.group(1) + m.group(2) + "_thm")
        pos = m.end()
    out.append(text[pos:])
    return "".join(out)


def port(text, is_umbrella):
    if text.startswith("module\n"):
        raise SystemExit("already ported")
    lines = text.split("\n")
    # 1. imports at the top
    i = 0
    imports = []
    while i < len(lines) and (lines[i].strip() == "" or IMPORT.match(lines[i])):
        if IMPORT.match(lines[i]):
            imports.append("public import " + IMPORT.match(lines[i]).group(1))
        i += 1
    if not imports:
        raise SystemExit("no imports found")
    rest = "\n".join(lines[i:]).lstrip("\n")
    # 2. the module docstring, if the file has one
    doc = ""
    body = rest
    if rest.startswith("/-!"):
        end = rest.find("-/", 3)
        if end < 0:
            raise SystemExit("unterminated module docstring")
        doc = rest[:end + 2]
        body = rest[end + 2:].lstrip("\n")
    doc = doc.replace("Lean `v4.34.1` / Mathlib `v4.34.1`", "Lean `v4.37.0` / Mathlib `v4.37.0`")
    doc = doc.replace("v4.34.1", "v4.37.0").replace(OLD_PIN, NEW_PIN)
    # 3. private declarations lose `private`
    n_private = len(PRIVATE_DECL.findall(body))
    body = PRIVATE_DECL.sub(r"\1\2", body)
    # 4. backing names for the compared theorems
    body = rename_identifiers(body, RENAMES)
    body = rename_dotted(body, RENAMES)
    body = body.rstrip("\n") + "\n"
    if is_umbrella:
        new = "module\n\n" + "\n".join(imports) + "\n"
    else:
        new = ("module\n\n" + "\n".join(imports) + "\n\n" + (doc + "\n\n" if doc else "")
               + "@[expose] public section\n\n" + body + "\nend\n")
    return new, n_private


def main():
    root = pathlib.Path(sys.argv[1])
    for rel in FILES:
        path = root / rel
        old = path.read_text(encoding="utf-8")
        new, n_private = port(old, rel == "Erdos195.lean")
        path.write_text(new, encoding="utf-8")
        print(f"ported {rel}: {len(old.splitlines())} -> {len(new.splitlines())} lines, "
              f"{n_private} private declarations made public")


if __name__ == "__main__":
    main()
