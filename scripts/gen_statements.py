#!/usr/bin/env python3
"""Generate Challenge.lean and Solution.lean from the proof modules.

Each compared theorem is written once: its statement is extracted from the `*_thm` theorem of the
proof module that proves it (`HEADLINES`), so the `sorry` statement of Challenge.lean and the
proved statement of Solution.lean are the statement of the proof module, by construction. The
definitions that the statements reach are copied word for word from `Erdos195/Definitions.lean`
and `Erdos195/Bounds.lean` (`DEFINITIONS`), in the same scope.

Usage: python3 scripts/gen_statements.py            (writes Challenge.lean and Solution.lean)
       python3 scripts/gen_statements.py --check    (exits 1 if the files would change)
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

UPSTREAM_COMMIT = "2b49a08b6537b0b59830b21679f9c5a92c06981c"

# (file, declaration name) copied word for word into Challenge.lean, in this order.
DEFINITIONS = [
    ("Erdos195/Definitions.lean", "List.IsAPOfLengthWith"),
    ("Erdos195/Definitions.lean", "List.IsAPOfLength"),
    ("Erdos195/Definitions.lean", "HasMonotoneAP"),
    ("Erdos195/Definitions.lean", "Erdos195Set"),
    ("Erdos195/Definitions.lean", "HasMonotoneAP_direct"),
    ("Erdos195/Bounds.lean", "T_Z"),
    ("Erdos195/Bounds.lean", "erdos_195_rank_growth_ge_stmt"),
]

# public name, proof module of the `*_thm` theorem, documentation of the statement
HEADLINES = [
    ("hasMonotoneAP_iff_direct", "Erdos195/Definitions.lean",
     "The upstream list formulation of a monotone `k`-term progression and the direct-index formulation agree for every bijection `f : ℕ ≃ ℤ` and every `2 ≤ k`."),
    ("hasMonotoneAP_mono_le", "Erdos195/Definitions.lean",
     "A permutation with a monotone `k₂`-term progression has a monotone `k₁`-term one for every `k₁ ≤ k₂`."),
    ("sSup_erdos195Set_le_of_avoiding", "Erdos195/Definitions.lean",
     "One bijection without a monotone `(m + 1)`-term progression bounds `sSup Erdos195Set` by `m` (the set is nonempty and the bijection gives `BddAbove Erdos195Set`, so this is not a junk value)."),
    ("eq_sSup_erdos195Set_iff", "Erdos195/Definitions.lean",
     "For `1 ≤ m`, `m = sSup Erdos195Set` exactly when every bijection has a monotone `m`-term progression and some bijection has no monotone `(m + 1)`-term one."),
    ("three_eq_sSup_erdos195Set_iff", "Erdos195/Definitions.lean",
     "`3 = sSup Erdos195Set` exactly when every bijection has a monotone 3-term progression and some bijection has no monotone 4-term one."),
    ("four_eq_sSup_erdos195Set_iff", "Erdos195/Definitions.lean",
     "`4 = sSup Erdos195Set` exactly when every bijection has a monotone 4-term progression and some bijection has no monotone 5-term one."),
    ("two_mul_le_T_Z", "Erdos195/Bounds.lean",
     "Pigeonhole: the `2r + 1` integers of `[-r, r]` occupy `2r + 1` distinct positions, so `2r ≤ T_Z f r`."),
    ("erdos_195_rank_growth_ge_mono", "Erdos195/Bounds.lean",
     "The rank-growth statement is monotone in the threshold: `q₁ ≤ q₂` and the statement for `q₂` give it for `q₁`."),
    ("erdos_195_rank_growth_ge_two", "Erdos195/Bounds.lean",
     "The pigeonhole bound `limsup T_Z(f, r)/r ≥ 2`, stated as `erdos_195_rank_growth_ge_stmt 2` (so for bijections with `¬ HasMonotoneAP f 4`); its proof rests on `two_mul_le_T_Z` and does not use that hypothesis."),
    ("erdos_195_rank_growth_ge_iff_frequently", "Erdos195/Bounds.lean",
     "The rank-growth statement, as a `Filter.Frequently` statement along `atTop`."),
    ("erdos_195_rank_growth_implies_ereal_limsup", "Erdos195/Bounds.lean",
     "The rational rank-growth statement implies the extended-real `Filter.limsup` bound `(q : ℝ) ≤ limsup (T_Z f r / r)`."),
    ("erdos_195_rank_growth_of_four_eq_sSup", "Erdos195/Bounds.lean",
     "If `4 = sSup Erdos195Set`, every bijection has a monotone 4-term progression and the rank-growth statement holds for every `q` (vacuously)."),
    ("sSup_le_three_of_not_rank_growth", "Erdos195/Bounds.lean",
     "Refuting the rank-growth statement for some `q` produces a bijection without a monotone 4-term progression, which gives `BddAbove Erdos195Set`, so `sSup Erdos195Set ≤ 3`."),
    ("erdos_195_rank_growth_ge_three", "Erdos195/MainTheorem.lean",
     "Elementary bound: every bijection without a monotone 4-term progression has `limsup T_Z(f, r)/r ≥ 3`."),
    ("erdos_195_ereal_limsup_ge_three", "Erdos195/MainTheorem.lean",
     "The bound `≥ 3` as an extended-real `Filter.limsup` statement."),
    ("erdos_195_rank_growth_ge_6903_2000", "Erdos195/MainTheorem.lean",
     "Single-scale dual certificate: every bijection without a monotone 4-term progression has `limsup T_Z(f, r)/r ≥ 6903/2000 = 3.4515`."),
    ("erdos_195_rank_growth_ge_certZ_uncond", "Erdos195/MainTheorem.lean",
     "Unconditional rational corollary `≥ 1299609247/379356250`."),
    ("erdos_195_rank_growth_ge_baseline_uncond", "Erdos195/MainTheorem.lean",
     "Unconditional rational corollary `≥ 3422028512/1000000000`."),
    ("erdos_195_ereal_limsup_ge_6903_2000", "Erdos195/MainTheorem.lean",
     "The single-scale bound `≥ 6903/2000` as an extended-real `Filter.limsup` statement."),
    ("erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond", "Erdos195/MainTheorem.lean",
     "The single-scale bound exceeds `2 + √2`: `2 + √2 < limsup (T_Z f r / r)`."),
    ("erdos_195_rank_growth_ge_36563_10000", "Erdos195/MainTheorem.lean",
     "Main theorem (multiscale dual certificate): every bijection `f : ℕ ≃ ℤ` without a monotone 4-term arithmetic progression has `limsup T_Z(f, r)/r ≥ 36563/10000 = 3.6563`."),
    ("erdos_195_ereal_limsup_ge_36563_10000", "Erdos195/MainTheorem.lean",
     "The main bound `≥ 36563/10000` as an extended-real `Filter.limsup` statement."),
]

OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "«": "»"}
CLOSE = {v: k for k, v in OPEN.items()}


def balanced(fragment):
    """Net bracket depth of a fragment of Lean source, ignoring comments and strings."""
    depth = 0
    k = 0
    while k < len(fragment):
        two = fragment[k:k + 2]
        if two == "/-":
            e = fragment.find("-/", k + 2)
            k = len(fragment) if e < 0 else e + 2
            continue
        if two == "--":
            e = fragment.find("\n", k)
            k = len(fragment) if e < 0 else e
            continue
        ch = fragment[k]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        k += 1
    return depth


def declaration(path, name):
    """The text of a top-level declaration `def name`: its docstring, its header and the lines of
    its body up to the first line after which the brackets balance."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?def " + re.escape(name) + r"\b")
    idx = [i for i, line in enumerate(lines) if pat.match(line)]
    if len(idx) != 1:
        sys.exit(f"definition {name} found {len(idx)} times in {path}")
    i = idx[0]
    start = i
    if i > 0 and lines[i - 1].strip() == "-/":
        k = i - 1
        while not lines[k].startswith("/--"):
            k -= 1
        start = k
    body = []
    j = i
    while True:
        body.append(lines[j])
        j += 1
        if ":=" in "\n".join(body) and balanced("\n".join(body)) == 0 and (
                j >= len(lines) or lines[j].strip() == ""):
            break
    if j < len(lines) and lines[j].strip() != "":
        sys.exit(f"definition {name} in {path} does not end where expected (next line: {lines[j]!r})")
    return "\n".join(lines[start:i] + body).rstrip() + "\n"


def statement(path, name):
    """The statement of `theorem name` in `path`: everything between the name and the `:=` that
    starts its proof, as written in the file."""
    text = (ROOT / path).read_text(encoding="utf-8")
    m = re.search(r"(?m)^theorem " + re.escape(name) + r"(?![\w])(.*?):=", text, re.S)
    if not m:
        sys.exit(f"theorem {name} not found in {path}")
    return m.group(1).rstrip()


def explicit_binders(stmt):
    """The names of the explicit binders `(x : T)` of a statement, up to its top-level `:`."""
    depth = 0
    out = []
    k = 0
    while k < len(stmt):
        ch = stmt[k]
        if ch == ":" and depth == 0:
            break
        if ch == "(" and depth == 0:
            m = re.match(r"\(([a-zA-Z\u8000-\uffff_][\w\u8000-\uffff]*'?)\s*:", stmt[k:])
            if m:
                out.append(m.group(1))
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        k += 1
    return out


HEADER_CHALLENGE = '''/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Erdős Problem #195 — rank growth of bijections without monotone 4-term progressions

[Erdős Problem #195](https://www.erdosproblems.com/195) asks for the largest `k` such that every
permutation of the integers contains a monotone `k`-term arithmetic progression; a permutation is a
one-sided bijection `f : ℕ ≃ ℤ` and the progression is taken in occurrence order, increasing or
decreasing. The answer is `3` or `4` and the question is **open**; it is not claimed here. Geneson
built a permutation without a monotone 6-term progression and Adenwalla one without a monotone
5-term progression.

This file states a partial result about every permutation without a monotone 4-term progression: its
rank grows. For such an `f`, `T_Z f r` is the last position at which an integer of `[-r, r]`
occurs, and the main theorem is `limsup T_Z(f, r) / r ≥ 36563/10000 = 3.6563`
(`erdos_195_rank_growth_ge_36563_10000`, with the extended-real form
`erdos_195_ereal_limsup_ge_36563_10000`). It is not known whether any such permutation exists; if
none does, these statements hold vacuously, and `erdos_195_rank_growth_of_four_eq_sSup` says so.
Each theorem is left as a `sorry` here and proved in `Solution.lean`.

The three definitions `List.IsAPOfLengthWith`, `List.IsAPOfLength` and `HasMonotoneAP` are copied
word for word from `Erdos195/Definitions.lean`, which copies them from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` of google-deepmind/formal-conjectures
(commit `''' + UPSTREAM_COMMIT + '''`; the binders that upstream takes from its `variable` line are
written out, and the docstrings say so). `Erdos195Set` is the set inside
`FormalConjectures/ErdosProblems/195.lean`. The further definitions (`HasMonotoneAP_direct`,
`T_Z`, `erdos_195_rank_growth_ge_stmt`) are copied word for word from the proof modules, in the
same scope (`scripts/verify_statements.py` checks every copy by text), so this file depends on
Mathlib only.

The two upstream variants `erdos_195.variants.leq_4_bound` and `erdos_195.variants.leq_5_bound`
state an upper bound on `sSup` of a set of natural numbers without `BddAbove`; they are not among
the compared theorems, and nothing here relies on them (the module documentation of
`Erdos195/Bounds.lean` says more). Every `sSup` statement below is an equation or is an upper bound
proved from a displayed bijection, which bounds the nonempty set above (`BddAbove Erdos195Set`).
-/

@[expose] public section

'''

HEADER_SOLUTION = '''module

public import Erdos195.MainTheorem

/-!
# Solution: Erdős Problem #195 — rank growth of bijections without monotone 4-term progressions

Proves the theorems stated in `Challenge.lean`. Each proof is the corresponding `*_thm` theorem of
the project: the six statements about `Erdos195Set` and `HasMonotoneAP` from
`Erdos195/Definitions.lean`, the seven general statements about `T_Z` and the rank-growth statement
from `Erdos195/Bounds.lean`, and the nine bounds re-exported by `Erdos195/MainTheorem.lean`: seven
proved in `Erdos195/RankGrowth.lean` (the elementary bound `3` and its extended-real form, the
single-scale certificate `6903/2000` with its two rational corollaries, its extended-real form and
the bound `2 + √2`), the multiscale certificate `36563/10000` proved in
`Erdos195/MultiScaleCertificate.lean` on the transfer theorem of `Erdos195/MultiScale.lean`, and the
extended-real form of `36563/10000` proved in `Erdos195/MainTheorem.lean` itself. The statements are
those of the proof modules, which
`Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide` in this file or in
anything it imports, and the theorems depend only on `propext`, `Classical.choice` and `Quot.sound`
(`scripts/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Erdos195
'''


def main():
    check = "--check" in sys.argv
    defs = "".join(declaration(path, name) for path, name in DEFINITIONS)
    # the two definitions of the root namespace come first, the five of `Erdos195` after
    root = "".join(declaration(p, n) + "\n" for p, n in DEFINITIONS[:3])
    namespaced = "".join(declaration(p, n) + "\n" for p, n in DEFINITIONS[3:])
    challenge = [HEADER_CHALLENGE, root, "namespace Erdos195\n\n", namespaced]
    solution = [HEADER_SOLUTION]
    # `open Filter` comes after the six statements of `Erdos195/Definitions.lean`, which, like that module,
    # do not need it; so each statement is stated in the open scope of the module that proves it
    opened = False
    for name, path, doc in HEADLINES:
        if not opened and path != "Erdos195/Definitions.lean":
            challenge.append("open Filter\n\n")
            solution.append("open Filter\n\n")
            opened = True
        stmt = statement(path, name + "_thm")
        args = "".join(a + " " for a in explicit_binders(stmt))
        challenge.append(f"/-- {doc} -/\ntheorem {name}{stmt} := by\n  sorry\n\n")
        solution.append(f"/-- {doc} -/\ntheorem {name}{stmt} :=\n  {name}_thm {args}".rstrip() + "\n\n")
    challenge.append("end Erdos195\n\nend\n")
    solution.append("end Erdos195\n\nend\n")
    new = {"Challenge.lean": "".join(challenge), "Solution.lean": "".join(solution)}
    changed = []
    for fname, text in new.items():
        path = ROOT / fname
        old = path.read_text(encoding="utf-8") if path.exists() else None
        if old != text:
            changed.append(fname)
            if not check:
                path.write_text(text, encoding="utf-8")
    if check:
        if changed:
            sys.exit("would change: " + ", ".join(changed))
        print(f"unchanged: {len(HEADLINES)} statements, {len(DEFINITIONS)} definitions")
    else:
        print("wrote " + ", ".join(new) + f" ({len(HEADLINES)} statements, {len(DEFINITIONS)} definitions)")


if __name__ == "__main__":
    main()
