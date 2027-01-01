#!/usr/bin/env python3
"""Generate formalization.yaml (format v0.4) from the Lean files and from the text below.

The alignment statements are read from the files: the English sentence of each compared theorem is
written here next to its public name (the sentence `scripts/gen_statements.py` writes as the
docstring is a short label, the one here says the statement), and the generator checks that every
name is a compared theorem of `comparator.json` and is declared in `Solution.lean`. Everything
else is text that a person wrote for this file.

Usage: python3 scripts/gen_formalization.py            (writes formalization.yaml)
       python3 scripts/gen_formalization.py --check    (exits 1 if the file would change)
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_COMMIT = "2b49a08b6537b0b59830b21679f9c5a92c06981c"
PIN_DATE = "2026-12-25"
SEARCH_DATE = "2026-12-26"

# public name, English statement
STATEMENTS = [
    ("hasMonotoneAP_iff_direct",
     "For every bijection f : ℕ ≃ ℤ and every k ≥ 2, the upstream list formulation HasMonotoneAP f k and the direct-index formulation HasMonotoneAP_direct f k (strictly increasing indices mapped to a + j·d with d ≠ 0) are equivalent"),
    ("hasMonotoneAP_mono_le",
     "If a bijection f : ℕ ≃ ℤ has a monotone k₂-term arithmetic progression and k₁ ≤ k₂, it has a monotone k₁-term one"),
    ("sSup_erdos195Set_le_of_avoiding",
     "If some bijection f : ℕ ≃ ℤ has no monotone (m + 1)-term progression, then sSup Erdos195Set ≤ m (Erdos195Set is nonempty and that bijection gives BddAbove Erdos195Set, so its sSup is not the junk value of an unbounded set of naturals)"),
    ("eq_sSup_erdos195Set_iff",
     "For 1 ≤ m: m = sSup Erdos195Set if and only if every bijection ℕ ≃ ℤ has a monotone m-term progression and some bijection has no monotone (m + 1)-term one"),
    ("three_eq_sSup_erdos195Set_iff",
     "3 = sSup Erdos195Set if and only if every bijection ℕ ≃ ℤ has a monotone 3-term progression and some bijection has no monotone 4-term one (the open alternative of Erdős Problem #195; neither direction is claimed)"),
    ("four_eq_sSup_erdos195Set_iff",
     "4 = sSup Erdos195Set if and only if every bijection ℕ ≃ ℤ has a monotone 4-term progression and some bijection has no monotone 5-term one (the other open alternative; neither direction is claimed)"),
    ("two_mul_le_T_Z",
     "For every bijection f : ℕ ≃ ℤ and every r, 2·r ≤ T_Z f r (pigeonhole; no progression hypothesis)"),
    ("erdos_195_rank_growth_ge_mono",
     "If q₁ ≤ q₂ are rationals and the rank-growth statement holds for q₂, it holds for q₁"),
    ("erdos_195_rank_growth_ge_two",
     "The statement erdos_195_rank_growth_ge_stmt 2, i.e. for every bijection f : ℕ ≃ ℤ with ¬ HasMonotoneAP f 4, every rational ε > 0 and every R there is r ≥ R with r > 0 and (2 − ε)·r ≤ T_Z f r, i.e. limsup T(r)/r ≥ 2; the avoidance hypothesis is part of the statement, and its proof rests on two_mul_le_T_Z alone"),
    ("erdos_195_rank_growth_ge_iff_frequently",
     "The rank-growth statement for q is equivalent to: for every bijection f : ℕ ≃ ℤ without a monotone 4-term progression and every rational ε > 0 there are arbitrarily large r with (q − ε)·r ≤ T_Z f r"),
    ("erdos_195_rank_growth_implies_ereal_limsup",
     "The rank-growth statement for q implies (q : ℝ) ≤ Filter.limsup (T_Z f r / r) in the extended reals for every bijection f : ℕ ≃ ℤ without a monotone 4-term progression"),
    ("erdos_195_rank_growth_of_four_eq_sSup",
     "If 4 = sSup Erdos195Set, the rank-growth statement holds for every rational q (vacuously: no bijection avoids monotone 4-term progressions)"),
    ("sSup_le_three_of_not_rank_growth",
     "If the rank-growth statement fails for some rational q, then sSup Erdos195Set ≤ 3 (a bijection without a monotone 4-term progression exists; it gives BddAbove Erdos195Set for the nonempty set)"),
    ("erdos_195_rank_growth_ge_three",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term arithmetic progression, every rational ε > 0 and every R there is r ≥ R with r > 0 and (3 − ε)·r ≤ T_Z f r, i.e. limsup T(r)/r ≥ 3"),
    ("erdos_195_ereal_limsup_ge_three",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, 3 ≤ Filter.limsup (T_Z f r / r) in the extended reals"),
    ("erdos_195_rank_growth_ge_6903_2000",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, limsup T(r)/r ≥ 6903/2000 = 3.4515 (single-scale dual certificate uncondCertR5, checked by the kernel)"),
    ("erdos_195_rank_growth_ge_certZ_uncond",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, limsup T(r)/r ≥ 1299609247/379356250 = 3.4258279572… (a corollary of 6903/2000)"),
    ("erdos_195_rank_growth_ge_baseline_uncond",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, limsup T(r)/r ≥ 3422028512/1000000000 = 3.422028512 (a corollary of 6903/2000)"),
    ("erdos_195_ereal_limsup_ge_6903_2000",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, 6903/2000 ≤ Filter.limsup (T_Z f r / r) in the extended reals"),
    ("erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, 2 + √2 < Filter.limsup (T_Z f r / r) in the extended reals"),
    ("erdos_195_rank_growth_ge_36563_10000",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term arithmetic progression, every rational ε > 0 and every R there is r ≥ R with r > 0 and (36563/10000 − ε)·r ≤ T_Z f r, i.e. limsup T(r)/r ≥ 36563/10000 = 3.6563 (multiscale dual certificate uncondCertR6: 229 breakpoints, 35 ratios, 35 two-dimensional potentials and 26 chunks of F3a, AP4 and Glue constraints (the transfer theorem also supports Fork6; this certificate has 0 Fork6 rows), every finite check proved in Lean by rfl)"),
    ("erdos_195_ereal_limsup_ge_36563_10000",
     "For every bijection f : ℕ ≃ ℤ without a monotone 4-term progression, 36563/10000 ≤ Filter.limsup (T_Z f r / r) in the extended reals"),
]


def q(s):
    """A YAML double-quoted scalar (JSON string syntax is a YAML subset)."""
    return json.dumps(s, ensure_ascii=False)


def main():
    comparator = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = [n.split(".", 1)[1] for n in comparator["theorem_names"]]
    solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    if sorted(n for n, _ in STATEMENTS) != sorted(names):
        sys.exit("STATEMENTS and comparator.json name different theorems")
    for name in names:
        if not re.search(r"(?m)^theorem " + name + r"(?![\w])", solution):
            sys.exit(f"{name} is not declared in Solution.lean")
    align = "\n".join(
        f'    - source: {q(text)}\n      lean: "Erdos195.{name}"\n      module: "Solution"\n      status: "proved"'
        for name, text in STATEMENTS)

    text = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# Metadata for formal-proof registries such as Palomar (formalization.yaml format v0.4).
# Generated by scripts/gen_formalization.py from the Lean files: the alignment statements are
# checked against comparator.json and Solution.lean, not retyped.
version: "v0.4"

project:
  name: {q("Erdős Problem #195 (permutations of ℤ without monotone arithmetic progressions): rank-growth lower bounds for every bijection ℕ ≃ ℤ without a monotone 4-term progression — limsup T(r)/r ≥ 36563/10000 = 3.6563 in Lean 4")}
  description: {q("Erdős Problem #195 asks for the largest k such that every permutation of the integers contains a monotone k-term arithmetic progression; a permutation is a one-sided bijection f : ℕ ≃ ℤ and the progression is taken in occurrence order. The answer is 3 or 4 and the problem is open; it is not claimed. In Lean the question is erdos_195 of google-deepmind/formal-conjectures at commit 2b49a08b6537b0b59830b21679f9c5a92c06981c, over the definitions HasMonotoneAP and the set Erdos195Set. This entry proves 22 Lean 4 theorems: rank-growth lower bounds for every bijection f : ℕ ≃ ℤ without a monotone 4-term progression (if one exists), together with the unconditional pointwise pigeonhole bound two_mul_le_T_Z (2·r ≤ T_Z f r for every bijection) and structural facts about HasMonotoneAP and Erdos195Set. Writing T_Z f r for the last position at which an integer of [−r, r] occurs, the headline bound is limsup T_Z f r / r ≥ 36563/10000 = 3.6563 (Erdos195.erdos_195_rank_growth_ge_36563_10000 and its extended-real form), which improves the pigeonhole bound 2, the elementary bound 3 and the single-scale bound 6903/2000 = 3.4515 of the same entry. The bound comes from a multiscale transfer theorem in Lean (Erdos195.MultiScale.uncond_multiscale_rank_growth: finite averaging over a multiplicative grid turns an exact dual certificate with F3a, AP4, Fork6 and Glue constraints into a bound on rank growth) and an exact certificate (229 breakpoints, 35 ratios, 35 two-dimensional potentials, 26 chunks of constraints) whose every finite check is proved in Lean by rfl; there is no native_decide and no string parsing. Six of the 22 theorems record elementary facts about HasMonotoneAP and Erdos195Set, including three_eq_sSup_erdos195Set_iff (3 = sSup Erdos195Set if and only if every bijection contains a monotone 3-term progression and some bijection avoids monotone 4-term progressions; the existence-only reduction relies on the classical theorem of Davis, Entringer, Graham and Simmons (1977) that every bijection contains a monotone 3-term progression, which is cited as background and not formalised here). Two further theorems link rank growth to Erdos195Set: erdos_195_rank_growth_of_four_eq_sSup shows that the rank-growth statement holds vacuously if 4 = sSup Erdos195Set, and sSup_le_three_of_not_rank_growth shows that refuting it for some q yields the upper bound sSup Erdos195Set ≤ 3 (which combines with the cited classical lower bound ≥ 3 of Davis, Entringer, Graham and Simmons to give 3, though that lower bound is not formalised here). The class of monotone 4-AP-free bijections is not known to be non-empty: if the answer to the problem is 4, every rank-growth lower bound for avoiding bijections in this entry holds vacuously, whereas unconditional results in the selection (such as the pointwise pigeonhole bound two_mul_le_T_Z for every bijection and the structural characterisations of HasMonotoneAP and Erdos195Set) do not depend on that avoidance hypothesis. Nothing here decides between 3 and 4. As far as found on " + SEARCH_DATE + " in the sources recorded in the README (the two structured endpoints of erdosledger.com for the problem, erdosproblems.ai, erdosproblemaday.com, the Palomar registry, GitHub, arXiv, Zenodo and OEIS), no earlier kernel-checked bound on limsup T(r)/r above the pigeonhole value 2 existed for this statistic, and the bound report listed on erdosledger.com for the problem is this project's own earlier version (3.6563); the certificate values 3.7386045480 and 3.7537326836 of the companion note are exact-arithmetic replays of stored certificates and are not in Lean, so 3.6563 is the strongest bound checked by a proof assistant in this repository, and no priority is claimed beyond the sources searched. Version 1.3.0 ported the proofs of version 1.1.0 from Lean and Mathlib v4.34.1 to v4.37.0 and to the module system (module headers, public imports, one exposed public section per file, backing names *_thm for the compared theorems, removal of private on helpers used by public theorems, and two proof-irrelevant edits listed in README.md). Version 1.3.1 (this entry) is a documentation-, metadata- and preflight-workflow-only update on top of v1.3.0 (commit 413a97ab063c8abf77ded40041d68be4b67a1685) addressing the Palomar editorial review of v1.3.0; all Lean files and comparator.json are byte-identical to v1.3.0.")}
  authors:
    - "Nicolas Fernando Martini"
  responsible_maintainers:
    - "Nicolas Fernando Martini"
  contact: "Nicolas Fernando Martini <nmartini.dev@gmail.com>"
  license: "Apache-2.0"

repository:
  role: "substantive-development"

classification:
  arxiv: ["math.CO"]
  msc2020: ["11B25", "05A05", "03B35"]

sources:
  - title: {q("Rank-growth lower bounds for bijections ℕ ≃ ℤ without monotone 4-term arithmetic progressions: limsup T(r)/r ≥ 6903/2000, ≥ 36563/10000 and the elementary bounds 2 and 3, with the multiscale transfer theorem and the exact certificates (the results first presented by this formalization)")}
    authors:
      - "Nicolas Fernando Martini"
    type: "original-proof"
    location: "Erdos195/MultiScale.lean (Erdos195.MultiScale.uncond_multiscale_rank_growth), Erdos195/MultiScaleCertificate.lean (uncondCertR6 and its kernel checks), Erdos195/RankGrowth.lean (uncondCertR5, erdos_195_rank_growth_ge_three), Erdos195/MainTheorem.lean, Erdos195/Bounds.lean, Solution.lean; README.md"
    relationship: "other"
    author_endorsement: "n/a"
    note: {q("Not a prior publication: this entry records, as the registry's provenance rules require, which results of the formalization are first presented by it. The mathematics (the credit telescoping, the shifted harmonic averaging, the single-scale and multiscale dual certificates and the transfer theorem that makes them unconditional) was developed for this repository and is proved in Lean here; the same repository published the bound 6903/2000 as version 1.0.0 and the bound 36563/10000 as version 1.1.0 (Lean 4 and Mathlib v4.34.1), and the latter was marked VERIFIED on erdosproblemaday.com (submission mzs8b5, 18 December 2026) for the Lean statement only. The companion note of the repository proves the transfer argument on paper and replays two larger certificates (3.7386045480 and 3.7537326836) in exact arithmetic; those two values are not in Lean and are not claimed by this entry. As far as found on " + SEARCH_DATE + " in the sources recorded in the README, no earlier bound on limsup T(r)/r beyond the pigeonhole value 2 existed for this statistic; the searches are negative results and cannot exclude unpublished or unindexed work, and no novelty is claimed for the mathematics beyond the statements. Every rank-growth lower bound in this entry is conditional on nothing beyond the avoidance of monotone 4-term progressions and holds vacuously if no such bijection exists; the selection also includes unconditional auxiliary theorems such as the pointwise pigeonhole bound two_mul_le_T_Z (for every bijection) and structural characterisations of HasMonotoneAP and Erdos195Set.")}
  - title: {q("Erdős Problem #195: the largest k such that every permutation of ℤ contains a monotone k-term arithmetic progression")}
    contributors:
      - name: "Paul Erdős"
        role: "problem-proposer"
    type: "web discussion"
    location: "https://www.erdosproblems.com/195"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("The open problem. Its structured record on erdosledger.com (https://erdosledger.com/problems/195, read on " + SEARCH_DATE + ") lists the status open, the two classical upper bounds and, as its only bound report, this project's own version with the Lean bound 3.6563; no claim on limsup T(r)/r by anyone else. The results of this entry are not from this page and do not settle the problem.")}
  - title: "Old and new problems and results in combinatorial number theory: van der Waerden's theorem and related topics"
    authors:
      - "Paul Erdős"
      - "Ronald L. Graham"
    type: "paper"
    location: "Enseignement Math. (2) 25 (1979), 325-344; monograph of the same title, Monographies de l'Enseignement Mathématique 28, Geneva, 1980"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Source of the problem, as cited by the upstream file and the problem page. Not formalised here.")}
  - title: "On permutations containing no long arithmetic progressions"
    authors:
      - "James A. Davis"
      - "Roger C. Entringer"
      - "Ronald L. Graham"
      - "Gustavus J. Simmons"
    type: "paper"
    location: "Acta Arith. 34 (1977), 81-90, doi:10.4064/aa-34-1-81-90"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Every permutation of the integers contains a monotone 3-term arithmetic progression, so the answer to Problem #195 is at least 3. Not formalised in this entry (three_eq_sSup_erdos195Set_iff and four_eq_sSup_erdos195Set_iff are characterisations; the first takes the forcing of 3-term progressions, the second that of 4-term progressions, as a hypothesis).")}
  - title: "Forbidden arithmetic progressions in permutations of subsets of the integers"
    authors:
      - "Jesse Geneson"
    type: "paper"
    location: "Discrete Math. 342 (2019), 1489-1491, doi:10.1016/j.disc.2019.02.004; arXiv:1803.06334"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("A permutation of the integers with no monotone 6-term progression, so the answer is at most 5. Formalised upstream (Palomar entry PALOMAR-2026-12-15-000018), not in this entry.")}
  - title: "Avoiding monotone arithmetic progressions in permutations of integers"
    authors:
      - "Sarosh Adenwalla"
    type: "paper"
    location: "Discrete Math. 347 (2024), 114183, doi:10.1016/j.disc.2024.114183; arXiv:2211.04451"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("A permutation of the integers with no monotone 5-term progression, so the answer is at most 4; with the previous source the answer is 3 or 4. Formalised upstream (Palomar entry PALOMAR-2026-12-15-000018), not in this entry. The theorems of this entry are about the hypothetical bijections with no monotone 4-term progression that neither source rules out.")}
  - title: "Formal Conjectures: FormalConjectures/ErdosProblems/195.lean and FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
    contributors:
      - name: "The Formal Conjectures Authors"
        role: "formal-statement-author"
    type: "other"
    location: {q("https://github.com/google-deepmind/formal-conjectures/blob/" + UPSTREAM_COMMIT + "/FormalConjectures/ErdosProblems/195.lean and https://github.com/google-deepmind/formal-conjectures/blob/" + UPSTREAM_COMMIT + "/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean")}
    relationship: "other"
    license: "Apache-2.0"
    author_endorsement: "not-contacted"
    note: {q("Source of the definitions List.IsAPOfLengthWith, List.IsAPOfLength and HasMonotoneAP and of the set written inline in erdos_195, all repeated word for word in Erdos195/Definitions.lean (the binders that upstream takes from its variable line are written out) and in Challenge.lean, pinned at commit " + UPSTREAM_COMMIT + " (the two files are byte-identical on the main branch at commit 9cc4999eb5fe9e94ca08e2d34ec19cae09e00fd1 of " + PIN_DATE + "; file SHA-256 6be8229ead53b508eaea95e381d542e81368c0cc05d0718ded2cd439c9ab8bb1 and 0b4811b451b8d630e2a999f78fc1581c0f9d4609772d78ca2f864e18ae860fde; verbatim copies under upstream/, compared by scripts/verify_statements.py). The repository imports Mathlib only. The open statement erdos_195 is not claimed. The two upstream variants erdos_195.variants.leq_4_bound and leq_5_bound state an upper bound on an sSup over ℕ without BddAbove (google-deepmind/formal-conjectures issue 11885); they are not among the compared theorems and nothing of this entry relies on them.")}
  - title: "Erdős Problem #195 on erdosproblems.ai (status page and proof claims)"
    contributors:
      - name: "erdosproblems.ai"
        role: "author"
    type: "other"
    location: "https://erdosproblems.ai/problems/195"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Status open when read on " + SEARCH_DATE + "; its curated proof claims are the two classical upper bounds. Listed to record the scope of the search; nothing of it is formalised here.")}
  - title: "Erdős Problem #195 on erdosproblemaday.com: problem page, working report and reader submissions"
    contributors:
      - name: "erdosproblemaday.com"
        role: "author"
    type: "other"
    location: "https://erdosproblemaday.com/problem/195"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Status OPEN when read on " + SEARCH_DATE + ". The reader submissions listed there in December 2026 are partial results on Problem #195 under other statistics or restrictions (SAT/DRAT obstructions for automatic orders by Josh Feingold, 2a55xr, 8qc3x6, paqnjz and npbfr7; ray reductions and structural obstructions by Abraham Ledesma Márquez, vgyc36; 3-AP-free orders and safe completion by Ignacio Rosales, pvdzm4; a finite packing inequality by Lidia López Sanz, 6vttne; opposing demands on a single ray by Javi Lopez, mjg9ve, marked VERIFIED since 24 December 2026 for the Lean 4 proof of two of its theorems; large inversions in orderings of [-N, N] by Tony Montero Canete, yfgd3e, marked VERIFIED on 24 December 2026 for its inversion theorem and the finite lemma behind it). None of their descriptions states a bound on limsup T(r)/r; they were read by their listing and review texts only, and none is formalised here. The submissions mzs8b5 (18 December 2026, VERIFIED) and 3v5r6v (23 December 2026, PARTIAL) are the author's own versions 1.1.0 and 1.2.0: the first for the Lean bound 3.6563; in the second the site's review CI-audited the Lean bound, replayed the exact certificate for 3.7537326836 and did not read the paper transfer argument behind it.")}
  - title: "Erdős problems 195 and 197: draft overview paper with partial results (erdos-195-197-paper)"
    contributors:
      - name: "Alex-lop"
        role: "author"
    type: "other"
    location: "https://github.com/Alex-lop/erdos-195-197-paper"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Draft overview paper of partial results on Problems #195 and #197 (as its description states). Not formalised here; not used.")}
  - title: "Erdős #195: partial results under other regularity conditions (erdos-195-partial-results)"
    contributors:
      - name: "Roma-Shem"
        role: "author"
    type: "other"
    location: "https://github.com/Roma-Shem/erdos-195-partial-results"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Lean-verified partial results on Erdős problem #195 on monotone 4-term progressions in listings of the integers under other regularity conditions (pairwise lag ratios, sign patterns), as its listing and the README of this repository record. Orthogonal to the cover-time ratio T(r)/r of this entry; not used here.")}
  - title: "Erdős #195, partial results: odd-difference and difference-not-divisible-by-4 monotone 4-term progressions (erdos-195-odd-difference, erdos-195-difference-not-div-4, erdos-195-197-paper)"
    contributors:
      - name: "Alex-lop"
        role: "author"
    type: "other"
    location: "https://github.com/Alex-lop/erdos-195-odd-difference"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Restrictions of the monotone 4-term progression by the parity or the 2-adic valuation of the common difference (as the repository descriptions state). Orthogonal to the statistic of this entry; not used here.")}
  - title: "Erdős #195: restricted monotone progressions in two indexing models (study of the math0 repository and its open pull request 186)"
    contributors:
      - name: "ahrazzle / Math0"
        role: "author"
    type: "other"
    location: "https://github.com/Foundation-0/math0/blob/7b261b221cfd857426f366f5b0f92d6c0fc107d6/studies/erdos-open-progress/erdos-195/README.md"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Report of 18 December 2026 in the structured record of erdosledger.com for the problem (state claim): a one-sided Lean construction avoiding odd-difference monotone 4-term progressions and all monotone 5-term progressions, and a doubly infinite construction avoiding 4-term progressions whose difference is not divisible by 4; only the one-sided lower bound of 3 is formalised, and the record notes that the open pull request reports author-run checks. Orthogonal to the statistic of this entry; not used here.")}
  - title: "Density bounds for permutations avoiding monotone arithmetic progressions"
    authors:
      - "Jesse Geneson"
    type: "paper"
    location: "arXiv:2608.12604 (2026)"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Subsets of ℤ of lower symmetric density arbitrarily close to 1 that can be ordered with no monotone 4-term progression (as the structured record of erdosledger.com summarises it); it does not order all of ℤ, so the value of k in the problem is unchanged. Not formalised here.")}
  - title: "Avoiding four-term progressions from finitely many starts"
    authors:
      - "William Thompson"
    type: "paper"
    location: "arXiv:2609.13350 (2026)"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Verified directly from Theorem 1 of arXiv:2609.13350 (10 September 2026): for every finite set A ⊂ ℤ and integer n ≥ 2, constructs a bijection p : ℕ → ℤ with p(j) = 2^j − 1 (0 ≤ j < n) that avoids only those monotone (ordered) 4-term arithmetic progressions a, a+d, a+2d, a+3d (d ≠ 0, in occurrence order) whose starting value a lies in A ∪ {2^j − 1 : 0 ≤ j < n}. Monotone 4-term progressions starting outside that finite set are not forbidden, and the bijection depends on A and n, so the theorem does not establish a fully 4-AP-free bijection or decide Erdős Problem #195. Not formalised here.")}
  - title: "Erdős Problem #195 (Wave 1): kernel-verified partial results, ray reductions, and structural obstructions (erdos-195-lean)"
    contributors:
      - name: "Abraham Ledesma Márquez"
        role: "author"
    type: "other"
    location: "https://github.com/AbrahamCete/erdos-195-lean; Zenodo record 25447486"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("Lean 4 v4.34.1 partial results around Problem #195 (as its description states; also submission vgyc36 on erdosproblemaday.com). Orthogonal to the statistic of this entry; not used here.")}
  - title: "Large inversions in orderings of the integers: four-term progressions plus large inversions in every ordering of [-N, N] (erdos-195-inversions)"
    contributors:
      - name: "mocca95"
        role: "author"
    type: "other"
    location: "https://github.com/mocca95/erdos-195-inversions"
    relationship: "background"
    author_endorsement: "not-contacted"
    note: {q("As its reader submission yfgd3e on erdosproblemaday.com states it (23 December 2026; marked VERIFIED on 24 December 2026 for the inversion theorem and the finite lemma behind it): there are constants lambda > 131/26 and eta, c > 0 such that in every ordering of [-N, N], for N large, the number of ordered four-term progressions plus the number of pairs y before x with |x| >= eta·N and |y| > lambda·|x| is at least c·N^2. A different statistic from T(r)/r; not used here.")}

related_formalizations:
  - id: "PALOMAR-2026-12-15-000018"
    relationship: "independent"
    note: {q("Formalises, for Problem #195, only the classical upper bounds k ≤ 5 (Geneson) and k ≤ 4 (Adenwalla). This entry proves none of them and claims no priority for them.")}
  - id: "https://github.com/AbrahamCete/erdos-195-lean"
    relationship: "independent"
    note: {q("Lean 4 v4.34.1 partial results around Problem #195 of another author, listed by the search of " + SEARCH_DATE + "; not used here.")}
  - id: "https://github.com/Roma-Shem/erdos-195-partial-results"
    relationship: "independent"
    note: {q("Lean-verified partial results under other regularity conditions, listed by the search of " + SEARCH_DATE + "; not used here.")}

automation:
  methods:
    - method: "agent"
      models: ["Gemini 4 Neon", "Codex GPT-6.3 Astra"]
      framework: "Agent-written Lean 4 proofs, exact-arithmetic certificates and verifiers, assembled and supervised by the author"
      tool_setup: {q("The proofs of Erdos195/, the certificates, the Python verifiers and the companion note were produced with AI assistance (versions 1.0.0 to 1.2.0). Every theorem of the Lean development is checked by the Lean 4 kernel (first v4.34.1) with the standard axioms only, and the certificate values of the note are replays of stored exact certificates by two independent standard-library verifiers; the kernel and the exact replays, not the agents, are what the results rest on. Claude Opus 5.5 assembled version 1.0.0 from the development tree. Grok 4.7 made the independent cross-family blind adversarial review of the version 1.2.0 certificate promotion and dual-verifier packet (no objection found after four local prose fixes).")}
      prompting_notes: {q("The agents worked from the problem statement and the author's instructions; the author decided on publication. The review of the version 1.2.0 packet covers the exact-arithmetic promotion to 3.7537326836, which is not part of this entry; the Lean proofs of versions 1.0.0 and 1.1.0 were machine-checked and, for 1.1.0, marked VERIFIED on erdosproblemaday.com (mzs8b5), but had no human referee.")}
    - method: "agent"
      models: ["GLM 5.4"]
      framework: "Port of the Lean 4 repository from v4.34.1 to v4.37.0 and to the module system, and registry packaging (version 1.3.0)"
      tool_setup: {q("A GLM 5.4 session ported the proofs of version 1.2.0 from Lean and Mathlib v4.34.1 to v4.37.0 and to the module system, and added Challenge.lean, Solution.lean, comparator.json, scripts/gen_statements.py, scripts/verify_statements.py, the vendored upstream copies under upstream/, NOTICE, the preflight workflow and this file. The v4.37.0 source is the v1.2.0 source plus exactly these edits: (1) a module header and public import lines in every file; (2) one @[expose] public section line with its closing end per file; (3) the removal of the private modifier from helpers that public theorems use; (4) the *_thm backing names of the 22 compared theorems and of their citations; (5) one tactic line of the proof of BMap.get_eq_of_getEq (Erdos195/MultiScale.lean), whose trailing alternatives the v4.37.0 linters reported as unused or never executed, replaced by a shorter equivalent list; (6) doc comments. No statement, definition or other proof changed. Builds, the Lean gate (leanchecker kernel replay, out-of-band axiom audit), lake comparator and the second kernels con-ron and nanoda were run on a compute host under a build lock.")}
      prompting_notes: {q("The port did not add mathematics. On 26 December 2026 two independent Gemini sessions reviewed the initial v1.3.0 port candidate blind (a proof-blind statement check and a blind adversarial review): neither found a mathematical or kernel defect, and both requested documentation, metadata, workflow and test-script fixes. Those fixes were incorporated into the published v1.3.0 tree (commit 413a97ab063c8abf77ded40041d68be4b67a1685) with zero changes to any Lean theorem statement, definition or proof, and that v1.3.0 tree cleared a follow-up blind adversarial recheck (Gemini, 26 December 2026; verdict: no objection found) and Palomar mechanical verification (26 December 2026). Version 1.3.1 edits only README.md, scripts/gen_formalization.py, formalization.yaml, CITATION.cff and .github/workflows/palomar-preflight.yml in response to the Palomar editorial review of v1.3.0 (1 January 2027); those v1.3.1 prose/metadata edits have not undergone an additional blind AI review, while all Lean files and comparator.json remain byte-identical to v1.3.0 (413a97a). The statements are checked by scripts/verify_statements.py and lake comparator against Challenge.lean, and the kernel checks are what the theorems rest on.")}
  notes: {q("All proof obligations of Solution.lean and of the seven modules it imports are checked by the Lean 4 kernel, replayed by the toolchain's leanchecker and audited out of band (scripts/lean_gate.py with scripts/lean/GateAudit.lean): axioms within propext, Classical.choice and Quot.sound only; zero sorry, admit and native_decide. The match with the upstream definitions is twofold: a byte comparison of the copies of Erdos195/Definitions.lean with the vendored files of the pinned commit (SHA-256 in NOTICE, scripts/verify_statements.py), and the comparator's check that Challenge.lean and Solution.lean state the same theorems over the same definitions.")}

status:
  scope: {q("Partial results on Erdős Problem #195, which stays open: lower bounds on limsup T(r)/r for every one-sided bijection f : ℕ ≃ ℤ without a monotone 4-term arithmetic progression, the strongest bound checked in Lean in this entry being 36563/10000 = 3.6563, together with the unconditional pointwise pigeonhole bound two_mul_le_T_Z (for every bijection) and elementary facts about HasMonotoneAP and Erdos195Set. Not claimed: the answer to Problem #195 (3 or 4); any existence or non-existence of a bijection avoiding monotone 4-term progressions; the values 3.7386045480 and 3.7537326836 of the companion note (exact-arithmetic certificate replays, not in Lean); anything about two-sided bijections ℤ ≃ ℤ; the classical bounds k ≥ 3, k ≤ 5 and k ≤ 4. If no monotone 4-AP-free bijection exists, every rank-growth lower bound for avoiding bijections holds vacuously, whereas unconditional auxiliary results such as two_mul_le_T_Z and the Erdos195Set characterisations do not depend on that avoidance hypothesis.")}
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: ["propext", "Classical.choice", "Quot.sound"]
  main_results:
    - declaration: "Erdos195.erdos_195_rank_growth_ge_36563_10000"
      file: "Solution.lean"
      sorry_count: 0
      axioms: ["propext", "Classical.choice", "Quot.sound"]
      comparator_config: "comparator.json"
    - declaration: "Erdos195.erdos_195_ereal_limsup_ge_36563_10000"
      file: "Solution.lean"
      sorry_count: 0
      axioms: ["propext", "Classical.choice", "Quot.sound"]
      comparator_config: "comparator.json"

fidelity:
  divergences: {q("The entry proves rank-growth bounds for bijections without monotone 4-term progressions, not the statement erdos_195, which stays open. The definitions List.IsAPOfLengthWith, List.IsAPOfLength and HasMonotoneAP and the set Erdos195Set are repeated word for word from the two upstream files at commit " + UPSTREAM_COMMIT + ", with the binders of the upstream variable line written out; the repository depends on Mathlib only and not on the FormalConjectures package. T_Z, HasMonotoneAP_direct and erdos_195_rank_growth_ge_stmt are definitions of this entry and do not occur upstream. The rank-growth statement is stated with rationals (q : ℚ, ε : ℚ) and in the extended reals through Filter.limsup; the two forms are linked by erdos_195_rank_growth_implies_ereal_limsup. The upstream variants leq_4_bound and leq_5_bound (an upper bound on an sSup over ℕ without BddAbove, see google-deepmind/formal-conjectures issue 11885) are deliberately not compared and not relied on; the entry's own sSup statements are equations or are proved from the nonempty set. Versions 1.3.0 and 1.3.1 change nothing mathematical against version 1.1.0; v1.3.1 edits documentation, metadata and the preflight workflow request_id only, leaving every Lean file and comparator.json byte-identical to v1.3.0 (413a97a).")}

review:
  status: "agent-reviewed (Lean proofs of v1.0.0–v1.1.0, exact-arithmetic packet of v1.2.0, and the v1.3.0 port snapshot 413a97a via statement check, blind adversarial review, and v2 recheck on 2026-12-26; v1.3.1 metadata/README/workflow edits have no additional blind review)"
  reviewers:
    - "Nicolas Fernando Martini"
    - "erdosproblemaday.com review of submission mzs8b5 (version 1.1.0, Lean bound 3.6563): VERIFIED, 18 December 2026"
    - "Grok 4.7: independent cross-family blind adversarial review of the version 1.2.0 certificate promotion and dual-verifier packet (2026-12-23): no objection found after four local prose fixes"
    - "Independent cross-model proof-blind statement check of the initial v1.3.0 port candidate (Gemini, 2026-12-26): all 22 theorem signatures and 7 definitions match without weakening or degenerate side hypotheses (not claiming non-vacuity of the rank-growth bounds, since existence of a 4-AP-free bijection remains open); documentation and metadata corrections requested"
    - "Independent cross-model blind adversarial review of the initial v1.3.0 port candidate (Gemini, 2026-12-26): port, comparator split and certificate replay sound; documentation, metadata, receipt-binding and test-harness corrections requested"
    - "Independent cross-model blind adversarial recheck (v2) of the published v1.3.0 tree (commit 413a97ab063c8abf77ded40041d68be4b67a1685; Gemini, 2026-12-26): no objection found"
  notes: {q("No human referee has checked the proofs. The Lean theorems are checked by the kernel with standard axioms only (leanchecker replay and out-of-band axiom audit by scripts/lean_gate.py), and the port to v4.37.0 is checked by the comparator against Challenge.lean; these mechanical checks, not the reviews, are what the theorems rest on. The reviewed object of the Grok review is the paper certificate 3.7537326836, which is not part of this entry. Review timeline for the v4.37.0 port: (1) on 26 December 2026 two independent Gemini sessions reviewed the initial v1.3.0 port candidate blind (a proof-blind statement check and a blind adversarial review), found no mathematical or kernel defect, and requested documentation, metadata, workflow and script fixes (the statement check's 'non-vacuous' verdict meant only that the definitions and unconditional structural statements are well-typed with no degenerate side hypotheses such as unguarded sSup or Nat.sub underflow; it did not claim that a monotone 4-AP-free bijection exists, which remains open); (2) those fixes were applied without changing any Lean theorem statement, definition or proof, and the resulting published v1.3.0 tree (commit 413a97ab063c8abf77ded40041d68be4b67a1685) cleared a blind adversarial recheck (v2, Gemini, 26 December 2026, verdict: no objection found) and Palomar mechanical verification (26 December 2026); (3) version 1.3.1 edits only README.md, scripts/gen_formalization.py, formalization.yaml, CITATION.cff and .github/workflows/palomar-preflight.yml to address the Palomar editorial review of v1.3.0 (1 January 2027), leaving every Lean file and comparator.json byte-identical to v1.3.0 (413a97a); those v1.3.1 prose/metadata/workflow edits themselves received no further blind AI review.")}

alignment:
  namespace: "Erdos195"
  statements:
{align}

acknowledgements: {q("Mathlib community, Lean FRO, the Formal Conjectures authors, the maintainers of erdosproblems.com, erdosproblems.ai, erdosproblemaday.com and erdosledger.com, and the authors of the prior work cited in the README.")}
'''
    path = ROOT / "formalization.yaml"
    if "--check" in sys.argv:
        old = path.read_text(encoding="utf-8") if path.exists() else None
        if old != text:
            sys.exit("formalization.yaml differs from scripts/gen_formalization.py")
        print(f"unchanged: formalization.yaml ({len(STATEMENTS)} alignment statements)")
        return
    path.write_text(text, encoding="utf-8")
    print(f"wrote formalization.yaml ({len(STATEMENTS)} alignment statements)")


if __name__ == "__main__":
    main()
