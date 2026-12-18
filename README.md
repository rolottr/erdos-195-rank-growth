# Erdős Problem #195: rank-growth lower bounds for monotone 4-AP-free permutations of ℤ

Version 1.1.0 — preliminary: statement checked in a separate session (the repository's record does not name the checker), wording review may follow.

A Lean 4 (`v4.34.1`) and Mathlib (`v4.34.1`) proof that every permutation of the integers without monotone 4-term arithmetic progressions, if one exists, satisfies $\limsup_{r\to\infty} T(r)/r \ge 36563/10000 = 3.6563$, where $T(r)$ is the last position at which an integer of $[-r, r]$ appears. A companion note proves on paper, with an exact rational certificate, the stronger bound $3.7386$ (its Theorem 2). A standard-library Python verifier replays the certificates in exact arithmetic.

It is not known whether any bijection $\mathbb{N} \to \mathbb{Z}$ avoiding monotone 4-term progressions exists: that is exactly the open question of Problem #195. Every result here therefore has the form "if such a bijection exists, then its rank growth satisfies ...". If the answer to #195 is 4, the class is empty and all results hold vacuously (Lean proves this: `erdos_195_rank_growth_of_four_eq_sSup`). They give no information on 3 versus 4. This is a partial result and does not solve Erdős Problem #195. Section [What is not claimed](#what-is-not-claimed) lists the limits.

## The problem

Let $f : \mathbb{N} \to \mathbb{Z}$ be a bijection (a listing $f(0), f(1), f(2), \dots$ of every integer exactly once). A monotone $k$-term arithmetic progression in $f$ is a choice of positions $i_1 < i_2 < \dots < i_k$ such that $f(i_1), \dots, f(i_k)$ is an arithmetic progression $a, a + d, \dots, a + (k-1)d$ with $d \ne 0$ (increasing or decreasing). Erdős Problem #195 ([erdosproblems.com/195](https://www.erdosproblems.com/195)) asks for the largest $k$ such that every such bijection contains a monotone $k$-term progression. Davis, Entringer, Graham and Simmons showed that $k \ge 3$, and Adenwalla built a bijection with no monotone 5-term progression, so the answer is 3 or 4. Which one is open.

The answer is 3 exactly when some bijection $f : \mathbb{N} \to \mathbb{Z}$ avoids monotone 4-term progressions. This repository studies such a hypothetical $f$. Write

$$T(r) = \max_{|z| \le r} f^{-1}(z),$$

the last position at which an integer of $[-r, r]$ appears. Since $[-r, r]$ has $2r + 1$ elements, $T(r) \ge 2r$ for every bijection. All results below are lower bounds on $\limsup_{r \to \infty} T(r)/r$ that hold for every bijection $f : \mathbb{N} \to \mathbb{Z}$ with no monotone 4-term progression. For every rational $q<3.6563$ (Lean), or $q<3.7386$ (paper), there are arbitrarily large radii $r$ for which some integer in $[-r,r]$ first appears at position $q r$ or later.

An analogy: think of $f$ as a queue in which every integer must eventually be served. The bound says that any queue order avoiding monotone 4-term progressions must, again and again, keep some small integers waiting while it serves more than three times as many others.

The Lean definitions of `HasMonotoneAP`, `List.IsAPOfLength`, `List.IsAPOfLengthWith` and the set `Erdos195Set` in `Erdos195/Definitions.lean` are copies of those of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `498eb19b85f394eab719c8fc271bc37ca251569b` (files `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` and `FormalConjectures/ErdosProblems/195.lean`): the defining bodies are the same, the binders that upstream takes from its `variable` line are written out, and `Erdos195Set` is a name for the set that upstream writes inline. This was checked by comparing the text, not by a Lean proof: this repository depends on Mathlib only.

The rank-growth statement itself is our own formulation. `T_Z` and `erdos_195_rank_growth_ge_stmt` (in `Erdos195/Bounds.lean`) do not occur in formal-conjectures, which states only the question for which $k$ every bijection has a monotone $k$-term progression, plus the solved bounds $k \le 5$ and $k \le 4$. The link to the upstream question is proved in Lean: `erdos_195_rank_growth_of_four_eq_sSup` shows that if the answer is 4 then the rank-growth statement holds vacuously for every $q$, and `sSup_le_three_of_not_rank_growth` shows that refuting it for any $q$ would prove the answer is at most 3.

## Results

The results come with different kinds of evidence, which are kept apart here and in the note. All four rows are statements about every bijection $f : \mathbb{N} \to \mathbb{Z}$ with no monotone 4-term progression. That class is not known to be non-empty, and if the answer to #195 is 4 it is empty and the rows hold vacuously.

| | Bound on $\limsup_{r\to\infty} T(r)/r$ | Evidence |
|---|---|---|
| 1 | Proved in Lean: $36563/10000 = 3.6563$ | `Erdos195.erdos_195_rank_growth_ge_36563_10000`, by multiscale transfer and an exact inline certificate. |
| 2 | $\ge 6903/2000 = 3.4515$ | Proved in Lean in version 1.0.0: `Erdos195.erdos_195_rank_growth_ge_6903_2000`, checked by the Lean 4 kernel with the standard axioms only. |
| 3 | $\ge q_{\mathrm{ms}} > 3.7386045480$ | Proved in the paper (Theorem 2 of the note), using the repaired transfer theorem (Theorem 6.1), which was reviewed by AI reviewers from two model families. The exact rational $q_{\mathrm{ms}}$ is certified by `data/cert_multiscale_b_r5.json`, which the shipped verifier replays exactly. Not machine-checked. |
| 4 | $\ge 3.7537326836$ | Improved exact certificate `data/attempt_14_cert.json`, built from the same 12 inequality families as the paper theorem and replayed exactly by the shipped verifier, but not yet written up as a theorem in the paper and with its quantitative transfer step not independently reviewed. Not claimed as a theorem. |

The exact rational of row 3 is

```text
q_ms = 7437262842153345957963588113338108246755600264779471393112385760621122407933607403
     / 1989315196780864110939521175965592157918556084488918488513087897946576913732664600
     = 3.73860454803161...
```

and the exact rational of row 4 is

```text
144962578382014872937803084581739976897210423248625236095123771723038419733134871587644265695255223917403371370139857118107921887
/ 38618247648208434426899640981157859705533589882282535544183535640215846967970344322365294214865293269861755701326558050919081180
= 3.75373268364081...
```

All decimals are downward truncations of the exact rational values.

### Lean statements for rows 1 and 2

Every theorem in this table is checked by the Lean 4 kernel and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean` and `verify.sh`). All names are in namespace `Erdos195`.

| Lean name | Statement, for every bijection $f : \mathbb{N} \to \mathbb{Z}$ with no monotone 4-term progression |
|---|---|
| `erdos_195_rank_growth_ge_36563_10000` | $\limsup_{r\to\infty} T(r)/r \ge 36563/10000 = 3.6563$ |
| `erdos_195_ereal_limsup_ge_36563_10000` | the 3.6563 bound in the extended reals |
| `two_mul_le_T_Z` | $T(r) \ge 2r$ for every $r$ (holds for every bijection) |
| `erdos_195_rank_growth_ge_three` | $\limsup_{r\to\infty} T(r)/r \ge 3$ |
| `erdos_195_rank_growth_ge_6903_2000` | $\limsup_{r\to\infty} T(r)/r \ge 6903/2000 = 3.4515$ |
| `erdos_195_ereal_limsup_ge_6903_2000` | the same bound, stated with Mathlib's `Filter.limsup` in the extended reals |
| `erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond` | $\limsup_{r\to\infty} T(r)/r > 2 + \sqrt{2} = 3.41421\ldots$ (strict, extended reals; see the note below on $2 + \sqrt{2}$) |
| `erdos_195_rank_growth_ge_certZ_uncond` | $\limsup_{r\to\infty} T(r)/r \ge 1299609247/379356250 = 3.4258279572\ldots$ (a corollary of 3.4515) |
| `erdos_195_rank_growth_ge_baseline_uncond` | $\limsup_{r\to\infty} T(r)/r \ge 3.422028512$ (a corollary of 3.4515) |

In Lean, $T(r)$ is `T_Z f r = (Finset.Icc (-r) r).sup f.symm`, and `erdos_195_rank_growth_ge_stmt q` says: for every `f : ℕ ≃ ℤ` with `¬ HasMonotoneAP f 4`, every rational $\varepsilon > 0$ and every $R$, there is $r \ge R$ with $r > 0$ and $(q - \varepsilon)\, r \le T(r)$. That is exactly $\limsup_{r\to\infty} T(r)/r \ge q$. The Lean proof is unconditional in this sense only: it assumes nothing about $f$ beyond avoiding monotone 4-term progressions (no limit object, no density hypothesis). It does not assume, and does not show, that such an $f$ exists. The bound 6903/2000 comes from a 28-row dual certificate (`uncondCertR5` in `Erdos195/RankGrowth.lean`) that the kernel checks by evaluation, without `native_decide`.

### Rows 3 and 4 in detail: what the certificates show

Row 3 rests on the transfer theorem (Theorem 6.1 of the note), which is proved on paper and not in Lean, and on the pointwise validity of the inequality families of Section 7 of the note. The first version of the proof of Theorem 6.1 had gaps (sign invariance under negative rescaling, the inverse-moment estimate, and the Følner bound). The version in this repository is the repaired proof. The repaired proof, and the pointwise validity of every inequality family with positive weight in the row 3 certificate, were checked by AI reviewers from two model families. No human referee has checked them, and none of this is machine-checked.

The verifier recomputes each certificate value from the stored rows in exact rational arithmetic. That replay checks the arithmetic and the expansion rules as coded. It does not check how the rows were found, and it is not a check of the transfer theorem.

Row 4 uses only the 12 inequality families Rect, Cell, AP4, AP, Fork6, Tri, Glue, Fork, TriLow, F3a, Back and Bridge, the same families as the row 3 certificate, all described in Section 7 of the note (`verify.sh` checks this list). It was found after the note was written. It is not stated as a theorem in the note, and the step that transfers its value to a bound on $\limsup T(r)/r$ has not been independently reviewed for this certificate. We list it as a certificate value only.

Two weaker certificates from Section 8 of the note are also shipped, because the verifier's self-test reads them: `data/attempt_9_cert.json` ($> 3.7129317255$) and `data/attempt_10_cert.json` ($> 3.7183312838$). Both are superseded by row 3. Each carries positive weight on one `Path` row, and the second also on one `ZeroE-ChainT1` row. Those two inequality families have not been independently reviewed, so these two values are not claimed.

### Not claimed

- Whether the answer to Erdős #195 is 3 or 4. In our judgement (an opinion, not a theorem) this method cannot decide it. The method assumes that a monotone 4-AP-free bijection exists and bounds how slowly it covers $[-r, r]$. Even an unbounded lower bound would only say that $\limsup T(r)/r = \infty$ for such a bijection, which is not a contradiction. A finite relaxation of the same cut families has an atomic solution of value about 3.81, so the current families cannot push the bound much past that (this ceiling was computed during development and is not re-verified here).
- Any bound above 3.6563 checked in Lean. The full transfer theorem of the paper (Theorem 6.1), the paper bound 3.7386 and the certificate value 3.7537 are not in Lean.
- Values found during development that are not exact or not fully checked, and are not shipped here: 3.5036 (its certificate contains floating-point numbers, so it is not an exact certificate); 3.7190 and 3.7280 (they rely on "OverlapFan" rows whose pointwise validity nobody has checked); 3.7481 (superseded by 3.7537, and it uses one `Path` row).
- The values 3.7430 and 3.7801 in Section 9 of the note. They are values of finite relaxations, used as diagnostics. They are not upper bounds for Erdős #195, nor for $\limsup T(r)/r$.
- Anything about bijections $\mathbb{Z} \to \mathbb{Z}$ (the two-sided variant).

## Prior work

These are the earlier results that the note cites or that we found when searching for overlapping work. All links were checked on 17 December 2026.

- P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number theory: van der Waerden's theorem and related topics*, Enseign. Math. (2) 25 (1979), 325–344 ([PDF](https://users.renyi.hu/~p_erdos/1979-07.pdf)), and the 1980 monograph of the same title ([PDF](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf)). Source of the problem.
- J. A. Davis, R. C. Entringer, R. L. Graham and G. J. Simmons, *On permutations containing no long arithmetic progressions*, Acta Arith. 34 (1977), 81–90, [doi:10.4064/aa-34-1-81-90](https://doi.org/10.4064/aa-34-1-81-90). Every permutation contains a monotone 3-term progression, so $k \ge 3$.
- J. Geneson, *Forbidden arithmetic progressions in permutations of subsets of the integers*, Discrete Math. 342 (2019), 1489–1491, [doi:10.1016/j.disc.2019.02.004](https://doi.org/10.1016/j.disc.2019.02.004). $k \le 5$.
- S. Adenwalla, *Avoiding monotone arithmetic progressions in permutations of integers*, Discrete Math. 347 (2024), 114183, [doi:10.1016/j.disc.2024.114183](https://doi.org/10.1016/j.disc.2024.114183), [arXiv:2211.04451](https://arxiv.org/abs/2211.04451). A bijection $\mathbb{N} \to \mathbb{Z}$ with no monotone 5-term progression, so $k \le 4$.
- J. Geneson, *Density bounds for permutations avoiding monotone arithmetic progressions*, [arXiv:2608.12604](https://arxiv.org/abs/2608.12604) (2026). Density version on $\mathbb{Z}$.
- W. Thompson, *Avoiding four-term progressions from finitely many starts*, [arXiv:2609.13350](https://arxiv.org/abs/2609.13350) (2026). Listings of all integers avoiding monotone 4-term progressions that start in a prescribed finite set.
- B. S. Ho, *A 4AP-free permutation of the positive integers*, [arXiv:2609.12780](https://arxiv.org/abs/2609.12780) (2026). Settles the companion problem #196 on $\mathbb{N}$, which is a different problem.
- [Alex-lop/erdos-195-197-paper](https://github.com/Alex-lop/erdos-195-197-paper) (commit `9faf749f`) and [Roma-Shem/erdos-195-partial-results](https://github.com/Roma-Shem/erdos-195-partial-results) (commit `6faddd71`). Partial results on #195 under other regularity conditions (pairwise lag ratios, sign patterns). The note explains how they differ from the cover-time ratio $T(r)/r$.
- Formal statements: [FormalConjectures/ErdosProblems/195.lean](https://github.com/google-deepmind/formal-conjectures/blob/2c24ebe7/FormalConjectures/ErdosProblems/195.lean) in google-deepmind/formal-conjectures. [Pull request #10583](https://github.com/google-deepmind/formal-conjectures/pull/10583) (merged 17 December 2026) links the Palomar entry [PALOMAR-2026-12-15-000018](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000018-v1.json), which for #195 formalises only the upper bounds $k \le 5$ and $k \le 4$. We make no priority claim for those.

Our search for earlier results on the same statistic ($\limsup T(r)/r$ for monotone 4-AP-free bijections) found none, in arXiv, Zenodo, GitHub, the formal-conjectures and Palomar records and the erdosproblems.com pages. That is a negative search result and cannot exclude unpublished or unindexed work.

About $2 + \sqrt{2}$: we found no bound on $\limsup T(r)/r$ beyond the pigeonhole bound 2 in the literature (see [Prior work](#prior-work)). The value $2 + \sqrt{2}$ is not a published barrier. It was an internal milestone of this work, and we state it only as a number we compare against.

## Changes in 1.1.0

The Lean bound increased from 6903/2000 to 36563/10000. The transfer theorem
`Erdos195.MultiScale.uncond_multiscale_rank_growth` handles F3a, AP4, Fork6
and Glue constraints. Its application uses two-dimensional potentials and an
exact certificate checked by the kernel. The axiom audit includes the transfer
theorem and both public forms of the new bound.

## Provenance of version 1.0.0

The repository was assembled from a private development repository. The Lean files, the note, the verifier and every file in `data/` except one come from one state of that repository (commit hashes omitted). The improved certificate `data/attempt_14_cert.json` (row 4) does not exist there. It comes from a later state of the same repository, where the file has git blob id `154522dc1358da3ab6e3474e0fa98b27c30c3537` and SHA-256 `a68b099459c6ee4feaa2ffcb3c044f6d60865210603cb3289bfa6806cbbd8a71` (also listed in `data/SHA256SUMS`). For version 1.0.0 the Lean files changed only in comments, the verifier only in file paths and comments, and the note as described below.

## Companion note

`paper/erdos195_rank_growth.tex` and `.pdf` (bibliography `paper/erdos195_references.bib`): the proofs of the version 1.0.0 Lean results in prose, the transfer theorem (Section 6), the cut families (Section 7), the certificate accounting (Section 8) and the relaxation diagnostics (Section 9). For version 1.0.0 only wording was changed: the author line, subtitle and footer, file paths, the description of the verification scripts, the wording about which parts are machine-checked (Section 7 now says which pointwise lemmas have Lean proofs), a scope paragraph on vacuity, on the meaning of "unconditional" and on $2 + \sqrt{2}$, the removal of one upward-rounded decimal that was labelled as rounding, and three bibliography DOIs. The mathematics, Theorem 2 and the lower bounds are unchanged.

The note describes version 1.0.0: its subtitle and Theorem 1 state the Lean bound $6903/2000 = 3.4515$ of that version. Version 1.1.0 proves $36563/10000 = 3.6563$ in Lean. The note was not updated for version 1.1.0 and says so in a scope paragraph.

## Repository layout

| Path | Content |
|---|---|
| `Erdos195.lean` | Root module |
| `Erdos195/Definitions.lean` | `HasMonotoneAP`, `Erdos195Set` (copied from formal-conjectures, see above) |
| `Erdos195/Bounds.lean` | `T_Z`, the statement `erdos_195_rank_growth_ge_stmt`, the pigeonhole bound, upstream variant statements |
| `Erdos195/PointwiseLemmas.lean` | Finite pointwise lemmas that force monotone 4-term progressions |
| `Erdos195/RankGrowth.lean` | Credit telescoping, shifted harmonic averaging, the dual certificate checker and `uncondCertR5` |
| `Erdos195/MultiScale.lean` | Multiscale certificate checks and transfer theorem |
| `Erdos195/MultiScaleCertificate.lean` | Exact certificate for 36563/10000 and its kernel checks |
| `Erdos195/MainTheorem.lean` | Public theorems |
| `Audit.lean` | `#print axioms` for the audited declarations |
| `scripts/verify_195_bank.py` | Exact rational certificate verifier (Python standard library only) |
| `data/` | The certificates and diagnostics read by the verifier, with `data/SHA256SUMS` |
| `paper/` | Companion note |
| `verify.sh` | End-to-end check |

## How to verify

Requirements: [elan](https://lean-lang.org/install/) (it installs Lean `v4.34.1` from `lean-toolchain`), `git`, and Python 3.9 or later. The data files total about 130 MB.

```sh
git clone https://github.com/rolottr/erdos-195-rank-growth.git
cd erdos-195-rank-growth
lake exe cache get   # download the prebuilt Mathlib for the pinned version
./verify.sh
```

`verify.sh` runs `lake exe cache get` itself when Mathlib is missing. It then:

1. scans every Lean source for `sorry`, `admit`, `native_decide`, `unsafe`, `axiom` declarations, `implemented_by` and `extern`, outside comments,
2. runs `lake build` and fails on any error or warning,
3. runs `lake env lean Audit.lean`, prints the axioms of the headline theorems and fails unless every audited declaration uses only `propext`, `Classical.choice` and `Quot.sound`,
4. replays the improved certificate `data/attempt_14_cert.json` (row 4) in exact rational arithmetic and checks the value 3.7537326836 and the row families (about 50 seconds),
5. runs the verifier self-test: the certificates for 3.7386, 3.7183 and 3.7129, the Lean certificate `uncondCertR5` read from `Erdos195/RankGrowth.lean`, the Section 9 diagnostics and 17 planted negative controls (about 70 seconds; `./verify.sh --quick` skips this step),
6. checks `data/SHA256SUMS` and that the note is present,

and prints `VERIFY_OK` as its last line when everything passes. For build planning, validation of the combined multiscale proof and certificate took about 100 seconds and about 9 GB of RAM with prebuilt Mathlib. In this release the transfer proof and concrete certificate compile as separate modules. Times vary by machine.

A single certificate can be replayed on its own with `python3 scripts/verify_195_bank.py --cert data/<file>.json`. To rebuild the note: `tectonic paper/erdos195_rank_growth.tex`.

## Provenance and AI assistance

Authored and maintained by Nicolas Fernando Martini (nmartini.dev@gmail.com). The proofs, the Lean formalisation, the certificates, the verifier and the note were produced with AI assistance (Gemini 4 Neon and Codex GPT-6.3 Astra). Claude Opus 5.5 assembled this repository from the development tree and adjusted the note's metadata, paths and wording. The results in the Lean table are machine-checked by the Lean 4 kernel with standard axioms only. Everything else is a proof on paper together with exact-arithmetic replays of stored certificates, reviewed by AI reviewers from more than one model family and not by a human referee.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE).
