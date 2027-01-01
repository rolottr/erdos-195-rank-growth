# Erdős Problem #195: rank-growth lower bounds for monotone 4-AP-free permutations of ℤ

Version 1.3.1 — documentation, metadata, and preflight-workflow-only update on top of version 1.3.0 (`413a97a`) addressing the Palomar Registry editorial review of `v1.3.0` (1 January 2027); every `.lean` file, `comparator.json`, build file, certificate, and verification script is byte-identical to `v1.3.0` (see [Changes in 1.3.1](#changes-in-131) and [Changes in 1.3.0](#changes-in-130)). Preliminary: the Lean 4 (`v4.37.0`, module system) theorems are verified by the Lean kernel (and the `3.6563` bound was independently confirmed at `erdosproblemaday.com/submission/mzs8b5`); the v1.2.0 certificate promotion (`3.7537326836`) and dual exact-arithmetic verification cleared independent cross-family AI blind review (Grok 4.7); the `v1.3.0` port (`413a97a`) cleared two independent cross-family AI blind reviews on the initial candidate plus a blind v2 adversarial recheck (Gemini, 26 December 2026, no objection found) and Palomar mechanical verification (no human referee yet). The documentation, metadata, and workflow edits introduced in `v1.3.1` have not received an additional blind AI review.

A Lean 4 (`v4.37.0`) and Mathlib (`v4.37.0`) proof that every permutation of the integers without monotone 4-term arithmetic progressions, if one exists, satisfies $\limsup_{r\to\infty} T(r)/r \ge 36563/10000 = 3.6563$, where $T(r)$ is the last position at which an integer of $[-r, r]$ appears. A companion note proves on paper, with exact rational certificates replayed by two independent standard-library Python verifiers, the stronger bounds $3.7386045480$ (Theorem 2, version 1.1.0) and $3.7537326836$ (Theorem 3, version 1.2.0).

It is not known whether any bijection $\mathbb{N} \to \mathbb{Z}$ avoiding monotone 4-term progressions exists: that is exactly the open question of Problem #195. Every rank-growth lower bound here therefore has the form "if such a bijection exists, then its rank growth satisfies ...". If the answer to #195 is 4, that class is empty and all of the rank-growth bounds for avoiding bijections hold vacuously (Lean proves this: `erdos_195_rank_growth_of_four_eq_sSup`), whereas unconditional auxiliary theorems in the repository — such as the pointwise pigeonhole bound `two_mul_le_T_Z` ($T(r) \ge 2r$ for every bijection) and the structural characterisations of `HasMonotoneAP` and `Erdos195Set` — do not depend on that avoidance hypothesis. These results give no information on 3 versus 4. This is a partial result and does not solve Erdős Problem #195. Section [What is not claimed](#not-claimed) lists the limits.

## The problem

Let $f : \mathbb{N} \to \mathbb{Z}$ be a bijection (a listing $f(0), f(1), f(2), \dots$ of every integer exactly once). A monotone $k$-term arithmetic progression in $f$ is a choice of positions $i_1 < i_2 < \dots < i_k$ such that $f(i_1), \dots, f(i_k)$ is an arithmetic progression $a, a + d, \dots, a + (k-1)d$ with $d \ne 0$ (increasing or decreasing). Erdős Problem #195 ([erdosproblems.com/195](https://www.erdosproblems.com/195)) asks for the largest $k$ such that every such bijection contains a monotone $k$-term progression. Davis, Entringer, Graham and Simmons showed that $k \ge 3$, and Adenwalla built a bijection with no monotone 5-term progression, so the answer is 3 or 4. Which one is open.

Given Davis, Entringer, Graham and Simmons's classical theorem ($k \ge 3$, cited as background and not formalised here), the answer is 3 exactly when some bijection $f : \mathbb{N} \to \mathbb{Z}$ avoids monotone 4-term progressions. This repository studies such a hypothetical $f$. Write

$$T(r) = \max_{|z| \le r} f^{-1}(z),$$

the last position at which an integer of $[-r, r]$ appears. Since $[-r, r]$ has $2r + 1$ elements, $T(r) \ge 2r$ for every bijection. All results below are lower bounds on $\limsup_{r \to \infty} T(r)/r$ that hold for every bijection $f : \mathbb{N} \to \mathbb{Z}$ with no monotone 4-term progression. For every rational $q<3.6563$ (Lean), $q<3.7386045480$ (paper Theorem 2), or $q<3.7537326836$ (paper Theorem 3), there are arbitrarily large radii $r$ for which some integer in $[-r,r]$ first appears at position $q r$ or later.

An analogy: think of $f$ as a queue in which every integer must eventually be served. The bound says that any queue order avoiding monotone 4-term progressions must, again and again, keep some small integers waiting while it serves more than three times as many others.

The Lean definitions of `HasMonotoneAP`, `List.IsAPOfLength`, `List.IsAPOfLengthWith` and the set `Erdos195Set` in `Erdos195/Definitions.lean` are copies of those of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `2b49a08b6537b0b59830b21679f9c5a92c06981c` (files `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` and `FormalConjectures/ErdosProblems/195.lean`, byte-identical on the `main` branch at `9cc4999eb5fe9e94ca08e2d34ec19cae09e00fd1` when re-checked on 26 December 2026): the defining bodies are the same, the binders that upstream takes from its `variable` line are written out, and `Erdos195Set` is a name for the set that upstream writes inline. This is checked by comparing the text with verbatim copies of the two upstream files stored under `upstream/` (`scripts/verify_statements.py`, run by `verify.sh`), not by a Lean proof: this repository depends on Mathlib only. `Challenge.lean` repeats the same definitions and states the 22 compared theorems with `sorry`; `Solution.lean` proves them (see `comparator.json`).

The rank-growth statement itself is our own formulation. `T_Z` and `erdos_195_rank_growth_ge_stmt` (in `Erdos195/Bounds.lean`) do not occur in formal-conjectures, which states only the question for which $k$ every bijection has a monotone $k$-term progression, plus the solved bounds $k \le 5$ and $k \le 4$. The links to the upstream question are proved in Lean: `three_eq_sSup_erdos195Set_iff` shows `3 = sSup Erdos195Set` if and only if every bijection contains a monotone 3-term progression and some bijection avoids monotone 4-term progressions (combining the first conjunct with the cited Davis–Entringer–Graham–Simmons theorem, which is not formalised here, yields the existence-only reduction); `erdos_195_rank_growth_of_four_eq_sSup` shows that if `4 = sSup Erdos195Set` then the rank-growth statement holds vacuously for every $q$; and `sSup_le_three_of_not_rank_growth` shows that refuting the rank-growth statement for any $q$ yields the upper bound `sSup Erdos195Set ≤ 3` (which would give equality `= 3` only together with the cited classical lower bound $k \ge 3$).

## Results

The results come with different kinds of evidence, which are kept apart here and in the note. All four rows are statements about every bijection $f : \mathbb{N} \to \mathbb{Z}$ with no monotone 4-term progression. That class is not known to be non-empty, and if the answer to #195 is 4 it is empty and the rows hold vacuously.

| | Bound on $\limsup_{r\to\infty} T(r)/r$ | Evidence |
|---|---|---|
| 1 | Proved in Lean: $36563/10000 = 3.6563$ | `Erdos195.erdos_195_rank_growth_ge_36563_10000` (version 1.1.0), by multiscale transfer and an exact inline certificate, checked by the Lean 4 kernel with standard axioms only. |
| 2 | Proved in Lean: $6903/2000 = 3.4515$ | `Erdos195.erdos_195_rank_growth_ge_6903_2000` (version 1.0.0), checked by the Lean 4 kernel with standard axioms only. |
| 3 | $\ge q_{\mathrm{ms}} > 3.7386045480$ | Proved in the paper (Theorem 2, version 1.1.0), using the repaired weak-$*$ transfer theorem (Theorem 6.1, AI-reviewed across two model families) and `data/cert_multiscale_b_r5.json` (79,794 rows, 45 anchors, 12 reviewed families). Replayed in exact arithmetic; not machine-checked in Lean. |
| 4 | $\ge q_{14} > 3.7537326836$ | Proved in the paper (Theorem 3, new in version 1.2.0), using the exact same Theorem 6.1 weak-$*$ transfer and the exact same 12 reviewed families as row 3 (`data/attempt_14_cert.json`, 132,991 rows, 60 anchors, **zero `Overlap` rows**), dual-verified in exact arithmetic by two independent pure-stdlib verifiers (`scripts/verify_195_bank.py` and `scripts/verify_195_lcm_exact.py`) and cleared by cross-family blind review. Not machine-checked in Lean. |

The exact rational of row 3 is

```text
q_ms = 7437262842153345957963588113338108246755600264779471393112385760621122407933607403
     / 1989315196780864110939521175965592157918556084488918488513087897946576913732664600
     = 3.73860454803161...
```

and the exact lowest-terms rational of row 4 (129-digit numerator and 128-digit denominator; downward 12-digit truncation `3.753732683640`) is

```text
144962578382014872937803084581739976897210423248625236095123771723038419733134871587644265695255223917403371370139857118107921887
/ 38618247648208434426899640981157859705533589882282535544183535640215846967970344322365294214865293269861755701326558050919081180
= 3.75373268364081...
```

All decimals are downward truncations of the exact rational values.

### Lean statements for rows 1 and 2

Every theorem in this table is checked by the Lean 4 kernel and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by `scripts/lean_gate.py` in `verify.sh`: build, `leanchecker` kernel replay of every local module, and an out-of-band axiom audit; `lake comparator` then checks that `Challenge.lean` and `Solution.lean` state the same theorems, and `scripts/second_kernel.sh` replays the proofs with the independent kernels con-ron and nanoda). All names are in namespace `Erdos195`; the public theorems are declared in `Solution.lean`, and the proofs are the theorems with the backing names `*_thm` of the modules `Erdos195/`.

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

Row 4 (`data/attempt_14_cert.json`, promoted to Theorem 3 in version 1.2.0) uses strictly the 12 independently-reviewed inequality families `Rect` (105,269), `Cell` (24,837: 2,004 3-var, 3,339 4-var, 19,494 5-var), `AP4` (2,392), `AP` (218), `Fork6` (125), `Tri` (56), `Glue` (30), `Fork` (22), `TriLow` (17), `F3a` (15), `Back` (7), and `Bridge` (3) — the exact same 12 families as row 3 (`data/cert_multiscale_b_r5.json`), with **zero `Overlap`, `OverlapGen`, `Path`, or `ZeroE-ChainT1` rows**. The cell infimum on $(0, 3/5000)$ equals $q_{14}$ and is attained at the right endpoint $x = 3/5000$ (reported by both verifiers under the region label `open (0, 3/5000)`). Two completely independent pure-stdlib exact-arithmetic verifiers replay `data/attempt_14_cert.json`: `scripts/verify_195_bank.py` (reference `Fraction` checker) and `scripts/verify_195_lcm_exact.py` (independent LCM-scaled arbitrary-precision integer checker with a 265-digit common denominator, strict 12-family allowlist, and 9 planted negative controls). Both verifiers agree on the exact lowest-terms rational (129-digit numerator and 128-digit denominator), downward 10- and 12-digit truncations, anchor count (60), all 12 family counts, and worst region label (`open (0, 3/5000)`), while reported breakpoint counts differ (647 active surviving marginal breakpoints vs 1,222 raw coordinates because the reference sweep retains cancelled pair/tensor threshold coordinates). The v1.2.0 promotion and dual-verifier packet cleared independent cross-family AI blind review with no objection found; like row 3, Theorem 6.1 and this certificate replay are not machine-checked in Lean and have not undergone human peer review.

Two weaker certificates from Section 8 of the note are also shipped, because the verifier's self-test reads them: `data/attempt_9_cert.json` ($> 3.7129317255$) and `data/attempt_10_cert.json` ($> 3.7183312838$). Both are superseded by row 3. Each carries positive weight on one `Path` row, and the second also on one `ZeroE-ChainT1` row. Those two inequality families have not been independently reviewed, so these two values are not claimed.

### Not claimed

- Whether the answer to Erdős #195 is 3 or 4. In our judgement (an opinion, not a theorem) this method cannot decide it. The method assumes that a monotone 4-AP-free bijection exists and bounds how slowly it covers $[-r, r]$. Even an unbounded lower bound would only say that $\limsup T(r)/r = \infty$ for such a bijection, which is not a contradiction. A finite relaxation of the same cut families has an atomic solution of value about 3.81, so the current families cannot push the bound much past that (this ceiling was computed during development and is not re-verified here).
- Any bound above 3.6563 checked in Lean. The full transfer theorem of the paper (Theorem 6.1), the paper bound 3.7386 and the certificate value 3.7537 are not in Lean.
- Values found during development that are not exact or not fully checked, and are not shipped here: 3.5036 (its certificate contains floating-point numbers, so it is not an exact certificate); 3.7190 and 3.7280 (they rely on "OverlapFan" rows whose pointwise validity nobody has checked); 3.7481 (superseded by 3.7537, and it uses one `Path` row).
- The values 3.7430 and 3.7801 in Section 9 of the note. They are values of finite relaxations, used as diagnostics. They are not upper bounds for Erdős #195, nor for $\limsup T(r)/r$.
- Anything about bijections $\mathbb{Z} \to \mathbb{Z}$ (the two-sided variant).

## Prior work

These are the earlier and concurrent results that the note cites or that we found when searching for overlapping work. All live trackers (`erdosproblems.ai/problems/195`, `lefttosolve.com/api/problems?q=Erdos195`, `erdosproblemaday.com/problem/195`, `google-deepmind/formal-conjectures`, `BoltonBailey/formal-conjectures-ai-review`, Palomar Registry, GitHub, arXiv, Zenodo, and OEIS) were rechecked on **23 December 2026**; Erdős Problem #195 remains open across all trackers.

- P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number theory: van der Waerden's theorem and related topics*, Enseign. Math. (2) 25 (1979), 325–344 ([PDF](https://users.renyi.hu/~p_erdos/1979-07.pdf)), and the 1980 monograph of the same title ([PDF](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf)). Source of the problem.
- J. A. Davis, R. C. Entringer, R. L. Graham and G. J. Simmons, *On permutations containing no long arithmetic progressions*, Acta Arith. 34 (1977), 81–90, [doi:10.4064/aa-34-1-81-90](https://doi.org/10.4064/aa-34-1-81-90). Every permutation contains a monotone 3-term progression, so $k \ge 3$.
- J. Geneson, *Forbidden arithmetic progressions in permutations of subsets of the integers*, Discrete Math. 342 (2019), 1489–1491, [doi:10.1016/j.disc.2019.02.004](https://doi.org/10.1016/j.disc.2019.02.004). $k \le 5$.
- S. Adenwalla, *Avoiding monotone arithmetic progressions in permutations of integers*, Discrete Math. 347 (2024), 114183, [doi:10.1016/j.disc.2024.114183](https://doi.org/10.1016/j.disc.2024.114183), [arXiv:2211.04451](https://arxiv.org/abs/2211.04451). A bijection $\mathbb{N} \to \mathbb{Z}$ with no monotone 5-term progression, so $k \le 4$.
- J. Geneson, *Density bounds for permutations avoiding monotone arithmetic progressions*, [arXiv:2608.12604](https://arxiv.org/abs/2608.12604) (2026). Density version on $\mathbb{Z}$.
- W. Thompson, *Avoiding four-term progressions from finitely many starts*, [arXiv:2609.13350](https://arxiv.org/abs/2609.13350) (2026). Verified directly from Theorem 1: for every finite set $A \subset \mathbb{Z}$ and integer $n \ge 2$, constructs a bijection $p : \mathbb{N} \to \mathbb{Z}$ with $p(j) = 2^j - 1$ ($0 \le j < n$) that avoids only those monotone (ordered) 4-term arithmetic progressions $a, a+d, a+2d, a+3d$ ($d \ne 0$, in occurrence order) whose starting value $a$ lies in $A \cup \{2^j - 1 : 0 \le j < n\}$. Monotone 4-term progressions starting outside that finite set are not forbidden, and $p$ depends on $A$ and $n$, so this does not establish a fully 4-AP-free bijection or decide #195.
- B. S. Ho, *A 4AP-free permutation of the positive integers*, [arXiv:2609.12780](https://arxiv.org/abs/2609.12780) (2026). Settles the companion problem #196 on $\mathbb{N}$, which is a different problem.
- [Alex-lop/erdos-195-197-paper](https://github.com/Alex-lop/erdos-195-197-paper) (commit `9faf749f`) and [Roma-Shem/erdos-195-partial-results](https://github.com/Roma-Shem/erdos-195-partial-results) (commit `6faddd71`). Partial results on #195 under other regularity conditions (pairwise lag ratios, sign patterns). The note explains how they differ from the cover-time ratio $T(r)/r$.
- Formal statements: [FormalConjectures/ErdosProblems/195.lean](https://github.com/google-deepmind/formal-conjectures/blob/2b49a08b6537b0b59830b21679f9c5a92c06981c/FormalConjectures/ErdosProblems/195.lean) in google-deepmind/formal-conjectures. [Pull request #10583](https://github.com/google-deepmind/formal-conjectures/pull/10583) (merged 17 December 2026) links the Palomar entry [PALOMAR-2026-12-15-000018](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000018-v1.json), which for #195 formalises only the upper bounds $k \le 5$ and $k \le 4$. We make no priority claim for those.
- Recent orthogonal partial submissions on [erdosproblemaday.com/problem/195](https://erdosproblemaday.com/problem/195) (checked 23 and 26 December 2026; listed factually without judging correctness):
  - Abraham Ledesma Márquez ([submission `vgyc36`](https://erdosproblemaday.com/submission/vgyc36), 20 December 2026; [AbrahamCete/erdos-195-lean](https://github.com/AbrahamCete/erdos-195-lean), [doi:10.5281/zenodo.25447486](https://doi.org/10.5281/zenodo.25447486)): Lean 4.34.1 ray reductions and structural obstructions around #195.
  - Ignacio Rosales ([submission `pvdzm4`](https://erdosproblemaday.com/submission/pvdzm4), 20 December 2026; [Iro007/erdos-problem-195](https://github.com/Iro007/erdos-problem-195)): structural theorems on 3-AP-free orders and Ho's safe-completion framework.
  - Lidia López Sanz ([submission `6vttne`](https://erdosproblemaday.com/submission/6vttne), 22 December 2026; [llopez-s/erdos-195-finite-cuts](https://github.com/llopez-s/erdos-195-finite-cuts)): finite packing inequality $t + \rho \ge r/2000$ via binary-tree recurrence (marked `UNVERIFIED` on tracker).
  - Javi Lopez ([submission `mjg9ve`](https://erdosproblemaday.com/submission/mjg9ve), 22 December 2026; [Javilop/erdos-195-opposing-fans](https://github.com/Javilop/erdos-195-opposing-fans)): opposing demands on a single ray in listings of $\mathbb{Z}$ (marked `UNVERIFIED` on 23 December and `VERIFIED` on 24 December 2026, after the author added a Lean 4 proof of two of its theorems).
  - Tony Montero Canete ([submission `yfgd3e`](https://erdosproblemaday.com/submission/yfgd3e), 23 December 2026; [mocca95/erdos-195-inversions](https://github.com/mocca95/erdos-195-inversions)): large inversions in every ordering of $[-N, N]$, the number of ordered four-term progressions plus the number of pairs $y$ before $x$ with $|x| \ge \eta N$ and $|y| > \lambda |x|$ at least $c N^2$ for constants $\lambda > 131/26$ and $\eta, c > 0$ (marked `VERIFIED` on 24 December 2026 for the inversion theorem and the finite lemma behind it).
  - Josh Feingold ([submissions `2a55xr`, `8qc3x6`, `paqnjz`, `npbfr7`](https://erdosproblemaday.com/problem/195), 9–15 December 2026): SAT/DRAT obstructions for automatic orders.
  - Our own version 1.1.0 submission ([submission `mzs8b5`](https://erdosproblemaday.com/submission/mzs8b5), 18 December 2026) was marked `VERIFIED` for the Lean bound `3.6563` (noting `3.7386` was not reviewed there); our version 1.2.0 submission ([submission `3v5r6v`](https://erdosproblemaday.com/submission/3v5r6v), 23 December 2026) was marked `PARTIAL`: the review CI-audited the Lean bound, replayed the exact certificate for `3.7537326836` and did not read the paper transfer argument behind it.

Our searches of 23 December 2026 and of 26 December 2026 (the second before version 1.3.0, now including the two structured endpoints of [erdosledger.com](https://erdosledger.com/problems/195) for the problem) for earlier or competing public results on the same statistic ($\limsup_{r\to\infty} T(r)/r$ for arbitrary monotone 4-AP-free bijections) found none beating `3.6563` (Lean), `3.7386045480` (Theorem 2), or `3.7537326836` (Theorem 3) across `erdosproblems.ai`, `lefttosolve.com`, `erdosproblemaday.com`, `erdosledger.com`, arXiv, Zenodo, GitHub, `formal-conjectures`, `formal-conjectures-ai-review`, Palomar, and OEIS. That is a negative search result and cannot exclude unpublished or unindexed work. The status is open on every tracker; the ledger lists, as its only bound on `limsup T(r)/r`, this repository's own report of 17 December 2026 (the Lean bound 3.6563), and otherwise the classical upper bounds, a restricted-model report of 18 December 2026 (a one-sided construction avoiding odd-difference monotone 4-term progressions; [Foundation-0/math0](https://github.com/Foundation-0/math0/blob/7b261b221cfd857426f366f5b0f92d6c0fc107d6/studies/erdos-open-progress/erdos-195/README.md)), and two 2026 preprints of Geneson (the density version on subsets of ℤ, arXiv:2608.12604) and Thompson (bijections of ℤ avoiding only those monotone 4-term progressions whose starting value lies in a prescribed finite set $A \cup \{2^j - 1 : 0 \le j < n\}$, arXiv:2609.13350). None of these bounds `limsup T(r)/r`. Also listed by that search, orthogonal to the statistic of this repository: [mocca95/erdos-195-inversions](https://github.com/mocca95/erdos-195-inversions) and [Iro007/erdos-problem-195](https://github.com/Iro007/erdos-problem-195).

About $2 + \sqrt{2}$: we found no bound on $\limsup T(r)/r$ beyond the pigeonhole bound 2 in the literature (see [Prior work](#prior-work)). The value $2 + \sqrt{2}$ is not a published barrier. It was an internal milestone of this work, and we state it only as a number we compare against.

## Changes in 1.3.1

Documentation, metadata, and preflight-workflow-only update on top of `v1.3.0` (`413a97a`) addressing the Palomar Registry editorial review of `v1.3.0` (1 January 2027); every `.lean` file, `comparator.json`, build file, certificate, and verification script is byte-identical to `v1.3.0`:

- Verified William Thompson's Theorem 1 directly from [arXiv:2609.13350](https://arxiv.org/abs/2609.13350) and updated both `formalization.yaml` (via `scripts/gen_formalization.py`) and `README.md` so both state unambiguously that avoidance is restricted to monotone 4-term progressions whose starting value lies in $A \cup \{2^j - 1 : 0 \le j < n\}$ (progressions starting outside that finite set are not forbidden, and the bijection depends on $A$ and $n$).
- Reconciled the review record across the README opening, changelog, provenance section, and `formalization.yaml` (removing the stale "had no blind review when this version was prepared" and "the corrected text itself was not reviewed again" lines left in `v1.3.0`), explicitly distinguishing the blind-reviewed initial port candidate, the blind-v2-rechecked `v1.3.0` snapshot (`413a97a`), and these unreviewed `v1.3.1` documentation/metadata/workflow edits; clarified that the statement check's "non-vacuous" label referred only to well-typed definitions and unconditional structural statements and did not claim existence of a monotone 4-AP-free bijection.
- Tightened the `formalization.yaml` description (`project.description`), `sources[0].note`, `status.scope`, and `README.md` opening/problem text to specify where Davis, Entringer, Graham and Simmons (1977) supplies the classical $k \ge 3$ lower bound for `three_eq_sSup_erdos195Set_iff` and `sSup_le_three_of_not_rank_growth`, and to limit the vacuity remark to the rank-growth bounds for avoiding bijections rather than unconditional theorems such as `two_mul_le_T_Z`.
- Updated `CITATION.cff` (`version: 1.3.1`, date `2027-01-01`) and bumped `.github/workflows/palomar-preflight.yml` `request_id` to `pal195pref02`.

## Changes in 1.3.0

No theorem, definition or proof changed beyond what the port to Lean and Mathlib `v4.37.0` and to the module system needs. The v4.37.0 source is the v1.2.0 source plus exactly these edits of the Lean files:

1. a `module` header and `public import` lines in every file;
2. one `@[expose] public section` line with its closing `end` per file, and the `private` modifier removed from the helpers that public theorems use (a public theorem may not lean on a private helper under the module system);
3. the 22 compared theorems renamed to backing names `*_thm` in the proof modules, with the public names declared in `Solution.lean` (the one-time migration is `scripts/port_to_module_system.py`, run on a checkout of tag `v1.2.0`; the renaming is comment-aware and its result is checked by `scripts/verify_statements.py`);
4. one tactic line of the proof of `BMap.get_eq_of_getEq` in `Erdos195/MultiScale.lean`: the v4.37.0 linters report the leading `rfl` of `all_goals first | rfl | exact h | exact h.symm | simp at h` as unused and a trailing `rfl` as never executed; the line is now `all_goals first | exact h | exact h.symm | simp_all`. The compiled module is byte-identical to the one built with the old line under the same toolchain (same SHA-256 of `MultiScale.olean`), so this edit changes no proof term;
5. documentation comments: module docstrings mention `v4.37.0` and the new upstream commit; the docstrings of `Challenge.lean` and `Solution.lean` (generated files) and the module docstring of `Erdos195/Bounds.lean` were corrected after the reviews (the statement `erdos_195_rank_growth_ge_two` is `erdos_195_rank_growth_ge_stmt 2`, avoidance hypothesis included; the two `sSup` upper bounds rest on `BddAbove Erdos195Set`; the module documentation of `Erdos195/Bounds.lean` explains the upstream variants whose `sSup` has no `BddAbove`, formal-conjectures issue 11885);
6. in `Challenge.lean` and `Solution.lean` (generated by `scripts/gen_statements.py`), `open Filter` stands after the six statements of `Erdos195/Definitions.lean`, so that every statement is made in the open scope of the module that proves it; no statement changed.

After two independent reviews of 26 December 2026 (a proof-blind statement check and a blind adversarial review by sessions of another model family), which found no mathematical or kernel defect, this version also corrects documentation, metadata and scripts: an unexpanded date placeholder in `formalization.yaml`; duplicated passages, a broken anchor, a stray backtick and a stale upstream commit in this file; the tracker verdicts of two reader submissions; `LEAN_NUM_THREADS=1` pinned in `.github/workflows/verify.yml`; one `lake build` instead of two in `verify.sh`; and a negative control of `scripts/second_kernel.sh` that now asserts the reason of the rejection (`sorryAx`). No Lean theorem, definition or proof differs from the first tree of version 1.3.0.

Added: `Challenge.lean`, `Solution.lean` and `comparator.json` (22 compared theorems), generated by `scripts/gen_statements.py` from the proof modules and checked by `scripts/verify_statements.py`; `formalization.yaml` (format v0.4) generated by `scripts/gen_formalization.py` and validated against the live schema with 0 errors; verbatim copies of the two upstream files under `upstream/` with their SHA-256 in `NOTICE`; the Lean gate `scripts/lean_gate.py` with `scripts/lean/`; the second-kernel dry run `scripts/second_kernel.sh`; the workflows `verify.yml` (runs `verify.sh`) and `palomar-preflight.yml`; and the canonical `lake-manifest.json` written by `lake update` for Mathlib `v4.37.0`. Removed: `Audit.lean` and `ci.yml` (both replaced). `verify.sh` was rewritten around the statement checks, the Lean gate and the comparator.

The mathematics of the Lean development, the certificates, the verifiers and the note are those of version 1.2.0.

## Changes in 1.2.0

- Promoted `data/attempt_14_cert.json` ($q_{14} > 3.7537326836$, 132,991 rows, 60 anchors, strictly within the 12 independently-reviewed Theorem 6.1 families, zero `Overlap` rows) to **Theorem 3 (Tier 2b)** in the companion note and README after independent cross-family blind review cleared it with no objection found.
- Added a completely independent pure-stdlib LCM-scaled exact integer verifier (`scripts/verify_195_lcm_exact.py`, ~5 s runtime, 265-digit common denominator, strict 12-family allowlist, 9 planted negative controls + positive control) and wired it into `verify.sh` and GitHub Actions CI (`.github/workflows/ci.yml`).
- Added `CONTINUE_PROMPT.md` at the repository root summarizing verified tiers, why stationary LP rank-growth bounds stall near `3.75–4.0`, and concrete next tracks (Palomar `v4.37.0` port of `3.6563`, algebraic Lean strengthening, breaking past `4.0`, and attacking `3` vs `4`).
- Updated the prior-work section to 23 December 2026 (crediting recent orthogonal December 20–22 submissions on `erdosproblemaday.com/problem/195`). All Lean 4 (`v1.1.0`, `36563/10000 = 3.6563`) proofs and `data/cert_multiscale_b_r5.json` (`3.7386045480`) remain untouched.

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

The note now includes a version 1.2.0 update adding Theorem 3 (`attempt_14_cert.json`, $> 3.7537326836$), updating the Section 1 summary table to include both the version 1.1.0 Lean bound (`36563/10000`) and Theorem 3, crediting recent December 2026 orthogonal partial works, and documenting the second independent verifier (`scripts/verify_195_lcm_exact.py`). Sections 2–5 and 9 retain the version 1.0.0 exposition of `6903/2000` and relaxation diagnostics.

## Repository layout

| Path | Content |
|---|---|
| `Challenge.lean` | The 22 compared theorems stated with `sorry`, over the definitions copied from the proof modules; imports Mathlib only |
| `Solution.lean` | The 22 public theorems, each proved by the `*_thm` theorem of a proof module |
| `comparator.json` | The compared theorems and the permitted axioms for `lake comparator` |
| `formalization.yaml` | Metadata for formal-proof registries (format v0.4), generated by `scripts/gen_formalization.py` |
| `NOTICE`, `upstream/` | Third-party notice; verbatim copies of the two upstream files (not compiled) |
| `Erdos195.lean` | Root module |
| `Erdos195/Definitions.lean` | `HasMonotoneAP`, `Erdos195Set` (copied from formal-conjectures, see above) |
| `Erdos195/Bounds.lean` | `T_Z`, the statement `erdos_195_rank_growth_ge_stmt`, the pigeonhole bound, upstream variant statements |
| `Erdos195/PointwiseLemmas.lean` | Finite pointwise lemmas that force monotone 4-term progressions |
| `Erdos195/RankGrowth.lean` | Credit telescoping, shifted harmonic averaging, the dual certificate checker and `uncondCertR5` |
| `Erdos195/MultiScale.lean` | Multiscale certificate checks and transfer theorem |
| `Erdos195/MultiScaleCertificate.lean` | Exact certificate for 36563/10000 and its kernel checks |
| `Erdos195/MainTheorem.lean` | Theorems with the backing names `*_thm` |
| `scripts/gen_statements.py`, `scripts/verify_statements.py` | Generate and check `Challenge.lean`, `Solution.lean` and `comparator.json` |
| `scripts/gen_formalization.py` | Generate `formalization.yaml` |
| `scripts/port_to_module_system.py` | The one-time migration from the v1.2.0 tree (v4.34.1) to the module system |
| `scripts/lean_gate.py`, `scripts/leanlex.py`, `scripts/lean/` | The Lean gate: source scan, build, pinned packages, `leanchecker` kernel replay, out-of-band axiom audit |
| `scripts/second_kernel.sh` | Dry run of the independent kernels con-ron and nanoda |
| `scripts/verify_195_bank.py` | Reference exact rational certificate verifier (Python standard library only) |
| `scripts/verify_195_lcm_exact.py` | Independent LCM-scaled exact integer verifier for `attempt_14_cert.json` (~5 s, 9 planted negative controls) |
| `data/` | The certificates and diagnostics read by the verifiers, with `data/SHA256SUMS` |
| `paper/` | Companion note (`.tex`, `.pdf`, `.bib`) |
| `CONTINUE_PROMPT.md` | Continuation brief covering verified tiers, the `3.75–4.0` LP bottleneck, and next research/Lean tracks |
| `.github/workflows/verify.yml` | GitHub Actions CI running `verify.sh` |
| `.github/workflows/palomar-preflight.yml` | Advisory mechanical preflight of a formal-proof registry (run by a maintainer) |
| `verify.sh` | End-to-end check |

## How to verify

Requirements: [elan](https://lean-lang.org/install/) (it installs Lean `v4.37.0` from `lean-toolchain`), `git`, and Python 3.9 or later. The data files total about 130 MB.

```sh
git clone https://github.com/rolottr/erdos-195-rank-growth.git
cd erdos-195-rank-growth
lake exe cache get   # download the prebuilt Mathlib for the pinned version
./verify.sh
bash scripts/second_kernel.sh   # optional: the independent kernels con-ron and nanoda
```

`verify.sh` fetches the prebuilt Mathlib itself when it is missing. It then:

1. checks the text: the definitions of `Challenge.lean` are word for word those of the proof modules and of the stored upstream files; `Challenge.lean` and `Solution.lean` are what `scripts/gen_statements.py` writes; `formalization.yaml` is what `scripts/gen_formalization.py` writes; no `sorry`, `admit`, `native_decide` or axiom in the proof modules;
2. builds with `lake build` and fails on any error or on any warning other than the 22 `sorry` warnings of `Challenge.lean`;
3. elaborates `Challenge.lean` and requires exactly those 22 `sorry` warnings and nothing else;
4. runs the Lean gate `scripts/lean_gate.py`: `lake build`, the pinned packages, `leanchecker` replaying every declaration of the eight local modules behind `Solution.lean` in the kernel, and an axiom audit of the 22 compared theorems run outside the audited modules (axioms within `propext`, `Classical.choice` and `Quot.sound`);
5. runs `lake comparator --config comparator.json` on `Challenge` and `Solution`;
6. replays `data/attempt_14_cert.json` (Theorem 3, row 4) in exact arithmetic with `scripts/verify_195_bank.py` (about 30 seconds) and with the independent `scripts/verify_195_lcm_exact.py`, whose self-test (9 planted negative controls) runs first, confirming exact agreement on the lowest-terms rational bound (`3.7537326836`) and `overlap_rows = 0`;
7. runs `scripts/verify_195_bank.py --self-test`: the certificates for 3.7386, 3.7183 and 3.7129, the Lean certificate `uncondCertR5` read from `Erdos195/RankGrowth.lean`, the Section 9 diagnostics and 17 planted negative controls (about 70 seconds; `./verify.sh --quick` skips this step);
8. checks `data/SHA256SUMS` and that the note is present,

and prints `VERIFY_OK` as its last line when everything passes. `scripts/second_kernel.sh` exports the 22 compared theorems from `Challenge` and from `Solution` with `leanexport`, replays the Solution export with con-ron and nanoda, requires that con-ron justify every compared theorem by the solution and that nanoda report no typechecker error, and requires that nanoda reject the Challenge export, which rests on `sorryAx`, naming that axiom as the reason in its log.

For build planning, on the compute host used for version 1.3.0 (one thread, prebuilt Mathlib, Linux x86-64, host shared with other jobs) the clean `lake build` took about 3 minutes, `verify.sh` about 6 to 7 minutes and the second kernels about 4 minutes with their exports; the slowest module is `Erdos195/MultiScaleCertificate.lean` (about 100 s in `lake build`), and the peak resident set size of a module was about 4.5 GiB (`Erdos195/MultiScaleCertificate.lean`; a module that only imports Mathlib needs about 3.2 GiB under this toolchain on that host). The exact receipts of the gates on the tree of this version are kept in the blind-review packet of the development record. Times vary by machine.

A single certificate can be replayed on its own with `python3 -B -O scripts/verify_195_lcm_exact.py --cert data/attempt_14_cert.json` (~5 s) or `python3 -B -O scripts/verify_195_bank.py --cert data/<file>.json`. To rebuild the note: `tectonic paper/erdos195_rank_growth.tex`.

## Provenance and AI assistance

Authored and maintained by Nicolas Fernando Martini (nmartini.dev@gmail.com). The proofs, the Lean formalisation, the certificates, the verifiers and the note were produced with AI assistance (Gemini 4 Neon and Codex GPT-6.3 Astra). Claude Opus 5.5 assembled version 1.0.0 from the development tree, and Grok 4.7 performed the independent cross-family blind adversarial review of the version 1.2.0 `3.7537326836` certificate promotion and dual-verifier packet (verdict: no objection found after four local prose fixes). A GLM 5.4 session made the port to `v4.37.0` and the module system and prepared the registry files of version 1.3.0 (no mathematics was added; the one tactic-line edit of the port leaves the compiled module byte-identical). On 26 December 2026 two independent sessions of another model family (Gemini) reviewed the initial `v1.3.0` port candidate blind — a proof-blind statement check (which confirmed signature match and absence of degenerate side hypotheses such as unguarded `sSup` or `Nat.sub` underflow, without claiming existence of a monotone 4-AP-free bijection) and a blind adversarial review. Neither found a mathematical or kernel defect, and their requested documentation, metadata, workflow, and script corrections were incorporated into the published `v1.3.0` tree (`413a97a`, with zero changes to any Lean theorem statement, definition, or proof), which then cleared a blind adversarial recheck (v2, Gemini, 26 December 2026; verdict: no objection found) and Palomar mechanical verification (26 December 2026). Version 1.3.1 edits only `README.md`, `scripts/gen_formalization.py`, `formalization.yaml`, `CITATION.cff`, and `.github/workflows/palomar-preflight.yml` in response to the Palomar editorial review of `v1.3.0` (1 January 2027); those `v1.3.1` documentation/metadata/workflow edits themselves received no further blind AI review, while all Lean files and `comparator.json` remain byte-identical to `v1.3.0` (`413a97a`). The results in the Lean table are machine-checked by the Lean 4 kernel with standard axioms only. Everything else is a proof on paper together with exact-arithmetic replays of stored certificates, reviewed by AI reviewers across multiple model families and not by a human referee.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE).
