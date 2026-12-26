# Continuation Prompt — Erdős Problem #195 (Monotone 4-AP-Free Permutations of $\mathbb{Z}$)

> **Status as of 2026-12-23:** Erdős Problem #195 (largest $k \in \{3, 4\}$ forced as a monotone $k$-term arithmetic progression in every one-sided bijection $f : \mathbb{N} \to \mathbb{Z}$) remains **open** on `erdosproblems.ai`, `lefttosolve.com`, and `erdosproblemaday.com`. No public work beats the verified rank-growth lower bounds on $\limsup_{r \to \infty} T(r)/r$ in this repository.

Copy-paste the brief below to launch a fresh research or Lean formalization session on Erdős #195.

---

## Context & Verified Baseline

We study one-sided bijections $f : \mathbb{N} \simeq \mathbb{Z}$ avoiding monotone 4-term arithmetic progressions (`¬ HasMonotoneAP f 4`), with symmetric cover-time radius $T(r) := \max_{|z| \le r} f^{-1}(z) \ge 2r$. (If the answer to Erdős #195 is $4$, no such bijection exists and all rank-growth lower bounds hold vacuously.)

### Verified Epistemic Tiers (`rolottr/erdos-195-rank-growth` v1.2.0; since version 1.3.0 the two Lean tiers are also built on Lean and Mathlib `v4.37.0` with the module system, theorem for theorem)

| Tier | Bound on $\limsup_{r\to\infty} T(r)/r$ | Artifact / Theorem | Verification Status |
|---|---|---|---|
| **Tier 1 (Lean 4 kernel)** | $\ge 6903/2000 = 3.4515$ | `Erdos195.erdos_195_rank_growth_ge_6903_2000` (`v1.0.0`) | Pure-kernel Lean `v4.34.1` / Mathlib `v4.34.1`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`native_decide`. |
| **Tier 1 (Lean 4 kernel)** | $\ge 36563/10000 = 3.6563$ | `Erdos195.erdos_195_rank_growth_ge_36563_10000` (`v1.1.0`) | Pure-kernel Lean `v4.34.1` / Mathlib `v4.34.1`, multiscale finite-averaging transfer (`Erdos195.MultiScale.uncond_multiscale_rank_growth`) + 35-ratio `RatPot` kernel certificate. Independently verified on `erdosproblemaday.com/submission/mzs8b5` (2026-12-19). |
| **Tier 2a (Paper + Exact $\mathbb{Q}$ Cert)** | $> 3.7386045480$ | `data/cert_multiscale_b_r5.json` (79,794 rows, 45 anchors, 982 breakpoints; Theorem 2, `v1.1.0`) | Paper weak-$*$ transfer theorem (Theorem 6.1, repaired and AI-reviewed across multiple model families) + exact rational replay across 12 reviewed cut families (`Rect`, `Cell`, `AP4`, `AP`, `Fork6`, `Tri`, `Glue`, `Fork`, `TriLow`, `F3a`, `Back`, `Bridge`). Not machine-checked in Lean. |
| **Tier 2b (Paper + Dual Exact $\mathbb{Q}$ Cert)** | $> 3.7537326836$ | `data/attempt_14_cert.json` (132,991 rows, 60 anchors, 647 active surviving marginal breakpoints / 1,222 raw coordinates, **zero `Overlap` rows**; Theorem 3, `v1.2.0`) | Same 12 independently-reviewed Theorem 6.1 families as `3.7386`; exact lowest-terms rational (129-digit numerator and 128-digit denominator; downward 12-digit truncation `3.753732683640`; cell infimum on $(0, 3/5000)$ attained at the right endpoint $x = 3/5000$). Dual-verified by `scripts/verify_195_bank.py` and the independent LCM-scaled exact integer verifier `scripts/verify_195_lcm_exact.py`. Not machine-checked in Lean. |

### Honest Status of Lean Formalization Above `3.6563`

- Neither `3.7386` nor `3.7537326836` is currently proved in Lean 4.
- Attempting to formalize a 79k–133k row JSON certificate by string-parsing serialized records inside Lean hits massive decoder complexity without bridging cleanly to `T_Z`, `HasMonotoneAP`, and `limsup`.
- By contrast, the direct algebraic finite-averaging + `RatPot` framework in `Erdos195/MultiScale.lean` already proves `36563/10000 = 3.6563` unconditionally in Lean 4 (~100 s build time, 8 files / 10,355 lines total, zero string parsing). Extending `Erdos195/MultiScale.lean` is the cleanest path to stronger Lean bounds.

### Orthogonal Recent Prior Work (Checked 2026-12-23)

- Recent December 20–22 submissions on `erdosproblemaday.com/problem/195` are all partial and orthogonal to $\limsup T(r)/r$:
  - `vgyc36` (2026-12-20, Abraham Ledesma Márquez, `AbrahamCete/erdos-195-lean`, Zenodo `25447486`): Lean 4.34.1 ray reductions and structural obstructions.
  - `pvdzm4` (2026-12-20, Ignacio Rosales, `Iro007/erdos-problem-195`): structural theorems on 3-AP-free orders and Ho's safe-completion framework.
  - `6vttne` (2026-12-22, Lidia López Sanz, `llopez-s/erdos-195-finite-cuts`): finite packing inequality $t + \rho \ge r/2000$ via binary-tree recurrence (UNVERIFIED on tracker).
  - `mjg9ve` (2026-12-22, Javi Lopez, `Javilop/erdos-195-opposing-fans`): opposing demands on a single ray in listings of $\mathbb{Z}$ (UNVERIFIED on tracker).
- Palomar entry `PALOMAR-2026-12-15-000018` (`formal-conjectures` PR #10583) covers only the classical upper bounds $k \le 5$ and $k \le 4$.

---

## Why Rank-Growth LP Bounds Stall Near $3.75\text{--}4.0$

1. **Relaxation ceiling around $3.81$:** A 28-atom relaxation witness (`U14 ≈ 3.81275`) satisfies the full Attempt 14 finite pool plus continuous 1-D tests (`Overlap`, `Fan`, `End`, `End2`, `Path`, `ZeroE`, `F3a`, `Band4AP`, `r3Z`, `CoreZ`). Although still refuted by out-of-pool conditional `AP4`/`Fork6`/`Tri`/`TriLow` cuts, each successive marginal increment ($3.7386 \to 3.7481 \to 3.7537$) required growing the LP to 273,921 rows and 204,674 variables (132,991 active dual rows). Pure local pricing on 2-D/5-label boxes faces steep diminishing returns below $3.85\text{--}4.0$.
2. **Conceptual barrier vs. settling #195 (3 vs 4):** Even proving $\limsup_{r\to\infty} T(r)/r \ge 4$ (or $\limsup_{r\to\infty} T(r)/r = \infty$) does **not** refute existence of a monotone 4-AP-free bijection $\mathbb{N} \to \mathbb{Z}$, because bijections can have arbitrarily slow cover rates (finite 4-AP-free orders on $[-N, N]$ up to $N = 1500$ already exhibit peak $T(r)/r \approx 1.5\sqrt{N}$ and harmonic excess $E/\log N \approx 16\text{--}22$).
3. **Stationary-limit bottleneck:** Local finite-label cuts (`Cell` on $\le 5$ labels, `AP4`, `Fork6`) only constrain the scale-invariant limit law $\Prob$ on $[0, 1]^{\mathbb{Q}}$ from Theorem 6.1. If there exists ANY scale-invariant distribution on $(X_a, \tau_{a,b})$ satisfying Theorem 6.1's axioms with finite $\E[X_1^{-1}] < \infty$, then NO finite collection of valid inequalities on $\Prob$ can push the lower bound past $2\E[X_1^{-1}]$. Deciding whether a scale-invariant 4-AP-free random order with finite $\E[X_1^{-1}]$ exists is the true mathematical bottleneck behind breaking past $4$ toward $\infty$.

---

## Concrete Next Directions

### Track 1 (Formalization): Palomar `v4.37.0` Port of `3.6563` — done in version 1.3.0 (port, `Challenge`/`Solution`, `comparator.json`, `formalization.yaml`, comparator and second-kernel dry runs); the registry submission itself is a human step
- Done in version 1.3.0: the eight proof modules and the 22 compared theorems on Lean `v4.37.0` with `module` headers, `Challenge.lean` (22 statements with `sorry` over the copied definitions) / `Solution.lean` / `comparator.json`, `formalization.yaml`, `lake comparator`, and the second-kernel (`con-ron` / `nanoda`) dry run; the mathematics is that of versions 1.0.0 and 1.1.0. What remains is the human step: push, preflight, submission and registration.

### Track 2 (Lean Strengthening): Direct Algebraic Multiscale Bridge Above `3.6563`
- Extend `Erdos195/MultiScale.lean`'s finite-averaging + `RatPot` kernel checker to support `Tri`/`TriLow`/`Bridge` (2-D pair-grid inequalities, avoiding higher-order tensors first to see if 2-D cuts alone cross `3.70+` in Lean) and eventually sparse 3–5-label `Cell` cancellation for `3.7386` / `3.7537`.

### Track 3 (Breaking Past $4.0$ / Proving $\limsup T(r)/r = \infty$)
- **Upper bound on the LP paradigm:** Try to construct an explicit scale-invariant (or dyadically periodic) 4-AP-free random order on $\mathbb{Q}$ with finite $\E[X_1^{-1}] = C/2 < \infty$; any such model proves a hard ceiling $C$ for the entire Theorem 6.1 stationary-LP method.
- **Lower bound past 4:** Seek global density-increment / Szemerédi-style or entropy/martingale arguments on the order $\prec$ of Theorem 6.1 showing that $\{a \in \mathbb{Q} : X_a > \varepsilon\}$ cannot retain positive density without forcing a monotone 4-AP.

### Track 4 (Attacking Erdős #195 Directly: 3 vs 4)
- **For answer $4$ (no avoiding bijection):** Study non-stationary forcing across dyadic scales, combining opposing-ray / finite-prefix forcing with the cover-time lag lower bound ($\limsup T(r)/r \ge 3.7537326836$).
- **For answer $3$ (constructing an avoiding bijection):** Any avoiding bijection $\mathbb{N} \to \mathbb{Z}$ must satisfy $\limsup_{r \to \infty} T(r)/r \ge 3.7537326836$ (and finite experiments up to $N = 1500$ suggest $T(r)/r \sim \sqrt{N}$). Focus on strongly superlinear / nested-block or multi-base valuation-interleaving constructions rather than linear-lag templates.
