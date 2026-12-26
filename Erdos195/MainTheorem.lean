module

public import Erdos195.Bounds
public import Erdos195.PointwiseLemmas
public import Erdos195.RankGrowth
public import Erdos195.MultiScaleCertificate

/-!
# Main Theorems — Erdős Problem #195 (One-Sided Monotone 4-AP Rank Growth)

Pure-kernel Lean 4 aggregation module (`0 sorry`, `0 admit`, `0 native_decide`, axioms strictly
within `[propext, Classical.choice, Quot.sound]`). The theorems of this module carry the backing
names `*_thm`; the public theorem names with the `Challenge.lean` statements are declared in
`Solution.lean` (version 1.3.0, the module-system port).

**Scope:** All theorems here concern **one-sided bijections `f : ℕ ≃ ℤ`** avoiding monotone
4-term arithmetic progressions (`¬ HasMonotoneAP f 4`), matching `Erdos195/Definitions.lean`
and `google-deepmind/formal-conjectures`. They are unconditional in the sense that they assume nothing about `f`
beyond avoiding monotone 4-APs (zero `DensityHyp` or weak-* limit assumptions). The class of such
`f` is not known to be non-empty: if it is empty (answer 4), the theorems hold vacuously
(`erdos_195_rank_growth_of_four_eq_sSup`).
- `Erdos195.erdos_195_rank_growth_ge_36563_10000` and its extended-real companion give
  the multiscale bound `36563/10000 = 3.6563`.
- `Erdos195.erdos_195_rank_growth_ge_three`: elementary standalone `limsup T_Z(f, r)/r ≥ 3`.
- `Erdos195.erdos_195_rank_growth_ge_6903_2000`: unconditional pure-kernel dual-certificate
  theorem `limsup T_Z(f, r)/r ≥ 6903/2000 = 3.4515 > 2 + √2`.
- `Erdos195.erdos_195_rank_growth_ge_certZ_uncond` and
  `Erdos195.erdos_195_rank_growth_ge_baseline_uncond`: unconditional rational corollaries
  (`1299609247/379356250` and `3422028512/1000000000`).
- `Erdos195.erdos_195_ereal_limsup_ge_6903_2000` and
  `Erdos195.erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond`: direct `EReal` `Filter.limsup`
  bounds (`≥ 6903/2000` and `> 2 + √2`).

These theorems do **not** claim to settle whether a monotone-4-AP-avoiding bijection `ℕ ≃ ℤ`
exists (`sSup Erdos195Set = 3` vs `4`) or the two-sided `ℤ ≃ ℤ` variant. The two upstream
variants `erdos_195.variants.leq_4_bound` and `erdos_195.variants.leq_5_bound` (upper bounds on
an `sSup` stated without `BddAbove`) are not among the compared theorems; see the module
documentation of `Erdos195/Bounds.lean`.
-/

@[expose] public section

namespace Erdos195

open Filter

/-- Unconditional elementary rank-growth lower bound `limsup T_Z(f, r)/r ≥ 3`. -/
theorem erdos_195_rank_growth_ge_three_thm : erdos_195_rank_growth_ge_stmt 3 :=
  RankGrowth.erdos_195_rank_growth_ge_three_thm

/-- Direct `EReal` `Filter.limsup` corollary `≥ 3` (unconditional). -/
theorem erdos_195_ereal_limsup_ge_three_thm (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((3 : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  RankGrowth.erdos_195_ereal_limsup_ge_three_thm f hf

/-- Single-scale certificate bound for bijections avoiding monotone four-term progressions. -/
theorem erdos_195_rank_growth_ge_6903_2000_thm : erdos_195_rank_growth_ge_stmt (6903 / 2000) :=
  RankGrowth.erdos_195_rank_growth_ge_6903_2000_thm

/-- Unconditional rational corollary `≥ 1299609247 / 379356250`. -/
theorem erdos_195_rank_growth_ge_certZ_uncond_thm :
    erdos_195_rank_growth_ge_stmt (1299609247 / 379356250) :=
  RankGrowth.erdos_195_rank_growth_ge_certZ_uncond_thm

/-- Unconditional rational corollary `≥ 3422028512 / 1000000000`. -/
theorem erdos_195_rank_growth_ge_baseline_uncond_thm :
    erdos_195_rank_growth_ge_stmt (3422028512 / 1000000000) :=
  RankGrowth.erdos_195_rank_growth_ge_baseline_uncond_thm

/-- Direct `EReal` `Filter.limsup` lower bound `≥ 6903 / 2000` (unconditional). -/
theorem erdos_195_ereal_limsup_ge_6903_2000_thm (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((6903 / 2000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  RankGrowth.erdos_195_ereal_limsup_ge_6903_2000_thm f hf

/-- The single-scale bound exceeds `2 + √2` in the extended reals. -/
theorem erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond_thm (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((2 + Real.sqrt 2 : ℝ) : EReal) <
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  RankGrowth.erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond_thm f hf

/-- Multiscale certificate bound for bijections avoiding monotone four-term progressions. -/
theorem erdos_195_rank_growth_ge_36563_10000_thm : erdos_195_rank_growth_ge_stmt (36563 / 10000) :=
  MultiScale.erdos_195_rank_growth_ge_36563_10000_thm

/-- Extended-real limsup form of the multiscale certificate bound. -/
theorem erdos_195_ereal_limsup_ge_36563_10000_thm (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((36563 / 10000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_rank_growth_implies_ereal_limsup_thm erdos_195_rank_growth_ge_36563_10000_thm f hf

end Erdos195

end
