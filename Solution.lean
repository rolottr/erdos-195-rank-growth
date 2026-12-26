module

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
/-- The upstream list formulation of a monotone `k`-term progression and the direct-index formulation agree for every bijection `f : ℕ ≃ ℤ` and every `2 ≤ k`. -/
theorem hasMonotoneAP_iff_direct (f : ℕ ≃ ℤ) {k : ℕ} (hk : 2 ≤ k) :
    HasMonotoneAP f k ↔ HasMonotoneAP_direct f k :=
  hasMonotoneAP_iff_direct_thm f hk

/-- A permutation with a monotone `k₂`-term progression has a monotone `k₁`-term one for every `k₁ ≤ k₂`. -/
theorem hasMonotoneAP_mono_le {f : ℕ ≃ ℤ} {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂)
    (h2 : HasMonotoneAP f k₂) : HasMonotoneAP f k₁ :=
  hasMonotoneAP_mono_le_thm h12 h2

/-- One bijection without a monotone `(m + 1)`-term progression bounds `sSup Erdos195Set` by `m` (the set is nonempty and the bijection gives `BddAbove Erdos195Set`, so this is not a junk value). -/
theorem sSup_erdos195Set_le_of_avoiding {m : ℕ} (f : ℕ ≃ ℤ)
    (hf : ¬ HasMonotoneAP f (m + 1)) : sSup Erdos195Set ≤ m :=
  sSup_erdos195Set_le_of_avoiding_thm f hf

/-- For `1 ≤ m`, `m = sSup Erdos195Set` exactly when every bijection has a monotone `m`-term progression and some bijection has no monotone `(m + 1)`-term one. -/
theorem eq_sSup_erdos195Set_iff {m : ℕ} (hm : 1 ≤ m) :
    m = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f m) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f (m + 1)) :=
  eq_sSup_erdos195Set_iff_thm hm

/-- `3 = sSup Erdos195Set` exactly when every bijection has a monotone 3-term progression and some bijection has no monotone 4-term one. -/
theorem three_eq_sSup_erdos195Set_iff :
    3 = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f 3) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4) :=
  three_eq_sSup_erdos195Set_iff_thm

/-- `4 = sSup Erdos195Set` exactly when every bijection has a monotone 4-term progression and some bijection has no monotone 5-term one. -/
theorem four_eq_sSup_erdos195Set_iff :
    4 = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5) :=
  four_eq_sSup_erdos195Set_iff_thm

open Filter

/-- Pigeonhole: the `2r + 1` integers of `[-r, r]` occupy `2r + 1` distinct positions, so `2r ≤ T_Z f r`. -/
theorem two_mul_le_T_Z (f : ℕ ≃ ℤ) (r : ℕ) : 2 * r ≤ T_Z f r :=
  two_mul_le_T_Z_thm f r

/-- The rank-growth statement is monotone in the threshold: `q₁ ≤ q₂` and the statement for `q₂` give it for `q₁`. -/
theorem erdos_195_rank_growth_ge_mono {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂)
    (h : erdos_195_rank_growth_ge_stmt q₂) :
    erdos_195_rank_growth_ge_stmt q₁ :=
  erdos_195_rank_growth_ge_mono_thm hq h

/-- The pigeonhole bound `limsup T_Z(f, r)/r ≥ 2`, stated as `erdos_195_rank_growth_ge_stmt 2` (so for bijections with `¬ HasMonotoneAP f 4`); its proof rests on `two_mul_le_T_Z` and does not use that hypothesis. -/
theorem erdos_195_rank_growth_ge_two : erdos_195_rank_growth_ge_stmt 2 :=
  erdos_195_rank_growth_ge_two_thm

/-- The rank-growth statement, as a `Filter.Frequently` statement along `atTop`. -/
theorem erdos_195_rank_growth_ge_iff_frequently (q : ℚ) :
    erdos_195_rank_growth_ge_stmt q ↔
      ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
        ∀ ε : ℚ, 0 < ε → ∃ᶠ r : ℕ in atTop, 0 < r ∧ (q - ε) * (r : ℚ) ≤ (T_Z f r : ℚ) :=
  erdos_195_rank_growth_ge_iff_frequently_thm q

/-- The rational rank-growth statement implies the extended-real `Filter.limsup` bound `(q : ℝ) ≤ limsup (T_Z f r / r)`. -/
theorem erdos_195_rank_growth_implies_ereal_limsup {q : ℚ}
    (h : erdos_195_rank_growth_ge_stmt q) (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((q : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_rank_growth_implies_ereal_limsup_thm h f hf

/-- If `4 = sSup Erdos195Set`, every bijection has a monotone 4-term progression and the rank-growth statement holds for every `q` (vacuously). -/
theorem erdos_195_rank_growth_of_four_eq_sSup (h4 : 4 = sSup Erdos195Set) (q : ℚ) :
    erdos_195_rank_growth_ge_stmt q :=
  erdos_195_rank_growth_of_four_eq_sSup_thm h4 q

/-- Refuting the rank-growth statement for some `q` produces a bijection without a monotone 4-term progression, which gives `BddAbove Erdos195Set`, so `sSup Erdos195Set ≤ 3`. -/
theorem sSup_le_three_of_not_rank_growth {q : ℚ}
    (hnot : ¬ erdos_195_rank_growth_ge_stmt q) :
    sSup Erdos195Set ≤ 3 :=
  sSup_le_three_of_not_rank_growth_thm hnot

/-- Elementary bound: every bijection without a monotone 4-term progression has `limsup T_Z(f, r)/r ≥ 3`. -/
theorem erdos_195_rank_growth_ge_three : erdos_195_rank_growth_ge_stmt 3 :=
  erdos_195_rank_growth_ge_three_thm

/-- The bound `≥ 3` as an extended-real `Filter.limsup` statement. -/
theorem erdos_195_ereal_limsup_ge_three (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((3 : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_ereal_limsup_ge_three_thm f hf

/-- Single-scale dual certificate: every bijection without a monotone 4-term progression has `limsup T_Z(f, r)/r ≥ 6903/2000 = 3.4515`. -/
theorem erdos_195_rank_growth_ge_6903_2000 : erdos_195_rank_growth_ge_stmt (6903 / 2000) :=
  erdos_195_rank_growth_ge_6903_2000_thm

/-- Unconditional rational corollary `≥ 1299609247/379356250`. -/
theorem erdos_195_rank_growth_ge_certZ_uncond :
    erdos_195_rank_growth_ge_stmt (1299609247 / 379356250) :=
  erdos_195_rank_growth_ge_certZ_uncond_thm

/-- Unconditional rational corollary `≥ 3422028512/1000000000`. -/
theorem erdos_195_rank_growth_ge_baseline_uncond :
    erdos_195_rank_growth_ge_stmt (3422028512 / 1000000000) :=
  erdos_195_rank_growth_ge_baseline_uncond_thm

/-- The single-scale bound `≥ 6903/2000` as an extended-real `Filter.limsup` statement. -/
theorem erdos_195_ereal_limsup_ge_6903_2000 (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((6903 / 2000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_ereal_limsup_ge_6903_2000_thm f hf

/-- The single-scale bound exceeds `2 + √2`: `2 + √2 < limsup (T_Z f r / r)`. -/
theorem erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((2 + Real.sqrt 2 : ℝ) : EReal) <
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond_thm f hf

/-- Main theorem (multiscale dual certificate): every bijection `f : ℕ ≃ ℤ` without a monotone 4-term arithmetic progression has `limsup T_Z(f, r)/r ≥ 36563/10000 = 3.6563`. -/
theorem erdos_195_rank_growth_ge_36563_10000 : erdos_195_rank_growth_ge_stmt (36563 / 10000) :=
  erdos_195_rank_growth_ge_36563_10000_thm

/-- The main bound `≥ 36563/10000` as an extended-real `Filter.limsup` statement. -/
theorem erdos_195_ereal_limsup_ge_36563_10000 (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((36563 / 10000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_ereal_limsup_ge_36563_10000_thm f hf

end Erdos195

end
