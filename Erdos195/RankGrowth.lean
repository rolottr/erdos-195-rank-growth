import Erdos195.Bounds
import Erdos195.PointwiseLemmas

/-!
# Erdős #195 — Unconditional Pure-Kernel Rank-Growth Theorem (`6903/2000 = 3.4515 > 2 + √2`)

Direct pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) importing `Erdos195.Bounds`
and `Erdos195.PointwiseLemmas`.

**Scope note:** All theorems in this module concern one-sided bijections `f : ℕ ≃ ℤ` avoiding
monotone 4-term arithmetic progressions (`¬ HasMonotoneAP f 4`). They assume nothing about `f`
beyond avoiding monotone 4-APs (zero `DensityHyp` or weak-* limit hypotheses). The class of such
`f` is not known to be non-empty (if it is empty, the theorems hold vacuously). They establish:
1. **`erdos_195_rank_growth_ge_6903_2000 : erdos_195_rank_growth_ge_stmt (6903 / 2000)`** (`= 3.4515`):
   proved directly from `¬ HasMonotoneAP f 4` via:
   - universal shifted harmonic averaging (`harmonic_scale_shift_Zbox`, exact `2L` boundary error),
   - exact strict-slack `F3a_strict` 4-AP exclusion (`harmonic_bound_F3a`, `23` rows),
   - exact all-paid `ChainT1` odd-cycle frustration (`harmonic_bound_ChainT1`, `5` cycles, testing
     both powers `(m/n)^k` and `(m/n)^(k+1)`),
   - pure-`Nat` kernel dual certificate checker `checkFastCert` (`uncondCertR5_valid := rfl`,
     `uncondCertR5_fast_ok := rfl`, `28` constraints, `71` positive breakpoints, `D = 2000`, `VNum = 12479`),
   - exact credit telescoping (`credit_telescoping`) and `log_add_one_le_harmonic`.
2. **`erdos_195_rank_growth_ge_certZ_uncond : erdos_195_rank_growth_ge_stmt (1299609247 / 379356250)`**
   and **`erdos_195_rank_growth_ge_baseline_uncond : erdos_195_rank_growth_ge_stmt (3422028512 / 1000000000)`**:
   unconditional rational corollaries matching earlier conditional benchmarks.
3. **`erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond`**:
   strict unconditional `EReal` `Filter.limsup` lower bound `> 2 + √2`.
4. **`erdos_195_rank_growth_ge_three` & `erdos_195_ereal_limsup_ge_three`**:
   elementary standalone unconditional `q = 3` proof via residue-class `F1(1)` exclusion.
-/

namespace Erdos195.RankGrowth

open Filter
open Erdos195.Pointwise

/-! ## Part 1: Excess Cover Time `ERad` -/

/-- Excess cover time above pigeonhole: `ERad f r = T_Z f r - 2 * r`. -/
def ERad (f : ℕ ≃ ℤ) (r : ℕ) : ℕ := T_Z f r - 2 * r

/-! ## Part 2: Credit Telescoping on `Zbox N` -/

def Zbox (N : ℕ) : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun z => z ≠ 0)

theorem Zbox_succ (N : ℕ) :
    Zbox (N + 1) = insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Zbox N)) := by
  ext z
  simp only [Zbox, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  push_cast
  omega

theorem Zbox_weight (N : ℕ) :
    ∑ z ∈ Zbox N, (1 : ℝ) / (z.natAbs : ℝ) = 2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  induction N with
  | zero =>
    have h0 : Zbox 0 = ∅ := by
      ext z
      simp only [Zbox, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; push_cast at h1 h2; omega
    simp [h0]
  | succ N ih =>
    rw [Zbox_succ]
    have h1 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Zbox N) := by
      simp only [Finset.mem_insert, Zbox, Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : (-((N : ℤ) + 1)) ∉ Zbox N := by
      simp only [Zbox, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    have e1 : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    have e2 : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    rw [e1, e2]
    ring

theorem harm_Icc_eq (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

/-- Exact excess count bound at radius `r`: at most `ERad f r` integers `z` satisfy
`|z| > r` and `pRad f z ≤ r`. -/
theorem excess_card_le (f : ℕ ≃ ℤ) (N r : ℕ) :
    ((Zbox N).filter (fun z => r < z.natAbs ∧ pRad f z ≤ r)).card ≤ ERad f r := by
  let S := (Zbox N).filter (fun z => r < z.natAbs ∧ pRad f z ≤ r)
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hdisj : Disjoint S I := by
    rw [Finset.disjoint_left]
    intro z hzS hzI
    simp only [S, Finset.mem_filter] at hzS
    rw [Finset.mem_Icc] at hzI
    omega
  have hsub : (S ∪ I).image f.symm ⊆ Finset.range (T_Z f r + 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hz with hzS | hzI
    · simp only [S, Finset.mem_filter] at hzS
      exact Nat.lt_succ_of_le (pRad_le_iff.mp hzS.2.2)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := f.symm) hzI)
  have hcard : (S ∪ I).card ≤ T_Z f r + 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ f.symm.injective, Finset.card_range] at h1
    exact h1
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hI : I.card = 2 * r + 1 := by
    dsimp only [I]; rw [Int.card_Icc]; omega
  dsimp only [S] at hcard
  unfold ERad
  omega

/-- Telescoping identity on `1 / a - 1 / b`. -/
theorem inv_sub_eq_sum (a b : ℕ) (_ha : 1 ≤ a) (hab : a ≤ b) :
    (1 : ℝ) / (a : ℝ) - 1 / (b : ℝ) =
      ∑ r ∈ Finset.Ico a b, ((1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hka ih =>
    rw [Finset.sum_Ico_succ_top hka, ← ih]
    push_cast
    ring

/-- **Exact Credit Telescoping on `Zbox N`** (zero error). -/
theorem credit_telescoping (f : ℕ ≃ ℤ) (N : ℕ) :
    ∑ z ∈ Zbox N, ((1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ)) ≤
      ∑ r ∈ Finset.Icc 1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 := by
  have hrew : ∀ z ∈ Zbox N,
      ((1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ)) =
        ∑ r ∈ Finset.Icc 1 N,
          if max (pRad f z) 1 ≤ r ∧ r < z.natAbs
          then ((1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1)) else 0 := by
    intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hza : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz0
    have hzN : z.natAbs ≤ N := by
      have hm := (Finset.mem_filter.mp hz).1
      rw [Finset.mem_Icc] at hm; omega
    have hle : max (pRad f z) 1 ≤ z.natAbs := max_le (pRad_le_natAbs f z) hza
    rw [inv_sub_eq_sum _ _ (le_max_right _ _) hle]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext r
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro _ _; rfl
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_Icc] at hr
  have hr1 : 1 ≤ r := hr.1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hstep : (1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1) ≤ 1 / (r : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    rw [div_sub_div _ _ (ne_of_gt hrpos) (ne_of_gt h1)]
    rw [div_le_div_iff₀ (mul_pos hrpos h1) (sq_pos_of_pos hrpos)]
    nlinarith
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Zbox N).filter (fun z => max (pRad f z) 1 ≤ r ∧ r < z.natAbs) =
      (Zbox N).filter (fun z => r < z.natAbs ∧ pRad f z ≤ r) := by
    ext z
    simp only [Finset.mem_filter, max_le_iff]
    constructor
    · rintro ⟨hz, ⟨hp, _⟩, hlt⟩; exact ⟨hz, hlt, hp⟩
    · rintro ⟨hz, hlt, hp⟩; exact ⟨hz, ⟨hp, hr1⟩, hlt⟩
  rw [hfilt]
  have hcard : (((Zbox N).filter (fun z => r < z.natAbs ∧ pRad f z ≤ r)).card : ℝ) ≤ (ERad f r : ℝ) := by
    exact_mod_cast excess_card_le f N r
  have hnn : 0 ≤ (1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    rw [sub_nonneg, one_div_le_one_div h1 hrpos]; linarith
  calc (((Zbox N).filter (fun z => r < z.natAbs ∧ pRad f z ≤ r)).card : ℝ) *
        ((1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1))
      ≤ (ERad f r : ℝ) * ((1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcard hnn
    _ ≤ (ERad f r : ℝ) * (1 / (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    _ = (ERad f r : ℝ) / (r : ℝ) ^ 2 := by ring

/-! ## Part 3: Unconditional Residue-Class `F1(1)` Exclusion & Finite Harmonic Averaging -/

noncomputable def xZ (f : ℕ ≃ ℤ) (z : ℤ) : ℝ :=
  ((max (pRad f z) 1 : ℕ) : ℝ) / (z.natAbs : ℝ)

noncomputable def indHalf (f : ℕ ≃ ℤ) (z : ℤ) : ℝ := by
  classical
  exact if (1 : ℝ) / 2 < xZ f z then 1 else 0

noncomputable def indTwoThirds (f : ℕ ≃ ℤ) (z : ℤ) : ℝ := by
  classical
  exact if (2 : ℝ) / 3 < xZ f z then 1 else 0

/-- 3-line pointwise dual lower bound for `q = 3`:
`2 ≤ 2*(1/x - 1) + 1_{x > 1/2} + 1_{x > 2/3}` for every `x ∈ (0, 1]`. -/
theorem dual_three_pointwise (f : ℕ ≃ ℤ) {z : ℤ} (hz : z ≠ 0) :
    (2 : ℝ) ≤ 2 * (1 / xZ f z - 1) + indHalf f z + indTwoThirds f z := by
  classical
  unfold indHalf indTwoThirds
  have hxpos : 0 < xZ f z := by
    unfold xZ
    have h1 : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz
    have h2 : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    positivity
  have hxle : xZ f z ≤ 1 := by
    unfold xZ
    have h1 : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz
    rw [div_le_one h1]
    exact_mod_cast max_le (pRad_le_natAbs f z) (Int.natAbs_pos.mpr hz)
  by_cases h1 : (1 : ℝ) / 2 < xZ f z
  · by_cases h2 : (2 : ℝ) / 3 < xZ f z
    · simp only [h1, h2, ↓reduceIte]
      have : (1 : ℝ) ≤ 1 / xZ f z := (le_div_iff₀ hxpos).mpr (by linarith)
      linarith
    · simp only [h1, h2, ↓reduceIte]
      push Not at h2
      have : (3 : ℝ) / 2 ≤ 1 / xZ f z := (le_div_iff₀ hxpos).mpr (by linarith)
      linarith
  · have h2 : ¬ ((2 : ℝ) / 3 < xZ f z) := by linarith
    simp only [h1, h2, ↓reduceIte]
    push Not at h1
    have : (2 : ℝ) ≤ 1 / xZ f z := (le_div_iff₀ hxpos).mpr (by linarith)
    linarith

/-- Exact residue-class `F1(1)` 4-AP exclusion on BOTH signs (`+` and `-`) for all `r < 6`
and all `m > M₀(f)`: ZERO threshold slack needed because `2*(m-r) ≤ 2m-r` and `3*(2m-r) ≤ 2*(3m-r)`! -/
theorem exists_F1_cutoff (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      (∀ m : ℕ, M₀ < m → ∀ r : ℕ, r < 6 →
        indHalf f ((2 * m - r : ℕ) : ℤ) + indTwoThirds f ((3 * m - r : ℕ) : ℤ) ≤ 1) ∧
      (∀ m : ℕ, M₀ < m → ∀ r : ℕ, r < 6 →
        indHalf f (-((2 * m - r : ℕ) : ℤ)) + indTwoThirds f (-((3 * m - r : ℕ) : ℤ)) ≤ 1) := by
  classical
  let K : ℕ := (Finset.Icc (-5 : ℤ) 5).sup f.symm
  let B : ℕ := (Finset.range (K + 1)).sup (fun k => (f k).natAbs)
  refine ⟨B + 10, by omega, ?_, ?_⟩
  · -- Positive side: 4-AP `(-r, m - r, 2m - r, 3m - r)` with step `+m`
    intro m hm r hr
    unfold indHalf indTwoThirds
    by_cases hA : (1 : ℝ) / 2 < xZ f ((2 * m - r : ℕ) : ℤ)
    · by_cases hB : (2 : ℝ) / 3 < xZ f ((3 * m - r : ℕ) : ℤ)
      · exfalso
        have ha : (-(r : ℤ)) ∈ Finset.Icc (-5 : ℤ) 5 := by rw [Finset.mem_Icc]; omega
        have hsym0 : f.symm (-(r : ℤ)) ≤ K := Finset.le_sup (f := f.symm) ha
        have h01 : f.symm (-(r : ℤ)) < f.symm (-(r : ℤ) + (m : ℤ)) := by
          by_contra hle
          push Not at hle
          have hmem : f.symm (-(r : ℤ) + (m : ℤ)) ∈ Finset.range (K + 1) := by
            rw [Finset.mem_range]; omega
          have hsup := Finset.le_sup (f := fun k => (f k).natAbs) hmem
          simp only [Equiv.apply_symm_apply] at hsup
          omega
        have h2m_pos : (0 : ℝ) < ((2 * m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - r)
        have h3m_pos : (0 : ℝ) < ((3 * m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * m - r)
        have hnat2 : (((2 * m - r : ℕ) : ℤ).natAbs : ℝ) = ((2 * m - r : ℕ) : ℝ) := by simp
        have hnat3 : (((3 * m - r : ℕ) : ℤ).natAbs : ℝ) = ((3 * m - r : ℕ) : ℝ) := by simp
        have hpA_gt : (2 * m - r : ℕ) < 2 * max (pRad f ((2 * m - r : ℕ) : ℤ)) 1 := by
          unfold xZ at hA
          rw [hnat2, div_lt_div_iff₀ (by norm_num) h2m_pos] at hA
          exact_mod_cast (by linarith : ((2 * m - r : ℕ) : ℝ) < 2 * ((max (pRad f ((2 * m - r : ℕ) : ℤ)) 1 : ℕ) : ℝ))
        have hpA : m - r < pRad f ((2 * m - r : ℕ) : ℤ) := by omega
        have hpB_gt : 2 * (3 * m - r : ℕ) < 3 * max (pRad f ((3 * m - r : ℕ) : ℤ)) 1 := by
          unfold xZ at hB
          rw [hnat3, div_lt_div_iff₀ (by norm_num) h3m_pos] at hB
          exact_mod_cast (by linarith : 2 * ((3 * m - r : ℕ) : ℝ) < 3 * ((max (pRad f ((3 * m - r : ℕ) : ℤ)) 1 : ℕ) : ℝ))
        have hpB : 2 * m - r < pRad f ((3 * m - r : ℕ) : ℤ) := by omega
        have e1 : -(r : ℤ) + (m : ℤ) = ((m - r : ℕ) : ℤ) := by omega
        have e2 : -(r : ℤ) + 2 * (m : ℤ) = ((2 * m - r : ℕ) : ℤ) := by omega
        have e3 : -(r : ℤ) + 3 * (m : ℤ) = ((3 * m - r : ℕ) : ℤ) := by omega
        have h12 : pRad f (-(r : ℤ) + (m : ℤ)) < pRad f (-(r : ℤ) + 2 * (m : ℤ)) := by
          rw [e1, e2]
          have hle := pRad_le_natAbs f ((m - r : ℕ) : ℤ)
          simp only [Int.natAbs_natCast] at hle
          omega
        have h23 : pRad f (-(r : ℤ) + 2 * (m : ℤ)) < pRad f (-(r : ℤ) + 3 * (m : ℤ)) := by
          rw [e2, e3]
          have hle := pRad_le_natAbs f ((2 * m - r : ℕ) : ℤ)
          simp only [Int.natAbs_natCast] at hle
          omega
        exact hfree (hasMonotoneAP_four_of_symm_pRad_chain f (a := -(r : ℤ)) (d := (m : ℤ))
          (by omega) h01 h12 h23)
      · simp only [hA, hB, ↓reduceIte]; norm_num
    · by_cases hB : (2 : ℝ) / 3 < xZ f ((3 * m - r : ℕ) : ℤ) <;>
        (simp only [hA, hB, ↓reduceIte]; norm_num)
  · -- Negative side: 4-AP `(r, r - m, r - 2m, r - 3m)` with step `-m`
    intro m hm r hr
    unfold indHalf indTwoThirds
    by_cases hA : (1 : ℝ) / 2 < xZ f (-((2 * m - r : ℕ) : ℤ))
    · by_cases hB : (2 : ℝ) / 3 < xZ f (-((3 * m - r : ℕ) : ℤ))
      · exfalso
        have ha : (r : ℤ) ∈ Finset.Icc (-5 : ℤ) 5 := by rw [Finset.mem_Icc]; omega
        have hsym0 : f.symm (r : ℤ) ≤ K := Finset.le_sup (f := f.symm) ha
        have h01 : f.symm (r : ℤ) < f.symm ((r : ℤ) + (-(m : ℤ))) := by
          by_contra hle
          push Not at hle
          have hmem : f.symm ((r : ℤ) + (-(m : ℤ))) ∈ Finset.range (K + 1) := by
            rw [Finset.mem_range]; omega
          have hsup := Finset.le_sup (f := fun k => (f k).natAbs) hmem
          simp only [Equiv.apply_symm_apply] at hsup
          omega
        have h2m_pos : (0 : ℝ) < ((2 * m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - r)
        have h3m_pos : (0 : ℝ) < ((3 * m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * m - r)
        have hnat2 : ((-((2 * m - r : ℕ) : ℤ)).natAbs : ℝ) = ((2 * m - r : ℕ) : ℝ) := by simp
        have hnat3 : ((-((3 * m - r : ℕ) : ℤ)).natAbs : ℝ) = ((3 * m - r : ℕ) : ℝ) := by simp
        have hpA_gt : (2 * m - r : ℕ) < 2 * max (pRad f (-((2 * m - r : ℕ) : ℤ))) 1 := by
          unfold xZ at hA
          rw [hnat2, div_lt_div_iff₀ (by norm_num) h2m_pos] at hA
          exact_mod_cast (by linarith : ((2 * m - r : ℕ) : ℝ) < 2 * ((max (pRad f (-((2 * m - r : ℕ) : ℤ))) 1 : ℕ) : ℝ))
        have hpA : m - r < pRad f (-((2 * m - r : ℕ) : ℤ)) := by omega
        have hpB_gt : 2 * (3 * m - r : ℕ) < 3 * max (pRad f (-((3 * m - r : ℕ) : ℤ))) 1 := by
          unfold xZ at hB
          rw [hnat3, div_lt_div_iff₀ (by norm_num) h3m_pos] at hB
          exact_mod_cast (by linarith : 2 * ((3 * m - r : ℕ) : ℝ) < 3 * ((max (pRad f (-((3 * m - r : ℕ) : ℤ))) 1 : ℕ) : ℝ))
        have hpB : 2 * m - r < pRad f (-((3 * m - r : ℕ) : ℤ)) := by omega
        have e1 : (r : ℤ) + (-(m : ℤ)) = -((m - r : ℕ) : ℤ) := by omega
        have e2 : (r : ℤ) + 2 * (-(m : ℤ)) = -((2 * m - r : ℕ) : ℤ) := by omega
        have e3 : (r : ℤ) + 3 * (-(m : ℤ)) = -((3 * m - r : ℕ) : ℤ) := by omega
        have h12 : pRad f ((r : ℤ) + (-(m : ℤ))) < pRad f ((r : ℤ) + 2 * (-(m : ℤ))) := by
          rw [e1, e2]
          have hle := pRad_le_natAbs f (-((m - r : ℕ) : ℤ))
          simp only [Int.natAbs_neg, Int.natAbs_natCast] at hle
          omega
        have h23 : pRad f ((r : ℤ) + 2 * (-(m : ℤ))) < pRad f ((r : ℤ) + 3 * (-(m : ℤ))) := by
          rw [e2, e3]
          have hle := pRad_le_natAbs f (-((2 * m - r : ℕ) : ℤ))
          simp only [Int.natAbs_neg, Int.natAbs_natCast] at hle
          omega
        exact hfree (hasMonotoneAP_four_of_symm_pRad_chain f (a := (r : ℤ)) (d := -(m : ℤ))
          (by omega) h01 h12 h23)
      · simp only [hA, hB, ↓reduceIte]; norm_num
    · by_cases hB : (2 : ℝ) / 3 < xZ f (-((3 * m - r : ℕ) : ℤ)) <;>
        (simp only [hA, hB, ↓reduceIte]; norm_num)

/-- Elementary telescoping bound `∑_{k=2}^N 1/k² ≤ 1`. -/
theorem sum_inv_sq_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  have h1 : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 2 N, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    rw [div_sub_div _ _ (ne_of_gt hk1) (ne_of_gt hk0)]
    rw [div_le_div_iff₀ (sq_pos_of_pos hk0) (mul_pos hk1 hk0)]
    nlinarith
  have h2 : ∑ k ∈ Finset.Icc 2 N, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rcases lt_or_ge n 1 with hn | hn
      · have : n = 0 := by omega
        subst this
        simp
      · rw [Finset.sum_Icc_succ_top (by omega)]
        -- Direct telescoping induction via `1 - 1/N`!
        clear h1 ih
        have ht : ∀ m : ℕ, 1 ≤ m →
            ∑ k ∈ Finset.Icc 2 m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ j hj ihj =>
            rw [Finset.sum_Icc_succ_top (by omega), ihj]
            push_cast
            ring
        rw [← Finset.sum_Icc_succ_top (by omega), ht (n + 1) (by omega)]
        have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
  exact le_trans h1 h2

/-- Generic injective map sum comparison on finite sets. -/
theorem sum_le_sum_of_inj_map {s t : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ → ℝ}
    (hmaps : ∀ x ∈ s, f x ∈ t)
    (hinj : ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂)
    (hb_nn : ∀ y ∈ t, 0 ≤ b y)
    (hle : ∀ x ∈ s, a x ≤ b (f x)) :
    ∑ x ∈ s, a x ≤ ∑ y ∈ t, b y := by
  calc ∑ x ∈ s, a x
      ≤ ∑ x ∈ s, b (f x) := Finset.sum_le_sum hle
    _ = ∑ y ∈ s.image f, b y := (Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)).symm
    _ ≤ ∑ y ∈ t, b y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact hmaps x hx
        · intro y hy _; exact hb_nn y hy

/-- Residue-class sum lower bound for step `2` (`c ∈ {0, 1, 2}` covers every `k ∈ [3M₀+3, N]` once). -/
theorem sum_pair_two (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k)
    (M₀ N c : ℕ) (hM : 2 ≤ M₀) (hc : c ≤ 2) :
    ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * g k ≤
      ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5),
        (g (2 * m - 2 * c) + g (2 * m - (2 * c + 1))) / (m : ℝ) := by
  let S := Finset.Icc (3 * M₀ + 3) N
  let S₀ := S.filter (fun k => k % 2 = 0)
  let S₁ := S.filter (fun k => k % 2 ≠ 0)
  have hsplit : ∑ k ∈ S, ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * g k =
      (∑ k ∈ S₀, ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * g k) +
      (∑ k ∈ S₁, ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * g k) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k => k % 2 = 0) _).symm
  have hrhs : ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5),
        (g (2 * m - 2 * c) + g (2 * m - (2 * c + 1))) / (m : ℝ) =
      (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), g (2 * m - 2 * c) / (m : ℝ)) +
      (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), g (2 * m - (2 * c + 1)) / (m : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hsplit, hrhs]
  apply add_le_add
  · -- Even `k` maps via `k ↦ (k + 2*c)/2` into `Icc (M₀+1) (N+5)`
    apply sum_le_sum_of_inj_map (f := fun k => (k + 2 * c) / 2)
    · intro k hk
      simp only [S₀, S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [S₀, S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
    · intro m _; exact div_nonneg (hg0 _) (Nat.cast_nonneg _)
    · intro k hk
      simp only [S₀, S, Finset.mem_filter, Finset.mem_Icc] at hk
      have heq : 2 * ((k + 2 * c) / 2) - 2 * c = k := by omega
      rw [heq]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hmpos : (0 : ℝ) < (((k + 2 * c) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (k + 2 * c) / 2)
      have h2m : (2 : ℝ) * (((k + 2 * c) / 2 : ℕ) : ℝ) = (k : ℝ) + 2 * (c : ℝ) := by
        exact_mod_cast (by omega : 2 * ((k + 2 * c) / 2) = k + 2 * c)
      have hcoef : (2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2 ≤ 1 / (((k + 2 * c) / 2 : ℕ) : ℝ) := by
        have hc_le : (c : ℝ) ≤ 2 := by exact_mod_cast hc
        rw [div_sub_div _ _ (ne_of_gt hkpos) (ne_of_gt (sq_pos_of_pos hkpos))]
        rw [div_le_div_iff₀ (mul_pos hkpos (sq_pos_of_pos hkpos)) hmpos]
        nlinarith
      calc ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * g k
          ≤ (1 / (((k + 2 * c) / 2 : ℕ) : ℝ)) * g k := mul_le_mul_of_nonneg_right hcoef (hg0 k)
        _ = g k / (((k + 2 * c) / 2 : ℕ) : ℝ) := by ring
  · -- Odd `k` maps via `k ↦ (k + 2*c + 1)/2` into `Icc (M₀+1) (N+5)`
    apply sum_le_sum_of_inj_map (f := fun k => (k + 2 * c + 1) / 2)
    · intro k hk
      simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
    · intro m _; exact div_nonneg (hg0 _) (Nat.cast_nonneg _)
    · intro k hk
      simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hk
      have heq : 2 * ((k + 2 * c + 1) / 2) - (2 * c + 1) = k := by omega
      rw [heq]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hmpos : (0 : ℝ) < (((k + 2 * c + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < (k + 2 * c + 1) / 2)
      have h2m : (2 : ℝ) * (((k + 2 * c + 1) / 2 : ℕ) : ℝ) = (k : ℝ) + 2 * (c : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * ((k + 2 * c + 1) / 2) = k + 2 * c + 1)
      have hcoef : (2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2 ≤ 1 / (((k + 2 * c + 1) / 2 : ℕ) : ℝ) := by
        have hc_le : (c : ℝ) ≤ 2 := by exact_mod_cast hc
        rw [div_sub_div _ _ (ne_of_gt hkpos) (ne_of_gt (sq_pos_of_pos hkpos))]
        rw [div_le_div_iff₀ (mul_pos hkpos (sq_pos_of_pos hkpos)) hmpos]
        nlinarith
      calc ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * g k
          ≤ (1 / (((k + 2 * c + 1) / 2 : ℕ) : ℝ)) * g k := mul_le_mul_of_nonneg_right hcoef (hg0 k)
        _ = g k / (((k + 2 * c + 1) / 2 : ℕ) : ℝ) := by ring

/-- Residue-class sum lower bound for step `3` (`c ∈ {0, 1}` covers every `k ∈ [3M₀+3, N]` once). -/
theorem sum_triple_three (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k)
    (M₀ N c : ℕ) (hM : 2 ≤ M₀) (hc : c ≤ 1) :
    ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, ((3 : ℝ) / (k : ℝ) - 15 / (k : ℝ) ^ 2) * g k ≤
      ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5),
        (g (3 * m - 3 * c) + g (3 * m - (3 * c + 1)) + g (3 * m - (3 * c + 2))) / (m : ℝ) := by
  let S := Finset.Icc (3 * M₀ + 3) N
  let S₀ := S.filter (fun k => k % 3 = 0)
  let S₁ := S.filter (fun k => k % 3 = 1)
  let S₂ := S.filter (fun k => k % 3 = 2)
  have hpart : ∀ h : ℕ → ℝ, ∑ k ∈ S, h k =
      (∑ k ∈ S₀, h k) + (∑ k ∈ S₁, h k) + (∑ k ∈ S₂, h k) := by
    intro h
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun k => k % 3 = 0) h).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun k => k % 3 ≠ 0)) (fun k => k % 3 = 1) h).symm
    have e1 : (S.filter (fun k => k % 3 ≠ 0)).filter (fun k => k % 3 = 1) = S₁ := by
      ext k; simp only [S₁, Finset.mem_filter]; constructor
      · rintro ⟨⟨hk, _⟩, h1⟩; exact ⟨hk, h1⟩
      · rintro ⟨hk, h1⟩; exact ⟨⟨hk, by omega⟩, h1⟩
    have e2 : (S.filter (fun k => k % 3 ≠ 0)).filter (fun k => ¬ k % 3 = 1) = S₂ := by
      ext k; simp only [S₂, Finset.mem_filter]; constructor
      · rintro ⟨⟨hk, h0⟩, h1⟩; exact ⟨hk, by omega⟩
      · rintro ⟨hk, h2⟩; exact ⟨⟨hk, by omega⟩, by omega⟩
    rw [e1, e2] at h2
    linarith
  have hrhs : ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5),
        (g (3 * m - 3 * c) + g (3 * m - (3 * c + 1)) + g (3 * m - (3 * c + 2))) / (m : ℝ) =
      (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), g (3 * m - 3 * c) / (m : ℝ)) +
      (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), g (3 * m - (3 * c + 2)) / (m : ℝ)) +
      (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), g (3 * m - (3 * c + 1)) / (m : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hpart, hrhs]
  have step_mod : ∀ (rem off : ℕ), rem < 3 → off ≤ 5 → (rem + off) % 3 = 0 →
      ∑ k ∈ S.filter (fun k => k % 3 = rem), ((3 : ℝ) / (k : ℝ) - 15 / (k : ℝ) ^ 2) * g k ≤
        ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), g (3 * m - off) / (m : ℝ) := by
    intro rem off hrem hoff hdiv
    apply sum_le_sum_of_inj_map (f := fun k => (k + off) / 3)
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
    · intro m _; exact div_nonneg (hg0 _) (Nat.cast_nonneg _)
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      have heq : 3 * ((k + off) / 3) - off = k := by omega
      rw [heq]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hmpos : (0 : ℝ) < (((k + off) / 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < (k + off) / 3)
      have h3m : (3 : ℝ) * (((k + off) / 3 : ℕ) : ℝ) = (k : ℝ) + (off : ℝ) := by
        exact_mod_cast (by omega : 3 * ((k + off) / 3) = k + off)
      have hcoef : (3 : ℝ) / (k : ℝ) - 15 / (k : ℝ) ^ 2 ≤ 1 / (((k + off) / 3 : ℕ) : ℝ) := by
        have hoff_le : (off : ℝ) ≤ 5 := by exact_mod_cast hoff
        rw [div_sub_div _ _ (ne_of_gt hkpos) (ne_of_gt (sq_pos_of_pos hkpos))]
        rw [div_le_div_iff₀ (mul_pos hkpos (sq_pos_of_pos hkpos)) hmpos]
        nlinarith
      calc ((3 : ℝ) / (k : ℝ) - 15 / (k : ℝ) ^ 2) * g k
          ≤ (1 / (((k + off) / 3 : ℕ) : ℝ)) * g k := mul_le_mul_of_nonneg_right hcoef (hg0 k)
        _ = g k / (((k + off) / 3 : ℕ) : ℝ) := by ring
  have h0 := step_mod 0 (3 * c) (by omega) (by omega) (by omega)
  have h1 := step_mod 1 (3 * c + 2) (by omega) (by omega) (by omega)
  have h2 := step_mod 2 (3 * c + 1) (by omega) (by omega) (by omega)
  linarith

/-- Exact finite harmonic averaging bound for `F1(1)` on `ℕ` (zero measure theory). -/
theorem harmonic_avg_F1_nat (A B : ℕ → ℝ)
    (hA0 : ∀ k, 0 ≤ A k) (hA1 : ∀ k, A k ≤ 1)
    (hB0 : ∀ k, 0 ≤ B k) (hB1 : ∀ k, B k ≤ 1)
    (M₀ : ℕ) (hM : 2 ≤ M₀)
    (hforb : ∀ m : ℕ, M₀ < m → ∀ r : ℕ, r < 6 → A (2 * m - r) + B (3 * m - r) ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (A k + B k) / (k : ℝ) ≤ (harmonic N : ℝ) + (6 * (M₀ : ℝ) + 25) := by
  have hp0 := sum_pair_two A hA0 M₀ N 0 hM (by omega)
  have hp1 := sum_pair_two A hA0 M₀ N 1 hM (by omega)
  have hp2 := sum_pair_two A hA0 M₀ N 2 hM (by omega)
  have ht0 := sum_triple_three B hB0 M₀ N 0 hM (by omega)
  have ht1 := sum_triple_three B hB0 M₀ N 1 hM (by omega)
  have hsum_m : ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5),
      ((A (2 * m - 0) + A (2 * m - 1)) + (A (2 * m - 2) + A (2 * m - 3)) +
        (A (2 * m - 4) + A (2 * m - 5)) +
       (B (3 * m - 0) + B (3 * m - 1) + B (3 * m - 2)) +
        (B (3 * m - 3) + B (3 * m - 4) + B (3 * m - 5))) / (m : ℝ) ≤
      6 * ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (1 : ℝ) / (m : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmgt : M₀ < m := by omega
    have h0 := hforb m hmgt 0 (by omega)
    have h1 := hforb m hmgt 1 (by omega)
    have h2 := hforb m hmgt 2 (by omega)
    have h3 := hforb m hmgt 3 (by omega)
    have h4 := hforb m hmgt 4 (by omega)
    have h5 := hforb m hmgt 5 (by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [mul_one_div, div_le_div_iff_of_pos_right hmpos]
    linarith
  -- Combine the 5 lower bounds (`hp0+hp1+hp2+ht0+ht1`) with `hsum_m`
  have hcomb : ∑ k ∈ Finset.Icc (3 * M₀ + 3) N,
      (6 * (A k + B k) / (k : ℝ) - 60 / (k : ℝ) ^ 2) ≤
      6 * ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (1 : ℝ) / (m : ℝ) := by
    have h_lhs_le : ∑ k ∈ Finset.Icc (3 * M₀ + 3) N,
        (6 * (A k + B k) / (k : ℝ) - 60 / (k : ℝ) ^ 2) ≤
        3 * (∑ k ∈ Finset.Icc (3 * M₀ + 3) N, ((2 : ℝ) / (k : ℝ) - 10 / (k : ℝ) ^ 2) * A k) +
        2 * (∑ k ∈ Finset.Icc (3 * M₀ + 3) N, ((3 : ℝ) / (k : ℝ) - 15 / (k : ℝ) ^ 2) * B k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      have hA1k := hA1 k; have hB1k := hB1 k
      have hsq : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
      have h_alg : 3 * ((2 / (k : ℝ) - 10 / (k : ℝ) ^ 2) * A k) +
          2 * ((3 / (k : ℝ) - 15 / (k : ℝ) ^ 2) * B k) =
          6 * (A k + B k) / (k : ℝ) - 30 * (1 / (k : ℝ) ^ 2) * A k - 30 * (1 / (k : ℝ) ^ 2) * B k := by
        ring
      have h60 : 60 / (k : ℝ) ^ 2 = 60 * (1 / (k : ℝ) ^ 2) := by ring
      nlinarith
    have h_rhs_eq :
        (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (A (2 * m - 2 * 0) + A (2 * m - (2 * 0 + 1))) / (m : ℝ)) +
        (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (A (2 * m - 2 * 1) + A (2 * m - (2 * 1 + 1))) / (m : ℝ)) +
        (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (A (2 * m - 2 * 2) + A (2 * m - (2 * 2 + 1))) / (m : ℝ)) +
        (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (B (3 * m - 3 * 0) + B (3 * m - (3 * 0 + 1)) + B (3 * m - (3 * 0 + 2))) / (m : ℝ)) +
        (∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (B (3 * m - 3 * 1) + B (3 * m - (3 * 1 + 1)) + B (3 * m - (3 * 1 + 2))) / (m : ℝ)) =
        ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5),
          ((A (2 * m - 0) + A (2 * m - 1)) + (A (2 * m - 2) + A (2 * m - 3)) +
            (A (2 * m - 4) + A (2 * m - 5)) +
           (B (3 * m - 0) + B (3 * m - 1) + B (3 * m - 2)) +
            (B (3 * m - 3) + B (3 * m - 4) + B (3 * m - 5))) / (m : ℝ) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    linarith
  -- Bound the tail harmonic sum `Icc (M₀+1) (N+5) ≤ H_N + 5`
  have hH_tail : ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (1 : ℝ) / (m : ℝ) ≤ (harmonic N : ℝ) + 5 := by
    have hsub : Finset.Icc (M₀ + 1) (N + 5) ⊆ Finset.Icc 1 (N + 5) := by
      intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    have h1 : ∑ m ∈ Finset.Icc (M₀ + 1) (N + 5), (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 (N + 5), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    have h2 : Finset.Icc 1 (N + 5) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + 5) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + 5)) := by
      rw [Finset.disjoint_left]; intro m a b; simp only [Finset.mem_Icc] at a b; omega
    rw [h2, Finset.sum_union hdisj, harm_Icc_eq] at h1
    have h3 : ∑ m ∈ Finset.Icc (N + 1) (N + 5), (1 : ℝ) / (m : ℝ) ≤ 5 := by
      calc ∑ m ∈ Finset.Icc (N + 1) (N + 5), (1 : ℝ) / (m : ℝ)
          ≤ ∑ _m ∈ Finset.Icc (N + 1) (N + 5), (1 : ℝ) := by
            apply Finset.sum_le_sum; intro m hm; rw [Finset.mem_Icc] at hm
            exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) (Nat.cast_nonneg _)
        _ = 5 := by simp [Nat.card_Icc]
    linarith
  -- Bound `∑_{k ∈ Icc (3M₀+3) N} 60 / k² ≤ 60`
  have hsq_tail : ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, (60 : ℝ) / (k : ℝ) ^ 2 ≤ 60 := by
    have hsub : Finset.Icc (3 * M₀ + 3) N ⊆ Finset.Icc 2 N := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity : ∀ k ∈ Finset.Icc 2 N, k ∉ Finset.Icc (3 * M₀ + 3) N → 0 ≤ (1 : ℝ) / (k : ℝ) ^ 2)
    have hmul : ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, (60 : ℝ) / (k : ℝ) ^ 2 =
        60 * ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hmul]
    linarith [sum_inv_sq_le_one N]
  -- Split `Icc 1 N` into `Icc 1 (min N (3M₀+2))` and `Icc (3M₀+3) N`
  have hhead : ∑ k ∈ Finset.Icc 1 (min N (3 * M₀ + 2)), (A k + B k) / (k : ℝ) ≤ 6 * (M₀ : ℝ) + 4 := by
    calc ∑ k ∈ Finset.Icc 1 (min N (3 * M₀ + 2)), (A k + B k) / (k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 (min N (3 * M₀ + 2)), (2 : ℝ) := by
          apply Finset.sum_le_sum; intro k hk; rw [Finset.mem_Icc] at hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have hAB : A k + B k ≤ 2 := by linarith [hA1 k, hB1 k]
          rw [div_le_iff₀ (by linarith)]; nlinarith
      _ = ((Finset.Icc 1 (min N (3 * M₀ + 2))).card : ℝ) * 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * M₀ + 2 : ℕ) : ℝ) * 2 := by
          have : (Finset.Icc 1 (min N (3 * M₀ + 2))).card ≤ 3 * M₀ + 2 := by simp [Nat.card_Icc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by norm_num)
      _ = 6 * (M₀ : ℝ) + 4 := by push_cast; ring
  have hpart_N : Finset.Icc 1 N = Finset.Icc 1 (min N (3 * M₀ + 2)) ∪ Finset.Icc (3 * M₀ + 3) N := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_N : Disjoint (Finset.Icc 1 (min N (3 * M₀ + 2))) (Finset.Icc (3 * M₀ + 3) N) := by
    rw [Finset.disjoint_left]; intro k a b; simp only [Finset.mem_Icc] at a b; omega
  rw [hpart_N, Finset.sum_union hdisj_N]
  have htail_sum : ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, (6 * (A k + B k) / (k : ℝ) - 60 / (k : ℝ) ^ 2) =
      6 * (∑ k ∈ Finset.Icc (3 * M₀ + 3) N, (A k + B k) / (k : ℝ)) -
      ∑ k ∈ Finset.Icc (3 * M₀ + 3) N, (60 : ℝ) / (k : ℝ) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [htail_sum] at hcomb
  linarith

/-- Symmetric `Zbox N` split into positive and negative `1..N` sums. -/
theorem sum_Zbox_eq (g : ℤ → ℝ) (N : ℕ) :
    ∑ z ∈ Zbox N, g z =
      (∑ k ∈ Finset.Icc 1 N, g (k : ℤ)) + (∑ k ∈ Finset.Icc 1 N, g (-(k : ℤ))) := by
  induction N with
  | zero =>
    have h0 : Zbox 0 = ∅ := by
      ext z; simp only [Zbox, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro a b; push_cast at a b; omega
    simp [h0]
  | succ n ih =>
    rw [Zbox_succ]
    have h1 : ((n : ℤ) + 1) ∉ insert (-((n : ℤ) + 1)) (Zbox n) := by
      simp only [Finset.mem_insert, Zbox, Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : (-((n : ℤ) + 1)) ∉ Zbox n := by
      simp only [Zbox, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, ih,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

/-! ## Part 4: Main Unconditional Theorem (`erdos_195_rank_growth_ge_three`) & `EReal` / `LeanDualDraft` Bridges -/

/-- Standard harmonic lower bound `log (N + 1) ≤ H_N`. -/
theorem log_add_one_le_harmonic (N : ℕ) : Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hstep : Real.log (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn2 hn)
      have heq : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by field_simp; ring
      rwa [heq] at h
    rw [Real.log_div (ne_of_gt hn2) (ne_of_gt hn)] at hstep
    rw [one_div] at hstep
    linarith

/-- **UNCONDITIONAL PURE-KERNEL THEOREM (`q = 3`):**
Every bijection `f : ℕ ≃ ℤ` avoiding monotone 4-term arithmetic progressions satisfies
$\limsup_{r \to \infty} T_{\mathbb{Z}}(f, r) / r \ge 3$ (zero extra hypotheses!). -/
theorem erdos_195_rank_growth_ge_three : erdos_195_rank_growth_ge_stmt 3 := by
  intro f hfree ε hε R
  obtain ⟨M₀, hM, hposF1, hnegF1⟩ := exists_F1_cutoff f hfree
  by_contra hcon
  push Not at hcon
  set R1 : ℕ := max R 1
  have hE : ∀ r ≥ R1, (ERad f r : ℝ) < (1 - (ε : ℝ)) * (r : ℝ) := by
    intro r hr
    have hRr : R ≤ r := le_trans (le_max_left R 1) hr
    have hrpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right R 1) hr)
    have hlt_q : (T_Z f r : ℚ) < (3 - ε) * (r : ℚ) := hcon r hRr hrpos
    have hlt : (T_Z f r : ℝ) < (3 - (ε : ℝ)) * (r : ℝ) := by exact_mod_cast hlt_q
    have h2 : 2 * r ≤ T_Z f r := two_mul_le_T_Z f r
    have hsub : (ERad f r : ℝ) = (T_Z f r : ℝ) - 2 * (r : ℝ) := by
      unfold ERad; rw [Nat.cast_sub h2]; push_cast; ring
    rw [hsub]; linarith
  have h1ε_pos : 0 < 1 - (ε : ℝ) := by
    have h0 := hE R1 le_rfl
    have hER : (0 : ℝ) ≤ (ERad f R1 : ℝ) := Nat.cast_nonneg _
    have hR1pos : (0 : ℝ) < (R1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right R 1))
    nlinarith
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set C : ℝ := ∑ r ∈ Finset.Icc 1 R1, (ERad f r : ℝ) / (r : ℝ) ^ 2
  set Kconst : ℝ := 6 * (M₀ : ℝ) + 25
  -- Pick `N ≥ R1` large enough that `ε * log(N + 1) > C + Kconst`
  obtain ⟨M, hMgt⟩ := exists_nat_gt (Real.exp ((C + Kconst + 1) / (ε : ℝ)))
  let N : ℕ := max M R1
  have hNR : R1 ≤ N := le_max_right M R1
  have hlog_big : C + Kconst + 1 < (ε : ℝ) * Real.log ((N : ℝ) + 1) := by
    have hlt : Real.exp ((C + Kconst + 1) / (ε : ℝ)) < (N : ℝ) + 1 := by
      have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left M R1
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp, div_lt_iff₀ hε_real] at hlog
    linarith
  -- Step A: Lower bound `H_N - Kconst ≤ ∑_{r=1}^N ERad f r / r²`
  have hdual_sum : 2 * (2 * (harmonic N : ℝ)) ≤
      2 * (∑ r ∈ Finset.Icc 1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2) +
      ∑ z ∈ Zbox N, (indHalf f z + indTwoThirds f z) / (z.natAbs : ℝ) := by
    have hpt : ∑ z ∈ Zbox N, (2 : ℝ) / (z.natAbs : ℝ) ≤
        ∑ z ∈ Zbox N, (2 * ((1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ)) +
          (indHalf f z + indTwoThirds f z) / (z.natAbs : ℝ)) := by
      apply Finset.sum_le_sum
      intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
      have hza : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz0
      have hptz := dual_three_pointwise f hz0
      have hwx : (1 / (z.natAbs : ℝ)) * (1 / xZ f z - 1) =
          (1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ) := by
        unfold xZ
        have hm : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
        field_simp
      have hmul := mul_le_mul_of_nonneg_left hptz (le_of_lt (one_div_pos.mpr hza))
      calc (2 : ℝ) / (z.natAbs : ℝ) = (1 / (z.natAbs : ℝ)) * 2 := by ring
        _ ≤ (1 / (z.natAbs : ℝ)) * (2 * (1 / xZ f z - 1) + indHalf f z + indTwoThirds f z) := hmul
        _ = 2 * ((1 / (z.natAbs : ℝ)) * (1 / xZ f z - 1)) +
              (indHalf f z + indTwoThirds f z) / (z.natAbs : ℝ) := by ring
        _ = 2 * ((1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ)) +
              (indHalf f z + indTwoThirds f z) / (z.natAbs : ℝ) := by rw [hwx]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    have hlhs : ∑ z ∈ Zbox N, (2 : ℝ) / (z.natAbs : ℝ) = 2 * (2 * (harmonic N : ℝ)) := by
      have : ∑ z ∈ Zbox N, (2 : ℝ) / (z.natAbs : ℝ) = 2 * ∑ z ∈ Zbox N, (1 : ℝ) / (z.natAbs : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      rw [this, Zbox_weight, harm_Icc_eq]
    rw [hlhs] at hpt
    linarith [credit_telescoping f N]
  -- Step B: Harmonic averaging bound on `Zbox N`
  have hind_bound : ∑ z ∈ Zbox N, (indHalf f z + indTwoThirds f z) / (z.natAbs : ℝ) ≤
      2 * ((harmonic N : ℝ) + Kconst) := by
    rw [sum_Zbox_eq]
    have hpos_avg := harmonic_avg_F1_nat
      (fun k => indHalf f (k : ℤ)) (fun k => indTwoThirds f (k : ℤ))
      (fun k => by classical unfold indHalf; split_ifs <;> norm_num)
      (fun k => by classical unfold indHalf; split_ifs <;> norm_num)
      (fun k => by classical unfold indTwoThirds; split_ifs <;> norm_num)
      (fun k => by classical unfold indTwoThirds; split_ifs <;> norm_num)
      M₀ hM hposF1 N
    have hneg_avg := harmonic_avg_F1_nat
      (fun k => indHalf f (-(k : ℤ))) (fun k => indTwoThirds f (-(k : ℤ)))
      (fun k => by classical unfold indHalf; split_ifs <;> norm_num)
      (fun k => by classical unfold indHalf; split_ifs <;> norm_num)
      (fun k => by classical unfold indTwoThirds; split_ifs <;> norm_num)
      (fun k => by classical unfold indTwoThirds; split_ifs <;> norm_num)
      M₀ hM hnegF1 N
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    linarith
  -- Step C: Upper bound `∑_{r=1}^N ERad f r / r² ≤ C + (1 - ε) * H_N`
  have hsplit : ∑ r ∈ Finset.Icc 1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 ≤
      C + (1 - (ε : ℝ)) * (harmonic N : ℝ) := by
    have hsub : Finset.Icc 1 N = Finset.Icc 1 R1 ∪ Finset.Ioc R1 N := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 R1) (Finset.Ioc R1 N) := by
      rw [Finset.disjoint_left]; intro r a b; simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
    rw [hsub, Finset.sum_union hdisj, ← harm_Icc_eq]
    have htail : ∑ r ∈ Finset.Ioc R1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 ≤
        (1 - (ε : ℝ)) * ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ) := by
      have hsub2 : Finset.Ioc R1 N ⊆ Finset.Icc 1 N := by
        intro r hr; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hr ⊢; omega
      calc ∑ r ∈ Finset.Ioc R1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2
          ≤ ∑ r ∈ Finset.Ioc R1 N, (1 - (ε : ℝ)) * (1 / (r : ℝ)) := by
            apply Finset.sum_le_sum; intro r hr; rw [Finset.mem_Ioc] at hr
            have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            have hEr := hE r (le_of_lt hr.1)
            rw [div_le_iff₀ (sq_pos_of_pos hr0)]
            have : (1 - (ε : ℝ)) * (1 / (r : ℝ)) * (r : ℝ) ^ 2 = (1 - (ε : ℝ)) * (r : ℝ) := by field_simp
            linarith
        _ = (1 - (ε : ℝ)) * ∑ r ∈ Finset.Ioc R1 N, (1 / (r : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ (1 - (ε : ℝ)) * ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt h1ε_pos)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun r _ _ => by positivity)
    linarith
  have hHlog := log_add_one_le_harmonic N
  nlinarith

/-- Direct `EReal` `Filter.limsup` corollary of `erdos_195_rank_growth_ge_three` (unconditional!). -/
theorem erdos_195_ereal_limsup_ge_three (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((3 : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  simpa using erdos_195_rank_growth_implies_ereal_limsup erdos_195_rank_growth_ge_three f hf

/-- Universal bridge converting any `LeanDualDraft`-style real `limsup` bound on `T_Z` into the
exact `Erdos195BoundsDef.lean` rational specification `erdos_195_rank_growth_ge_stmt q`. -/
theorem rank_growth_ge_of_real_limsup {q : ℚ}
    (h : ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
      ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r ≥ R, ((q : ℝ) - ε) * (r : ℝ) ≤ (T_Z f r : ℝ)) :
    erdos_195_rank_growth_ge_stmt q := by
  intro f hf ε hε R
  obtain ⟨r, hr, hbound⟩ := h f hf (ε : ℝ) (by exact_mod_cast hε) (max R 1)
  refine ⟨r, le_trans (le_max_left R 1) hr, lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right R 1) hr), ?_⟩
  exact_mod_cast hbound

/-! ## Part 5: Unconditional Pure-Kernel Dual Certificate Engine (`> 2 + √2`, zero `DensityHyp`!) -/

/-! ### Part 5A: Pure-`Nat` Fast Dual Checker (`checkFastCert`) and Direct Real Soundness -/

/-- Nonnegative rational `num / den` stored without GCD normalization for fast kernel reduction. -/
structure FFrac where
  num : ℕ
  den : ℕ
  deriving Repr

noncomputable def FFrac.toReal (q : FFrac) : ℝ := (q.num : ℝ) / (q.den : ℝ)
def FFrac.toRat (q : FFrac) : ℚ := (q.num : ℚ) / (q.den : ℚ)
def FFrac.posDen (q : FFrac) : Bool := Nat.blt 0 q.den
def FFrac.pos (q : FFrac) : Bool := Nat.blt 0 q.num && Nat.blt 0 q.den
def FFrac.le (a b : FFrac) : Bool := Nat.ble (a.num * b.den) (b.num * a.den)
def FFrac.lt (a b : FFrac) : Bool := Nat.blt (a.num * b.den) (b.num * a.den)
def FFrac.eqOne (a : FFrac) : Bool := Nat.beq a.num a.den && Nat.blt 0 a.den

/-- One weighted interval indicator `w · 1[lo < x ∧ (x ≤ hi if hiInc else x < hi)]`. -/
structure FTerm where
  w : ℕ
  lo : FFrac
  hi : FFrac
  hiInc : Bool
  deriving Repr

def FTerm.mem (t : FTerm) (x : ℝ) : Prop :=
  t.lo.toReal < x ∧ (if t.hiInc then x ≤ t.hi.toReal else x < t.hi.toReal)

noncomputable def FTerm.val (t : FTerm) (x : ℝ) : ℝ := by
  classical
  exact if t.mem x then (t.w : ℝ) else 0

def FTerm.valid (t : FTerm) : Bool := t.lo.posDen && t.hi.posDen

/-- A constraint `∑ terms ≤ rhs` (integer `rhs : ℕ`) with dual multiplier `yNum / D`. -/
structure FCon where
  terms : List FTerm
  rhs : ℕ
  yNum : ℕ
  deriving Repr

noncomputable def FCon.val (c : FCon) (x : ℝ) : ℝ := (c.terms.map (fun t => t.val x)).sum
def FCon.valid (c : FCon) : Bool := c.terms.all FTerm.valid

def ftermOK (t : FTerm) (l u : FFrac) : Bool :=
  (t.lo.le l && u.le t.hi) || (u.le t.lo || t.hi.le l)

def ftermOpenVal (t : FTerm) (l u : FFrac) : ℕ :=
  if t.lo.le l && u.le t.hi then t.w else 0

def ftermPtVal (t : FTerm) (p : FFrac) : ℕ :=
  if t.lo.lt p && (if t.hiInc then p.le t.hi else p.lt t.hi) then t.w else 0

def fconOK (c : FCon) (l u : FFrac) : Bool := c.terms.all (fun t => ftermOK t l u)
def fconOpenVal (c : FCon) (l u : FFrac) : ℕ := (c.terms.map (fun t => ftermOpenVal t l u)).sum
def fconPtVal (c : FCon) (p : FFrac) : ℕ := (c.terms.map (fun t => ftermPtVal t p)).sum

def checkFastOpen (M D VNum : ℕ) (fcs : List FCon) (l u : FFrac) : Bool :=
  fcs.all (fun c => fconOK c l u) &&
  Nat.ble u.num u.den &&
  Nat.ble (VNum * u.num)
    (M * D * (u.den - u.num) + u.num * (fcs.map (fun c => c.yNum * fconOpenVal c l u)).sum)

def checkFastPt (M D VNum : ℕ) (fcs : List FCon) (p : FFrac) : Bool :=
  Nat.ble p.num p.den &&
  Nat.ble (VNum * p.num)
    (M * D * (p.den - p.num) + p.num * (fcs.map (fun c => c.yNum * fconPtVal c p)).sum)

def checkFastChain (M D VNum : ℕ) (fcs : List FCon) : FFrac → List FFrac → Bool
  | prev, [] => prev.eqOne
  | prev, b :: bs =>
    b.pos && prev.lt b &&
    checkFastOpen M D VNum fcs prev b &&
    checkFastPt M D VNum fcs b &&
    checkFastChain M D VNum fcs b bs

/-- Pure-`Nat` certificate checker reducing directly in the Lean kernel (`rfl`). -/
def checkFastCert (M D VNum : ℕ) (fcs : List FCon) (fbps : List FFrac) : Bool :=
  Nat.blt 0 D && fcs.all FCon.valid && checkFastChain M D VNum fcs ⟨0, 1⟩ fbps

private theorem ffrac_le_real_iff {a b : FFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.le b = true ↔ a.toReal ≤ b.toReal := by
  unfold FFrac.le FFrac.toReal
  rw [Nat.ble_eq, div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

private theorem ffrac_lt_real_iff {a b : FFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.lt b = true ↔ a.toReal < b.toReal := by
  unfold FFrac.lt FFrac.toReal
  rw [Nat.blt_eq, div_lt_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

private theorem ffrac_eqOne_real {a : FFrac} (h : a.eqOne = true) : a.toReal = 1 := by
  unfold FFrac.eqOne at h
  unfold FFrac.toReal
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  rw [h.1]
  exact div_self (by exact_mod_cast ne_of_gt h.2)

private theorem fterm_val_open {t : FTerm} {l u : FFrac} (ht : t.valid = true)
    (hl : 0 < l.den) (hu : 0 < u.den) (hok : ftermOK t l u = true)
    {x : ℝ} (hlx : l.toReal < x) (hxu : x < u.toReal) :
    t.val x = (ftermOpenVal t l u : ℝ) := by
  classical
  unfold FTerm.valid FFrac.posDen at ht
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at ht
  unfold ftermOK at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
  rw [ffrac_le_real_iff ht.1 hl, ffrac_le_real_iff hu ht.2,
    ffrac_le_real_iff hu ht.1, ffrac_le_real_iff ht.2 hl] at hok
  unfold FTerm.val ftermOpenVal FTerm.mem
  by_cases hin : t.lo.toReal ≤ l.toReal ∧ u.toReal ≤ t.hi.toReal
  · have hb : (t.lo.le l && u.le t.hi) = true := by
      rw [Bool.and_eq_true]
      exact ⟨(ffrac_le_real_iff ht.1 hl).mpr hin.1, (ffrac_le_real_iff hu ht.2).mpr hin.2⟩
    have hmem : t.lo.toReal < x ∧ (if t.hiInc then x ≤ t.hi.toReal else x < t.hi.toReal) := by
      refine ⟨lt_of_le_of_lt hin.1 hlx, ?_⟩
      have hlt : x < t.hi.toReal := lt_of_lt_of_le hxu hin.2
      cases t.hiInc <;> simp [hlt, le_of_lt hlt]
    simp [hmem, hb]
  · have hdis : u.toReal ≤ t.lo.toReal ∨ t.hi.toReal ≤ l.toReal := by tauto
    have hb : (t.lo.le l && u.le t.hi) = false := by
      cases h : (t.lo.le l && u.le t.hi)
      · rfl
      · exfalso; rw [Bool.and_eq_true] at h
        exact hin ⟨(ffrac_le_real_iff ht.1 hl).mp h.1, (ffrac_le_real_iff hu ht.2).mp h.2⟩
    have hnot : ¬ (t.lo.toReal < x ∧ (if t.hiInc then x ≤ t.hi.toReal else x < t.hi.toReal)) := by
      rintro ⟨h1, h2⟩
      rcases hdis with hd | hd
      · linarith
      · cases hinc : t.hiInc <;> simp only [hinc, Bool.false_eq_true, ↓reduceIte] at h2 <;> linarith
    simp [hnot, hb]

private theorem fterm_val_pt {t : FTerm} {p : FFrac} (ht : t.valid = true) (hp : 0 < p.den) :
    t.val p.toReal = (ftermPtVal t p : ℝ) := by
  classical
  unfold FTerm.valid FFrac.posDen at ht
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at ht
  unfold FTerm.val ftermPtVal FTerm.mem
  have h1 := ffrac_lt_real_iff ht.1 hp
  have h2le := ffrac_le_real_iff hp ht.2
  have h2lt := ffrac_lt_real_iff hp ht.2
  cases t.hiInc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hc : t.lo.toReal < p.toReal ∧ p.toReal < t.hi.toReal
    · have hb : (t.lo.lt p && p.lt t.hi) = true := by
        rw [Bool.and_eq_true]; exact ⟨h1.mpr hc.1, h2lt.mpr hc.2⟩
      simp [hc, hb]
    · have hb : (t.lo.lt p && p.lt t.hi) = false := by
        cases h : (t.lo.lt p && p.lt t.hi)
        · rfl
        · exfalso; rw [Bool.and_eq_true] at h; exact hc ⟨h1.mp h.1, h2lt.mp h.2⟩
      simp [hc, hb]
  · simp only [↓reduceIte]
    by_cases hc : t.lo.toReal < p.toReal ∧ p.toReal ≤ t.hi.toReal
    · have hb : (t.lo.lt p && p.le t.hi) = true := by
        rw [Bool.and_eq_true]; exact ⟨h1.mpr hc.1, h2le.mpr hc.2⟩
      simp [hc, hb]
    · have hb : (t.lo.lt p && p.le t.hi) = false := by
        cases h : (t.lo.lt p && p.le t.hi)
        · rfl
        · exfalso; rw [Bool.and_eq_true] at h; exact hc ⟨h1.mp h.1, h2le.mp h.2⟩
      simp [hc, hb]

private theorem fcon_val_open {c : FCon} {l u : FFrac} (hc : c.valid = true)
    (hl : 0 < l.den) (hu : 0 < u.den) (hok : fconOK c l u = true)
    {x : ℝ} (hlx : l.toReal < x) (hxu : x < u.toReal) :
    c.val x = (fconOpenVal c l u : ℝ) := by
  unfold FCon.valid at hc; rw [List.all_eq_true] at hc
  unfold fconOK at hok; rw [List.all_eq_true] at hok
  unfold FCon.val fconOpenVal
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simpa using fterm_val_open (hc t ht) hl hu (hok t ht) hlx hxu

private theorem fcon_val_pt {c : FCon} {p : FFrac} (hc : c.valid = true) (hp : 0 < p.den) :
    c.val p.toReal = (fconPtVal c p : ℝ) := by
  unfold FCon.valid at hc; rw [List.all_eq_true] at hc
  unfold FCon.val fconPtVal
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simpa using fterm_val_pt (hc t ht) hp

private theorem fcon_weighted_sum_open {fcs : List FCon} {l u : FFrac}
    (hfcs : ∀ c ∈ fcs, c.valid = true) (hok : ∀ c ∈ fcs, fconOK c l u = true)
    (hl : 0 < l.den) (hu : 0 < u.den) (D : ℕ) {x : ℝ} (hlx : l.toReal < x) (hxu : x < u.toReal) :
    (fcs.map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val x)).sum =
      ((fcs.map (fun c => c.yNum * fconOpenVal c l u)).sum : ℝ) / (D : ℝ) := by
  induction fcs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    rw [ih (fun c' hc' => hfcs c' (by simp [hc'])) (fun c' hc' => hok c' (by simp [hc']))]
    congr 1
    rw [fcon_val_open (hfcs c (by simp)) hl hu (hok c (by simp)) hlx hxu, Nat.cast_mul]
    ring

private theorem fcon_weighted_sum_pt {fcs : List FCon} {p : FFrac}
    (hfcs : ∀ c ∈ fcs, c.valid = true) (hp : 0 < p.den) (D : ℕ) :
    (fcs.map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val p.toReal)).sum =
      ((fcs.map (fun c => c.yNum * fconPtVal c p)).sum : ℝ) / (D : ℝ) := by
  induction fcs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    rw [ih (fun c' hc' => hfcs c' (by simp [hc']))]
    congr 1
    rw [fcon_val_pt (hfcs c (by simp)) hp, Nat.cast_mul]
    ring

private theorem nat_ineq_to_real {M D VNum S : ℕ} {u : FFrac}
    (hD : 0 < D) (hu_num : 0 < u.num) (hu_den : 0 < u.den) (hu_le : u.num ≤ u.den)
    (hineq : VNum * u.num ≤ M * D * (u.den - u.num) + u.num * S) :
    (VNum : ℝ) / (D : ℝ) ≤ (M : ℝ) * (1 / u.toReal - 1) + (S : ℝ) / (D : ℝ) := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hun : (0 : ℝ) < (u.num : ℝ) := by exact_mod_cast hu_num
  have hud : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast hu_den
  have hr : ((VNum * u.num : ℕ) : ℝ) ≤ ((M * D * (u.den - u.num) + u.num * S : ℕ) : ℝ) := by
    exact_mod_cast hineq
  have hsub : ((u.den - u.num : ℕ) : ℝ) = (u.den : ℝ) - (u.num : ℝ) := by
    rw [Nat.cast_sub hu_le]
  simp only [Nat.cast_add, Nat.cast_mul, hsub] at hr
  unfold FFrac.toReal
  rw [one_div_div]
  have hmul : ((VNum : ℝ) / (D : ℝ)) * ((D : ℝ) * (u.num : ℝ)) ≤
      ((M : ℝ) * ((u.den : ℝ) / (u.num : ℝ) - 1) + (S : ℝ) / (D : ℝ)) *
        ((D : ℝ) * (u.num : ℝ)) := by
    have h1 : ((VNum : ℝ) / (D : ℝ)) * ((D : ℝ) * (u.num : ℝ)) = (VNum : ℝ) * (u.num : ℝ) := by
      field_simp
    have h2 : ((M : ℝ) * ((u.den : ℝ) / (u.num : ℝ) - 1) + (S : ℝ) / (D : ℝ)) *
        ((D : ℝ) * (u.num : ℝ)) =
        (M : ℝ) * (D : ℝ) * ((u.den : ℝ) - (u.num : ℝ)) + (u.num : ℝ) * (S : ℝ) := by
      field_simp
    rw [h1, h2]
    exact hr
  exact le_of_mul_le_mul_right hmul (mul_pos hD' hun)

private theorem checkFastChain_sound {M D VNum : ℕ} {fcs : List FCon}
    (hD : 0 < D) (hfcs : ∀ c ∈ fcs, c.valid = true) :
    ∀ (fbps : List FFrac) (prev : FFrac), 0 < prev.den →
      checkFastChain M D VNum fcs prev fbps = true →
      ∀ x : ℝ, prev.toReal < x → x ≤ 1 →
        (VNum : ℝ) / (D : ℝ) ≤
          (M : ℝ) * (1 / x - 1) + (fcs.map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val x)).sum := by
  intro fbps
  induction fbps with
  | nil =>
    intro prev _ h x hx hx1
    have h1 : prev.toReal = 1 := ffrac_eqOne_real h
    linarith
  | cons b bs ih =>
    intro prev hprev h x hx hx1
    simp only [checkFastChain, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hbpos, hlt⟩, hopen⟩, hpt⟩, hrest⟩ := h
    unfold FFrac.pos at hbpos
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hbpos
    obtain ⟨hb_num, hb_den⟩ := hbpos
    rcases lt_trichotomy x b.toReal with hxb | rfl | hxb
    · unfold checkFastOpen at hopen
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.ble_eq] at hopen
      obtain ⟨⟨hok, hble⟩, hineq⟩ := hopen
      rw [fcon_weighted_sum_open hfcs hok hprev hb_den D hx hxb]
      have hstep := nat_ineq_to_real hD hb_num hb_den hble hineq
      have hx0 : 0 < x := by
        have hp0 : (0 : ℝ) ≤ prev.toReal := by unfold FFrac.toReal; positivity
        linarith
      have hmono : (M : ℝ) * (1 / b.toReal - 1) ≤ (M : ℝ) * (1 / x - 1) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
        have := one_div_le_one_div_of_le hx0 (le_of_lt hxb)
        linarith
      linarith
    · unfold checkFastPt at hpt
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hpt
      obtain ⟨hble, hineq⟩ := hpt
      rw [fcon_weighted_sum_pt hfcs hb_den D]
      exact nat_ineq_to_real hD hb_num hb_den hble hineq
    · exact ih b hb_den hrest x hxb hx1

/-- **Direct real soundness of the pure-`Nat` kernel dual checker `checkFastCert`.** -/
theorem checkFastCert_sound {M D VNum : ℕ} {fcs : List FCon} {fbps : List FFrac}
    (h : checkFastCert M D VNum fcs fbps = true) :
    ∀ x : ℝ, 0 < x → x ≤ 1 →
      (VNum : ℝ) / (D : ℝ) ≤
        (M : ℝ) * (1 / x - 1) + (fcs.map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val x)).sum := by
  unfold checkFastCert at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨hD, hfcs⟩, hch⟩ := h
  intro x hx0 hx1
  have h0 : (⟨0, 1⟩ : FFrac).toReal = 0 := by unfold FFrac.toReal; norm_num
  exact checkFastChain_sound hD hfcs fbps ⟨0, 1⟩ Nat.one_pos hch x (by rwa [h0]) hx1


/-! ### Part 5B: Universal Scale-Shift Harmonic Averaging (`harmonic_scale_shift_Zbox`) -/

private theorem sum_le_sum_of_inj_prod {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {g : α → β} {a : α → ℝ} {b : β → ℝ}
    (hmap : ∀ x ∈ s, g x ∈ t) (hinj : Set.InjOn g s)
    (hle : ∀ x ∈ s, a x ≤ b (g x)) (hb0 : ∀ y ∈ t, 0 ≤ b y) :
    ∑ x ∈ s, a x ≤ ∑ y ∈ t, b y := by
  calc ∑ x ∈ s, a x
      ≤ ∑ x ∈ s, b (g x) := Finset.sum_le_sum hle
    _ = ∑ y ∈ s.image g, b y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ t, b y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact hmap x hx
        · intro y hy _
          exact hb0 y hy

/-- **Universal positive-ray scale-shift harmonic averaging (zero `1/n²` tail needed!).**
For any `ψ : ℕ → ℝ` with `0 ≤ ψ ≤ 1` and any positive `c ∣ L`,
`∑_{n=1}^N ψ(n)/n ≤ L + (1/L) ∑_{r=0}^{L-1} ∑_{t=1}^N ψ(c·t + r)/t`. -/
theorem harmonic_scale_shift_nat (ψ : ℕ → ℝ) (h0 : ∀ n, 0 ≤ ψ n) (h1 : ∀ n, ψ n ≤ 1)
    (c L : ℕ) (hc : 1 ≤ c) (hdvd : c ∣ L) (hL : 1 ≤ L) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ψ n / (n : ℝ) ≤
      (L : ℝ) + (1 / (L : ℝ)) *
        ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => div_nonneg (h0 _) (Nat.cast_nonneg _)))
  by_cases hNL : N < L
  · -- Entire range `Icc 1 N` has at most `N < L` terms, each `≤ 1`
    have hhead : ∑ n ∈ Finset.Icc 1 N, ψ n / (n : ℝ) ≤ (L : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 N, ψ n / (n : ℝ)
          ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro n hn; rw [Finset.mem_Icc] at hn
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
            exact (div_le_one (by linarith)).mpr (le_trans (h1 n) hn1)
        _ = (N : ℝ) := by simp
        _ ≤ (L : ℝ) := by exact_mod_cast (by omega : N ≤ L)
    have h0' : 0 ≤ (1 / (L : ℝ)) *
        ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) :=
      mul_nonneg (by positivity) hsum_nn
    linarith
  · push Not at hNL
    -- Split `Icc 1 N = Icc 1 (L - 1) ∪ Icc L N`
    have hsplit : ∑ n ∈ Finset.Icc 1 N, ψ n / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 (L - 1), ψ n / (n : ℝ) + ∑ n ∈ Finset.Icc L N, ψ n / (n : ℝ) := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 (L - 1) ∪ Finset.Icc L N := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (L - 1)) (Finset.Icc L N) := by
        rw [Finset.disjoint_left]; intro n ha hb; simp only [Finset.mem_Icc] at ha hb; omega
      rw [hunion, Finset.sum_union hdisj]
    have hhead : ∑ n ∈ Finset.Icc 1 (L - 1), ψ n / (n : ℝ) ≤ (L : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 (L - 1), ψ n / (n : ℝ)
          ≤ ∑ _n ∈ Finset.Icc 1 (L - 1), (1 : ℝ) := by
            apply Finset.sum_le_sum; intro n hn; rw [Finset.mem_Icc] at hn
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
            exact (div_le_one (by linarith)).mpr (le_trans (h1 n) hn1)
        _ = ((L - 1 : ℕ) : ℝ) := by simp
        _ ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    -- Tail bound: `L * ∑_{n ∈ Icc L N} ψ n / n ≤ ∑_{r < L} ∑_{t ∈ Icc 1 N} ψ (c*t + r) / t`
    obtain ⟨q, hLq⟩ := hdvd
    -- `L = c * q`
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hLq; omega
      · exact hpos
    set S : Finset (ℕ × ℕ) := Finset.Icc L N ×ˢ Finset.range q
    set T : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.Icc 1 N
    let g : ℕ × ℕ → ℕ × ℕ := fun p => (p.2 * c + p.1 % c, p.1 / c - p.2)
    have hkey : (L : ℝ) * ∑ n ∈ Finset.Icc L N, ψ n / (n : ℝ) ≤
        ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) := by
      have hlhs : (L : ℝ) * ∑ n ∈ Finset.Icc L N, ψ n / (n : ℝ) =
          ∑ p ∈ S, (c : ℝ) * (ψ p.1 / (p.1 : ℝ)) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        have : (L : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hLq
        rw [this]; ring
      have hrhs : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) =
          ∑ y ∈ T, ψ (c * y.2 + y.1) / (y.2 : ℝ) := by
        rw [Finset.sum_product]
      rw [hlhs, hrhs]
      apply sum_le_sum_of_inj_prod (g := g)
      · intro p hp
        rcases p with ⟨n, a⟩
        simp only [S, T, g, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        have hq_le : q ≤ n / c := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < c)]
          rw [mul_comm]
          omega
        have hrem : n % c < c := Nat.mod_lt n (by omega)
        have hdiv_le : n / c ≤ n := Nat.div_le_self n c
        refine ⟨?_, ?_, ?_⟩
        · have : (a + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
          nlinarith
        · omega
        · omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨n₁, a₁⟩
        rcases p₂ with ⟨n₂, a₂⟩
        simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
          Finset.mem_range] at hp₁ hp₂
        simp only [g, Prod.mk.injEq] at heq
        have hcpos : 0 < c := by omega
        have hr1 : n₁ % c < c := Nat.mod_lt n₁ hcpos
        have hr2 : n₂ % c < c := Nat.mod_lt n₂ hcpos
        have hmod : n₁ % c = n₂ % c := by
          have := congrArg (· % c) heq.1
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at this
          exact this
        have ha : a₁ = a₂ := by
          have h1 : a₁ * c = a₂ * c := by omega
          exact Nat.eq_of_mul_eq_mul_right hcpos h1
        have hq1_le : q ≤ n₁ / c := (Nat.le_div_iff_mul_le hcpos).mpr (by rw [mul_comm]; omega)
        have hq2_le : q ≤ n₂ / c := (Nat.le_div_iff_mul_le hcpos).mpr (by rw [mul_comm]; omega)
        have hdiv : n₁ / c = n₂ / c := by omega
        have hn : n₁ = n₂ := by
          rw [← Nat.div_add_mod n₁ c, ← Nat.div_add_mod n₂ c, hdiv, hmod]
        exact Prod.ext hn ha
      · intro p hp
        rcases p with ⟨n, a⟩
        simp only [S, g, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        have hcpos : 0 < c := by omega
        have hq_le : q ≤ n / c := (Nat.le_div_iff_mul_le hcpos).mpr (by rw [mul_comm]; omega)
        have hrec : c * (n / c - a) + (a * c + n % c) = n := by
          have hmul : c * (n / c - a) + a * c = c * (n / c) := by
            rw [Nat.mul_sub_left_distrib, mul_comm a c]
            have hle : c * a ≤ c * (n / c) := Nat.mul_le_mul_left c (by omega)
            omega
          have hdm := Nat.div_add_mod n c
          omega
        rw [hrec]
        have hct_le : c * (n / c - a) ≤ n := by omega
        have ht_pos : (0 : ℝ) < ((n / c - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / c - a)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hratio : (c : ℝ) / (n : ℝ) ≤ 1 / ((n / c - a : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hn_pos ht_pos]
          have : ((c * (n / c - a) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hct_le
          push_cast at this; linarith
        have hmul := mul_le_mul_of_nonneg_left hratio (h0 n)
        calc (c : ℝ) * (ψ n / (n : ℝ)) = ψ n * ((c : ℝ) / (n : ℝ)) := by ring
          _ ≤ ψ n * (1 / ((n / c - a : ℕ) : ℝ)) := hmul
          _ = ψ n / ((n / c - a : ℕ) : ℝ) := by ring
      · intro y _
        exact div_nonneg (h0 _) (Nat.cast_nonneg _)
    have hdiv : ∑ n ∈ Finset.Icc L N, ψ n / (n : ℝ) ≤
        (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) := by
      have := (le_div_iff₀' hLpos).mpr hkey
      simpa [div_eq_mul_inv, one_div, mul_comm] using this
    linarith

/-- Two-sided `Zbox` scale-shift harmonic averaging. -/
theorem harmonic_scale_shift_Zbox (φ : ℤ → ℝ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1)
    (c L : ℕ) (hc : 1 ≤ c) (hdvd : c ∣ L) (hL : 1 ≤ L) (N : ℕ) :
    ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ) ≤
      2 * (L : ℝ) + (1 / (L : ℝ)) *
        ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          (φ ((c * t + r : ℕ) : ℤ) + φ (-((c * t + r : ℕ) : ℤ))) / (t : ℝ) := by
  rw [sum_Zbox_eq]
  have hp := harmonic_scale_shift_nat (fun n => φ (n : ℤ))
    (fun n => h0 _) (fun n => h1 _) c L hc hdvd hL N
  have hm := harmonic_scale_shift_nat (fun n => φ (-(n : ℤ)))
    (fun n => h0 _) (fun n => h1 _) c L hc hdvd hL N
  simp only [Int.natAbs_natCast, Int.natAbs_neg]
  have hcombine :
      (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((c * t + r : ℕ) : ℤ) / (t : ℝ)) +
      (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ (-((c * t + r : ℕ) : ℤ)) / (t : ℝ)) =
      ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
        (φ ((c * t + r : ℕ) : ℤ) + φ (-((c * t + r : ℕ) : ℤ))) / (t : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    ring
  have hscaled :
      (1 / (L : ℝ)) * (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((c * t + r : ℕ) : ℤ) / (t : ℝ)) +
      (1 / (L : ℝ)) * (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ (-((c * t + r : ℕ) : ℤ)) / (t : ℝ)) =
      (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
        (φ ((c * t + r : ℕ) : ℤ) + φ (-((c * t + r : ℕ) : ℤ))) / (t : ℝ) := by
    rw [← mul_add, hcombine]
  linarith


/-! ### Part 5C: Unconditional Pointwise & Harmonic Bounds for `F3a_strict` -/

private theorem pRad_gt_of_xZ_gt (f : ℕ ≃ ℤ) {z : ℤ} {α : ℝ} (hz : z ≠ 0)
    (hx : α < xZ f z) (h1 : 1 < α * (z.natAbs : ℝ)) :
    α * (z.natAbs : ℝ) < (pRad f z : ℝ) := by
  unfold xZ at hx
  have hza : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz
  have hmax : α * (z.natAbs : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := (lt_div_iff₀ hza).mp hx
  have hgt1 : (1 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := lt_trans h1 hmax
  have hgt1_nat : 1 < max (pRad f z) 1 := by exact_mod_cast hgt1
  have hp1 : 1 ≤ pRad f z := by omega
  have heq : max (pRad f z) 1 = pRad f z := max_eq_left hp1
  rwa [heq] at hmax

private theorem pRad_le_of_xZ_le (f : ℕ ≃ ℤ) {z : ℤ} {β : ℝ} (hz : z ≠ 0)
    (hx : xZ f z ≤ β) :
    (pRad f z : ℝ) ≤ β * (z.natAbs : ℝ) := by
  unfold xZ at hx
  have hza : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz
  have hmax : ((max (pRad f z) 1 : ℕ) : ℝ) ≤ β * (z.natAbs : ℝ) := (div_le_iff₀ hza).mp hx
  have hle : (pRad f z : ℝ) ≤ ((max (pRad f z) 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  exact le_trans hle hmax

/-- Decidable `Nat` side-condition checker for an `F3a_strict` constraint. -/
def validF3a (p q : ℕ) (U3 r2 f3 f4 : FFrac) : Bool :=
  Nat.blt 0 q && Nat.blt q p && Nat.blt p (2 * q) &&
  U3.pos && r2.pos && f3.pos && f4.pos &&
  Nat.ble U3.num U3.den &&
  Nat.blt r2.num r2.den &&
  Nat.blt f4.num f4.den &&
  Nat.ble ((p - q) * r2.den) (r2.num * q) &&
  Nat.blt (q * f3.den) (f3.num * (p + q)) &&
  f3.lt U3 &&
  Nat.blt ((p + q) * U3.num * f4.den) (f4.num * (2 * p + q) * U3.den)

def f3aCon (U3 r2 f3 f4 : FFrac) (yNum : ℕ) : FCon :=
  ⟨[⟨1, r2, ⟨1, 1⟩, true⟩, ⟨1, f3, U3, U3.eqOne⟩, ⟨1, f4, ⟨1, 1⟩, true⟩], 2, yNum⟩

private theorem f3aCon_valid {p q : ℕ} {U3 r2 f3 f4 : FFrac} {yNum : ℕ}
    (hv : validF3a p q U3 r2 f3 f4 = true) : (f3aCon U3 r2 f3 f4 yNum).valid = true := by
  unfold validF3a FFrac.pos FFrac.lt at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, hU3d⟩⟩, ⟨_, hr2d⟩⟩, ⟨_, hf3d⟩⟩, ⟨_, hf4d⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hv
  unfold f3aCon FCon.valid FTerm.valid FFrac.posDen
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨⟨hr2d, Nat.one_pos⟩, ⟨hf3d, hU3d⟩, ⟨hf4d, Nat.one_pos⟩⟩

theorem harmonic_bound_F3a (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    (p q : ℕ) (U3 r2 f3 f4 : FFrac) (yNum : ℕ)
    (hv : validF3a p q U3 r2 f3 f4 = true) :
    ∃ C : ℝ, ∀ N : ℕ,
      ∑ z ∈ Zbox N, (f3aCon U3 r2 f3 f4 yNum).val (xZ f z) / (z.natAbs : ℝ) ≤
        2 * (2 * (harmonic N : ℝ)) + C := by
  unfold validF3a FFrac.pos FFrac.lt at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hqp⟩, hp2q⟩, ⟨hU3n, hU3d⟩⟩, ⟨hr2n, hr2d⟩⟩, ⟨hf3n, hf3d⟩⟩,
    ⟨hf4n, hf4d⟩⟩, hU3le⟩, _⟩, _⟩, hr2_ok⟩, hf3_ok⟩, _⟩, hf4_ok⟩ := hv
  let t1 : FTerm := ⟨1, r2, ⟨1, 1⟩, true⟩
  let t2 : FTerm := ⟨1, f3, U3, U3.eqOne⟩
  let t3 : FTerm := ⟨1, f4, ⟨1, 1⟩, true⟩
  let φ₁ : ℤ → ℝ := fun z => t1.val (xZ f z)
  let φ₂ : ℤ → ℝ := fun z => t2.val (xZ f z)
  let φ₃ : ℤ → ℝ := fun z => t3.val (xZ f z)
  have hφ_01 : ∀ (t : FTerm) (htw : t.w = 1) (z : ℤ), 0 ≤ t.val (xZ f z) ∧ t.val (xZ f z) ≤ 1 := by
    intro t htw z; classical unfold FTerm.val; rw [htw]; split_ifs <;> norm_num
  have hr2_pos : (0 : ℝ) < r2.toReal := by unfold FFrac.toReal; positivity
  have hf3_pos : (0 : ℝ) < f3.toReal := by unfold FFrac.toReal; positivity
  have hf4_pos : (0 : ℝ) < f4.toReal := by unfold FFrac.toReal; positivity
  have hU3_pos : (0 : ℝ) < U3.toReal := by unfold FFrac.toReal; positivity
  have hr2_ineq : ((p - q : ℕ) : ℝ) ≤ r2.toReal * (q : ℝ) := by
    unfold FFrac.toReal
    rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hr2d)]
    exact_mod_cast hr2_ok
  have hf3_gap : (0 : ℝ) < f3.toReal * ((p + q : ℕ) : ℝ) - (q : ℝ) := by
    unfold FFrac.toReal
    have hq' : ((q * f3.den : ℕ) : ℝ) < ((f3.num * (p + q) : ℕ) : ℝ) := by exact_mod_cast hf3_ok
    have hd : (0 : ℝ) < (f3.den : ℝ) := by exact_mod_cast hf3d
    push_cast at hq' ⊢
    have : (q : ℝ) < (f3.num : ℝ) / (f3.den : ℝ) * ((p : ℝ) + (q : ℝ)) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hd]; linarith
    linarith
  have hf4_gap : (0 : ℝ) < f4.toReal * ((2 * p + q : ℕ) : ℝ) - U3.toReal * ((p + q : ℕ) : ℝ) := by
    unfold FFrac.toReal
    have hq' : (((p + q) * U3.num * f4.den : ℕ) : ℝ) <
        ((f4.num * (2 * p + q) * U3.den : ℕ) : ℝ) := by exact_mod_cast hf4_ok
    have hd4 : (0 : ℝ) < (f4.den : ℝ) := by exact_mod_cast hf4d
    have hdU : (0 : ℝ) < (U3.den : ℝ) := by exact_mod_cast hU3d
    push_cast at hq' ⊢
    have h1 : ((U3.num : ℝ) / (U3.den : ℝ) * ((p : ℝ) + (q : ℝ))) * ((f4.den : ℝ) * (U3.den : ℝ)) <
        ((f4.num : ℝ) / (f4.den : ℝ) * (2 * (p : ℝ) + (q : ℝ))) * ((f4.den : ℝ) * (U3.den : ℝ)) := by
      have e1 : ((U3.num : ℝ) / (U3.den : ℝ) * ((p : ℝ) + (q : ℝ))) * ((f4.den : ℝ) * (U3.den : ℝ)) =
          ((p : ℝ) + (q : ℝ)) * (U3.num : ℝ) * (f4.den : ℝ) := by field_simp
      have e2 : ((f4.num : ℝ) / (f4.den : ℝ) * (2 * (p : ℝ) + (q : ℝ))) * ((f4.den : ℝ) * (U3.den : ℝ)) =
          (f4.num : ℝ) * (2 * (p : ℝ) + (q : ℝ)) * (U3.den : ℝ) := by field_simp
      rw [e1, e2]; linarith
    have := lt_of_mul_lt_mul_right h1 (le_of_lt (mul_pos hd4 hdU))
    linarith
  let L : ℕ := q * (p + q) * (2 * p + q)
  have hL1 : 1 ≤ L := by
    have : 0 < q * (p + q) * (2 * p + q) := by positivity
    omega
  -- Choose cutoff `T₀` so all strict slack inequalities hold for `t > T₀` and `r < L`
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max (max ((L : ℝ) + 1)
    (max (1 / (r2.toReal * (q : ℝ))) (max (1 / (f3.toReal * ((p + q : ℕ) : ℝ)))
      (1 / (f4.toReal * ((2 * p + q : ℕ) : ℝ))))))
    (max ((L : ℝ) / (f3.toReal * ((p + q : ℕ) : ℝ) - (q : ℝ)))
      (U3.toReal * (L : ℝ) / (f4.toReal * ((2 * p + q : ℕ) : ℝ) - U3.toReal * ((p + q : ℕ) : ℝ)))))
  -- Pointwise exclusion for `t > T₀`, `r < L`, both signs
  have hpt : ∀ (sgn : Bool) (r : ℕ), r < L → ∀ t : ℕ, T₀ < t →
      let z1 : ℤ := if sgn then ((q * t + r : ℕ) : ℤ) else -((q * t + r : ℕ) : ℤ)
      let z2 : ℤ := if sgn then (((p + q) * t + r : ℕ) : ℤ) else -(((p + q) * t + r : ℕ) : ℤ)
      let z3 : ℤ := if sgn then (((2 * p + q) * t + r : ℕ) : ℤ) else -(((2 * p + q) * t + r : ℕ) : ℤ)
      φ₁ z1 + φ₂ z2 + φ₃ z3 ≤ 2 := by
    intro sgn r hr t ht
    dsimp only
    classical
    set z1 : ℤ := if sgn then ((q * t + r : ℕ) : ℤ) else -((q * t + r : ℕ) : ℤ)
    set z2 : ℤ := if sgn then (((p + q) * t + r : ℕ) : ℤ) else -(((p + q) * t + r : ℕ) : ℤ)
    set z3 : ℤ := if sgn then (((2 * p + q) * t + r : ℕ) : ℤ) else -(((2 * p + q) * t + r : ℕ) : ℤ)
    have ht_real : (T₀ : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hL_lt_t : (L : ℝ) < (t : ℝ) := by
      have : (L : ℝ) + 1 < (T₀ : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀
      linarith
    have hLt_nat : L < t := by exact_mod_cast hL_lt_t
    by_cases h1m : t1.mem (xZ f z1)
    · by_cases h2m : t2.mem (xZ f z2)
      · by_cases h3m : t3.mem (xZ f z3)
        · exfalso
          set z0 : ℤ := if sgn then -(((p - q : ℕ) : ℤ) * (t : ℤ)) + (r : ℤ)
                        else (((p - q : ℕ) : ℤ) * (t : ℤ)) - (r : ℤ)
          set d : ℤ := if sgn then (p : ℤ) * (t : ℤ) else -((p : ℤ) * (t : ℤ))
          have ht0 : 0 < t := by omega
          have hd0 : d ≠ 0 := by
            have hpt0 : p * t ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
            cases sgn <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;> omega
          have he1 : z0 + d = z1 := by cases sgn <;> simp only [z0, z1, d, Bool.false_eq_true, ↓reduceIte] <;> push_cast [Nat.cast_sub (le_of_lt hqp)] <;> ring
          have he2 : z0 + 2 * d = z2 := by cases sgn <;> simp only [z0, z2, d, Bool.false_eq_true, ↓reduceIte] <;> push_cast [Nat.cast_sub (le_of_lt hqp)] <;> ring
          have he3 : z0 + 3 * d = z3 := by cases sgn <;> simp only [z0, z3, d, Bool.false_eq_true, ↓reduceIte] <;> push_cast [Nat.cast_sub (le_of_lt hqp)] <;> ring
          have hz1_abs : z1.natAbs = q * t + r := by
            cases sgn <;> simp only [z1, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
          have hz2_abs : z2.natAbs = (p + q) * t + r := by
            cases sgn <;> simp only [z2, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
          have hz3_abs : z3.natAbs = (2 * p + q) * t + r := by
            cases sgn <;> simp only [z3, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
          have hz0_abs : z0.natAbs ≤ (p - q) * t := by
            have hr_le : r ≤ (p - q) * t := by
              have h1 : 1 ≤ p - q := by omega
              have h2 : t ≤ (p - q) * t := Nat.le_mul_of_pos_left t h1
              omega
            cases sgn <;> simp only [z0, Bool.false_eq_true, ↓reduceIte] <;> omega
          have hz1_ne : z1 ≠ 0 := by
            intro h; have h0 := congrArg Int.natAbs h; rw [hz1_abs] at h0
            simp only [Int.natAbs_zero] at h0; have : 0 < q * t := mul_pos hq0 ht0; omega
          have hz2_ne : z2 ≠ 0 := by
            intro h; have h0 := congrArg Int.natAbs h; rw [hz2_abs] at h0
            simp only [Int.natAbs_zero] at h0; have : 0 < (p + q) * t := mul_pos (by omega) ht0; omega
          have hz3_ne : z3 ≠ 0 := by
            intro h; have h0 := congrArg Int.natAbs h; rw [hz3_abs] at h0
            simp only [Int.natAbs_zero] at h0; have : 0 < (2 * p + q) * t := mul_pos (by omega) ht0; omega
          -- Unpack `pRad` strict bounds
          have hp1_gt : r2.toReal * (z1.natAbs : ℝ) < (pRad f z1 : ℝ) := by
            apply pRad_gt_of_xZ_gt f hz1_ne h1m.1
            have hq_pos : (0 : ℝ) < r2.toReal * (q : ℝ) := mul_pos hr2_pos (by exact_mod_cast hq0)
            have h1t : 1 / (r2.toReal * (q : ℝ)) < (t : ℝ) := lt_trans (lt_of_le_of_lt
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT₀) ht_real
            have h1q : 1 < r2.toReal * (q : ℝ) * (t : ℝ) := by rwa [div_lt_iff₀ hq_pos, mul_comm] at h1t
            have hnr : 0 ≤ r2.toReal * (r : ℝ) := mul_nonneg (le_of_lt hr2_pos) (Nat.cast_nonneg r)
            rw [hz1_abs]; push_cast; linarith
          have hp2_gt : f3.toReal * (z2.natAbs : ℝ) < (pRad f z2 : ℝ) := by
            apply pRad_gt_of_xZ_gt f hz2_ne h2m.1
            have hq_pos : (0 : ℝ) < f3.toReal * ((p + q : ℕ) : ℝ) := mul_pos hf3_pos (by positivity)
            have h1t : 1 / (f3.toReal * ((p + q : ℕ) : ℝ)) < (t : ℝ) := lt_trans (lt_of_le_of_lt
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hT₀) ht_real
            have h1q : 1 < f3.toReal * ((p + q : ℕ) : ℝ) * (t : ℝ) := by rwa [div_lt_iff₀ hq_pos, mul_comm] at h1t
            have hnr : 0 ≤ f3.toReal * (r : ℝ) := mul_nonneg (le_of_lt hf3_pos) (Nat.cast_nonneg r)
            rw [hz2_abs]; push_cast at h1q ⊢; linarith
          have hp2_le : (pRad f z2 : ℝ) ≤ U3.toReal * (z2.natAbs : ℝ) := by
            apply pRad_le_of_xZ_le f hz2_ne
            have h2u := h2m.2
            dsimp only [t2] at h2u
            cases hU : U3.eqOne <;> simp only [hU, Bool.false_eq_true, ↓reduceIte] at h2u
            · exact le_of_lt h2u
            · exact h2u
          have hp3_gt : f4.toReal * (z3.natAbs : ℝ) < (pRad f z3 : ℝ) := by
            apply pRad_gt_of_xZ_gt f hz3_ne h3m.1
            have hq_pos : (0 : ℝ) < f4.toReal * ((2 * p + q : ℕ) : ℝ) := mul_pos hf4_pos (by positivity)
            have h1t : 1 / (f4.toReal * ((2 * p + q : ℕ) : ℝ)) < (t : ℝ) := lt_trans (lt_of_le_of_lt
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hT₀) ht_real
            have h1q : 1 < f4.toReal * ((2 * p + q : ℕ) : ℝ) * (t : ℝ) := by rwa [div_lt_iff₀ hq_pos, mul_comm] at h1t
            have hnr : 0 ≤ f4.toReal * (r : ℝ) := mul_nonneg (le_of_lt hf4_pos) (Nat.cast_nonneg r)
            rw [hz3_abs]; push_cast at h1q ⊢; linarith
          -- Chain `pRad f z0 < pRad f z1 < pRad f z2 < pRad f z3`
          have h01 : pRad f z0 < pRad f z1 := by
            have ha0 : (pRad f z0 : ℝ) ≤ ((p - q : ℕ) : ℝ) * (t : ℝ) := by
              have := le_trans (pRad_le_natAbs f z0) hz0_abs
              exact_mod_cast this
            have ha1 : ((p - q : ℕ) : ℝ) * (t : ℝ) ≤ r2.toReal * (z1.natAbs : ℝ) := by
              have hmt := mul_le_mul_of_nonneg_right hr2_ineq (Nat.cast_nonneg (α := ℝ) t)
              have hnr : 0 ≤ r2.toReal * (r : ℝ) := mul_nonneg (le_of_lt hr2_pos) (Nat.cast_nonneg r)
              rw [hz1_abs]; push_cast; linarith
            exact_mod_cast lt_of_le_of_lt (le_trans ha0 ha1) hp1_gt
          have h12 : pRad f z1 < pRad f z2 := by
            have ha1 : (pRad f z1 : ℝ) ≤ (z1.natAbs : ℝ) := by exact_mod_cast pRad_le_natAbs f z1
            have hgap_t : (L : ℝ) / (f3.toReal * ((p + q : ℕ) : ℝ) - (q : ℝ)) < (t : ℝ) :=
              lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀) ht_real
            have hLlt : (L : ℝ) < (t : ℝ) * (f3.toReal * ((p + q : ℕ) : ℝ) - (q : ℝ)) :=
              (div_lt_iff₀ hf3_gap).mp hgap_t
            have hrL : (r : ℝ) < (L : ℝ) := by exact_mod_cast hr
            have ha2 : (z1.natAbs : ℝ) < f3.toReal * (z2.natAbs : ℝ) := by
              have hnr : 0 ≤ f3.toReal * (r : ℝ) := mul_nonneg (le_of_lt hf3_pos) (Nat.cast_nonneg r)
              rw [hz1_abs, hz2_abs]; push_cast at hLlt ⊢; linarith
            exact_mod_cast lt_of_le_of_lt ha1 (lt_trans ha2 hp2_gt)
          have h23 : pRad f z2 < pRad f z3 := by
            have hgap_t : U3.toReal * (L : ℝ) /
                (f4.toReal * ((2 * p + q : ℕ) : ℝ) - U3.toReal * ((p + q : ℕ) : ℝ)) < (t : ℝ) :=
              lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hT₀) ht_real
            have hLlt : U3.toReal * (L : ℝ) <
                (t : ℝ) * (f4.toReal * ((2 * p + q : ℕ) : ℝ) - U3.toReal * ((p + q : ℕ) : ℝ)) :=
              (div_lt_iff₀ hf4_gap).mp hgap_t
            have hrL : (r : ℝ) < (L : ℝ) := by exact_mod_cast hr
            have ha3 : U3.toReal * (z2.natAbs : ℝ) < f4.toReal * (z3.natAbs : ℝ) := by
              have hnr : 0 ≤ f4.toReal * (r : ℝ) := mul_nonneg (le_of_lt hf4_pos) (Nat.cast_nonneg r)
              have hUr : U3.toReal * (r : ℝ) < U3.toReal * (L : ℝ) := mul_lt_mul_of_pos_left hrL hU3_pos
              rw [hz2_abs, hz3_abs]; push_cast at hLlt ⊢; linarith
            exact_mod_cast lt_of_le_of_lt hp2_le (lt_trans ha3 hp3_gt)
          apply hfree
          apply hasMonotoneAP_four_of_pRad_strictMono f (a := z0) (d := d) hd0
          · rwa [he1]
          · rwa [he1, he2]
          · rwa [he2, he3]
        · unfold φ₁ φ₂ φ₃ FTerm.val; simp [t1, t2, t3, h1m, h2m, h3m]; norm_num
      · unfold φ₁ φ₂ φ₃ FTerm.val; simp [t1, t2, t3, h1m, h2m]; split_ifs <;> norm_num
    · unfold φ₁ φ₂ φ₃ FTerm.val; simp [t1, t2, t3, h1m]; split_ifs <;> norm_num
  -- Integrate via `harmonic_scale_shift_Zbox`
  refine ⟨6 * (L : ℝ) + 6 * (T₀ : ℝ), fun N => ?_⟩
  have hval : ∀ z : ℤ, (f3aCon U3 r2 f3 f4 yNum).val (xZ f z) = φ₁ z + φ₂ z + φ₃ z := by
    intro z; simp [f3aCon, FCon.val, φ₁, φ₂, φ₃, t1, t2, t3, add_assoc]
  have hsum_split : ∑ z ∈ Zbox N, (f3aCon U3 r2 f3 f4 yNum).val (xZ f z) / (z.natAbs : ℝ) =
      (∑ z ∈ Zbox N, φ₁ z / (z.natAbs : ℝ)) +
      (∑ z ∈ Zbox N, φ₂ z / (z.natAbs : ℝ)) +
      (∑ z ∈ Zbox N, φ₃ z / (z.natAbs : ℝ)) := by
    simp_rw [hval, add_div, Finset.sum_add_distrib]
  rw [hsum_split]
  have h1s := harmonic_scale_shift_Zbox φ₁ (fun z => (hφ_01 t1 rfl z).1) (fun z => (hφ_01 t1 rfl z).2)
    q L (by omega) ⟨(p + q) * (2 * p + q), by ring⟩ hL1 N
  have h2s := harmonic_scale_shift_Zbox φ₂ (fun z => (hφ_01 t2 rfl z).1) (fun z => (hφ_01 t2 rfl z).2)
    (p + q) L (by omega) ⟨q * (2 * p + q), by ring⟩ hL1 N
  have h3s := harmonic_scale_shift_Zbox φ₃ (fun z => (hφ_01 t3 rfl z).1) (fun z => (hφ_01 t3 rfl z).2)
    (2 * p + q) L (by omega) ⟨q * (p + q), by ring⟩ hL1 N
  have hinner : ∀ r ∈ Finset.range L,
      ∑ t ∈ Finset.Icc 1 N,
        ((φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) +
         (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) +
         (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ)))) / (t : ℝ) ≤
      4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ) := by
    intro r hr
    have hrL : r < L := Finset.mem_range.mp hr
    calc ∑ t ∈ Finset.Icc 1 N,
            ((φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) +
             (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) +
             (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ)))) / (t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 N, (4 / (t : ℝ) + if t ≤ T₀ then (6 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro t ht; rw [Finset.mem_Icc] at ht
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
          by_cases hle : t ≤ T₀
          · simp only [hle, ↓reduceIte]
            have hnum : (φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) +
                (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) +
                (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ))) ≤ 6 := by
              linarith [(hφ_01 t1 rfl ((q * t + r : ℕ) : ℤ)).2, (hφ_01 t1 rfl (-((q * t + r : ℕ) : ℤ))).2,
                (hφ_01 t2 rfl (((p + q) * t + r : ℕ) : ℤ)).2, (hφ_01 t2 rfl (-(((p + q) * t + r : ℕ) : ℤ))).2,
                (hφ_01 t3 rfl (((2 * p + q) * t + r : ℕ) : ℤ)).2, (hφ_01 t3 rfl (-(((2 * p + q) * t + r : ℕ) : ℤ))).2]
            have hdiv6 : ((φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) +
                (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) +
                (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ)))) / (t : ℝ) ≤ 6 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have h4pos : (0 : ℝ) ≤ 4 / (t : ℝ) := by positivity
            linarith
          · simp only [hle, ↓reduceIte, add_zero]
            have hp_t := hpt true r hrL t (by omega)
            have hm_t := hpt false r hrL t (by omega)
            simp only [↓reduceIte, Bool.false_eq_true] at hp_t hm_t
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith
      _ = 4 * (harmonic N : ℝ) + ∑ t ∈ Finset.Icc 1 N, (if t ≤ T₀ then (6 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← harm_Icc_eq]
          congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      _ ≤ 4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ) := by
          have hcut : ∑ t ∈ Finset.Icc 1 N, (if t ≤ T₀ then (6 : ℝ) else 0) ≤ 6 * (T₀ : ℝ) := by
            rw [← Finset.sum_filter]
            have hsub : (Finset.Icc 1 N).filter (fun t => t ≤ T₀) ⊆ Finset.Icc 1 T₀ := by
              intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
            calc ∑ _t ∈ (Finset.Icc 1 N).filter (fun t => t ≤ T₀), (6 : ℝ)
                ≤ ∑ _t ∈ Finset.Icc 1 T₀, (6 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
              _ = 6 * (T₀ : ℝ) := by simp [mul_comm]
          linarith
  have hcombine :
      (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) / (t : ℝ)) +
      (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) / (t : ℝ)) +
      (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ))) / (t : ℝ)) ≤
      (L : ℝ) * (4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ)) := by
    have heq :
        (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) / (t : ℝ)) +
        (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) / (t : ℝ)) +
        (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ))) / (t : ℝ)) =
        ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          ((φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) +
           (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) +
           (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ)))) / (t : ℝ) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro t _; ring
    rw [heq]
    calc ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
            ((φ₁ ((q * t + r : ℕ) : ℤ) + φ₁ (-((q * t + r : ℕ) : ℤ))) +
             (φ₂ (((p + q) * t + r : ℕ) : ℤ) + φ₂ (-(((p + q) * t + r : ℕ) : ℤ))) +
             (φ₃ (((2 * p + q) * t + r : ℕ) : ℤ) + φ₃ (-(((2 * p + q) * t + r : ℕ) : ℤ)))) / (t : ℝ)
        ≤ ∑ _r ∈ Finset.range L, (4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ)) := Finset.sum_le_sum hinner
      _ = (L : ℝ) * (4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hscaled := mul_le_mul_of_nonneg_left hcombine (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
  have hcancel : (1 / (L : ℝ)) * ((L : ℝ) * (4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ))) =
      4 * (harmonic N : ℝ) + 6 * (T₀ : ℝ) := by field_simp
  rw [hcancel] at hscaled
  linarith


/-! ### Part 5D: Unconditional Pointwise & Harmonic Bounds for `ChainT1_cycle` -/

/-- Decidable `Nat` side-condition checker for a single hop ratio `P / Q`. -/
def hopOK (a b u : FFrac) (P Q : ℕ) : Bool :=
  Nat.blt Q P && Nat.blt P (2 * Q) &&
  Nat.blt (Q * b.den) (b.num * P) &&
  Nat.blt ((2 * Q - P) * a.den) (a.num * Q) &&
  Nat.blt (3 * Q * u.den) (2 * P * u.den + u.num * (2 * Q - P)) &&
  Nat.blt (2 * P * u.den) (3 * Q * u.den + u.num * (2 * Q - P))

/-- Decidable `Nat` side-condition checker for an all-paid `ChainT1` odd cycle of ratio `t = m/n`. -/
def validChainT1 (a b u : FFrac) (k m n : ℕ) : Bool :=
  a.pos && b.pos && u.pos && a.le b &&
  Nat.blt a.num a.den && Nat.blt b.num b.den && Nat.blt u.num u.den &&
  Nat.blt 0 k && Nat.blt 0 n && Nat.blt n m &&
  hopOK a b u (m ^ k) (n ^ k) &&
  hopOK a b u (m ^ (k + 1)) (n ^ (k + 1))

def chainT1Con (a b u : FFrac) (k yNum : ℕ) : FCon :=
  ⟨[⟨k, a, ⟨1, 1⟩, true⟩, ⟨k + 1, b, ⟨1, 1⟩, true⟩, ⟨2 * k + 1, u, ⟨1, 1⟩, true⟩], 3 * k + 1, yNum⟩

private theorem chainT1Con_valid {a b u : FFrac} {k m n yNum : ℕ}
    (hv : validChainT1 a b u k m n = true) : (chainT1Con a b u k yNum).valid = true := by
  unfold validChainT1 FFrac.pos at hv
  simp only [Bool.and_eq_true, Nat.blt_eq] at hv
  unfold chainT1Con FCon.valid FTerm.valid FFrac.posDen
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq]
  refine ⟨⟨hv.1.1.1.1.1.1.1.1.1.1.1.2, Nat.one_pos⟩,
    ⟨hv.1.1.1.1.1.1.1.1.1.1.2.2, Nat.one_pos⟩,
    ⟨hv.1.1.1.1.1.1.1.1.1.2.2, Nat.one_pos⟩⟩

theorem forbid_ChainT1_hop (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    {Xc Yc L : ℕ} (hX0 : 0 < Xc) (hXY : Xc < Yc) (hY2X : Yc < 2 * Xc)
    (hb_ok : (Xc : ℝ) < b * (Yc : ℝ))
    (ha_ok : ((2 * Xc - Yc : ℕ) : ℝ) < a * (Xc : ℝ))
    (hu_ok1 : 3 * (Xc : ℝ) - 2 * (Yc : ℝ) < u * ((2 * Xc - Yc : ℕ) : ℝ))
    (hu_ok2 : 2 * (Yc : ℝ) - 3 * (Xc : ℝ) < u * ((2 * Xc - Yc : ℕ) : ℝ)) :
    ∃ T₀ : ℕ, ∀ (sgn : Bool) (r : ℕ), r < L → ∀ t : ℕ, T₀ < t →
      let z1 : ℤ := if sgn then (((2 * Xc - Yc) * t + r : ℕ) : ℤ) else -(((2 * Xc - Yc) * t + r : ℕ) : ℤ)
      let z2 : ℤ := if sgn then ((Xc * t + r : ℕ) : ℤ) else -((Xc * t + r : ℕ) : ℤ)
      let z3 : ℤ := if sgn then ((Yc * t + r : ℕ) : ℤ) else -((Yc * t + r : ℕ) : ℤ)
      ¬ (b < xZ f z3 ∧ a < xZ f z2 ∧ u < xZ f z1) := by
  let Zc : ℕ := 2 * Xc - Yc
  have hZc_pos : 0 < Zc := by omega
  have hgap_b : 0 < b * (Yc : ℝ) - (Xc : ℝ) := by linarith
  have hgap_a : 0 < a * (Xc : ℝ) - (Zc : ℝ) := by linarith
  have hWabs : |(3 * (Xc : ℝ) - 2 * (Yc : ℝ))| < u * (Zc : ℝ) := abs_lt.mpr ⟨by linarith, hu_ok1⟩
  have hgap_u : 0 < u * (Zc : ℝ) - |(3 * (Xc : ℝ) - 2 * (Yc : ℝ))| := by linarith
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max
    (max (1 / (b * (Yc : ℝ))) (max (1 / (a * (Xc : ℝ))) (1 / (u * (Zc : ℝ)))))
    (max ((L : ℝ) / (b * (Yc : ℝ) - (Xc : ℝ)))
      (max ((L : ℝ) / (a * (Xc : ℝ) - (Zc : ℝ)))
        ((L : ℝ) / (u * (Zc : ℝ) - |(3 * (Xc : ℝ) - 2 * (Yc : ℝ))|)))))
  refine ⟨T₀, fun sgn r hr t ht => ?_⟩
  dsimp only
  rintro ⟨h3, h2, h1⟩
  set z1 : ℤ := if sgn then ((Zc * t + r : ℕ) : ℤ) else -((Zc * t + r : ℕ) : ℤ)
  set z2 : ℤ := if sgn then ((Xc * t + r : ℕ) : ℤ) else -((Xc * t + r : ℕ) : ℤ)
  set z3 : ℤ := if sgn then ((Yc * t + r : ℕ) : ℤ) else -((Yc * t + r : ℕ) : ℤ)
  set Wc : ℤ := 3 * (Xc : ℤ) - 2 * (Yc : ℤ)
  set z0 : ℤ := if sgn then Wc * (t : ℤ) + (r : ℤ) else -(Wc * (t : ℤ) + (r : ℤ))
  set d : ℤ := if sgn then ((Yc : ℤ) - (Xc : ℤ)) * (t : ℤ) else -(((Yc : ℤ) - (Xc : ℤ)) * (t : ℤ))
  have ht_real : (T₀ : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < t := by
    have h0 : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
    have : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt h0 ht_real
    exact_mod_cast this
  have hd0 : d ≠ 0 := by
    have : ((Yc : ℤ) - (Xc : ℤ)) * (t : ℤ) ≠ 0 := by
      apply mul_ne_zero <;> omega
    cases sgn <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;> omega
  have he1 : z0 + d = z1 := by
    have hZcast : (Zc : ℤ) = 2 * (Xc : ℤ) - (Yc : ℤ) := by dsimp [Zc]; omega
    cases sgn <;> simp only [z0, z1, d, Wc, Bool.false_eq_true, ↓reduceIte] <;>
      push_cast [hZcast] <;> ring
  have he2 : z0 + 2 * d = z2 := by
    cases sgn <;> simp only [z0, z2, d, Wc, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  have he3 : z0 + 3 * d = z3 := by
    cases sgn <;> simp only [z0, z3, d, Wc, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  have hz1_abs : z1.natAbs = Zc * t + r := by
    cases sgn <;> simp only [z1, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hz2_abs : z2.natAbs = Xc * t + r := by
    cases sgn <;> simp only [z2, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hz3_abs : z3.natAbs = Yc * t + r := by
    cases sgn <;> simp only [z3, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hz1_ne : z1 ≠ 0 := by
    intro h; have h0 := congrArg Int.natAbs h; rw [hz1_abs] at h0
    simp only [Int.natAbs_zero] at h0; have : 0 < Zc * t := mul_pos hZc_pos ht0; omega
  have hz2_ne : z2 ≠ 0 := by
    intro h; have h0 := congrArg Int.natAbs h; rw [hz2_abs] at h0
    simp only [Int.natAbs_zero] at h0; have : 0 < Xc * t := mul_pos hX0 ht0; omega
  have hz3_ne : z3 ≠ 0 := by
    intro h; have h0 := congrArg Int.natAbs h; rw [hz3_abs] at h0
    simp only [Int.natAbs_zero] at h0; have : 0 < Yc * t := mul_pos (by omega) ht0; omega
  have hz0_abs : (z0.natAbs : ℝ) ≤ |(3 * (Xc : ℝ) - 2 * (Yc : ℝ))| * (t : ℝ) + (r : ℝ) := by
    have hEq : (z0.natAbs : ℝ) = |(Wc : ℝ) * (t : ℝ) + (r : ℝ)| := by
      have hcast : ((z0.natAbs : ℕ) : ℝ) = |(z0 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]
      cases sgn <;> simp only [z0, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, abs_neg,
        Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hEq]
    have htri := abs_add_le ((Wc : ℝ) * (t : ℝ)) (r : ℝ)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] at htri
    have hWc : (Wc : ℝ) = 3 * (Xc : ℝ) - 2 * (Yc : ℝ) := by dsimp only [Wc]; push_cast; ring
    rw [hWc] at htri ⊢
    exact htri
  have hp1_gt : u * (z1.natAbs : ℝ) < (pRad f z1 : ℝ) := by
    apply pRad_gt_of_xZ_gt f hz1_ne h1
    have hpos : (0 : ℝ) < u * (Zc : ℝ) := mul_pos hu (by exact_mod_cast hZc_pos)
    have h1t : 1 / (u * (Zc : ℝ)) < (t : ℝ) := lt_trans (lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT₀) ht_real
    have h1q : 1 < u * (Zc : ℝ) * (t : ℝ) := by rwa [div_lt_iff₀ hpos, mul_comm] at h1t
    have hnr : 0 ≤ u * (r : ℝ) := mul_nonneg (le_of_lt hu) (Nat.cast_nonneg r)
    rw [hz1_abs]; push_cast; linarith
  have hp2_gt : a * (z2.natAbs : ℝ) < (pRad f z2 : ℝ) := by
    apply pRad_gt_of_xZ_gt f hz2_ne h2
    have hpos : (0 : ℝ) < a * (Xc : ℝ) := mul_pos ha (by exact_mod_cast hX0)
    have h1t : 1 / (a * (Xc : ℝ)) < (t : ℝ) := lt_trans (lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT₀) ht_real
    have h1q : 1 < a * (Xc : ℝ) * (t : ℝ) := by rwa [div_lt_iff₀ hpos, mul_comm] at h1t
    have hnr : 0 ≤ a * (r : ℝ) := mul_nonneg (le_of_lt ha) (Nat.cast_nonneg r)
    rw [hz2_abs]; push_cast; linarith
  have hp3_gt : b * (z3.natAbs : ℝ) < (pRad f z3 : ℝ) := by
    apply pRad_gt_of_xZ_gt f hz3_ne h3
    have hpos : (0 : ℝ) < b * (Yc : ℝ) := mul_pos hb (by exact_mod_cast (by omega : 0 < Yc))
    have h1t : 1 / (b * (Yc : ℝ)) < (t : ℝ) := lt_trans (lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀) ht_real
    have h1q : 1 < b * (Yc : ℝ) * (t : ℝ) := by rwa [div_lt_iff₀ hpos, mul_comm] at h1t
    have hnr : 0 ≤ b * (r : ℝ) := mul_nonneg (le_of_lt hb) (Nat.cast_nonneg r)
    rw [hz3_abs]; push_cast; linarith
  have hrL : (r : ℝ) < (L : ℝ) := by exact_mod_cast hr
  have h01 : pRad f z0 < pRad f z1 := by
    have ha0 : (pRad f z0 : ℝ) ≤ (z0.natAbs : ℝ) := by exact_mod_cast pRad_le_natAbs f z0
    have hgt : (L : ℝ) / (u * (Zc : ℝ) - |(3 * (Xc : ℝ) - 2 * (Yc : ℝ))|) < (t : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT₀) ht_real
    have hLlt : (L : ℝ) < (t : ℝ) * (u * (Zc : ℝ) - |(3 * (Xc : ℝ) - 2 * (Yc : ℝ))|) :=
      (div_lt_iff₀ hgap_u).mp hgt
    have ha1 : (z0.natAbs : ℝ) < u * (z1.natAbs : ℝ) := by
      have hnr : 0 ≤ u * (r : ℝ) := mul_nonneg (le_of_lt hu) (Nat.cast_nonneg r)
      rw [hz1_abs]; push_cast; linarith
    exact_mod_cast lt_of_le_of_lt ha0 (lt_trans ha1 hp1_gt)
  have h12 : pRad f z1 < pRad f z2 := by
    have ha1 : (pRad f z1 : ℝ) ≤ (z1.natAbs : ℝ) := by exact_mod_cast pRad_le_natAbs f z1
    have hgt : (L : ℝ) / (a * (Xc : ℝ) - (Zc : ℝ)) < (t : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT₀) ht_real
    have hLlt : (L : ℝ) < (t : ℝ) * (a * (Xc : ℝ) - (Zc : ℝ)) :=
      (div_lt_iff₀ hgap_a).mp hgt
    have ha2 : (z1.natAbs : ℝ) < a * (z2.natAbs : ℝ) := by
      have hnr : 0 ≤ a * (r : ℝ) := mul_nonneg (le_of_lt ha) (Nat.cast_nonneg r)
      rw [hz1_abs, hz2_abs]; push_cast; linarith
    exact_mod_cast lt_of_le_of_lt ha1 (lt_trans ha2 hp2_gt)
  have h23 : pRad f z2 < pRad f z3 := by
    have ha2 : (pRad f z2 : ℝ) ≤ (z2.natAbs : ℝ) := by exact_mod_cast pRad_le_natAbs f z2
    have hgt : (L : ℝ) / (b * (Yc : ℝ) - (Xc : ℝ)) < (t : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀) ht_real
    have hLlt : (L : ℝ) < (t : ℝ) * (b * (Yc : ℝ) - (Xc : ℝ)) :=
      (div_lt_iff₀ hgap_b).mp hgt
    have ha3 : (z2.natAbs : ℝ) < b * (z3.natAbs : ℝ) := by
      have hnr : 0 ≤ b * (r : ℝ) := mul_nonneg (le_of_lt hb) (Nat.cast_nonneg r)
      rw [hz2_abs, hz3_abs]; push_cast; linarith
    exact_mod_cast lt_of_le_of_lt ha2 (lt_trans ha3 hp3_gt)
  apply hfree
  apply hasMonotoneAP_four_of_pRad_strictMono f (a := z0) (d := d) hd0
  · rwa [he1]
  · rwa [he1, he2]
  · rwa [he2, he3]

private theorem hopOK_real {a b u : FFrac} {P Q : ℕ}
    (ha_d : 0 < a.den) (hb_d : 0 < b.den) (hu_d : 0 < u.den)
    (hok : hopOK a b u P Q = true) :
    Q < P ∧ P < 2 * Q ∧
    (Q : ℝ) < b.toReal * (P : ℝ) ∧
    ((2 * Q - P : ℕ) : ℝ) < a.toReal * (Q : ℝ) ∧
    3 * (Q : ℝ) - 2 * (P : ℝ) < u.toReal * ((2 * Q - P : ℕ) : ℝ) ∧
    2 * (P : ℝ) - 3 * (Q : ℝ) < u.toReal * ((2 * Q - P : ℕ) : ℝ) := by
  unfold hopOK at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨hQP, hP2Q⟩, hb⟩, ha⟩, hu1⟩, hu2⟩ := hok
  refine ⟨hQP, hP2Q, ?_, ?_, ?_, ?_⟩
  · unfold FFrac.toReal
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by exact_mod_cast hb_d)]
    exact_mod_cast hb
  · unfold FFrac.toReal
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by exact_mod_cast ha_d)]
    exact_mod_cast ha
  · unfold FFrac.toReal
    have hu1' : ((3 * Q * u.den : ℕ) : ℝ) < ((2 * P * u.den + u.num * (2 * Q - P) : ℕ) : ℝ) := by
      exact_mod_cast hu1
    have hd : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast hu_d
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
    push_cast at hu1' ⊢; linarith
  · unfold FFrac.toReal
    have hu2' : ((2 * P * u.den : ℕ) : ℝ) < ((3 * Q * u.den + u.num * (2 * Q - P) : ℕ) : ℝ) := by
      exact_mod_cast hu2
    have hd : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast hu_d
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
    push_cast at hu2' ⊢; linarith

private theorem chainT1_avg_combine
    (indA indB indU : ℤ → ℝ) (X Y Z W : ℕ → ℕ) (k L T₀ N : ℕ)
    (hL1 : 1 ≤ L)
    (hA01 : ∀ z, 0 ≤ indA z ∧ indA z ≤ 1)
    (hB01 : ∀ z, 0 ≤ indB z ∧ indB z ≤ 1)
    (hU01 : ∀ z, 0 ≤ indU z ∧ indU z ≤ 1)
    (hX_pos : ∀ i < k, 1 ≤ X i) (hY_pos : ∀ i < k + 1, 1 ≤ Y i)
    (hZ_pos : ∀ i < k + 1, 1 ≤ Z i) (hW_pos : ∀ i < k, 1 ≤ W i)
    (hX_dvd : ∀ i < k, X i ∣ L) (hY_dvd : ∀ i < k + 1, Y i ∣ L)
    (hZ_dvd : ∀ i < k + 1, Z i ∣ L) (hW_dvd : ∀ i < k, W i ∣ L)
    (hpt : ∀ (sgn : Bool) (r : ℕ), r < L → ∀ t : ℕ, T₀ < t →
      let mk : ℕ → ℤ := fun c => if sgn then ((c * t + r : ℕ) : ℤ) else -((c * t + r : ℕ) : ℤ)
      (∑ i ∈ Finset.range k, indA (mk (X i))) +
      (∑ i ∈ Finset.range (k + 1), indB (mk (Y i))) +
      (∑ i ∈ Finset.range (k + 1), indU (mk (Z i))) +
      (∑ i ∈ Finset.range k, indU (mk (W i))) ≤ (3 * k + 1 : ℕ)) :
    (k : ℝ) * (∑ z ∈ Zbox N, indA z / (z.natAbs : ℝ)) +
    ((k + 1 : ℕ) : ℝ) * (∑ z ∈ Zbox N, indB z / (z.natAbs : ℝ)) +
    ((k + 1 : ℕ) : ℝ) * (∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ)) +
    (k : ℝ) * (∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ)) ≤
      ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) +
      (2 * ((4 * k + 2 : ℕ) : ℝ) * (L : ℝ) + 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ)) := by
  let avg : (ℤ → ℝ) → ℕ → ℝ := fun φ c =>
    (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
      (φ ((c * t + r : ℕ) : ℤ) + φ (-((c * t + r : ℕ) : ℤ))) / (t : ℝ)
  have hSA : (k : ℝ) * ∑ z ∈ Zbox N, indA z / (z.natAbs : ℝ) ≤
      (k : ℝ) * (2 * (L : ℝ)) + ∑ i ∈ Finset.range k, avg indA (X i) := by
    have hstep : ∀ i ∈ Finset.range k,
        ∑ z ∈ Zbox N, indA z / (z.natAbs : ℝ) ≤ 2 * (L : ℝ) + avg indA (X i) := fun i hi =>
      harmonic_scale_shift_Zbox indA (fun z => (hA01 z).1) (fun z => (hA01 z).2)
        (X i) L (hX_pos i (Finset.mem_range.mp hi)) (hX_dvd i (Finset.mem_range.mp hi)) hL1 N
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hSB : ((k + 1 : ℕ) : ℝ) * ∑ z ∈ Zbox N, indB z / (z.natAbs : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (2 * (L : ℝ)) + ∑ i ∈ Finset.range (k + 1), avg indB (Y i) := by
    have hstep : ∀ i ∈ Finset.range (k + 1),
        ∑ z ∈ Zbox N, indB z / (z.natAbs : ℝ) ≤ 2 * (L : ℝ) + avg indB (Y i) := fun i hi =>
      harmonic_scale_shift_Zbox indB (fun z => (hB01 z).1) (fun z => (hB01 z).2)
        (Y i) L (hY_pos i (Finset.mem_range.mp hi)) (hY_dvd i (Finset.mem_range.mp hi)) hL1 N
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hSU1 : ((k + 1 : ℕ) : ℝ) * ∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (2 * (L : ℝ)) + ∑ i ∈ Finset.range (k + 1), avg indU (Z i) := by
    have hstep : ∀ i ∈ Finset.range (k + 1),
        ∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ) ≤ 2 * (L : ℝ) + avg indU (Z i) := fun i hi =>
      harmonic_scale_shift_Zbox indU (fun z => (hU01 z).1) (fun z => (hU01 z).2)
        (Z i) L (hZ_pos i (Finset.mem_range.mp hi)) (hZ_dvd i (Finset.mem_range.mp hi)) hL1 N
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hSU2 : (k : ℝ) * ∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ) ≤
      (k : ℝ) * (2 * (L : ℝ)) + ∑ i ∈ Finset.range k, avg indU (W i) := by
    have hstep : ∀ i ∈ Finset.range k,
        ∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ) ≤ 2 * (L : ℝ) + avg indU (W i) := fun i hi =>
      harmonic_scale_shift_Zbox indU (fun z => (hU01 z).1) (fun z => (hU01 z).2)
        (W i) L (hW_pos i (Finset.mem_range.mp hi)) (hW_dvd i (Finset.mem_range.mp hi)) hL1 N
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have havg_sum :
      (∑ i ∈ Finset.range k, avg indA (X i)) +
      (∑ i ∈ Finset.range (k + 1), avg indB (Y i)) +
      (∑ i ∈ Finset.range (k + 1), avg indU (Z i)) +
      (∑ i ∈ Finset.range k, avg indU (W i)) ≤
      ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) + 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ) := by
    have hpull : ∀ (m' : ℕ) (φ : ℤ → ℝ) (c : ℕ → ℕ),
        ∑ i ∈ Finset.range m', avg φ (c i) =
          (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
            (∑ i ∈ Finset.range m', (φ ((c i * t + r : ℕ) : ℤ) + φ (-((c i * t + r : ℕ) : ℤ)))) / (t : ℝ) := by
      intro m' φ c; dsimp only [avg]; rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _; rw [Finset.sum_div]
    rw [hpull k indA X, hpull (k + 1) indB Y, hpull (k + 1) indU Z, hpull k indU W]
    have hmerge :
        (1 / (L : ℝ)) * (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          (∑ i ∈ Finset.range k, (indA ((X i * t + r : ℕ) : ℤ) + indA (-((X i * t + r : ℕ) : ℤ)))) / (t : ℝ)) +
        (1 / (L : ℝ)) * (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          (∑ i ∈ Finset.range (k + 1), (indB ((Y i * t + r : ℕ) : ℤ) + indB (-((Y i * t + r : ℕ) : ℤ)))) / (t : ℝ)) +
        (1 / (L : ℝ)) * (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          (∑ i ∈ Finset.range (k + 1), (indU ((Z i * t + r : ℕ) : ℤ) + indU (-((Z i * t + r : ℕ) : ℤ)))) / (t : ℝ)) +
        (1 / (L : ℝ)) * (∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          (∑ i ∈ Finset.range k, (indU ((W i * t + r : ℕ) : ℤ) + indU (-((W i * t + r : ℕ) : ℤ)))) / (t : ℝ)) =
        (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N,
          (((∑ i ∈ Finset.range k, indA ((X i * t + r : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range (k + 1), indB ((Y i * t + r : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range (k + 1), indU ((Z i * t + r : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range k, indU ((W i * t + r : ℕ) : ℤ))) +
           ((∑ i ∈ Finset.range k, indA (-((X i * t + r : ℕ) : ℤ))) +
            (∑ i ∈ Finset.range (k + 1), indB (-((Y i * t + r : ℕ) : ℤ))) +
            (∑ i ∈ Finset.range (k + 1), indU (-((Z i * t + r : ℕ) : ℤ))) +
            (∑ i ∈ Finset.range k, indU (-((W i * t + r : ℕ) : ℤ))))) / (t : ℝ) := by
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro t _
      simp_rw [Finset.sum_add_distrib]; ring
    rw [hmerge]
    have hinner : ∀ r ∈ Finset.range L,
        ∑ t ∈ Finset.Icc 1 N,
          (((∑ i ∈ Finset.range k, indA ((X i * t + r : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range (k + 1), indB ((Y i * t + r : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range (k + 1), indU ((Z i * t + r : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range k, indU ((W i * t + r : ℕ) : ℤ))) +
           ((∑ i ∈ Finset.range k, indA (-((X i * t + r : ℕ) : ℤ))) +
            (∑ i ∈ Finset.range (k + 1), indB (-((Y i * t + r : ℕ) : ℤ))) +
            (∑ i ∈ Finset.range (k + 1), indU (-((Z i * t + r : ℕ) : ℤ))) +
            (∑ i ∈ Finset.range k, indU (-((W i * t + r : ℕ) : ℤ))))) / (t : ℝ) ≤
        ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) + 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ) := by
      intro r hr
      have hrL : r < L := Finset.mem_range.mp hr
      calc _ ≤ ∑ t ∈ Finset.Icc 1 N,
              (2 * ((3 * k + 1 : ℕ) : ℝ) / (t : ℝ) +
                if t ≤ T₀ then 2 * ((4 * k + 2 : ℕ) : ℝ) else 0) := by
            apply Finset.sum_le_sum; intro t ht; rw [Finset.mem_Icc] at ht
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
            by_cases hle : t ≤ T₀
            · simp only [hle, ↓reduceIte]
              have hb1 : ∀ (m' : ℕ) (g : ℕ → ℝ), (∀ i, g i ≤ 1) → ∑ i ∈ Finset.range m', g i ≤ (m' : ℝ) := by
                intro m' g hg
                calc ∑ i ∈ Finset.range m', g i ≤ ∑ _i ∈ Finset.range m', (1 : ℝ) := Finset.sum_le_sum (fun i _ => hg i)
                  _ = (m' : ℝ) := by simp
              have hnum_le :
                  (((∑ i ∈ Finset.range k, indA ((X i * t + r : ℕ) : ℤ)) +
                    (∑ i ∈ Finset.range (k + 1), indB ((Y i * t + r : ℕ) : ℤ)) +
                    (∑ i ∈ Finset.range (k + 1), indU ((Z i * t + r : ℕ) : ℤ)) +
                    (∑ i ∈ Finset.range k, indU ((W i * t + r : ℕ) : ℤ))) +
                   ((∑ i ∈ Finset.range k, indA (-((X i * t + r : ℕ) : ℤ))) +
                    (∑ i ∈ Finset.range (k + 1), indB (-((Y i * t + r : ℕ) : ℤ))) +
                    (∑ i ∈ Finset.range (k + 1), indU (-((Z i * t + r : ℕ) : ℤ))) +
                    (∑ i ∈ Finset.range k, indU (-((W i * t + r : ℕ) : ℤ))))) ≤ 2 * ((4 * k + 2 : ℕ) : ℝ) := by
                have s1 := hb1 k (fun i => indA ((X i * t + r : ℕ) : ℤ)) (fun i => (hA01 _).2)
                have s2 := hb1 (k + 1) (fun i => indB ((Y i * t + r : ℕ) : ℤ)) (fun i => (hB01 _).2)
                have s3 := hb1 (k + 1) (fun i => indU ((Z i * t + r : ℕ) : ℤ)) (fun i => (hU01 _).2)
                have s4 := hb1 k (fun i => indU ((W i * t + r : ℕ) : ℤ)) (fun i => (hU01 _).2)
                have s5 := hb1 k (fun i => indA (-((X i * t + r : ℕ) : ℤ))) (fun i => (hA01 _).2)
                have s6 := hb1 (k + 1) (fun i => indB (-((Y i * t + r : ℕ) : ℤ))) (fun i => (hB01 _).2)
                have s7 := hb1 (k + 1) (fun i => indU (-((Z i * t + r : ℕ) : ℤ))) (fun i => (hU01 _).2)
                have s8 := hb1 k (fun i => indU (-((W i * t + r : ℕ) : ℤ))) (fun i => (hU01 _).2)
                push_cast at s1 s2 s3 s4 s5 s6 s7 s8 ⊢; linarith
              have hdiv_le :
                  (((∑ i ∈ Finset.range k, indA ((X i * t + r : ℕ) : ℤ)) +
                    (∑ i ∈ Finset.range (k + 1), indB ((Y i * t + r : ℕ) : ℤ)) +
                    (∑ i ∈ Finset.range (k + 1), indU ((Z i * t + r : ℕ) : ℤ)) +
                    (∑ i ∈ Finset.range k, indU ((W i * t + r : ℕ) : ℤ))) +
                   ((∑ i ∈ Finset.range k, indA (-((X i * t + r : ℕ) : ℤ))) +
                    (∑ i ∈ Finset.range (k + 1), indB (-((Y i * t + r : ℕ) : ℤ))) +
                    (∑ i ∈ Finset.range (k + 1), indU (-((Z i * t + r : ℕ) : ℤ))) +
                    (∑ i ∈ Finset.range k, indU (-((W i * t + r : ℕ) : ℤ))))) / (t : ℝ) ≤
                  2 * ((4 * k + 2 : ℕ) : ℝ) := by
                rw [div_le_iff₀ (by linarith)]
                have h2pos : (0 : ℝ) ≤ 2 * ((4 * k + 2 : ℕ) : ℝ) := by positivity
                have hmul1 : 2 * ((4 * k + 2 : ℕ) : ℝ) ≤ 2 * ((4 * k + 2 : ℕ) : ℝ) * (t : ℝ) := by nlinarith
                linarith
              have hpos0 : (0 : ℝ) ≤ 2 * ((3 * k + 1 : ℕ) : ℝ) / (t : ℝ) := by positivity
              linarith
            · simp only [hle, ↓reduceIte, add_zero]
              have hp_t := hpt true r hrL t (by omega)
              have hm_t := hpt false r hrL t (by omega)
              simp only [↓reduceIte, Bool.false_eq_true] at hp_t hm_t
              apply div_le_div_of_nonneg_right _ (by linarith)
              linarith
        _ = ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) +
            ∑ t ∈ Finset.Icc 1 N, (if t ≤ T₀ then 2 * ((4 * k + 2 : ℕ) : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, ← harm_Icc_eq]
            congr 1; rw [show ((3 * k + 1 : ℕ) : ℝ) * (2 * ∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ)) =
                (2 * ((3 * k + 1 : ℕ) : ℝ)) * ∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ) by ring,
                Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t _; ring
        _ ≤ ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) + 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ) := by
            have hcut : ∑ t ∈ Finset.Icc 1 N, (if t ≤ T₀ then 2 * ((4 * k + 2 : ℕ) : ℝ) else 0) ≤
                2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ) := by
              rw [← Finset.sum_filter]
              have hsub : (Finset.Icc 1 N).filter (fun t => t ≤ T₀) ⊆ Finset.Icc 1 T₀ := by
                intro t ht; simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢; omega
              calc ∑ _t ∈ (Finset.Icc 1 N).filter (fun t => t ≤ T₀), 2 * ((4 * k + 2 : ℕ) : ℝ)
                  ≤ ∑ _t ∈ Finset.Icc 1 T₀, 2 * ((4 * k + 2 : ℕ) : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                _ = 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ) := by simp [mul_comm]
            linarith
    have hsum_r := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_r
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hmul := mul_le_mul_of_nonneg_left hsum_r (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
    have hcancel : (1 / (L : ℝ)) * ((L : ℝ) * (((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) +
        2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ))) =
        ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) + 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ) := by
      field_simp
    linarith
  push_cast at hSA hSB hSU1 hSU2 havg_sum ⊢
  linarith

theorem harmonic_bound_ChainT1 (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    (a b u : FFrac) (k m n yNum : ℕ)
    (hv : validChainT1 a b u k m n = true) :
    ∃ C : ℝ, ∀ N : ℕ,
      ∑ z ∈ Zbox N, (chainT1Con a b u k yNum).val (xZ f z) / (z.natAbs : ℝ) ≤
        ((3 * k + 1 : ℕ) : ℝ) * (2 * (harmonic N : ℝ)) + C := by
  unfold validChainT1 FFrac.pos at hv
  simp only [Bool.and_eq_true, Nat.blt_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha_n, ha_d⟩, ⟨hb_n, hb_d⟩⟩, ⟨hu_n, hu_d⟩⟩, hab⟩, _⟩, _⟩, _⟩,
    hk0⟩, hn0⟩, hnm⟩, hfwd_ok⟩, hbwd_ok⟩ := hv
  have ha_pos : (0 : ℝ) < a.toReal := by unfold FFrac.toReal; positivity
  have hb_pos : (0 : ℝ) < b.toReal := by unfold FFrac.toReal; positivity
  have hu_pos : (0 : ℝ) < u.toReal := by unfold FFrac.toReal; positivity
  have hab_real : a.toReal ≤ b.toReal := (ffrac_le_real_iff ha_d hb_d).mp hab
  have hm0 : 0 < m := by omega
  obtain ⟨hfk_lt, hfk_2, hfb, hfa, hfu1, hfu2⟩ := hopOK_real ha_d hb_d hu_d hfwd_ok
  obtain ⟨hbk_lt, hbk_2, hbb, hba, hbu1, hbu2⟩ := hopOK_real ha_d hb_d hu_d hbwd_ok
  -- Define exact integer cycle `X i = n^(2k - i) * m^i`, `Y i = n^(k - i) * m^(k + i)`
  let X : ℕ → ℕ := fun i => n ^ (2 * k - i) * m ^ i
  let Y : ℕ → ℕ := fun i => n ^ (k - i) * m ^ (k + i)
  let Z : ℕ → ℕ := fun i => 2 * X i - Y i
  let W : ℕ → ℕ := fun i => 2 * X i - Y (i + 1)
  let L : ℕ := m ^ (2 * k) * n ^ (2 * k) * (2 * n ^ k - m ^ k) * (2 * n ^ (k + 1) - m ^ (k + 1))
  have hL1 : 1 ≤ L := by
    have h1 : 0 < m ^ (2 * k) := pow_pos hm0 _
    have h2 : 0 < n ^ (2 * k) := pow_pos hn0 _
    have h3 : 0 < 2 * n ^ k - m ^ k := by omega
    have h4 : 0 < 2 * n ^ (k + 1) - m ^ (k + 1) := by omega
    have : 0 < L := by positivity
    omega
  have hX_pos : ∀ i, 1 ≤ X i := fun i => by
    dsimp only [X]
    have : 0 < n ^ (2 * k - i) * m ^ i := mul_pos (pow_pos hn0 _) (pow_pos hm0 _)
    omega
  have hY_pos : ∀ i, 1 ≤ Y i := fun i => by
    dsimp only [Y]
    have : 0 < n ^ (k - i) * m ^ (k + i) := mul_pos (pow_pos hn0 _) (pow_pos hm0 _)
    omega
  have hZ_eq : ∀ i ≤ k, Z i = n ^ (k - i) * m ^ i * (2 * n ^ k - m ^ k) := by
    intro i hi
    have hX_fac : X i = n ^ (k - i) * m ^ i * n ^ k := by
      dsimp only [X]; rw [mul_right_comm, ← pow_add]; congr 2; omega
    have hY_fac : Y i = n ^ (k - i) * m ^ i * m ^ k := by
      dsimp only [Y]; rw [mul_assoc, ← pow_add]; congr 2; omega
    dsimp only [Z]; rw [hX_fac, hY_fac, Nat.mul_sub_left_distrib]
    congr 1; ring
  have hW_eq : ∀ i < k, W i = n ^ (k - 1 - i) * m ^ i * (2 * n ^ (k + 1) - m ^ (k + 1)) := by
    intro i hi
    have hX_fac : X i = n ^ (k - 1 - i) * m ^ i * n ^ (k + 1) := by
      dsimp only [X]; rw [mul_right_comm, ← pow_add]; congr 2; omega
    have hY_fac : Y (i + 1) = n ^ (k - 1 - i) * m ^ i * m ^ (k + 1) := by
      dsimp only [Y]; rw [mul_assoc, ← pow_add]; congr 1
      · congr 1; omega
      · congr 1; omega
    dsimp only [W]; rw [hX_fac, hY_fac, Nat.mul_sub_left_distrib]
    congr 1; ring
  have hZ_pos : ∀ i ≤ k, 1 ≤ Z i := fun i hi => by
    rw [hZ_eq i hi]
    have : 0 < n ^ (k - i) * m ^ i * (2 * n ^ k - m ^ k) :=
      mul_pos (mul_pos (pow_pos hn0 _) (pow_pos hm0 _)) (by omega)
    omega
  have hW_pos : ∀ i < k, 1 ≤ W i := fun i hi => by
    rw [hW_eq i hi]
    have : 0 < n ^ (k - 1 - i) * m ^ i * (2 * n ^ (k + 1) - m ^ (k + 1)) :=
      mul_pos (mul_pos (pow_pos hn0 _) (pow_pos hm0 _)) (by omega)
    omega
  -- Divisibility of `X i, Y i, Z i, W i` into `L`
  have hdvd_pow : ∀ a₁ a₂ : ℕ, a₁ ≤ 2 * k → a₂ ≤ 2 * k →
      n ^ a₁ * m ^ a₂ ∣ m ^ (2 * k) * n ^ (2 * k) := by
    intro a₁ a₂ h1 h2
    refine ⟨m ^ (2 * k - a₂) * n ^ (2 * k - a₁), ?_⟩
    have e1 : n ^ a₁ * n ^ (2 * k - a₁) = n ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    have e2 : m ^ a₂ * m ^ (2 * k - a₂) = m ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    calc m ^ (2 * k) * n ^ (2 * k)
        = (m ^ a₂ * m ^ (2 * k - a₂)) * (n ^ a₁ * n ^ (2 * k - a₁)) := by rw [e1, e2]
      _ = n ^ a₁ * m ^ a₂ * (m ^ (2 * k - a₂) * n ^ (2 * k - a₁)) := by ring
  have hX_dvd : ∀ i ≤ k, X i ∣ L := fun i hi =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdvd_pow (2 * k - i) i (by omega) (by omega)) _) _
  have hY_dvd : ∀ i ≤ k, Y i ∣ L := fun i hi =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdvd_pow (k - i) (k + i) (by omega) (by omega)) _) _
  have hZ_dvd : ∀ i ≤ k, Z i ∣ L := fun i hi => by
    rw [hZ_eq i hi]
    have h1 := hdvd_pow (k - i) i (by omega) (by omega)
    exact dvd_mul_of_dvd_left (mul_dvd_mul h1 (dvd_refl _)) _
  have hW_dvd : ∀ i < k, W i ∣ L := fun i hi => by
    rw [hW_eq i hi]
    have h1 := hdvd_pow (k - 1 - i) i (by omega) (by omega)
    have h2 : n ^ (k - 1 - i) * m ^ i * (2 * n ^ (k + 1) - m ^ (k + 1)) ∣
        m ^ (2 * k) * n ^ (2 * k) * (2 * n ^ (k + 1) - m ^ (k + 1)) :=
      mul_dvd_mul h1 (dvd_refl _)
    have hLrew : L = (m ^ (2 * k) * n ^ (2 * k) * (2 * n ^ (k + 1) - m ^ (k + 1))) *
        (2 * n ^ k - m ^ k) := by dsimp only [L]; ring
    rw [hLrew]; exact dvd_mul_of_dvd_left h2 _
  -- Extract a single uniform cutoff `T₀` covering all `k + 1` forward and `k` backward hops
  have hfwd_exists : ∀ i ≤ k, ∃ T : ℕ, ∀ (sgn : Bool) (r : ℕ), r < L → ∀ t : ℕ, T < t →
      let z1 : ℤ := if sgn then ((Z i * t + r : ℕ) : ℤ) else -((Z i * t + r : ℕ) : ℤ)
      let z2 : ℤ := if sgn then ((X i * t + r : ℕ) : ℤ) else -((X i * t + r : ℕ) : ℤ)
      let z3 : ℤ := if sgn then ((Y i * t + r : ℕ) : ℤ) else -((Y i * t + r : ℕ) : ℤ)
      ¬ (b.toReal < xZ f z3 ∧ a.toReal < xZ f z2 ∧ u.toReal < xZ f z1) := by
    intro i hi
    let cfac : ℕ := n ^ (k - i) * m ^ i
    have hcf_pos : (0 : ℝ) < (cfac : ℝ) := by
      dsimp only [cfac]; positivity
    have hX_fac : X i = cfac * n ^ k := by
      dsimp only [X, cfac]; rw [mul_right_comm, ← pow_add]; congr 2; omega
    have hY_fac : Y i = cfac * m ^ k := by
      dsimp only [Y, cfac]; rw [mul_assoc, ← pow_add]; congr 2; omega
    have hXY : X i < Y i := by rw [hX_fac, hY_fac]; exact Nat.mul_lt_mul_of_pos_left hfk_lt (by positivity)
    have hY2X : Y i < 2 * X i := by
      rw [hX_fac, hY_fac]; have : 2 * (cfac * n ^ k) = cfac * (2 * n ^ k) := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hfk_2 (by positivity)
    have hZ_fac : ((2 * X i - Y i : ℕ) : ℝ) = (cfac : ℝ) * ((2 * n ^ k - m ^ k : ℕ) : ℝ) := by
      have heq := hZ_eq i hi
      dsimp only [Z] at heq
      rw [heq]
      exact Nat.cast_mul cfac (2 * n ^ k - m ^ k)
    have hXr : (X i : ℝ) = (cfac : ℝ) * ((n ^ k : ℕ) : ℝ) := by rw [hX_fac]; exact Nat.cast_mul cfac (n ^ k)
    have hYr : (Y i : ℝ) = (cfac : ℝ) * ((m ^ k : ℕ) : ℝ) := by rw [hY_fac]; exact Nat.cast_mul cfac (m ^ k)
    exact forbid_ChainT1_hop f hfree ha_pos hb_pos hu_pos (by have := hX_pos i; omega) hXY hY2X
      (by rw [hXr, hYr]; have h1 := mul_lt_mul_of_pos_left hfb hcf_pos; linarith)
      (by rw [hZ_fac, hXr]; have h1 := mul_lt_mul_of_pos_left hfa hcf_pos; linarith)
      (by rw [hZ_fac, hXr, hYr]; have h1 := mul_lt_mul_of_pos_left hfu1 hcf_pos; linarith)
      (by rw [hZ_fac, hXr, hYr]; have h1 := mul_lt_mul_of_pos_left hfu2 hcf_pos; linarith)
  have hbwd_exists : ∀ i < k, ∃ T : ℕ, ∀ (sgn : Bool) (r : ℕ), r < L → ∀ t : ℕ, T < t →
      let z1 : ℤ := if sgn then ((W i * t + r : ℕ) : ℤ) else -((W i * t + r : ℕ) : ℤ)
      let z2 : ℤ := if sgn then ((X i * t + r : ℕ) : ℤ) else -((X i * t + r : ℕ) : ℤ)
      let z3 : ℤ := if sgn then ((Y (i + 1) * t + r : ℕ) : ℤ) else -((Y (i + 1) * t + r : ℕ) : ℤ)
      ¬ (b.toReal < xZ f z3 ∧ a.toReal < xZ f z2 ∧ u.toReal < xZ f z1) := by
    intro i hi
    let cfac : ℕ := n ^ (k - 1 - i) * m ^ i
    have hcf_pos : (0 : ℝ) < (cfac : ℝ) := by dsimp only [cfac]; positivity
    have hX_fac : X i = cfac * n ^ (k + 1) := by
      dsimp only [X, cfac]; rw [mul_right_comm, ← pow_add]; congr 2; omega
    have hY_fac : Y (i + 1) = cfac * m ^ (k + 1) := by
      dsimp only [Y, cfac]; rw [mul_assoc, ← pow_add]; congr 1
      · congr 1; omega
      · congr 1; omega
    have hXY : X i < Y (i + 1) := by rw [hX_fac, hY_fac]; exact Nat.mul_lt_mul_of_pos_left hbk_lt (by positivity)
    have hY2X : Y (i + 1) < 2 * X i := by
      rw [hX_fac, hY_fac]; have : 2 * (cfac * n ^ (k + 1)) = cfac * (2 * n ^ (k + 1)) := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hbk_2 (by positivity)
    have hW_fac : ((2 * X i - Y (i + 1) : ℕ) : ℝ) =
        (cfac : ℝ) * ((2 * n ^ (k + 1) - m ^ (k + 1) : ℕ) : ℝ) := by
      have heq := hW_eq i hi
      dsimp only [W] at heq
      rw [heq]
      exact Nat.cast_mul cfac (2 * n ^ (k + 1) - m ^ (k + 1))
    have hXr : (X i : ℝ) = (cfac : ℝ) * ((n ^ (k + 1) : ℕ) : ℝ) := by
      rw [hX_fac]; exact Nat.cast_mul cfac (n ^ (k + 1))
    have hYr : (Y (i + 1) : ℝ) = (cfac : ℝ) * ((m ^ (k + 1) : ℕ) : ℝ) := by
      rw [hY_fac]; exact Nat.cast_mul cfac (m ^ (k + 1))
    exact forbid_ChainT1_hop f hfree ha_pos hb_pos hu_pos (by have := hX_pos i; omega) hXY hY2X
      (by rw [hXr, hYr]; have h1 := mul_lt_mul_of_pos_left hbb hcf_pos; linarith)
      (by rw [hW_fac, hXr]; have h1 := mul_lt_mul_of_pos_left hba hcf_pos; linarith)
      (by rw [hW_fac, hXr, hYr]; have h1 := mul_lt_mul_of_pos_left hbu1 hcf_pos; linarith)
      (by rw [hW_fac, hXr, hYr]; have h1 := mul_lt_mul_of_pos_left hbu2 hcf_pos; linarith)
  choose Tf hTf using hfwd_exists
  choose Tb hTb using hbwd_exists
  let T₀ : ℕ := max
    ((Finset.range (k + 1)).sup (fun i => if h : i ≤ k then Tf i h else 0))
    ((Finset.range k).sup (fun i => if h : i < k then Tb i h else 0))
  -- Define the three 0/1 indicator functions `indA`, `indB`, `indU` on `ℤ`
  let indA : ℤ → ℝ := fun z => by classical exact if a.toReal < xZ f z ∧ xZ f z ≤ 1 then 1 else 0
  let indB : ℤ → ℝ := fun z => by classical exact if b.toReal < xZ f z ∧ xZ f z ≤ 1 then 1 else 0
  let indU : ℤ → ℝ := fun z => by classical exact if u.toReal < xZ f z ∧ xZ f z ≤ 1 then 1 else 0
  have hind_01 : ∀ (g : ℤ → ℝ), (∀ z, g z = 0 ∨ g z = 1) → ∀ z, 0 ≤ g z ∧ g z ≤ 1 := by
    intro g hg z; rcases hg z with h | h <;> simp [h]
  have hA01 : ∀ z, indA z = 0 ∨ indA z = 1 := fun z => by classical dsimp [indA]; split_ifs <;> simp
  have hB01 : ∀ z, indB z = 0 ∨ indB z = 1 := fun z => by classical dsimp [indB]; split_ifs <;> simp
  have hU01 : ∀ z, indU z = 0 ∨ indU z = 1 := fun z => by classical dsimp [indU]; split_ifs <;> simp
  -- Pointwise odd-cycle bound for all `t > T₀`, `r < L`, both signs
  have hpt : ∀ (sgn : Bool) (r : ℕ), r < L → ∀ t : ℕ, T₀ < t →
      let mk : ℕ → ℤ := fun c => if sgn then ((c * t + r : ℕ) : ℤ) else -((c * t + r : ℕ) : ℤ)
      (∑ i ∈ Finset.range k, indA (mk (X i))) +
      (∑ i ∈ Finset.range (k + 1), indB (mk (Y i))) +
      (∑ i ∈ Finset.range (k + 1), indU (mk (Z i))) +
      (∑ i ∈ Finset.range k, indU (mk (W i))) ≤ (3 * k + 1 : ℕ) := by
    intro sgn r hr t ht
    dsimp only
    let mk : ℕ → ℤ := fun c => if sgn then ((c * t + r : ℕ) : ℤ) else -((c * t + r : ℕ) : ℤ)
    let Afun : ℕ → ℝ := fun i => 1 - indA (mk (X i))
    let Dfun : ℕ → ℝ := fun i => indB (mk (Y i))
    let Effun : ℕ → ℝ := fun i => 1 - indU (mk (Z i))
    let Ebfun : ℕ → ℝ := fun i => 1 - indU (mk (W i))
    have hdisj : Dfun 0 + Afun k ≤ 1 := by
      have hXYeq : X k = Y 0 := by dsimp only [X, Y]; simp [show 2 * k - k = k by omega]
      dsimp only [Dfun, Afun]; rw [hXYeq]
      classical dsimp only [indA, indB]
      split_ifs with h1 h2
      · norm_num
      · exfalso; exact h2 ⟨lt_of_le_of_lt hab_real h1.1, h1.2⟩
      · norm_num
      · norm_num
    have hfwd_e : ∀ i ≤ k, Dfun i * (1 - Afun i) ≤ Effun i := by
      intro i hi
      have hTi : Tf i hi < t := by
        have hle : Tf i hi ≤ T₀ := by
          refine le_trans ?_ (le_max_left _ _)
          have := Finset.le_sup (f := fun j => if h : j ≤ k then Tf j h else 0)
            (Finset.mem_range.mpr (by omega : i < k + 1))
          simpa [hi] using this
        omega
      have hforb := hTf i hi sgn r hr t hTi
      dsimp only [Dfun, Afun, Effun]
      classical dsimp only [indA, indB, indU]
      split_ifs with hb_m ha_m hu_m
      · exfalso; exact hforb ⟨hb_m.1, ha_m.1, hu_m.1⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    have hbwd_e : ∀ i < k, Dfun (i + 1) * (1 - Afun i) ≤ Ebfun i := by
      intro i hi
      have hTi : Tb i hi < t := by
        have hle : Tb i hi ≤ T₀ := by
          refine le_trans ?_ (le_max_right _ _)
          have := Finset.le_sup (f := fun j => if h : j < k then Tb j h else 0)
            (Finset.mem_range.mpr hi)
          simpa [hi] using this
        omega
      have hforb := hTb i hi sgn r hr t hTi
      dsimp only [Dfun, Afun, Ebfun]
      classical dsimp only [indA, indB, indU]
      split_ifs with hb_m ha_m hu_m
      · exfalso; exact hforb ⟨hb_m.1, ha_m.1, hu_m.1⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    have hfrust := odd_cycle_chain_bound k Afun Dfun Effun Ebfun
      (fun i _ => by rcases hA01 (mk (X i)) with h | h <;> simp [Afun, h])
      (fun i _ => hB01 (mk (Y i)))
      (fun i _ => by rcases hU01 (mk (Z i)) with h | h <;> simp [Effun, h])
      hdisj hfwd_e hbwd_e
    have hDsplit : ∑ i ∈ Finset.range (k + 1), Dfun i =
        Dfun 0 + ∑ i ∈ Finset.range k, Dfun (i + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hEf_sum : ∑ i ∈ Finset.range (k + 1), Effun i =
        ((k + 1 : ℕ) : ℝ) - ∑ i ∈ Finset.range (k + 1), indU (mk (Z i)) := by
      dsimp only [Effun]; rw [Finset.sum_sub_distrib]; simp
    have hEb_sum : ∑ i ∈ Finset.range k, ((Afun i - Dfun (i + 1)) + Ebfun i) =
        2 * (k : ℝ) - (∑ i ∈ Finset.range k, indA (mk (X i))) -
        (∑ i ∈ Finset.range k, Dfun (i + 1)) - (∑ i ∈ Finset.range k, indU (mk (W i))) := by
      have h1 : ∀ i, (Afun i - Dfun (i + 1)) + Ebfun i =
          (2 : ℝ) - indA (mk (X i)) - Dfun (i + 1) - indU (mk (W i)) := by
        intro i; dsimp only [Afun, Ebfun]; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      simp [mul_comm]
    rw [hEf_sum, hEb_sum] at hfrust
    have hD_eq : ∑ i ∈ Finset.range (k + 1), indB (mk (Y i)) =
        Dfun 0 + ∑ i ∈ Finset.range k, Dfun (i + 1) := hDsplit
    have h3k : ((3 * k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 2 * (k : ℝ) := by push_cast; ring
    rw [hD_eq, h3k]
    linarith
  -- Sum over `r < L`, `t ∈ Icc 1 N` and combine via `harmonic_scale_shift_Zbox`
  refine ⟨2 * ((4 * k + 2 : ℕ) : ℝ) * (L : ℝ) + 2 * ((4 * k + 2 : ℕ) : ℝ) * (T₀ : ℝ), fun N => ?_⟩
  have hval : ∀ z : ℤ, (chainT1Con a b u k yNum).val (xZ f z) =
      (k : ℝ) * indA z + ((k + 1 : ℕ) : ℝ) * indB z + ((2 * k + 1 : ℕ) : ℝ) * indU z := by
    intro z
    unfold chainT1Con FCon.val
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h11 : (⟨1, 1⟩ : FFrac).toReal = 1 := by unfold FFrac.toReal; norm_num
    have h1 : (⟨k, a, ⟨1, 1⟩, true⟩ : FTerm).val (xZ f z) = (k : ℝ) * indA z := by
      classical unfold FTerm.val FTerm.mem; dsimp only [indA]
      simp only [h11, ↓reduceIte]; split_ifs <;> ring
    have h2 : (⟨k + 1, b, ⟨1, 1⟩, true⟩ : FTerm).val (xZ f z) = ((k + 1 : ℕ) : ℝ) * indB z := by
      classical unfold FTerm.val FTerm.mem; dsimp only [indB]
      simp only [h11, ↓reduceIte]; split_ifs <;> ring
    have h3 : (⟨2 * k + 1, u, ⟨1, 1⟩, true⟩ : FTerm).val (xZ f z) = ((2 * k + 1 : ℕ) : ℝ) * indU z := by
      classical unfold FTerm.val FTerm.mem; dsimp only [indU]
      simp only [h11, ↓reduceIte]; split_ifs <;> ring
    rw [h1, h2, h3]; ring
  have hsum_main : ∑ z ∈ Zbox N, (chainT1Con a b u k yNum).val (xZ f z) / (z.natAbs : ℝ) =
      (k : ℝ) * (∑ z ∈ Zbox N, indA z / (z.natAbs : ℝ)) +
      ((k + 1 : ℕ) : ℝ) * (∑ z ∈ Zbox N, indB z / (z.natAbs : ℝ)) +
      ((k + 1 : ℕ) : ℝ) * (∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ)) +
      (k : ℝ) * (∑ z ∈ Zbox N, indU z / (z.natAbs : ℝ)) := by
    simp_rw [hval, add_div, Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum]
    push_cast; ring
  rw [hsum_main]
  exact chainT1_avg_combine indA indB indU X Y Z W k L T₀ N hL1
    (hind_01 indA hA01) (hind_01 indB hB01) (hind_01 indU hU01)
    (fun i _ => hX_pos i) (fun i _ => hY_pos i)
    (fun i hi => hZ_pos i (by omega)) (fun i hi => hW_pos i hi)
    (fun i hi => hX_dvd i (by omega)) (fun i hi => hY_dvd i (by omega))
    (fun i hi => hZ_dvd i (by omega)) (fun i hi => hW_dvd i hi) hpt


/-! ## Part 6: Unified Unconditional Certificate Assembly & Pure-Kernel `6903/2000 = 3.4515 > 2 + √2` -/

/-- One self-certifying unconditional constraint (`F3a_strict` or all-paid `ChainT1` odd cycle). -/
inductive UItem where
  | f3a (p q : ℕ) (U3 r2 f3 f4 : FFrac) (yNum : ℕ)
  | chainT1 (a b u : FFrac) (k m n yNum : ℕ)
  deriving Repr

def UItem.valid : UItem → Bool
  | .f3a p q U3 r2 f3 f4 _ => validF3a p q U3 r2 f3 f4
  | .chainT1 a b u k m n _ => validChainT1 a b u k m n

def UItem.toFCon : UItem → FCon
  | .f3a _ _ U3 r2 f3 f4 yNum => f3aCon U3 r2 f3 f4 yNum
  | .chainT1 a b u k _ _ yNum => chainT1Con a b u k yNum

def penNum (items : List UItem) : ℕ :=
  (items.map (fun it => it.toFCon.yNum * it.toFCon.rhs)).sum

private theorem uitem_harmonic_bound (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4) (it : UItem)
    (hv : it.valid = true) :
    ∃ C : ℝ, ∀ N : ℕ,
      ∑ z ∈ Zbox N, it.toFCon.val (xZ f z) / (z.natAbs : ℝ) ≤
        (it.toFCon.rhs : ℝ) * (2 * (harmonic N : ℝ)) + C := by
  cases it with
  | f3a p q U3 r2 f3 f4 yNum =>
    simpa [UItem.toFCon, f3aCon] using harmonic_bound_F3a f hfree p q U3 r2 f3 f4 yNum hv
  | chainT1 a b u k m n yNum =>
    simpa [UItem.toFCon, chainT1Con] using harmonic_bound_ChainT1 f hfree a b u k m n yNum hv

private theorem uitems_weighted_harmonic_bound (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    (D : ℕ) (items : List UItem) (hv : items.all UItem.valid = true) :
    ∃ C : ℝ, ∀ N : ℕ,
      ((items.map UItem.toFCon).map (fun c =>
          ((c.yNum : ℝ) / (D : ℝ)) * ∑ z ∈ Zbox N, c.val (xZ f z) / (z.natAbs : ℝ))).sum ≤
        ((penNum items : ℝ) / (D : ℝ)) * (2 * (harmonic N : ℝ)) + C := by
  induction items with
  | nil =>
    exact ⟨0, fun N => by simp [penNum]⟩
  | cons it rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨C₁, hC₁⟩ := uitem_harmonic_bound f hfree it hv.1
    obtain ⟨C₂, hC₂⟩ := ih hv.2
    refine ⟨((it.toFCon.yNum : ℝ) / (D : ℝ)) * C₁ + C₂, fun N => ?_⟩
    simp only [List.map_cons, List.sum_cons, penNum, Nat.cast_add, Nat.cast_mul, add_div]
    have hmul := mul_le_mul_of_nonneg_left (hC₁ N)
      (by positivity : (0 : ℝ) ≤ (it.toFCon.yNum : ℝ) / (D : ℝ))
    have hrest := hC₂ N
    dsimp only [penNum] at hrest
    have heq : ((it.toFCon.yNum : ℝ) / (D : ℝ)) * ((it.toFCon.rhs : ℝ) * (2 * (harmonic N : ℝ)) + C₁) =
        (it.toFCon.yNum : ℝ) * (it.toFCon.rhs : ℝ) / (D : ℝ) * (2 * (harmonic N : ℝ)) +
          ((it.toFCon.yNum : ℝ) / (D : ℝ)) * C₁ := by ring
    rw [add_mul]
    linarith

private theorem sum_zbox_list_interchange (N : ℕ) (f : ℕ ≃ ℤ) (D : ℕ) (fcs : List FCon) :
    ∑ z ∈ Zbox N, (1 / (z.natAbs : ℝ)) *
        (fcs.map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val (xZ f z))).sum =
      (fcs.map (fun c =>
        ((c.yNum : ℝ) / (D : ℝ)) * ∑ z ∈ Zbox N, c.val (xZ f z) / (z.natAbs : ℝ))).sum := by
  induction fcs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; ring

/-- **Universal Unconditional Rank-Growth Theorem (ZERO `DensityHyp`!)**:
Any list of valid `UItem` constraints passing `checkFastCert 2 D VNum ... = true` unconditionally
proves `erdos_195_rank_growth_ge_stmt (2 + (VNum - penNum) / D)` for every monotone-4-AP-avoiding
bijection `f : ℕ ≃ ℤ`. -/
theorem uncond_rank_growth_of_cert (D VNum : ℕ) (items : List UItem) (fbps : List FFrac)
    (_hD : 0 < D) (hvalid : items.all UItem.valid = true)
    (hfast : checkFastCert 2 D VNum (items.map UItem.toFCon) fbps = true) :
    erdos_195_rank_growth_ge_stmt (2 + (((VNum : ℚ) - (penNum items : ℚ)) / (D : ℚ))) := by
  intro f hfree ε hε R
  by_contra hcon
  push Not at hcon
  set B : ℝ := ((VNum : ℝ) - (penNum items : ℝ)) / (D : ℝ)
  set R1 : ℕ := max R 1
  have hE : ∀ r ≥ R1, (ERad f r : ℝ) < (B - (ε : ℝ)) * (r : ℝ) := by
    intro r hr
    have hRr : R ≤ r := le_trans (le_max_left R 1) hr
    have hrpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right R 1) hr)
    have hlt_q := hcon r hRr hrpos
    have hlt : (T_Z f r : ℝ) < (2 + B - (ε : ℝ)) * (r : ℝ) := by
      have hcast : ((2 + ((VNum : ℚ) - (penNum items : ℚ)) / (D : ℚ) - ε : ℚ) : ℝ) =
          2 + B - (ε : ℝ) := by
        dsimp only [B]; push_cast; ring
      have h' : (T_Z f r : ℝ) <
          ((2 + ((VNum : ℚ) - (penNum items : ℚ)) / (D : ℚ) - ε : ℚ) : ℝ) * (r : ℝ) := by
        exact_mod_cast hlt_q
      rwa [hcast] at h'
    have h2 := two_mul_le_T_Z f r
    have hsub : (ERad f r : ℝ) = (T_Z f r : ℝ) - 2 * (r : ℝ) := by
      unfold ERad; rw [Nat.cast_sub h2]; push_cast; ring
    rw [hsub]; linarith
  have hBε_pos : 0 < B - (ε : ℝ) := by
    have h0 := hE R1 le_rfl
    have hER : (0 : ℝ) ≤ (ERad f R1 : ℝ) := Nat.cast_nonneg _
    have hR1pos : (0 : ℝ) < (R1 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right R 1))
    nlinarith
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨Kconst, hKconst⟩ := uitems_weighted_harmonic_bound f hfree D items hvalid
  set C : ℝ := ∑ r ∈ Finset.Icc 1 R1, (ERad f r : ℝ) / (r : ℝ) ^ 2
  obtain ⟨M, hMgt⟩ := exists_nat_gt (Real.exp ((C + |Kconst| / 2 + 1) / (ε : ℝ)))
  let N : ℕ := max M R1
  have hNR : R1 ≤ N := le_max_right M R1
  have hlog_big : C + |Kconst| / 2 + 1 < (ε : ℝ) * Real.log ((N : ℝ) + 1) := by
    have hlt : Real.exp ((C + |Kconst| / 2 + 1) / (ε : ℝ)) < (N : ℝ) + 1 := by
      have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left M R1
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp, div_lt_iff₀ hε_real] at hlog
    linarith
  -- Step A: Pointwise dual sum over `Zbox N` + credit telescoping
  have hdual := checkFastCert_sound hfast
  have hlow : B * (harmonic N : ℝ) ≤
      (∑ r ∈ Finset.Icc 1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2) + Kconst / 2 := by
    have hpt : ∑ z ∈ Zbox N, ((VNum : ℝ) / (D : ℝ)) * (1 / (z.natAbs : ℝ)) ≤
        ∑ z ∈ Zbox N, (2 * ((1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ)) +
          (1 / (z.natAbs : ℝ)) *
            ((items.map UItem.toFCon).map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val (xZ f z))).sum) := by
      apply Finset.sum_le_sum; intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
      have hza : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz0
      have hx0 : 0 < xZ f z := by
        unfold xZ
        have hm : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
        positivity
      have hx1 : xZ f z ≤ 1 := by
        unfold xZ; rw [div_le_one hza]
        exact_mod_cast max_le (pRad_le_natAbs f z) (Int.natAbs_pos.mpr hz0)
      have hdz := hdual (xZ f z) hx0 hx1
      have hwx : (1 / (z.natAbs : ℝ)) * (1 / xZ f z - 1) =
          (1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ) := by
        unfold xZ
        have hm : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
        field_simp
      have hmul := mul_le_mul_of_nonneg_left hdz (le_of_lt (one_div_pos.mpr hza))
      push_cast at hmul
      calc ((VNum : ℝ) / (D : ℝ)) * (1 / (z.natAbs : ℝ))
          = (1 / (z.natAbs : ℝ)) * ((VNum : ℝ) / (D : ℝ)) := by ring
        _ ≤ (1 / (z.natAbs : ℝ)) * (2 * (1 / xZ f z - 1) +
            ((items.map UItem.toFCon).map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val (xZ f z))).sum) := hmul
        _ = 2 * ((1 / (z.natAbs : ℝ)) * (1 / xZ f z - 1)) +
            (1 / (z.natAbs : ℝ)) *
              ((items.map UItem.toFCon).map (fun c => ((c.yNum : ℝ) / (D : ℝ)) * c.val (xZ f z))).sum := by ring
        _ = _ := by rw [hwx]
    rw [← Finset.mul_sum, Zbox_weight, harm_Icc_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_zbox_list_interchange] at hpt
    have hcr := credit_telescoping f N
    have hK := hKconst N
    have hB_eq : B = (VNum : ℝ) / (D : ℝ) - (penNum items : ℝ) / (D : ℝ) := by
      dsimp only [B]; rw [sub_div]
    rw [hB_eq]
    linarith
  -- Step B: Upper bound `∑_{r=1}^N ERad f r / r² ≤ C + (B - ε) * H_N`
  have hsplit : ∑ r ∈ Finset.Icc 1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 ≤
      C + (B - (ε : ℝ)) * (harmonic N : ℝ) := by
    have hsub : Finset.Icc 1 N = Finset.Icc 1 R1 ∪ Finset.Ioc R1 N := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 R1) (Finset.Ioc R1 N) := by
      rw [Finset.disjoint_left]; intro r a b; simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
    rw [hsub, Finset.sum_union hdisj, ← harm_Icc_eq]
    have htail : ∑ r ∈ Finset.Ioc R1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 ≤
        (B - (ε : ℝ)) * ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ) := by
      have hsub2 : Finset.Ioc R1 N ⊆ Finset.Icc 1 N := by
        intro r hr; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hr ⊢; omega
      calc ∑ r ∈ Finset.Ioc R1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2
          ≤ ∑ r ∈ Finset.Ioc R1 N, (B - (ε : ℝ)) * (1 / (r : ℝ)) := by
            apply Finset.sum_le_sum; intro r hr; rw [Finset.mem_Ioc] at hr
            have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            have hEr := hE r (le_of_lt hr.1)
            rw [div_le_iff₀ (sq_pos_of_pos hr0)]
            have : (B - (ε : ℝ)) * (1 / (r : ℝ)) * (r : ℝ) ^ 2 = (B - (ε : ℝ)) * (r : ℝ) := by field_simp
            linarith
        _ = (B - (ε : ℝ)) * ∑ r ∈ Finset.Ioc R1 N, (1 / (r : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ (B - (ε : ℝ)) * ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hBε_pos)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun r _ _ => by positivity)
    linarith
  have hHlog := log_add_one_le_harmonic N
  have hKabs : Kconst ≤ |Kconst| := le_abs_self Kconst
  nlinarith

/-- Concrete 28-constraint unconditional certificate (`23` `F3a_strict` + `5` all-paid `ChainT1`
odd cycles, `D = 2000`, `VNum = 12479`, `penNum = 9576`, exact bound `6903 / 2000 = 3.4515`). -/
def uncondCertR5_items : List UItem := [
  .f3a 23 19 ⟨1, 1⟩ ⟨4, 19⟩ ⟨181, 400⟩ ⟨1293, 2000⟩ 183,
  .f3a 24 19 ⟨11, 20⟩ ⟨5, 19⟩ ⟨221, 500⟩ ⟨353, 1000⟩ 126,
  .f3a 11 10 ⟨1, 1⟩ ⟨1, 10⟩ ⟨953, 2000⟩ ⟨1313, 2000⟩ 275,
  .chainT1 ⟨13, 24⟩ ⟨7, 10⟩ ⟨1, 4⟩ 6 82 77 5,
  .f3a 23 15 ⟨13, 20⟩ ⟨8, 15⟩ ⟨79, 200⟩ ⟨81, 200⟩ 13,
  .f3a 14 11 ⟨1, 1⟩ ⟨3, 11⟩ ⟨881, 2000⟩ ⟨1283, 2000⟩ 377,
  .f3a 6 5 ⟨3, 4⟩ ⟨1, 5⟩ ⟨91, 200⟩ ⟨971, 2000⟩ 38,
  .chainT1 ⟨3, 5⟩ ⟨5, 7⟩ ⟨1, 3⟩ 3 47 42 60,
  .f3a 11 8 ⟨3, 5⟩ ⟨3, 8⟩ ⟨843, 2000⟩ ⟨761, 2000⟩ 127,
  .f3a 14 9 ⟨1, 1⟩ ⟨5, 9⟩ ⟨783, 2000⟩ ⟨311, 500⟩ 76,
  .f3a 22 17 ⟨13, 20⟩ ⟨5, 17⟩ ⟨109, 250⟩ ⟨52, 125⟩ 83,
  .f3a 27 17 ⟨13, 20⟩ ⟨10, 17⟩ ⟨773, 2000⟩ ⟨403, 1000⟩ 38,
  .chainT1 ⟨4, 7⟩ ⟨5, 7⟩ ⟨3, 10⟩ 4 82 75 99,
  .f3a 25 19 ⟨11, 20⟩ ⟨6, 19⟩ ⟨54, 125⟩ ⟨351, 1000⟩ 548,
  .f3a 26 17 ⟨13, 20⟩ ⟨9, 17⟩ ⟨791, 2000⟩ ⟨811, 2000⟩ 164,
  .f3a 25 16 ⟨1, 1⟩ ⟨9, 16⟩ ⟨781, 2000⟩ ⟨1243, 2000⟩ 26,
  .f3a 20 13 ⟨13, 20⟩ ⟨7, 13⟩ ⟨197, 500⟩ ⟨81, 200⟩ 15,
  .f3a 21 13 ⟨13, 20⟩ ⟨8, 13⟩ ⟨153, 400⟩ ⟨201, 500⟩ 36,
  .f3a 23 17 ⟨13, 20⟩ ⟨6, 17⟩ ⟨851, 2000⟩ ⟨413, 1000⟩ 23,
  .f3a 11 8 ⟨1, 1⟩ ⟨3, 8⟩ ⟨843, 2000⟩ ⟨1267, 2000⟩ 27,
  .f3a 4 3 ⟨13, 20⟩ ⟨1, 3⟩ ⟨429, 1000⟩ ⟨207, 500⟩ 12,
  .f3a 25 18 ⟨1, 1⟩ ⟨7, 18⟩ ⟨419, 1000⟩ ⟨253, 400⟩ 42,
  .f3a 27 17 ⟨1, 1⟩ ⟨10, 17⟩ ⟨773, 2000⟩ ⟨31, 50⟩ 26,
  .f3a 4 3 ⟨11, 20⟩ ⟨1, 3⟩ ⟨429, 1000⟩ ⟨701, 2000⟩ 22,
  .chainT1 ⟨9, 16⟩ ⟨7, 10⟩ ⟨1, 4⟩ 5 57 53 17,
  .f3a 25 19 ⟨13, 20⟩ ⟨6, 19⟩ ⟨54, 125⟩ ⟨829, 2000⟩ 35,
  .chainT1 ⟨6, 11⟩ ⟨11, 16⟩ ⟨1, 4⟩ 6 33 31 140,
  .f3a 4 3 ⟨1, 1⟩ ⟨1, 3⟩ ⟨429, 1000⟩ ⟨1273, 2000⟩ 19
]

def uncondCertR5_fbps : List FFrac := [
  ⟨1, 10⟩, ⟨1, 5⟩, ⟨4, 19⟩, ⟨1, 4⟩, ⟨5, 19⟩, ⟨3, 11⟩, ⟨5, 17⟩, ⟨3, 10⟩,
  ⟨6, 19⟩, ⟨1, 3⟩, ⟨701, 2000⟩, ⟨351, 1000⟩, ⟨6, 17⟩, ⟨353, 1000⟩, ⟨3, 8⟩, ⟨761, 2000⟩,
  ⟨153, 400⟩, ⟨773, 2000⟩, ⟨7, 18⟩, ⟨781, 2000⟩, ⟨783, 2000⟩, ⟨197, 500⟩, ⟨79, 200⟩, ⟨791, 2000⟩,
  ⟨201, 500⟩, ⟨403, 1000⟩, ⟨81, 200⟩, ⟨811, 2000⟩, ⟨413, 1000⟩, ⟨207, 500⟩, ⟨829, 2000⟩, ⟨52, 125⟩,
  ⟨419, 1000⟩, ⟨843, 2000⟩, ⟨851, 2000⟩, ⟨429, 1000⟩, ⟨54, 125⟩, ⟨109, 250⟩, ⟨881, 2000⟩, ⟨221, 500⟩,
  ⟨181, 400⟩, ⟨91, 200⟩, ⟨953, 2000⟩, ⟨971, 2000⟩, ⟨9, 17⟩, ⟨8, 15⟩, ⟨7, 13⟩, ⟨13, 24⟩,
  ⟨6, 11⟩, ⟨11, 20⟩, ⟨5, 9⟩, ⟨9, 16⟩, ⟨4, 7⟩, ⟨10, 17⟩, ⟨3, 5⟩, ⟨8, 13⟩,
  ⟨31, 50⟩, ⟨1243, 2000⟩, ⟨311, 500⟩, ⟨253, 400⟩, ⟨1267, 2000⟩, ⟨1273, 2000⟩, ⟨1283, 2000⟩, ⟨1293, 2000⟩,
  ⟨13, 20⟩, ⟨1313, 2000⟩, ⟨11, 16⟩, ⟨7, 10⟩, ⟨5, 7⟩, ⟨3, 4⟩, ⟨1, 1⟩
]

theorem uncondCertR5_valid : uncondCertR5_items.all UItem.valid = true := rfl

theorem uncondCertR5_fast_ok :
    checkFastCert 2 2000 12479 (uncondCertR5_items.map UItem.toFCon) uncondCertR5_fbps = true := rfl

theorem uncondCertR5_pen_eq : penNum uncondCertR5_items = 9576 := rfl

/-- **UNCONDITIONAL PURE-KERNEL THEOREM (`6903 / 2000 = 3.4515 > 1299609247/379356250 > 2 + √2`):**
Every bijection `f : ℕ ≃ ℤ` avoiding monotone 4-APs satisfies
$\limsup_{r \to \infty} T_{\mathbb{Z}}(f, r) / r \ge 6903 / 2000 = 3.4515$
(COMPLETELY UNCONDITIONAL — ZERO `DensityHyp`!). -/
theorem erdos_195_rank_growth_ge_6903_2000 : erdos_195_rank_growth_ge_stmt (6903 / 2000) := by
  have h := uncond_rank_growth_of_cert 2000 12479 uncondCertR5_items uncondCertR5_fbps
    (by decide) uncondCertR5_valid uncondCertR5_fast_ok
  rw [uncondCertR5_pen_eq] at h
  have hq : (2 : ℚ) + (((12479 : ℕ) : ℚ) - ((9576 : ℕ) : ℚ)) / ((2000 : ℕ) : ℚ) = 6903 / 2000 := by norm_num
  rwa [hq] at h

/-- **UNCONDITIONAL PURE-KERNEL THEOREM (`1299609247 / 379356250 ≈ 3.4258279572`):**
Unconditional rational benchmark (zero `DensityHyp`). -/
theorem erdos_195_rank_growth_ge_certZ_uncond :
    erdos_195_rank_growth_ge_stmt (1299609247 / 379356250) :=
  erdos_195_rank_growth_ge_mono (by norm_num) erdos_195_rank_growth_ge_6903_2000

/-- **UNCONDITIONAL PURE-KERNEL THEOREM (`3422028512 / 1000000000`):** -/
theorem erdos_195_rank_growth_ge_baseline_uncond :
    erdos_195_rank_growth_ge_stmt (3422028512 / 1000000000) :=
  erdos_195_rank_growth_ge_mono (by norm_num) erdos_195_rank_growth_ge_6903_2000

/-- Direct `EReal` `Filter.limsup` lower bound `≥ 6903 / 2000 = 3.4515` (unconditional!). -/
theorem erdos_195_ereal_limsup_ge_6903_2000 (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((6903 / 2000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop :=
  erdos_195_rank_growth_implies_ereal_limsup erdos_195_rank_growth_ge_6903_2000 f hf

/-- **UNCONDITIONAL STRICT `EReal` `Filter.limsup` THEOREM (`> 2 + √2`, ZERO `DensityHyp`!):** -/
theorem erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((2 + Real.sqrt 2 : ℝ) : EReal) <
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  have hlt : ((2 + Real.sqrt 2 : ℝ) : EReal) < (((6903 / 2000 : ℚ) : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    have hsq : Real.sqrt 2 < (2903 / 2000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith
  exact lt_of_lt_of_le hlt (erdos_195_ereal_limsup_ge_6903_2000 f hf)

end Erdos195.RankGrowth
