module

public import Erdos195.Bounds

/-!
# Erdős #195 — Finite Pointwise 4-AP Exclusion, Odd-Cycle Frustration, and Triangle Gluing

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, zero-warning build,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of the **finite pointwise
combinatorial lemmas** underlying our monotone-4-AP obstructions on one-sided bijections
`f : ℕ ≃ ℤ`:

1. Radius-rank `pRad f z = min {r | f⁻¹(z) ≤ T_Z f r}` and direct monotonicity bridges to
   `Erdos195.HasMonotoneAP f 4` (`symm_lt_of_pRad_lt`, `hasMonotoneAP_four_of_symm_strictMono`,
   `hasMonotoneAP_four_of_pRad_strictMono`, `hasMonotoneAP_four_of_symm_pRad_chain`).
2. Pointwise 4-AP forcing kernels directly from `¬ HasMonotoneAP f 4`:
   - `forbid_AP_pRad` / `forbid_AP_scaled` (general `AP` / `AP4` / `F1` / `F3a` / `Back` forcing),
   - `forbid_AP4_zero_start` (exact `w = 0` zero-anchored `(0, d, 2d, 3d)` forcing for all `|d| > M₀(f)`),
   - `forbid_Fork_two_sign` / `forbid_Fork6_scaled` (general 6-point `Fork6` forcing with independent caps),
   - `forbid_ChainT1_step` (exact `(3x - 2y, 2x - y, x, y)` coupling step),
   - `forbid_ZeroE_step` (exact `ρ = 3/2` zero-`E` step anchored at `-r`),
   - `forbid_r3Z_triple` (predecessor forcing for `r3Z`),
   - `forbid_Band4AP_quadruple` (scaled-deadline band forcing for `Band4AP`).
3. Pointwise algebraic inequalities for odd-cycle frustration and conditional triangle gluing:
   - `odd_cycle_chain_bound` (general `k`-hop odd-cycle frustration inequality),
   - `tri_upper_pointwise` (pointwise `Tri` upper gluing),
   - `tri_lower_bonferroni_pointwise` (pointwise Bonferroni `TriLow` lower gluing).
4. Contrapositive link to `Erdos195.Erdos195Set` (`four_mem_erdos195Set_of_obstruction`).

**Epistemic scope note:** Every theorem in this file is a purely finite pointwise statement
about individual integer tuples or `{0, 1}`-valued indicators. This file does **not** formalize
weak-* subsequence extraction or the multi-scale distributional LP transfer; unconditional
asymptotic rank-growth theorems are proved in `Erdos195/RankGrowth.lean`.
-/

@[expose] public section

namespace Erdos195.Pointwise

/-! ## Part 1: Radius-rank `pRad` and bridge to `HasMonotoneAP f 4` -/

/-- Exact cover time `T_Z f r = max_{|z| ≤ r} f⁻¹(z)` (definitional alias of `Erdos195.T_Z`). -/
abbrev TRad (f : ℕ ≃ ℤ) (r : ℕ) : ℕ := Erdos195.T_Z f r

theorem symm_le_TRad {f : ℕ ≃ ℤ} {z : ℤ} {r : ℕ} (hz : z.natAbs ≤ r) :
    f.symm z ≤ TRad f r := by
  apply Erdos195.le_T_Z_of_mem_Icc f r
  rw [Finset.mem_Icc]
  omega

theorem TRad_mono (f : ℕ ≃ ℤ) {r s : ℕ} (h : r ≤ s) : TRad f r ≤ TRad f s :=
  Erdos195.T_Z_mono f h

/-- Radius-rank `p(z) := min {r | f⁻¹(z) ≤ T_Z f r}`. -/
noncomputable def pRad (f : ℕ ≃ ℤ) (z : ℤ) : ℕ :=
  Nat.find (⟨z.natAbs, symm_le_TRad (le_refl z.natAbs)⟩ : ∃ r : ℕ, f.symm z ≤ TRad f r)

theorem pRad_le_natAbs (f : ℕ ≃ ℤ) (z : ℤ) : pRad f z ≤ z.natAbs :=
  Nat.find_min' _ (symm_le_TRad (le_refl z.natAbs))

theorem symm_le_TRad_pRad (f : ℕ ≃ ℤ) (z : ℤ) : f.symm z ≤ TRad f (pRad f z) :=
  Nat.find_spec (⟨z.natAbs, symm_le_TRad (le_refl z.natAbs)⟩ : ∃ r : ℕ, f.symm z ≤ TRad f r)

theorem pRad_le_iff {f : ℕ ≃ ℤ} {z : ℤ} {r : ℕ} : pRad f z ≤ r ↔ f.symm z ≤ TRad f r := by
  constructor
  · intro h
    exact le_trans (symm_le_TRad_pRad f z) (TRad_mono f h)
  · intro h
    exact Nat.find_min' _ h

/-- Strict inequality in radius-rank `p(a) < p(b)` forces strict occurrence order `f⁻¹(a) < f⁻¹(b)`. -/
theorem symm_lt_of_pRad_lt {f : ℕ ≃ ℤ} {a b : ℤ} (h : pRad f a < pRad f b) :
    f.symm a < f.symm b := by
  have ha : f.symm a ≤ TRad f (pRad f a) := symm_le_TRad_pRad f a
  have hb : ¬ (f.symm b ≤ TRad f (pRad f a)) :=
    Nat.find_min (⟨b.natAbs, symm_le_TRad (le_refl b.natAbs)⟩ : ∃ r : ℕ, f.symm b ≤ TRad f r) h
  omega

/-- Direct bridge to upstream `HasMonotoneAP f 4` from strict occurrence order on a 4-AP. -/
theorem hasMonotoneAP_four_of_symm_strictMono (f : ℕ ≃ ℤ) {a d : ℤ} (hd : d ≠ 0)
    (h01 : f.symm a < f.symm (a + d))
    (h12 : f.symm (a + d) < f.symm (a + 2 * d))
    (h23 : f.symm (a + 2 * d) < f.symm (a + 3 * d)) :
    HasMonotoneAP f 4 := by
  rw [Erdos195.hasMonotoneAP_iff_direct_thm f (by decide)]
  let idx : Fin 4 → ℕ := fun j =>
    match j with
    | ⟨0, _⟩ => f.symm a
    | ⟨1, _⟩ => f.symm (a + d)
    | ⟨2, _⟩ => f.symm (a + 2 * d)
    | ⟨3, _⟩ => f.symm (a + 3 * d)
  refine ⟨idx, a, d, ?_, hd, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> dsimp [idx] <;> omega
  · intro j
    fin_cases j <;> simp [idx]

/-- Strict `pRad` increase along `(a, a+d, a+2d, a+3d)` forces `HasMonotoneAP f 4`. -/
theorem hasMonotoneAP_four_of_pRad_strictMono (f : ℕ ≃ ℤ) {a d : ℤ} (hd : d ≠ 0)
    (h01 : pRad f a < pRad f (a + d))
    (h12 : pRad f (a + d) < pRad f (a + 2 * d))
    (h23 : pRad f (a + 2 * d) < pRad f (a + 3 * d)) :
    HasMonotoneAP f 4 :=
  hasMonotoneAP_four_of_symm_strictMono f hd
    (symm_lt_of_pRad_lt h01) (symm_lt_of_pRad_lt h12) (symm_lt_of_pRad_lt h23)

/-- Mixed chain handling `pRad` ties on the first link (used by `F1`, `F2`, `Fork`, and zero-anchored `AP4`). -/
theorem hasMonotoneAP_four_of_symm_pRad_chain (f : ℕ ≃ ℤ) {a d : ℤ} (hd : d ≠ 0)
    (h01 : f.symm a < f.symm (a + d))
    (h12 : pRad f (a + d) < pRad f (a + 2 * d))
    (h23 : pRad f (a + 2 * d) < pRad f (a + 3 * d)) :
    HasMonotoneAP f 4 :=
  hasMonotoneAP_four_of_symm_strictMono f hd h01
    (symm_lt_of_pRad_lt h12) (symm_lt_of_pRad_lt h23)

/-! ## Part 2: Pointwise 4-AP forcing kernels directly from `¬ HasMonotoneAP f 4` -/

/-- General `AP` forcing kernel: a 4-AP-free bijection forbids strictly increasing `pRad`. -/
theorem forbid_AP_pRad {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4) {a d : ℤ} (hd : d ≠ 0) :
    ¬ (pRad f a < pRad f (a + d) ∧ pRad f (a + d) < pRad f (a + 2 * d) ∧
      pRad f (a + 2 * d) < pRad f (a + 3 * d)) := by
  rintro ⟨h01, h12, h23⟩
  exact hfree (hasMonotoneAP_four_of_pRad_strictMono f hd h01 h12 h23)

/-- Universal scaled-deadline `AP` kernel (`F1`, `F3a`, `AP`, `Back`): using `p(z) ≤ |z|` at
the predecessor `a` and scaled intervals on `(a+d, a+2d, a+3d)`. -/
theorem forbid_AP_scaled {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4) {a d : ℤ} (hd : d ≠ 0)
    (h1 : (a.natAbs : ℝ) < (pRad f (a + d) : ℝ))
    (h2 : (pRad f (a + d) : ℝ) < (pRad f (a + 2 * d) : ℝ))
    (h3 : (pRad f (a + 2 * d) : ℝ) < (pRad f (a + 3 * d) : ℝ)) : False := by
  have h01 : pRad f a < pRad f (a + d) := by
    have hle : (pRad f a : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast pRad_le_natAbs f a
    have hlt : (pRad f a : ℝ) < (pRad f (a + d) : ℝ) := lt_of_le_of_lt hle h1
    exact_mod_cast hlt
  have h12 : pRad f (a + d) < pRad f (a + 2 * d) := by exact_mod_cast h2
  have h23 : pRad f (a + 2 * d) < pRad f (a + 3 * d) := by exact_mod_cast h3
  exact forbid_AP_pRad hfree hd ⟨h01, h12, h23⟩

/-- Zero-anchored `AP4` (`w = 0`, `(0, d, 2d, 3d)`) forcing kernel:
for every bijection `f : ℕ ≃ ℤ` avoiding monotone 4-APs, once `|d|` exceeds the finite prefix
maximum `M₀(f) = max_{k ≤ f⁻¹(0)} |f(k)|`, we have `f⁻¹(0) < f⁻¹(d)` unconditionally (even
if `pRad f d = 0`), forbidding `pRad f d < pRad f (2*d) < pRad f (3*d)`. -/
theorem forbid_AP4_zero_start {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4) :
    ∃ M₀ : ℕ, ∀ d : ℤ, M₀ < d.natAbs →
      ¬ (pRad f d < pRad f (2 * d) ∧ pRad f (2 * d) < pRad f (3 * d)) := by
  refine ⟨(Finset.range (f.symm 0 + 1)).sup (fun k => (f k).natAbs), ?_⟩
  intro d hd
  rintro ⟨h12, h23⟩
  have hd0 : d ≠ 0 := by omega
  have h01 : f.symm 0 < f.symm d := by
    by_contra hle
    push Not at hle
    have hmem : f.symm d ∈ Finset.range (f.symm 0 + 1) := by
      rw [Finset.mem_range]; omega
    have hsup : (f (f.symm d)).natAbs ≤ (Finset.range (f.symm 0 + 1)).sup (fun k => (f k).natAbs) :=
      Finset.le_sup (f := fun k => (f k).natAbs) hmem
    simp only [Equiv.apply_symm_apply] at hsup
    omega
  apply hfree
  apply hasMonotoneAP_four_of_symm_pRad_chain f (a := 0) (d := d) hd0
  · simpa using h01
  · simpa using h12
  · simpa using h23

/-- Universal two-sign `F2` / `Fork` forcing kernel for any distinct `u ≠ v : ℤ`:
if both continuations `(v, u, 2u-v, 3u-2v)` and `(u, v, 2v-u, 3v-2u)` increase in `pRad`
on their last two links, whichever of `u, v` appears earlier in `f` completes a 4-AP. -/
theorem forbid_Fork_two_sign {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4) {u v : ℤ} (huv : u ≠ v) :
    ¬ (pRad f u < pRad f (2 * u - v) ∧ pRad f (2 * u - v) < pRad f (3 * u - 2 * v) ∧
      pRad f v < pRad f (2 * v - u) ∧ pRad f (2 * v - u) < pRad f (3 * v - 2 * u)) := by
  rintro ⟨hu1, hu2, hv1, hv2⟩
  have hne : f.symm u ≠ f.symm v := fun h => huv (f.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have h1 : u + (v - u) = v := by ring
    have h2 : u + 2 * (v - u) = 2 * v - u := by ring
    have h3 : u + 3 * (v - u) = 3 * v - 2 * u := by ring
    apply hfree
    apply hasMonotoneAP_four_of_symm_pRad_chain f hd
    · rwa [h1]
    · rwa [h1, h2]
    · rwa [h2, h3]
  · have hd : u - v ≠ 0 := sub_ne_zero.mpr huv
    have h1 : v + (u - v) = u := by ring
    have h2 : v + 2 * (u - v) = 2 * u - v := by ring
    have h3 : v + 3 * (u - v) = 3 * u - 2 * v := by ring
    apply hfree
    apply hasMonotoneAP_four_of_symm_pRad_chain f hd
    · rwa [h1]
    · rwa [h1, h2]
    · rwa [h2, h3]

/-- Real-threshold `Fork6` forcing kernel with independent caps `tu, tv, vu, vv` on both
pivots `u ≠ v` and their forward steps `(2u-v, 3u-2v)` and `(2v-u, 3v-2u)`. -/
theorem forbid_Fork6_scaled {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4) {u v : ℤ} (huv : u ≠ v)
    {tu tv vu vv : ℝ}
    (hu0 : (pRad f u : ℝ) ≤ tu)
    (hu1l : tu < (pRad f (2 * u - v) : ℝ))
    (hu1u : (pRad f (2 * u - v) : ℝ) ≤ vu)
    (hu2l : vu < (pRad f (3 * u - 2 * v) : ℝ))
    (hv0 : (pRad f v : ℝ) ≤ tv)
    (hv1l : tv < (pRad f (2 * v - u) : ℝ))
    (hv1u : (pRad f (2 * v - u) : ℝ) ≤ vv)
    (hv2l : vv < (pRad f (3 * v - 2 * u) : ℝ)) : False := by
  have h1 : pRad f u < pRad f (2 * u - v) := by exact_mod_cast lt_of_le_of_lt hu0 hu1l
  have h2 : pRad f (2 * u - v) < pRad f (3 * u - 2 * v) := by exact_mod_cast lt_of_le_of_lt hu1u hu2l
  have h3 : pRad f v < pRad f (2 * v - u) := by exact_mod_cast lt_of_le_of_lt hv0 hv1l
  have h4 : pRad f (2 * v - u) < pRad f (3 * v - 2 * u) := by exact_mod_cast lt_of_le_of_lt hv1u hv2l
  exact forbid_Fork_two_sign hfree huv ⟨h1, h2, h3, h4⟩

/-- Exact `(3x - 2y, 2x - y, x, y)` multi-scale coupling step (`ChainT1`). -/
theorem forbid_ChainT1_step {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4)
    {x y : ℤ} (hxy : x ≠ y) {α β γ : ℝ}
    (hβ : ((x.natAbs : ℝ)) ≤ β * (y.natAbs : ℝ))
    (hα : (((2 * x - y).natAbs : ℝ)) ≤ α * (x.natAbs : ℝ))
    (hγ : (((3 * x - 2 * y).natAbs : ℝ)) ≤ γ * ((2 * x - y).natAbs : ℝ))
    (hDy : β * (y.natAbs : ℝ) < (pRad f y : ℝ))
    (hAx : α * (x.natAbs : ℝ) < (pRad f x : ℝ))
    (hEz : γ * ((2 * x - y).natAbs : ℝ) < (pRad f (2 * x - y) : ℝ)) : False := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have e1 : (3 * x - 2 * y) + (y - x) = 2 * x - y := by ring
  have e2 : (3 * x - 2 * y) + 2 * (y - x) = x := by ring
  have e3 : (3 * x - 2 * y) + 3 * (y - x) = y := by ring
  have hp1 : ((3 * x - 2 * y).natAbs : ℝ) < (pRad f (2 * x - y) : ℝ) := lt_of_le_of_lt hγ hEz
  have hp2 : (pRad f (2 * x - y) : ℝ) < (pRad f x : ℝ) := by
    have hle : (pRad f (2 * x - y) : ℝ) ≤ ((2 * x - y).natAbs : ℝ) := by
      exact_mod_cast pRad_le_natAbs f (2 * x - y)
    exact lt_of_le_of_lt (le_trans hle hα) hAx
  have hp3 : (pRad f x : ℝ) < (pRad f y : ℝ) := by
    have hle : (pRad f x : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast pRad_le_natAbs f x
    exact lt_of_le_of_lt (le_trans hle hβ) hDy
  apply forbid_AP_scaled hfree (a := 3 * x - 2 * y) hd
  · rwa [e1]
  · rwa [e1, e2]
  · rwa [e2, e3]

/-- Exact Zero-`E` `ρ = 3/2` step anchored at `-r`: once `pRad f (-r) < pRad f (m - r)`,
`D_{3m-r} = 1` and `A_{2m-r} = 0` directly force `HasMonotoneAP f 4` with zero error event `E`. -/
theorem forbid_ZeroE_step {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4)
    {m r : ℤ} (hm : m ≠ 0)
    (h01 : pRad f (-r) < pRad f (m - r))
    (h12 : (m - r).natAbs < pRad f (2 * m - r))
    (h23 : (2 * m - r).natAbs < pRad f (3 * m - r)) : False := by
  have e1 : -r + m = m - r := by ring
  have e2 : -r + 2 * m = 2 * m - r := by ring
  have e3 : -r + 3 * m = 3 * m - r := by ring
  have hp12 : pRad f (m - r) < pRad f (2 * m - r) :=
    lt_of_le_of_lt (pRad_le_natAbs f (m - r)) h12
  have hp23 : pRad f (2 * m - r) < pRad f (3 * m - r) :=
    lt_of_le_of_lt (pRad_le_natAbs f (2 * m - r)) h23
  apply forbid_AP_pRad hfree (a := -r) (d := m) hm
  refine ⟨?_, ?_, ?_⟩
  · rwa [e1]
  · rwa [e1, e2]
  · rwa [e2, e3]

/-- Exact `r3Z` predecessor forcing kernel: any 3-AP `(j, j+d, j+2d)` inside `[A, B]`
with `1 ≤ d ≤ 2A - 1` whose three terms satisfy `(B - 1) * z < B * pRad f z` forces
`HasMonotoneAP f 4` via predecessor `j - d`. -/
theorem forbid_r3Z_triple {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4)
    {A B j d : ℕ} (hA : 1 ≤ A) (hAj : A ≤ j) (hj2d : j + 2 * d ≤ B)
    (hd1 : 1 ≤ d) (hdA : d ≤ 2 * A - 1)
    (hj : (B - 1) * j < B * pRad f (j : ℤ))
    (hjd : (B - 1) * (j + d) < B * pRad f ((j + d : ℕ) : ℤ))
    (hj2 : (B - 1) * (j + 2 * d) < B * pRad f ((j + 2 * d : ℕ) : ℤ)) : False := by
  have hB : 1 ≤ B := by omega
  have hpred_abs : ((j : ℤ) - (d : ℤ)).natAbs ≤ j - 1 := by omega
  have hpred_le : B * ((j : ℤ) - (d : ℤ)).natAbs ≤ (B - 1) * j := by
    have h1 : B * ((j : ℤ) - (d : ℤ)).natAbs ≤ B * (j - 1) := Nat.mul_le_mul_left B hpred_abs
    have h2 : B * (j - 1) ≤ (B - 1) * j := by
      have : j ≤ B := by omega
      zify [hB, (by omega : 1 ≤ j)]
      nlinarith
    exact le_trans h1 h2
  have h01 : pRad f ((j : ℤ) - (d : ℤ)) < pRad f (j : ℤ) := by
    have hle := pRad_le_natAbs f ((j : ℤ) - (d : ℤ))
    have hm : B * pRad f ((j : ℤ) - (d : ℤ)) < B * pRad f (j : ℤ) :=
      lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left B hle) hpred_le) hj
    exact Nat.lt_of_mul_lt_mul_left hm
  have h12 : pRad f (j : ℤ) < pRad f ((j + d : ℕ) : ℤ) := by
    have hle : pRad f (j : ℤ) ≤ j := by simpa using pRad_le_natAbs f (j : ℤ)
    have hBj : B * j ≤ (B - 1) * (j + d) := by
      zify [hB]
      nlinarith
    have hm : B * pRad f (j : ℤ) < B * pRad f ((j + d : ℕ) : ℤ) :=
      lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left B hle) hBj) hjd
    exact Nat.lt_of_mul_lt_mul_left hm
  have h23 : pRad f ((j + d : ℕ) : ℤ) < pRad f ((j + 2 * d : ℕ) : ℤ) := by
    have hle : pRad f ((j + d : ℕ) : ℤ) ≤ j + d := by
      simpa only [Int.natAbs_natCast] using pRad_le_natAbs f ((j + d : ℕ) : ℤ)
    have hBjd : B * (j + d) ≤ (B - 1) * (j + 2 * d) := by
      zify [hB]
      nlinarith
    have hm : B * pRad f ((j + d : ℕ) : ℤ) < B * pRad f ((j + 2 * d : ℕ) : ℤ) :=
      lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left B hle) hBjd) hj2
    exact Nat.lt_of_mul_lt_mul_left hm
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have e1 : ((j : ℤ) - (d : ℤ)) + (d : ℤ) = (j : ℤ) := by ring
  have e2 : ((j : ℤ) - (d : ℤ)) + 2 * (d : ℤ) = ((j + d : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((j : ℤ) - (d : ℤ)) + 3 * (d : ℤ) = ((j + 2 * d : ℕ) : ℤ) := by push_cast; ring
  apply forbid_AP_pRad hfree (a := (j : ℤ) - (d : ℤ)) (d := (d : ℤ)) hd0
  refine ⟨?_, ?_, ?_⟩
  · rwa [e1]
  · rwa [e1, e2]
  · rwa [e2, e3]

/-- Exact `Band4AP` forcing kernel: for `b * (K - 1) < a * K`, no increasing 4-AP inside `[1, K]`
can have all four scaled deadlines in `(a, b]`. -/
theorem forbid_Band4AP_quadruple {f : ℕ ≃ ℤ} (hfree : ¬ HasMonotoneAP f 4)
    {a b : ℝ} (ha : 0 < a) {K j d : ℕ} (hj1 : 1 ≤ j) (hd1 : 1 ≤ d) (hj3d : j + 3 * d ≤ K)
    (hband : b * ((K : ℝ) - 1) < a * (K : ℝ))
    (h0u : (pRad f (j : ℤ) : ℝ) ≤ b * (j : ℝ))
    (h1l : a * ((j + d : ℕ) : ℝ) < (pRad f ((j + d : ℕ) : ℤ) : ℝ))
    (h1u : (pRad f ((j + d : ℕ) : ℤ) : ℝ) ≤ b * ((j + d : ℕ) : ℝ))
    (h2l : a * ((j + 2 * d : ℕ) : ℝ) < (pRad f ((j + 2 * d : ℕ) : ℤ) : ℝ))
    (h2u : (pRad f ((j + 2 * d : ℕ) : ℤ) : ℝ) ≤ b * ((j + 2 * d : ℕ) : ℝ))
    (h3l : a * ((j + 3 * d : ℕ) : ℝ) < (pRad f ((j + 3 * d : ℕ) : ℤ) : ℝ)) : False := by
  have step_lt : ∀ m : ℕ, m + d ≤ K → 1 ≤ m → b * (m : ℝ) ≤ a * ((m + d : ℕ) : ℝ) := by
    intro m hmd hm1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hmd_le : (m : ℝ) * (K : ℝ) ≤ ((m + d : ℕ) : ℝ) * ((K : ℝ) - 1) := by
      have : m * K ≤ (m + d) * (K - 1) := by
        zify [(by omega : 1 ≤ K)]
        nlinarith
      have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
      have hcast : ((m * K : ℕ) : ℝ) ≤ (((m + d) * (K - 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [hsub] at hcast ⊢
      linarith
    have hbpos : 0 < b := by
      by_contra hb0
      push Not at hb0
      have : (0 : ℝ) ≤ (pRad f (j : ℤ) : ℝ) := Nat.cast_nonneg _
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      nlinarith
    have hmul : b * (m : ℝ) * (K : ℝ) ≤ a * ((m + d : ℕ) : ℝ) * (K : ℝ) := by
      have h1 : b * (m : ℝ) * (K : ℝ) ≤ b * (((m + d : ℕ) : ℝ) * ((K : ℝ) - 1)) := by
        nlinarith
      have h2 : b * (((m + d : ℕ) : ℝ) * ((K : ℝ) - 1)) ≤ a * ((m + d : ℕ) : ℝ) * (K : ℝ) := by
        have hpos : (0 : ℝ) ≤ ((m + d : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    exact le_of_mul_le_mul_right hmul hKpos
  have hp01 : pRad f (j : ℤ) < pRad f ((j + d : ℕ) : ℤ) := by
    have hstep := step_lt j (by omega) hj1
    exact_mod_cast lt_of_le_of_lt (le_trans h0u hstep) h1l
  have hp12 : pRad f ((j + d : ℕ) : ℤ) < pRad f ((j + 2 * d : ℕ) : ℤ) := by
    have hstep := step_lt (j + d) (by omega) (by omega)
    have heq : j + d + d = j + 2 * d := by omega
    rw [heq] at hstep
    exact_mod_cast lt_of_le_of_lt (le_trans h1u hstep) h2l
  have hp23 : pRad f ((j + 2 * d : ℕ) : ℤ) < pRad f ((j + 3 * d : ℕ) : ℤ) := by
    have hstep := step_lt (j + 2 * d) (by omega) (by omega)
    have heq : j + 2 * d + d = j + 3 * d := by omega
    rw [heq] at hstep
    exact_mod_cast lt_of_le_of_lt (le_trans h2u hstep) h3l
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have e1 : (j : ℤ) + (d : ℤ) = ((j + d : ℕ) : ℤ) := by push_cast; ring
  have e2 : (j : ℤ) + 2 * (d : ℤ) = ((j + 2 * d : ℕ) : ℤ) := by push_cast; ring
  have e3 : (j : ℤ) + 3 * (d : ℤ) = ((j + 3 * d : ℕ) : ℤ) := by push_cast; ring
  apply forbid_AP_pRad hfree (a := (j : ℤ)) (d := (d : ℤ)) hd0
  refine ⟨?_, ?_, ?_⟩
  · rwa [e1]
  · rwa [e1, e2]
  · rwa [e2, e3]

/-! ## Part 3: Pointwise odd-cycle frustration & `Tri` / `TriLow` gluing inequalities -/

/-- **Pointwise Odd-Cycle Frustration Theorem**:
for any `k : ℕ`, `{0, 1}`-valued indicators `A, D` with endpoint disjointness `D 0 + A k ≤ 1`,
forward edge bounds `D i * (1 - A i) ≤ Ef i` (`i ≤ k`), and backward edge bounds
`D (i + 1) * (1 - A i) ≤ Eb i` (`i < k`), we have pointwise:
`D 0 ≤ ∑_{i=0}^k Ef i + ∑_{i=0}^{k-1} ((A i - D (i + 1)) + Eb i)`. -/
theorem odd_cycle_chain_bound (k : ℕ) (A D Ef Eb : ℕ → ℝ)
    (hA : ∀ i ≤ k, A i = 0 ∨ A i = 1)
    (hD : ∀ i ≤ k, D i = 0 ∨ D i = 1)
    (hEf0 : ∀ i ≤ k, 0 ≤ Ef i)
    (hdisj : D 0 + A k ≤ 1)
    (hfwd : ∀ i ≤ k, D i * (1 - A i) ≤ Ef i)
    (hbwd : ∀ i < k, D (i + 1) * (1 - A i) ≤ Eb i) :
    D 0 ≤ (∑ i ∈ Finset.range (k + 1), Ef i) +
      ∑ i ∈ Finset.range k, ((A i - D (i + 1)) + Eb i) := by
  have hbwd_nn : ∀ i < k, 0 ≤ (A i - D (i + 1)) + Eb i := by
    intro i hi
    have h1 := hbwd i hi
    rcases hA i (by omega) with hAi | hAi <;> rcases hD (i + 1) (by omega) with hDi | hDi <;>
      simp [hAi, hDi] at h1 ⊢ <;> linarith
  have hsum_Ef_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), Ef i :=
    Finset.sum_nonneg (fun i hi => hEf0 i (by rw [Finset.mem_range] at hi; omega))
  have hsum_bwd_nn : 0 ≤ ∑ i ∈ Finset.range k, ((A i - D (i + 1)) + Eb i) :=
    Finset.sum_nonneg (fun i hi => hbwd_nn i (Finset.mem_range.mp hi))
  rcases hD 0 (Nat.zero_le k) with hD0 | hD0
  · linarith
  · have hAk : A k = 0 := by
      rcases hA k le_rfl with h | h
      · exact h
      · linarith
    by_cases hexF : ∃ i ∈ Finset.range (k + 1), 1 ≤ Ef i
    · obtain ⟨i, hi, h1⟩ := hexF
      have hle : Ef i ≤ ∑ j ∈ Finset.range (k + 1), Ef j :=
        Finset.single_le_sum (fun j hj => hEf0 j (by rw [Finset.mem_range] at hj; omega)) hi
      linarith
    · by_cases hexB : ∃ i ∈ Finset.range k, 1 ≤ (A i - D (i + 1)) + Eb i
      · obtain ⟨i, hi, h1⟩ := hexB
        have hle : (A i - D (i + 1)) + Eb i ≤ ∑ j ∈ Finset.range k, ((A j - D (j + 1)) + Eb j) :=
          Finset.single_le_sum (fun j hj => hbwd_nn j (Finset.mem_range.mp hj)) hi
        linarith
      · exfalso
        push Not at hexF hexB
        have hDm : ∀ m ≤ k, D m = 1 := by
          intro m hm
          induction m with
          | zero => exact hD0
          | succ m ih =>
            have hD_prev : D m = 1 := ih (by omega)
            have hAm : A m = 1 := by
              rcases hA m (by omega) with h | h
              · have := hfwd m (by omega)
                have hlt := hexF m (Finset.mem_range.mpr (by omega))
                rw [hD_prev, h] at this; linarith
              · exact h
            rcases hD (m + 1) hm with h | h
            · have hb1 := hbwd m (by omega)
              have hlt := hexB m (Finset.mem_range.mpr (by omega))
              rw [hAm, h] at hb1 hlt; linarith
            · exact h
        have hDk : D k = 1 := hDm k le_rfl
        have := hfwd k le_rfl
        have hlt := hexF k (Finset.mem_range.mpr (Nat.lt_succ_self k))
        rw [hDk, hAk] at this
        linarith

/-- **Pointwise `Tri` Upper Gluing Inequality** for any finite covering `H : Fin n → Prop`
and any events `Ea, Eb : Prop` with arbitrary selection mask `mask : Fin n → Bool`. -/
theorem tri_upper_pointwise {n : ℕ} (H : Fin n → Prop) (Ea Eb : Prop)
    [DecidablePred H] [Decidable Ea] [Decidable Eb]
    (hcov : ∃ i : Fin n, H i) (mask : Fin n → Bool) :
    (if Ea ∧ Eb then (1 : ℝ) else 0) ≤
      ∑ i : Fin n, (if mask i then (if H i ∧ Ea then (1 : ℝ) else 0)
        else (if H i ∧ Eb then (1 : ℝ) else 0)) := by
  have hnn : ∀ i : Fin n, 0 ≤ (if mask i then (if H i ∧ Ea then (1 : ℝ) else 0)
      else (if H i ∧ Eb then (1 : ℝ) else 0)) := by
    intro i; split_ifs <;> norm_num
  by_cases hab : Ea ∧ Eb
  · obtain ⟨i, hi⟩ := hcov
    have h1 : (1 : ℝ) = (if mask i then (if H i ∧ Ea then (1 : ℝ) else 0)
        else (if H i ∧ Eb then (1 : ℝ) else 0)) := by
      cases mask i <;> simp [hi, hab.1, hab.2]
    have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    have hite : (if Ea ∧ Eb then (1 : ℝ) else 0) = 1 := by simp [hab]
    linarith
  · have hite : (if Ea ∧ Eb then (1 : ℝ) else 0) = 0 := by simp [hab]
    rw [hite]
    exact Finset.sum_nonneg (fun i _ => hnn i)

/-- **Pointwise Bonferroni `TriLow` Lower Gluing Inequality** for any pairwise-disjoint
family `H : Fin n → Prop` and any events `Ea, Eb : Prop` with arbitrary mask `mask : Fin n → Bool`. -/
theorem tri_lower_bonferroni_pointwise {n : ℕ} (H : Fin n → Prop) (Ea Eb : Prop)
    [DecidablePred H] [Decidable Ea] [Decidable Eb]
    (hdisj : ∀ i j : Fin n, i ≠ j → ¬ (H i ∧ H j)) (mask : Fin n → Bool) :
    ∑ i : Fin n, (if mask i then
        ((if H i ∧ Ea then (1 : ℝ) else 0) + (if H i ∧ Eb then (1 : ℝ) else 0) -
          (if H i then (1 : ℝ) else 0)) else 0) ≤
      (if Ea ∧ Eb then (1 : ℝ) else 0) := by
  have hterm : ∀ i : Fin n,
      (if mask i then
        ((if H i ∧ Ea then (1 : ℝ) else 0) + (if H i ∧ Eb then (1 : ℝ) else 0) -
          (if H i then (1 : ℝ) else 0)) else 0) ≤
      (if H i ∧ Ea ∧ Eb then (1 : ℝ) else 0) := by
    intro i
    by_cases hm : mask i = true <;> by_cases hH : H i <;> by_cases hEa : Ea <;>
      by_cases hEb : Eb <;> simp [hm, hH, hEa, hEb]
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have h2 : ∑ i : Fin n, (if H i ∧ Ea ∧ Eb then (1 : ℝ) else 0) ≤
      (if Ea ∧ Eb then (1 : ℝ) else 0) := by
    by_cases hex : ∃ i : Fin n, H i ∧ Ea ∧ Eb
    · obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i₀ →
          (if H j ∧ Ea ∧ Eb then (1 : ℝ) else 0) = 0 := by
        intro j _ hj
        have hnot : ¬ (H j ∧ Ea ∧ Eb) := fun h => hdisj j i₀ hj ⟨h.1, hi₀.1⟩
        simp [hnot]
      rw [Finset.sum_eq_single i₀ hzero (by simp)]
      simp [hi₀.1, hi₀.2.1, hi₀.2.2]
    · push Not at hex
      have hzero : ∑ i : Fin n, (if H i ∧ Ea ∧ Eb then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hnot : ¬ (H i ∧ Ea ∧ Eb) := fun h => hex i h.1 h.2.1 h.2.2
        simp [hnot]
      rw [hzero]
      split_ifs <;> norm_num
  exact le_trans h1 h2

/-! ## Part 4: Contrapositive link to `Erdos195.Erdos195Set` -/

/-- If a bijection `f : ℕ ≃ ℤ` avoids monotone 4-APs, then `sSup Erdos195Set ≤ 3`. -/
theorem erdos195_avoiding_four_bounds_sSup (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4) :
    sSup Erdos195.Erdos195Set ≤ 3 :=
  Erdos195.sSup_erdos195Set_le_of_avoiding_thm f hfree

/-- Contrapositive obstruction bridge: if every bijection `f : ℕ ≃ ℤ` satisfying
`¬ HasMonotoneAP f 4` forces some impossible condition `P f`, then `4 ∈ Erdos195.Erdos195Set`. -/
theorem four_mem_erdos195Set_of_obstruction (P : (ℕ ≃ ℤ) → Prop)
    (hforce : ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 → P f)
    (himp : ∀ f : ℕ ≃ ℤ, ¬ P f) :
    4 ∈ Erdos195.Erdos195Set := by
  intro f
  by_contra hfree
  exact himp f (hforce f hfree)

end Erdos195.Pointwise

end
