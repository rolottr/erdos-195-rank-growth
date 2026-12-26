module

public import Erdos195.Definitions

/-!
# Bounds & Specification Extension — Erdős Problem #195

Pure-Mathlib (`v4.37.0`, zero `sorry`, zero `native_decide`, standard axioms only) formal
specification layer importing `Erdos195.Definitions` and stating:

1. The bijective occurrence-time radius `Erdos195.T_Z (f : ℕ ≃ ℤ) (r : ℕ)` and rational
   `limsup` lower-bound predicate `Erdos195.erdos_195_rank_growth_ge_stmt (q : ℚ)`,
   together with the pigeonhole baseline
   `two_mul_le_T_Z`, `Filter.Frequently` / `EReal` `Filter.limsup` bridges, and logical links
   to `Erdos195Set`.
2. The verbatim `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/195.lean`,
   commit `2b49a08b6537b0b59830b21679f9c5a92c06981c`) upstream solved-variant statements
   (`erdos_195_leq_5_bound_stmt` [Ge19], `erdos_195_leq_4_bound_stmt` [Ad22]) and implication helpers.

**On the two upstream variants (`sSup` without `BddAbove`):** they state an upper bound on
`sSup Erdos195Set`, a set of naturals, without `BddAbove Erdos195Set`. Mathlib's `Nat.sSup` of an
unbounded set is the junk value `0`, so a statement of that shape can hold trivially
(google-deepmind/formal-conjectures issue 11885). The two statements are kept here only as a
record of the upstream text and of elementary relations between them: they are not among the
compared theorems of `comparator.json`, `Challenge.lean` and `Solution.lean` do not restate them,
and no compared theorem of this repository relies on them. Every `sSup` statement that is
compared either states an equation `m = sSup Erdos195Set` or proves an upper bound from a
displayed bijection, which gives `BddAbove Erdos195Set` for the nonempty set.

**Scope note:** All definitions in this module concern one-sided bijections `f : ℕ ≃ ℤ`
(matching `Erdos195/Definitions.lean` and `google-deepmind/formal-conjectures`).
-/

@[expose] public section

namespace Erdos195

open Filter

/-- Retained backward-compatibility marker from the pre-solution stub. -/
theorem bounds_stub : True := trivial

/-! ## Part 1: Occurrence-Time Radius `T_Z` and Rational `limsup` Lower-Bound Specification -/

/-- Exact bijective occurrence-time radius of the symmetric interval `[-r, r]` under `f : ℕ ≃ ℤ`:
the largest index `n : ℕ` at which some integer `z` with `|z| ≤ r` occurs. -/
def T_Z (f : ℕ ≃ ℤ) (r : ℕ) : ℕ :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).sup f.symm

/-- Rational `limsup` lower bound $\limsup_{r \to \infty} T_{\mathbb{Z}}(f, r) / r \ge q$ for
every one-sided bijection `f : ℕ ≃ ℤ` avoiding monotone 4-term arithmetic progressions. -/
def erdos_195_rank_growth_ge_stmt (q : ℚ) : Prop :=
  ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
    ∀ ε : ℚ, 0 < ε → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ 0 < r ∧
      (q - ε) * (r : ℚ) ≤ (T_Z f r : ℚ)

/-- Statement that every bijection `ℕ ≃ ℤ` contains a monotone 4-term AP (the `4 ∈ Erdos195Set`
half of `4 = sSup Erdos195Set`). -/
def erdos_195_four_forced_stmt : Prop :=
  ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4

theorem le_T_Z_of_mem_Icc (f : ℕ ≃ ℤ) (r : ℕ) {z : ℤ}
    (hz : z ∈ Finset.Icc (-(r : ℤ)) (r : ℤ)) :
    f.symm z ≤ T_Z f r :=
  Finset.le_sup (f := f.symm) hz

theorem le_T_Z_of_abs_le (f : ℕ ≃ ℤ) (r : ℕ) {z : ℤ} (hz : |z| ≤ (r : ℤ)) :
    f.symm z ≤ T_Z f r :=
  le_T_Z_of_mem_Icc f r (Finset.mem_Icc.mpr (abs_le.mp hz))

theorem T_Z_mono (f : ℕ ≃ ℤ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    T_Z f r₁ ≤ T_Z f r₂ := by
  apply Finset.sup_mono
  intro z hz
  rw [Finset.mem_Icc] at hz ⊢
  omega

/-- Exact pigeonhole lower bound: the `2 * r + 1` distinct integers in `[-r, r]` map injectively
into `{0, ..., T_Z f r}`, so `2 * r ≤ T_Z f r`. -/
theorem two_mul_le_T_Z_thm (f : ℕ ≃ ℤ) (r : ℕ) : 2 * r ≤ T_Z f r := by
  let I : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hsub : I.image f.symm ⊆ Finset.range (T_Z f r + 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_T_Z_of_mem_Icc f r hz))
  have hcard_le : (I.image f.symm).card ≤ T_Z f r + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hcard_img : (I.image f.symm).card = I.card :=
    Finset.card_image_of_injective I f.symm.injective
  have hcard_I : I.card = 2 * r + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  omega

/-- Monotonicity of `erdos_195_rank_growth_ge_stmt` in the threshold `q`. -/
theorem erdos_195_rank_growth_ge_mono_thm {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂)
    (h : erdos_195_rank_growth_ge_stmt q₂) :
    erdos_195_rank_growth_ge_stmt q₁ := by
  intro f hf ε hε R
  rcases h f hf ε hε R with ⟨r, hRr, hrpos, hbound⟩
  refine ⟨r, hRr, hrpos, ?_⟩
  have hrmul : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hrmul) hbound

/-- Unconditional pigeonhole baseline: `erdos_195_rank_growth_ge_stmt 2` holds for all bijections
(even without using `¬ HasMonotoneAP f 4`). -/
theorem erdos_195_rank_growth_ge_two_thm : erdos_195_rank_growth_ge_stmt 2 := by
  intro f _ ε hε R
  refine ⟨max R 1, le_max_left R 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right R 1), ?_⟩
  set r := max R 1
  have h2 : (2 : ℚ) * (r : ℚ) ≤ (T_Z f r : ℚ) := by
    exact_mod_cast two_mul_le_T_Z_thm f r
  have hrmul : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  have hle : (2 - ε) * (r : ℚ) ≤ (2 : ℚ) * (r : ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) hrmul
  exact le_trans hle h2

/-- Equivalence with `Filter.Frequently` along `Filter.atTop`. -/
theorem erdos_195_rank_growth_ge_iff_frequently_thm (q : ℚ) :
    erdos_195_rank_growth_ge_stmt q ↔
      ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
        ∀ ε : ℚ, 0 < ε → ∃ᶠ r : ℕ in atTop, 0 < r ∧ (q - ε) * (r : ℚ) ≤ (T_Z f r : ℚ) := by
  simp only [erdos_195_rank_growth_ge_stmt, Filter.frequently_atTop]

/-- Bridge to `EReal` `Filter.limsup`: `erdos_195_rank_growth_ge_stmt q` implies
`(q : EReal) ≤ limsup_{r → ∞} (T_Z f r / r)` for every monotone-4-AP-avoiding `f : ℕ ≃ ℤ`. -/
theorem erdos_195_rank_growth_implies_ereal_limsup_thm {q : ℚ}
    (h : erdos_195_rank_growth_ge_stmt q) (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((q : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  rw [Filter.le_limsup_iff]
  intro y hy
  rcases EReal.exists_between_coe_real hy with ⟨x, hxy, hxq⟩
  have hxq_real : x < (q : ℝ) := by exact_mod_cast hxq
  obtain ⟨q', hxq', hq'q⟩ := exists_rat_btwn hxq_real
  have hε : (0 : ℚ) < q - q' := sub_pos.mpr (Rat.cast_lt.mp hq'q)
  rw [Filter.frequently_atTop]
  intro R
  rcases h f hf (q - q') hε R with ⟨r, hRr, hrpos, hbound⟩
  refine ⟨r, hRr, ?_⟩
  have hq'_le : (q' : ℚ) * (r : ℚ) ≤ (T_Z f r : ℚ) := by
    have : q - (q - q') = q' := by ring
    rwa [this] at hbound
  have hq'_real : (q' : ℝ) * (r : ℝ) ≤ (T_Z f r : ℝ) := by exact_mod_cast hq'_le
  have hrpos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpos
  have hdiv : (q' : ℝ) ≤ (T_Z f r : ℝ) / (r : ℝ) := (le_div_iff₀ hrpos_real).mpr hq'_real
  have hlt_real : x < (T_Z f r : ℝ) / (r : ℝ) := lt_of_lt_of_le hxq' hdiv
  exact lt_trans hxy (EReal.coe_lt_coe_iff.mpr hlt_real)

/-- Connection to `Erdos195`: if `4 = sSup Erdos195Set`, then every `f : ℕ ≃ ℤ` has a monotone
4-AP, so `erdos_195_rank_growth_ge_stmt q` holds vacuously for every `q : ℚ`. -/
theorem erdos_195_rank_growth_of_four_eq_sSup_thm (h4 : 4 = sSup Erdos195Set) (q : ℚ) :
    erdos_195_rank_growth_ge_stmt q := by
  have hall := (four_eq_sSup_erdos195Set_iff_thm.mp h4).1
  intro f hf
  exact False.elim (hf (hall f))

/-- Contrapositive connection to `Erdos195`: refuting `erdos_195_rank_growth_ge_stmt q` for any `q`
witnesses a monotone-4-AP-avoiding bijection `ℕ ≃ ℤ` (and hence `sSup Erdos195Set ≤ 3`). -/
theorem sSup_le_three_of_not_rank_growth_thm {q : ℚ}
    (hnot : ¬ erdos_195_rank_growth_ge_stmt q) :
    sSup Erdos195Set ≤ 3 := by
  have hex : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 := by
    by_contra hall
    push Not at hall
    exact hnot (fun f hf ↦ False.elim (hf (hall f)))
  rcases hex with ⟨f, hf⟩
  exact sSup_erdos195Set_le_of_avoiding_thm f hf

/-! ## Part 2: Verbatim `FormalConjectures` Upstream Variant Statements -/

/-- Geneson's upper bound `k ≤ 5` [Ge19].
Matches `Erdos195.erdos_195.variants.leq_5_bound` from `FormalConjectures/ErdosProblems/195.lean`
verbatim. -/
def erdos_195_leq_5_bound_stmt : Prop :=
  5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}

/-- Adenwalla's upper bound `k ≤ 4` [Ad22].
Matches `Erdos195.erdos_195.variants.leq_4_bound` from `FormalConjectures/ErdosProblems/195.lean`
verbatim. -/
def erdos_195_leq_4_bound_stmt : Prop :=
  4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}

/-- Lower bound `3 ≤ sSup Erdos195Set` (every bijection `ℕ ≃ ℤ` contains a monotone 3-AP,
with `Erdos195Set` bounded above). -/
def erdos_195_three_le_stmt : Prop :=
  3 ≤ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}

theorem erdos_195_leq_5_bound_iff_set :
    erdos_195_leq_5_bound_stmt ↔ sSup Erdos195Set ≤ 5 :=
  Iff.rfl

theorem erdos_195_leq_4_bound_iff_set :
    erdos_195_leq_4_bound_stmt ↔ sSup Erdos195Set ≤ 4 :=
  Iff.rfl

theorem erdos_195_three_le_iff_set :
    erdos_195_three_le_stmt ↔ 3 ≤ sSup Erdos195Set :=
  Iff.rfl

/-- Adenwalla's `≤ 4` bound directly implies Geneson's `≤ 5` bound. -/
theorem leq_5_of_leq_4 (h : erdos_195_leq_4_bound_stmt) : erdos_195_leq_5_bound_stmt :=
  le_trans h (by omega)

/-- A single bijection `f : ℕ ≃ ℤ` avoiding monotone 5-APs certifies `erdos_195_leq_4_bound_stmt`. -/
theorem erdos_195_leq_4_of_avoiding_five (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 5) :
    erdos_195_leq_4_bound_stmt :=
  sSup_erdos195Set_le_of_avoiding_thm (m := 4) f hf

/-- A single bijection `f : ℕ ≃ ℤ` avoiding monotone 6-APs certifies `erdos_195_leq_5_bound_stmt`. -/
theorem erdos_195_leq_5_of_avoiding_six (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 6) :
    erdos_195_leq_5_bound_stmt :=
  sSup_erdos195Set_le_of_avoiding_thm (m := 5) f hf

/-- Any positive lower bound `3 ≤ sSup Erdos195Set` implies `BddAbove Erdos195Set`
(ruling out the Mathlib `Nat.sSup = 0` unbounded junk value). -/
theorem bddAbove_of_three_le (h3 : erdos_195_three_le_stmt) : BddAbove Erdos195Set := by
  by_contra hnot
  have h0 : sSup Erdos195Set = 0 := Nat.sSup_of_not_bddAbove hnot
  have h3' : 3 ≤ sSup Erdos195Set := h3
  omega

/-- Combining `erdos_195_three_le_stmt` and `erdos_195_leq_4_bound_stmt` pins
`3 ≤ sSup Erdos195Set ≤ 4`. -/
theorem three_le_and_le_four (h3 : erdos_195_three_le_stmt)
    (h4 : erdos_195_leq_4_bound_stmt) :
    3 ≤ sSup Erdos195Set ∧ sSup Erdos195Set ≤ 4 :=
  ⟨h3, h4⟩

/-- Combining universal monotone 3-AP existence with an explicit 5-AP-avoiding bijection pins
`3 ≤ sSup Erdos195Set ≤ 4` (constructing `BddAbove Erdos195Set` directly from the witness). -/
theorem three_le_and_le_four_of_witness (h3 : ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 3)
    (h5 : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5) :
    3 ≤ sSup Erdos195Set ∧ sSup Erdos195Set ≤ 4 := by
  rcases h5 with ⟨f, hf⟩
  have hbdd : BddAbove Erdos195Set := by
    refine ⟨4, fun k hk ↦ ?_⟩
    by_contra hgt
    exact hf (erdos195Set_downward_closed (by omega) hk f)
  exact ⟨le_csSup hbdd h3, erdos_195_leq_4_of_avoiding_five f hf⟩

/-- `3 ≤ sSup Erdos195Set` and `sSup Erdos195Set ≤ 4` pin the exact open Erdős #195 value
to `3` or `4`. -/
theorem eq_three_or_four_of_three_le_and_leq_4 (h3 : erdos_195_three_le_stmt)
    (h4 : erdos_195_leq_4_bound_stmt) :
    3 = sSup Erdos195Set ∨ 4 = sSup Erdos195Set := by
  have h3' : 3 ≤ sSup Erdos195Set := h3
  have h4' : sSup Erdos195Set ≤ 4 := h4
  omega

/-- If `3 ≤ sSup Erdos195Set` and some bijection avoids monotone 4-APs, then `3 = sSup Erdos195Set`. -/
theorem three_eq_sSup_of_three_le_and_avoiding_four (h3 : erdos_195_three_le_stmt)
    (h4 : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4) :
    3 = sSup Erdos195Set := by
  rcases h4 with ⟨f, hf⟩
  have hle : sSup Erdos195Set ≤ 3 := sSup_erdos195Set_le_of_avoiding_thm (m := 3) f hf
  have h3' : 3 ≤ sSup Erdos195Set := h3
  omega

end Erdos195

end
