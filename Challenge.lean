/-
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
(commit `2b49a08b6537b0b59830b21679f9c5a92c06981c`; the binders that upstream takes from its `variable` line are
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

/--
A list version of `Set.IsAPOfLengthWith`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
Copied from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`: same body; the binders
`{α} [AddCommMonoid α]` that upstream takes from its `variable` line are written out.
-/
def List.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨
  s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
Copied from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`: same body; the binders
`{α} [AddCommMonoid α]` that upstream takes from its `variable` line are written out.
-/
def List.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
decreasing arithmetic progression of length `k`.
Copied from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`: same body; the binders
`{α} [AddCommMonoid α]` that upstream takes from its `variable` line are written out.
-/
def HasMonotoneAP {α : Type*} [AddCommMonoid α] {β : Type*} [Preorder β] (f : β → α) (k : ℕ) :
    Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

namespace Erdos195

/--
The set of lengths `k : ℕ` forced to occur as a monotone `k`-term arithmetic progression
in every one-sided permutation `f : ℕ ≃ ℤ` of the integers.
Matches the set inside `FormalConjectures/ErdosProblems/195.lean`.
-/
def Erdos195Set : Set ℕ :=
  {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}

/--
Independent direct-index formulation of a monotone `k`-term arithmetic progression in a
one-sided bijection `f : ℕ ≃ ℤ`: strictly increasing indices `idx : Fin k → ℕ` mapped to
`a + j * d` for some `a : ℤ` and nonzero step `d : ℤ` (signed `d ≠ 0` covers both
strictly increasing `d > 0` and strictly decreasing `d < 0` progressions).
-/
def HasMonotoneAP_direct (f : ℕ ≃ ℤ) (k : ℕ) : Prop :=
  ∃ (idx : Fin k → ℕ) (a d : ℤ),
    StrictMono idx ∧ d ≠ 0 ∧ ∀ j : Fin k, f (idx j) = a + (j : ℕ) * d

def T_Z (f : ℕ ≃ ℤ) (r : ℕ) : ℕ :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).sup f.symm

def erdos_195_rank_growth_ge_stmt (q : ℚ) : Prop :=
  ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
    ∀ ε : ℚ, 0 < ε → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ 0 < r ∧
      (q - ε) * (r : ℚ) ≤ (T_Z f r : ℚ)

/-- The upstream list formulation of a monotone `k`-term progression and the direct-index formulation agree for every bijection `f : ℕ ≃ ℤ` and every `2 ≤ k`. -/
theorem hasMonotoneAP_iff_direct (f : ℕ ≃ ℤ) {k : ℕ} (hk : 2 ≤ k) :
    HasMonotoneAP f k ↔ HasMonotoneAP_direct f k := by
  sorry

/-- A permutation with a monotone `k₂`-term progression has a monotone `k₁`-term one for every `k₁ ≤ k₂`. -/
theorem hasMonotoneAP_mono_le {f : ℕ ≃ ℤ} {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂)
    (h2 : HasMonotoneAP f k₂) : HasMonotoneAP f k₁ := by
  sorry

/-- One bijection without a monotone `(m + 1)`-term progression bounds `sSup Erdos195Set` by `m` (the set is nonempty and the bijection gives `BddAbove Erdos195Set`, so this is not a junk value). -/
theorem sSup_erdos195Set_le_of_avoiding {m : ℕ} (f : ℕ ≃ ℤ)
    (hf : ¬ HasMonotoneAP f (m + 1)) : sSup Erdos195Set ≤ m := by
  sorry

/-- For `1 ≤ m`, `m = sSup Erdos195Set` exactly when every bijection has a monotone `m`-term progression and some bijection has no monotone `(m + 1)`-term one. -/
theorem eq_sSup_erdos195Set_iff {m : ℕ} (hm : 1 ≤ m) :
    m = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f m) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f (m + 1)) := by
  sorry

/-- `3 = sSup Erdos195Set` exactly when every bijection has a monotone 3-term progression and some bijection has no monotone 4-term one. -/
theorem three_eq_sSup_erdos195Set_iff :
    3 = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f 3) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4) := by
  sorry

/-- `4 = sSup Erdos195Set` exactly when every bijection has a monotone 4-term progression and some bijection has no monotone 5-term one. -/
theorem four_eq_sSup_erdos195Set_iff :
    4 = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5) := by
  sorry

open Filter

/-- Pigeonhole: the `2r + 1` integers of `[-r, r]` occupy `2r + 1` distinct positions, so `2r ≤ T_Z f r`. -/
theorem two_mul_le_T_Z (f : ℕ ≃ ℤ) (r : ℕ) : 2 * r ≤ T_Z f r := by
  sorry

/-- The rank-growth statement is monotone in the threshold: `q₁ ≤ q₂` and the statement for `q₂` give it for `q₁`. -/
theorem erdos_195_rank_growth_ge_mono {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂)
    (h : erdos_195_rank_growth_ge_stmt q₂) :
    erdos_195_rank_growth_ge_stmt q₁ := by
  sorry

/-- The pigeonhole bound `limsup T_Z(f, r)/r ≥ 2`, stated as `erdos_195_rank_growth_ge_stmt 2` (so for bijections with `¬ HasMonotoneAP f 4`); its proof rests on `two_mul_le_T_Z` and does not use that hypothesis. -/
theorem erdos_195_rank_growth_ge_two : erdos_195_rank_growth_ge_stmt 2 := by
  sorry

/-- The rank-growth statement, as a `Filter.Frequently` statement along `atTop`. -/
theorem erdos_195_rank_growth_ge_iff_frequently (q : ℚ) :
    erdos_195_rank_growth_ge_stmt q ↔
      ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
        ∀ ε : ℚ, 0 < ε → ∃ᶠ r : ℕ in atTop, 0 < r ∧ (q - ε) * (r : ℚ) ≤ (T_Z f r : ℚ) := by
  sorry

/-- The rational rank-growth statement implies the extended-real `Filter.limsup` bound `(q : ℝ) ≤ limsup (T_Z f r / r)`. -/
theorem erdos_195_rank_growth_implies_ereal_limsup {q : ℚ}
    (h : erdos_195_rank_growth_ge_stmt q) (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((q : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  sorry

/-- If `4 = sSup Erdos195Set`, every bijection has a monotone 4-term progression and the rank-growth statement holds for every `q` (vacuously). -/
theorem erdos_195_rank_growth_of_four_eq_sSup (h4 : 4 = sSup Erdos195Set) (q : ℚ) :
    erdos_195_rank_growth_ge_stmt q := by
  sorry

/-- Refuting the rank-growth statement for some `q` produces a bijection without a monotone 4-term progression, which gives `BddAbove Erdos195Set`, so `sSup Erdos195Set ≤ 3`. -/
theorem sSup_le_three_of_not_rank_growth {q : ℚ}
    (hnot : ¬ erdos_195_rank_growth_ge_stmt q) :
    sSup Erdos195Set ≤ 3 := by
  sorry

/-- Elementary bound: every bijection without a monotone 4-term progression has `limsup T_Z(f, r)/r ≥ 3`. -/
theorem erdos_195_rank_growth_ge_three : erdos_195_rank_growth_ge_stmt 3 := by
  sorry

/-- The bound `≥ 3` as an extended-real `Filter.limsup` statement. -/
theorem erdos_195_ereal_limsup_ge_three (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((3 : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  sorry

/-- Single-scale dual certificate: every bijection without a monotone 4-term progression has `limsup T_Z(f, r)/r ≥ 6903/2000 = 3.4515`. -/
theorem erdos_195_rank_growth_ge_6903_2000 : erdos_195_rank_growth_ge_stmt (6903 / 2000) := by
  sorry

/-- Unconditional rational corollary `≥ 1299609247/379356250`. -/
theorem erdos_195_rank_growth_ge_certZ_uncond :
    erdos_195_rank_growth_ge_stmt (1299609247 / 379356250) := by
  sorry

/-- Unconditional rational corollary `≥ 3422028512/1000000000`. -/
theorem erdos_195_rank_growth_ge_baseline_uncond :
    erdos_195_rank_growth_ge_stmt (3422028512 / 1000000000) := by
  sorry

/-- The single-scale bound `≥ 6903/2000` as an extended-real `Filter.limsup` statement. -/
theorem erdos_195_ereal_limsup_ge_6903_2000 (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((6903 / 2000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  sorry

/-- The single-scale bound exceeds `2 + √2`: `2 + √2 < limsup (T_Z f r / r)`. -/
theorem erdos_195_ereal_limsup_gt_two_add_sqrt_two_uncond (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ((2 + Real.sqrt 2 : ℝ) : EReal) <
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  sorry

/-- Main theorem (multiscale dual certificate): every bijection `f : ℕ ≃ ℤ` without a monotone 4-term arithmetic progression has `limsup T_Z(f, r)/r ≥ 36563/10000 = 3.6563`. -/
theorem erdos_195_rank_growth_ge_36563_10000 : erdos_195_rank_growth_ge_stmt (36563 / 10000) := by
  sorry

/-- The main bound `≥ 36563/10000` as an extended-real `Filter.limsup` statement. -/
theorem erdos_195_ereal_limsup_ge_36563_10000 (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    (((36563 / 10000 : ℚ) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ ↦ (((T_Z f r : ℝ) / (r : ℝ)) : EReal)) atTop := by
  sorry

end Erdos195

end
