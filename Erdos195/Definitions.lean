module

public import Mathlib

/-!
# Pre-Solution Formal Specification of Erdős Problem #195

Exact upstream-compatible pure-kernel Lean 4 specification, frozen against
`google-deepmind/formal-conjectures` commit `2b49a08b6537b0b59830b21679f9c5a92c06981c`
(`FormalConjectures/ErdosProblems/195.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), together with:

1. An independent direct-index formulation `Erdos195.HasMonotoneAP_direct` and a
   pure-kernel equivalence proof `Erdos195.hasMonotoneAP_iff_direct` for `2 ≤ k`.
2. Exact `sSup` characterization theorems for `3 = sSup Erdos195.Erdos195Set` and
   `4 = sSup Erdos195.Erdos195Set`.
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

theorem List.IsAPOfLengthWith.length {α : Type*} [AddCommMonoid α] {s : List α} {l : ℕ} {a d : α}
    (h : s.IsAPOfLengthWith l a d) : s.length = l := by
  cases h <;> simp_all

theorem List.IsAPOfLength.length {α : Type*} [AddCommMonoid α] {s : List α} {l : ℕ}
    (h : s.IsAPOfLength l) : s.length = l := by
  obtain ⟨_, _, h⟩ := h
  exact List.IsAPOfLengthWith.length h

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

/--
Exact equivalence between the upstream `List`-based predicate `HasMonotoneAP f k` and the
independent direct-index predicate `HasMonotoneAP_direct f k` for every `f : ℕ ≃ ℤ` and `2 ≤ k`.
-/
theorem hasMonotoneAP_iff_direct_thm (f : ℕ ≃ ℤ) {k : ℕ} (hk : 2 ≤ k) :
    HasMonotoneAP f k ↔ HasMonotoneAP_direct f k := by
  constructor
  · rintro ⟨l, ⟨a, d, hap⟩, hpw⟩
    have hlen : l.length = k := by
      have hm : (l.map f).length = k := List.IsAPOfLengthWith.length hap
      simpa using hm
    let idx : Fin k → ℕ := fun j ↦ l[j.1]'(by omega)
    have hmono : StrictMono idx := by
      intro i j hij
      have hpw' := List.pairwise_iff_getElem.mp hpw
      exact hpw' i.1 j.1 (by omega) (by omega) hij
    have h01 : idx ⟨0, by omega⟩ < idx ⟨1, by omega⟩ :=
      hmono (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    have hf01 : f (idx ⟨0, by omega⟩) ≠ f (idx ⟨1, by omega⟩) :=
      fun heq ↦ ne_of_lt h01 (f.injective heq)
    rcases hap with hinc | hdec
    · have hval : ∀ j : Fin k, f (idx j) = a + (j : ℕ) * d := by
        intro j
        have hget : (l.map f)[j.1]'(by simp [hlen]) =
            ((List.range k).map (fun n ↦ a + n • d))[j.1]'(by simp) := by
          simp only [hinc]
        rw [List.getElem_map, List.getElem_map, List.getElem_range] at hget
        simpa [idx, nsmul_eq_mul] using hget
      have hd : d ≠ 0 := by
        intro hd0
        apply hf01
        rw [hval ⟨0, by omega⟩, hval ⟨1, by omega⟩, hd0]
        simp
      exact ⟨idx, a, d, hmono, hd, hval⟩
    · let a' : ℤ := a + ((k - 1 : ℕ) : ℤ) * d
      have hval : ∀ j : Fin k, f (idx j) = a' + (j : ℕ) * (-d) := by
        intro j
        have hget : (l.map f)[j.1]'(by simp [hlen]) =
            ((List.range k).reverse.map (fun n ↦ a + n • d))[j.1]'(by simp) := by
          simp only [hdec]
        rw [List.getElem_map, List.getElem_map, List.getElem_reverse, List.getElem_range] at hget
        have hjle : j.1 ≤ k - 1 := by omega
        have hsub : ((k - 1 - j.1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (j.1 : ℤ) := by
          exact Nat.cast_sub hjle
        have hsimp : f (idx j) = a + ((k - 1 - j.1 : ℕ) : ℤ) * d := by
          simpa [idx, nsmul_eq_mul, List.length_range] using hget
        rw [hsimp, hsub]
        dsimp only [a']
        ring
      have hd : -d ≠ 0 := by
        intro hd0
        apply hf01
        rw [hval ⟨0, by omega⟩, hval ⟨1, by omega⟩, hd0]
        simp
      exact ⟨idx, a', -d, hmono, hd, hval⟩
  · rintro ⟨idx, a, d, hmono, _, hval⟩
    refine ⟨List.ofFn idx, ⟨a, d, Or.inl ?_⟩, ?_⟩
    · apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        have hi : i < k := by simpa using hi₁
        rw [List.getElem_map, List.getElem_ofFn, List.getElem_map, List.getElem_range]
        simpa [nsmul_eq_mul] using hval ⟨i, hi⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hmono (show (⟨i, by simpa using hi⟩ : Fin k) < ⟨j, by simpa using hj⟩ from hij)

/-- Every permutation vacuously has a monotone 0-term AP (the empty list). -/
theorem hasMonotoneAP_zero (f : ℕ ≃ ℤ) : HasMonotoneAP f 0 :=
  ⟨[], ⟨0, 0, Or.inl rfl⟩, List.Pairwise.nil⟩

/-- Every permutation has a monotone 1-term AP. -/
theorem hasMonotoneAP_one (f : ℕ ≃ ℤ) : HasMonotoneAP f 1 :=
  ⟨[0], ⟨f 0, 0, Or.inl (by simp)⟩, List.pairwise_singleton _ _⟩

/-- `Erdos195Set` is always nonempty (`0 ∈ Erdos195Set`). -/
theorem erdos195Set_nonempty : Erdos195Set.Nonempty :=
  ⟨0, hasMonotoneAP_zero⟩

/-- Having a monotone AP is downward-monotone in the progression length `k`. -/
theorem hasMonotoneAP_mono_le_thm {f : ℕ ≃ ℤ} {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂)
    (h2 : HasMonotoneAP f k₂) : HasMonotoneAP f k₁ := by
  by_cases hk1 : k₁ < 2
  · interval_cases k₁
    · exact hasMonotoneAP_zero f
    · exact hasMonotoneAP_one f
  · have h1ge : 2 ≤ k₁ := by omega
    have h2ge : 2 ≤ k₂ := by omega
    rw [hasMonotoneAP_iff_direct_thm f h1ge]
    obtain ⟨idx, a, d, hmono, hd, hval⟩ := (hasMonotoneAP_iff_direct_thm f h2ge).mp h2
    refine ⟨fun j ↦ idx (Fin.castLE h12 j), a, d, ?_, hd, ?_⟩
    · intro i j hij
      exact hmono (show Fin.castLE h12 i < Fin.castLE h12 j from hij)
    · intro j
      simpa using hval (Fin.castLE h12 j)

/-- `Erdos195Set` is downward-closed. -/
theorem erdos195Set_downward_closed {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂)
    (h2 : k₂ ∈ Erdos195Set) : k₁ ∈ Erdos195Set :=
  fun f ↦ hasMonotoneAP_mono_le_thm h12 (h2 f)

/-- A single bijection avoiding monotone `(m + 1)`-APs bounds `sSup Erdos195Set` above by `m`. -/
theorem sSup_erdos195Set_le_of_avoiding_thm {m : ℕ} (f : ℕ ≃ ℤ)
    (hf : ¬ HasMonotoneAP f (m + 1)) : sSup Erdos195Set ≤ m := by
  apply csSup_le erdos195Set_nonempty
  intro k hk
  by_contra hgt
  exact hf (erdos195Set_downward_closed (by omega) hk f)

/-- Exact characterization of `m = sSup Erdos195Set` for any positive `m : ℕ`. -/
theorem eq_sSup_erdos195Set_iff_thm {m : ℕ} (hm : 1 ≤ m) :
    m = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f m) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f (m + 1)) := by
  constructor
  · intro heq
    have hbdd : BddAbove Erdos195Set := by
      by_contra hnot
      have h0 : sSup Erdos195Set = 0 := Nat.sSup_of_not_bddAbove hnot
      omega
    have hmem : m ∈ Erdos195Set := by
      rw [heq]
      exact Nat.sSup_mem erdos195Set_nonempty hbdd
    have hnotmem : m + 1 ∉ Erdos195Set := by
      intro hsucc
      have hle : m + 1 ≤ sSup Erdos195Set := le_csSup hbdd hsucc
      omega
    refine ⟨hmem, ?_⟩
    exact Classical.not_forall.mp hnotmem
  · rintro ⟨hall, ⟨f, hf⟩⟩
    have hle : ∀ k ∈ Erdos195Set, k ≤ m := by
      intro k hk
      by_contra hgt
      exact hf (erdos195Set_downward_closed (by omega) hk f)
    have hgreat : IsGreatest Erdos195Set m := ⟨hall, hle⟩
    exact hgreat.csSup_eq.symm

/-- Exact characterization of `3 = sSup Erdos195Set`. -/
theorem three_eq_sSup_erdos195Set_iff_thm :
    3 = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f 3) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4) :=
  eq_sSup_erdos195Set_iff_thm (by decide)

/-- Direct constructor for `3 = sSup Erdos195Set`. -/
theorem three_eq_sSup_erdos195Set (h3 : ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 3)
    (h4 : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4) : 3 = sSup Erdos195Set :=
  three_eq_sSup_erdos195Set_iff_thm.mpr ⟨h3, h4⟩

/-- Exact characterization of `4 = sSup Erdos195Set`. -/
theorem four_eq_sSup_erdos195Set_iff_thm :
    4 = sSup Erdos195Set ↔
      (∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4) ∧ (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5) :=
  eq_sSup_erdos195Set_iff_thm (by decide)

/-- Direct constructor for `4 = sSup Erdos195Set`. -/
theorem four_eq_sSup_erdos195Set (h4 : ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4)
    (h5 : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5) : 4 = sSup Erdos195Set :=
  four_eq_sSup_erdos195Set_iff_thm.mpr ⟨h4, h5⟩

end Erdos195

end
