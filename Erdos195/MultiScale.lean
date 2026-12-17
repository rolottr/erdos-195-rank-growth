import Erdos195.Bounds
import Erdos195.RankGrowth

/-!
# Multiscale transfer for the rank-growth bound

Finite averaging over a multiplicative grid transfers an exact dual certificate with
F3a, AP4, Fork6 and Glue constraints to a bound on rank growth. The certificate in
`Erdos195.MultiScaleCertificate` yields `36563 / 10000`. The only hypothesis on the
bijection is avoidance of monotone four-term progressions. If no such bijection exists,
the bound holds vacuously.
-/

namespace Erdos195.MultiScale

open Filter Erdos195.RankGrowth Erdos195.Pointwise

/-! ## Depth-Parameterized Binary Map `BMap` & Exact Soundness -/

inductive BMap where
  | empty : BMap
  | leaf (v : ℤ) : BMap
  | node (l r : BMap) : BMap
  deriving DecidableEq

def BMap.wf : ℕ → BMap → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => l.wf d ∧ r.wf d

def BMap.add : ℕ → ℕ → ℤ → BMap → BMap
  | 0, _, v, .empty => .leaf v
  | 0, _, v, .leaf w => .leaf (w + v)
  | 0, _, v, .node _ _ => .leaf v
  | d + 1, k, v, .empty =>
    if k % 2 == 0 then .node (BMap.add d (k / 2) v .empty) .empty
    else .node .empty (BMap.add d (k / 2) v .empty)
  | d + 1, k, v, .leaf _ =>
    if k % 2 == 0 then .node (BMap.add d (k / 2) v .empty) .empty
    else .node .empty (BMap.add d (k / 2) v .empty)
  | d + 1, k, v, .node l r =>
    if k % 2 == 0 then .node (BMap.add d (k / 2) v l) r
    else .node l (BMap.add d (k / 2) v r)

def BMap.allZero : BMap → Bool
  | .empty => true
  | .leaf v => v == 0
  | .node l r => l.allZero && r.allZero

def BMap.eval : ℕ → (ℕ → ℝ) → BMap → ℝ
  | _, _, .empty => 0
  | 0, f, .leaf v => (v : ℝ) * f 0
  | _ + 1, _, .leaf _ => 0
  | 0, _, .node _ _ => 0
  | d + 1, f, .node l r =>
      BMap.eval d (fun n => f (2 * n)) l + BMap.eval d (fun n => f (2 * n + 1)) r

private theorem BMap.wf_empty (d : ℕ) : BMap.wf d .empty := by
  cases d <;> trivial

private theorem BMap.wf_add (d k : ℕ) (v : ℤ) : ∀ (m : BMap), m.wf d → (BMap.add d k v m).wf d := by
  induction d generalizing k with
  | zero =>
    intro m _
    cases m <;> simp [BMap.add, BMap.wf]
  | succ d ih =>
    intro m hm
    cases m with
    | empty =>
      simp only [BMap.add]
      split_ifs <;> simp [BMap.wf, ih (k / 2) .empty (BMap.wf_empty d)]
    | leaf _ => exact False.elim hm
    | node l r =>
      simp only [BMap.add]
      split_ifs <;> simp [BMap.wf, hm.1, hm.2, ih (k / 2) l hm.1, ih (k / 2) r hm.2]

private theorem BMap.eval_allZero (d : ℕ) (f : ℕ → ℝ) :
    ∀ (m : BMap), m.allZero = true → BMap.eval d f m = 0 := by
  induction d generalizing f with
  | zero =>
    intro m hz
    cases m with
    | empty => rfl
    | leaf v =>
      simp only [BMap.allZero, beq_iff_eq] at hz
      simp [BMap.eval, hz]
    | node _ _ => rfl
  | succ d ih =>
    intro m hz
    cases m with
    | empty => rfl
    | leaf _ => rfl
    | node l r =>
      simp only [BMap.allZero, Bool.and_eq_true] at hz
      simp [BMap.eval, ih (fun n => f (2 * n)) l hz.1, ih (fun n => f (2 * n + 1)) r hz.2]

private theorem BMap.eval_add (d k : ℕ) (v : ℤ) (f : ℕ → ℝ) (hk : k < 2 ^ d) :
    ∀ (m : BMap), m.wf d → BMap.eval d f (BMap.add d k v m) = BMap.eval d f m + (v : ℝ) * f k := by
  induction d generalizing k f with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    intro m _
    cases m with
    | empty => simp [BMap.add, BMap.eval]
    | leaf w => simp [BMap.add, BMap.eval]; ring
    | node _ _ => simp [BMap.add, BMap.eval]
  | succ d ih =>
    intro m hm
    have hkd : k / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hmod_cases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    cases m with
    | empty =>
      simp only [BMap.add]
      rcases hmod_cases with h0 | h1
      · have hbeq : (k % 2 == 0) = true := by simp [h0]
        simp only [hbeq, ↓reduceIte, BMap.eval]
        rw [ih (k / 2) (fun n => f (2 * n)) hkd .empty (BMap.wf_empty d)]
        have hk_eq : 2 * (k / 2) = k := by omega
        simp [BMap.eval, hk_eq]
      · have hbeq : (k % 2 == 0) = false := by simp [h1]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BMap.eval]
        rw [ih (k / 2) (fun n => f (2 * n + 1)) hkd .empty (BMap.wf_empty d)]
        have hk_eq : 2 * (k / 2) + 1 = k := by omega
        simp [BMap.eval, hk_eq]
    | leaf _ => exact False.elim hm
    | node l r =>
      simp only [BMap.add]
      rcases hmod_cases with h0 | h1
      · have hbeq : (k % 2 == 0) = true := by simp [h0]
        simp only [hbeq, ↓reduceIte, BMap.eval]
        rw [ih (k / 2) (fun n => f (2 * n)) hkd l hm.1]
        have hk_eq : 2 * (k / 2) = k := by omega
        rw [hk_eq]; ring
      · have hbeq : (k % 2 == 0) = false := by simp [h1]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BMap.eval]
        rw [ih (k / 2) (fun n => f (2 * n + 1)) hkd r hm.2]
        have hk_eq : 2 * (k / 2) + 1 = k := by omega
        rw [hk_eq]; ring


/-! ## Two-Sided Affine Scale-Shift & Finite Multiplicative Grid `GridAvg` -/

private theorem harmonic_scale_shift_nat_upper (ψ : ℕ → ℝ) (h0 : ∀ n, 0 ≤ ψ n) (h1 : ∀ n, ψ n ≤ 1)
    (c L : ℕ) (hc : 1 ≤ c) (hdvd : c ∣ L) (hL : 1 ≤ L) (N : ℕ) :
    (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) ≤
      (L : ℝ) + ∑ n ∈ Finset.Icc 1 N, ψ n / (n : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcomp := harmonic_scale_shift_nat (fun n => 1 - ψ n)
    (fun n => by linarith [h1 n]) (fun n => by linarith [h0 n]) c L hc hdvd hL N
  have h1_eq : ∑ n ∈ Finset.Icc 1 N, (1 - ψ n) / (n : ℝ) =
      (harmonic N : ℝ) - ∑ n ∈ Finset.Icc 1 N, ψ n / (n : ℝ) := by
    rw [← harm_Icc_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have h2_eq : (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (1 - ψ (c * t + r)) / (t : ℝ) =
      (harmonic N : ℝ) - (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) := by
    have hsub : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (1 - ψ (c * t + r)) / (t : ℝ) =
        (L : ℝ) * (harmonic N : ℝ) - ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) := by
      have : ∀ r, ∑ t ∈ Finset.Icc 1 N, (1 - ψ (c * t + r)) / (t : ℝ) =
          (harmonic N : ℝ) - ∑ t ∈ Finset.Icc 1 N, ψ (c * t + r) / (t : ℝ) := by
        intro r; rw [← harm_Icc_eq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsub]; field_simp
  linarith

private theorem harmonic_tail_mul_le (c N : ℕ) (hc : 1 ≤ c) :
    ∑ n ∈ Finset.Ioc N (c * N), (1 : ℝ) / (n : ℝ) ≤ (c : ℝ) := by
  calc ∑ n ∈ Finset.Ioc N (c * N), (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ Finset.Ioc N (c * N), (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro n hn
        rw [Finset.mem_Ioc] at hn
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn.1)
    _ = ((Finset.Ioc N (c * N)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (c : ℝ) := by
        rw [Nat.card_Ioc, div_le_iff₀ (by positivity)]
        have hle : c * N - N ≤ c * (N + 1) := by
          have : c * (N + 1) = c * N + c := by ring
          omega
        exact_mod_cast hle

private theorem harmonic_scale_shift_sub_nat_upper (φ : ℤ → ℝ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1)
    (c L : ℕ) (hc : 1 ≤ c) (hdvd : c ∣ L) (hL : 1 ≤ L) (N : ℕ) :
    (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) ≤
      2 * (L : ℝ) + ∑ n ∈ Finset.Icc 1 N, φ (-(n : ℤ)) / (n : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨q, hLq⟩ := hdvd
  have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hp; simp at hLq; omega; exact hp
  have hq_le_L : q ≤ L := by
    have : 1 * q ≤ c * q := Nat.mul_le_mul_right q hc
    omega
  have hc_le_L : c ≤ L := by
    have : c * 1 ≤ c * q := Nat.mul_le_mul_left c hq1
    omega
  by_cases hNq : N ≤ q
  · have hbound : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) ≤
        (L : ℝ) * (q : ℝ) := by
      calc ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ)
          ≤ ∑ _r ∈ Finset.range L, ∑ _t ∈ Finset.Icc 1 N, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro t ht
            rw [Finset.mem_Icc] at ht
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
            exact (div_le_one (by linarith)).mpr (le_trans (h1 _) ht1)
        _ = (L : ℝ) * (N : ℝ) := by simp
        _ ≤ (L : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hNq) (Nat.cast_nonneg L)
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, φ (-(n : ℤ)) / (n : ℝ) :=
      Finset.sum_nonneg (fun n _ => div_nonneg (h0 _) (Nat.cast_nonneg _))
    have hdiv : (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) ≤ (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
      have hcancel : (1 / (L : ℝ)) * ((L : ℝ) * (q : ℝ)) = (q : ℝ) := by field_simp
      linarith
    have hqL : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hq_le_L
    linarith
  · push Not at hNq
    have hsplit : ∀ r, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) =
        ∑ t ∈ Finset.Icc 1 q, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) +
        ∑ t ∈ Finset.Icc (q + 1) N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) := by
      intro r
      have hu : Finset.Icc 1 N = Finset.Icc 1 q ∪ Finset.Icc (q + 1) N := by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hd : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) N) := by
        rw [Finset.disjoint_left]; intro t a b; simp only [Finset.mem_Icc] at a b; omega
      rw [hu, Finset.sum_union hd]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hhead : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 q, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) ≤
        (L : ℝ) * (q : ℝ) := by
      calc ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 q, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ)
          ≤ ∑ _r ∈ Finset.range L, ∑ _t ∈ Finset.Icc 1 q, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro t ht
            rw [Finset.mem_Icc] at ht
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
            exact (div_le_one (by linarith)).mpr (le_trans (h1 _) ht1)
        _ = (L : ℝ) * (q : ℝ) := by simp
    -- Tail: injective map `(r, t) ↦ (c * t - r, r / c)` into `Icc 1 (c * N) ×ˢ range q`
    set S : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.Icc (q + 1) N
    set T : Finset (ℕ × ℕ) := Finset.Icc 1 (c * N) ×ˢ Finset.range q
    let g : ℕ × ℕ → ℕ × ℕ := fun p => (c * p.2 - p.1, p.1 / c)
    have htail : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc (q + 1) N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) ≤
        (L : ℝ) * ∑ n ∈ Finset.Icc 1 (c * N), φ (-(n : ℤ)) / (n : ℝ) := by
      have hlhs : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc (q + 1) N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) =
          ∑ p ∈ S, φ ((p.1 : ℤ) - (c : ℤ) * (p.2 : ℤ)) / (p.2 : ℝ) := by rw [Finset.sum_product]
      have hrhs : (L : ℝ) * ∑ n ∈ Finset.Icc 1 (c * N), φ (-(n : ℤ)) / (n : ℝ) =
          ∑ y ∈ T, (c : ℝ) * (φ (-(y.1 : ℤ)) / (y.1 : ℝ)) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
        have : (L : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hLq
        rw [this]; ring
      rw [hlhs, hrhs]
      apply sum_le_sum_of_inj_prod (g := g)
      · intro p hp; rcases p with ⟨r, t⟩
        simp only [S, T, g, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        have hcq : c * (q + 1) = L + c := by rw [Nat.mul_add, mul_one, ← hLq]
        have hct_ge : L + c ≤ c * t := by rw [← hcq]; exact Nat.mul_le_mul_left c hp.2.1
        have hct_le : c * t ≤ c * N := Nat.mul_le_mul_left c hp.2.2
        have hrc : r / c < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < c)).mpr (by rw [mul_comm]; omega)
        exact ⟨⟨by omega, by omega⟩, hrc⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨r₁, t₁⟩; rcases p₂ with ⟨r₂, t₂⟩
        simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
        simp only [g, Prod.mk.injEq] at heq
        have hcpos : 0 < c := by omega
        have hcq : c * (q + 1) = L + c := by rw [Nat.mul_add, mul_one, ← hLq]
        have hct1 : r₁ < c * t₁ := by have := Nat.mul_le_mul_left c hp₁.2.1; omega
        have hct2 : r₂ < c * t₂ := by have := Nat.mul_le_mul_left c hp₂.2.1; omega
        have heq_add : c * t₁ + r₂ = c * t₂ + r₁ := by omega
        have hmod : r₁ % c = r₂ % c := by
          have h1 := congrArg (· % c) heq_add
          simp only [Nat.mul_add_mod_self_left] at h1
          exact h1.symm
        have hr : r₁ = r₂ := by rw [← Nat.div_add_mod r₁ c, ← Nat.div_add_mod r₂ c, heq.2, hmod]
        have ht : t₁ = t₂ := Nat.eq_of_mul_eq_mul_left hcpos (by omega : c * t₁ = c * t₂)
        exact Prod.ext hr ht
      · intro p hp; rcases p with ⟨r, t⟩
        simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
        have hcq : c * (q + 1) = L + c := by rw [Nat.mul_add, mul_one, ← hLq]
        have hct_ge : L + c ≤ c * t := by rw [← hcq]; exact Nat.mul_le_mul_left c hp.2.1
        have hsub_eq : ((r : ℤ) - (c : ℤ) * (t : ℤ)) = -(((c * t - r : ℕ) : ℤ)) := by omega
        dsimp only [g]
        rw [hsub_eq]
        have hn_pos : (0 : ℝ) < ((c * t - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c * t - r)
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have hratio : 1 / (t : ℝ) ≤ (c : ℝ) / ((c * t - r : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ ht_pos hn_pos]
          have : ((c * t - r : ℕ) : ℝ) ≤ (c : ℝ) * (t : ℝ) := by exact_mod_cast Nat.sub_le (c * t) r
          linarith
        have hmul := mul_le_mul_of_nonneg_left hratio (h0 (-((c * t - r : ℕ) : ℤ)))
        calc φ (-((c * t - r : ℕ) : ℤ)) / (t : ℝ) = φ (-((c * t - r : ℕ) : ℤ)) * (1 / (t : ℝ)) := by ring
          _ ≤ φ (-((c * t - r : ℕ) : ℤ)) * ((c : ℝ) / ((c * t - r : ℕ) : ℝ)) := hmul
          _ = (c : ℝ) * (φ (-((c * t - r : ℕ) : ℤ)) / ((c * t - r : ℕ) : ℝ)) := by ring
      · intro y _; exact mul_nonneg (Nat.cast_nonneg c) (div_nonneg (h0 _) (Nat.cast_nonneg _))
    -- Split `Icc 1 (c * N) = Icc 1 N ∪ Ioc N (c * N)`
    have hcn_split : ∑ n ∈ Finset.Icc 1 (c * N), φ (-(n : ℤ)) / (n : ℝ) ≤
        (c : ℝ) + ∑ n ∈ Finset.Icc 1 N, φ (-(n : ℤ)) / (n : ℝ) := by
      have hu : Finset.Icc 1 (c * N) = Finset.Icc 1 N ∪ Finset.Ioc N (c * N) := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have hNle : N ≤ c * N := Nat.le_mul_of_pos_left N hc
        omega
      have hd : Disjoint (Finset.Icc 1 N) (Finset.Ioc N (c * N)) := by
        rw [Finset.disjoint_left]; intro n a b; simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
      rw [hu, Finset.sum_union hd]
      have htail2 : ∑ n ∈ Finset.Ioc N (c * N), φ (-(n : ℤ)) / (n : ℝ) ≤ (c : ℝ) := by
        calc ∑ n ∈ Finset.Ioc N (c * N), φ (-(n : ℤ)) / (n : ℝ)
            ≤ ∑ n ∈ Finset.Ioc N (c * N), (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum (fun n _ => div_le_div_of_nonneg_right (h1 _) (Nat.cast_nonneg _))
          _ ≤ (c : ℝ) := harmonic_tail_mul_le c N hc
      linarith
    have htot := mul_le_mul_of_nonneg_left (add_le_add hhead htail) (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
    have hcancel1 : (1 / (L : ℝ)) * ((L : ℝ) * (q : ℝ) + (L : ℝ) * ∑ n ∈ Finset.Icc 1 (c * N), φ (-(n : ℤ)) / (n : ℝ)) =
        (q : ℝ) + ∑ n ∈ Finset.Icc 1 (c * N), φ (-(n : ℤ)) / (n : ℝ) := by field_simp
    have hqL : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hq_le_L
    have hcL : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast hc_le_L
    linarith

private theorem harmonic_scale_shift_sub_nat_lower (φ : ℤ → ℝ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1)
    (c L : ℕ) (hc : 1 ≤ c) (hdvd : c ∣ L) (hL : 1 ≤ L) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, φ (-(n : ℤ)) / (n : ℝ) ≤
      2 * (L : ℝ) + (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcomp := harmonic_scale_shift_sub_nat_upper (fun z => 1 - φ z)
    (fun z => by linarith [h1 z]) (fun z => by linarith [h0 z]) c L hc hdvd hL N
  have h1_eq : ∑ n ∈ Finset.Icc 1 N, (1 - φ (-(n : ℤ))) / (n : ℝ) =
      (harmonic N : ℝ) - ∑ n ∈ Finset.Icc 1 N, φ (-(n : ℤ)) / (n : ℝ) := by
    rw [← harm_Icc_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have h2_eq : (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (1 - φ ((r : ℤ) - (c : ℤ) * (t : ℤ))) / (t : ℝ) =
      (harmonic N : ℝ) - (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) := by
    have hsub : ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, (1 - φ ((r : ℤ) - (c : ℤ) * (t : ℤ))) / (t : ℝ) =
        (L : ℝ) * (harmonic N : ℝ) - ∑ r ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) := by
      have : ∀ r, ∑ t ∈ Finset.Icc 1 N, (1 - φ ((r : ℤ) - (c : ℤ) * (t : ℤ))) / (t : ℝ) =
          (harmonic N : ℝ) - ∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ) := by
        intro r; rw [← harm_Icc_eq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsub]; field_simp
  linarith

private theorem sum_Zbox_neg (N : ℕ) (g : ℤ → ℝ) :
    ∑ w ∈ Zbox N, g (-w) / (w.natAbs : ℝ) = ∑ w ∈ Zbox N, g w / (w.natAbs : ℝ) := by
  apply Finset.sum_bij (fun w _ => -w)
  · intro w hw; simp only [Zbox, Finset.mem_filter, Finset.mem_Icc] at hw ⊢; omega
  · intro w₁ _ w₂ _ h; omega
  · intro w hw; refine ⟨-w, ?_, by omega⟩
    simp only [Zbox, Finset.mem_filter, Finset.mem_Icc] at hw ⊢; omega
  · intro w _; simp [Int.natAbs_neg]

/-- Two-sided `Zbox` affine scale-shift identity (`r + a * w` for any nonzero `a : ℤ`, `|a| ∣ L`). -/
theorem harmonic_affine_shift_Zbox (φ : ℤ → ℝ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1)
    (a : ℤ) (ha : a ≠ 0) (L : ℕ) (hdvd : a.natAbs ∣ L) (hL : 1 ≤ L) (N : ℕ) :
    |(1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N, φ ((r : ℤ) + a * w) / (w.natAbs : ℝ) -
      ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ)| ≤ 3 * (L : ℝ) := by
  set c : ℕ := a.natAbs
  have hc1 : 1 ≤ c := Int.natAbs_pos.mpr ha
  -- Normalize sign of `a` via `w ↦ -w` on `Zbox N`
  have hnorm : ∀ r : ℕ, ∑ w ∈ Zbox N, φ ((r : ℤ) + a * w) / (w.natAbs : ℝ) =
      ∑ w ∈ Zbox N, φ ((r : ℤ) + (c : ℤ) * w) / (w.natAbs : ℝ) := by
    intro r
    by_cases hpos : 0 ≤ a
    · have ha_eq : a = (c : ℤ) := (Int.natAbs_of_nonneg hpos).symm
      rw [ha_eq]
    · have ha_eq : a = -(c : ℤ) := by omega
      rw [ha_eq]
      have := sum_Zbox_neg N (fun w => φ ((r : ℤ) + (c : ℤ) * w))
      simpa [mul_neg, neg_mul] using this
  simp_rw [hnorm]
  have hsplit_inner : ∀ r : ℕ, ∑ w ∈ Zbox N, φ ((r : ℤ) + (c : ℤ) * w) / (w.natAbs : ℝ) =
      (∑ t ∈ Finset.Icc 1 N, φ (((c * t + r : ℕ) : ℤ)) / (t : ℝ)) +
      (∑ t ∈ Finset.Icc 1 N, φ ((r : ℤ) - (c : ℤ) * (t : ℤ)) / (t : ℝ)) := by
    intro r
    rw [sum_Zbox_eq]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    congr 1
    · apply Finset.sum_congr rfl; intro t _
      have heq : (r : ℤ) + (c : ℤ) * (t : ℤ) = ((c * t + r : ℕ) : ℤ) := by push_cast; ring
      rw [heq]
    · apply Finset.sum_congr rfl; intro t _
      have heq : (r : ℤ) + (c : ℤ) * -(t : ℤ) = (r : ℤ) - (c : ℤ) * (t : ℤ) := by ring
      rw [heq]
  simp_rw [hsplit_inner, Finset.sum_add_distrib, mul_add]
  have hzsplit : ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ) =
      (∑ n ∈ Finset.Icc 1 N, φ (n : ℤ) / (n : ℝ)) +
      (∑ n ∈ Finset.Icc 1 N, φ (-(n : ℤ)) / (n : ℝ)) := by
    rw [sum_Zbox_eq]; simp only [Int.natAbs_natCast, Int.natAbs_neg]
  rw [hzsplit]
  have hp_lo := harmonic_scale_shift_nat (fun n => φ (n : ℤ)) (fun n => h0 _) (fun n => h1 _) c L hc1 hdvd hL N
  have hp_hi := harmonic_scale_shift_nat_upper (fun n => φ (n : ℤ)) (fun n => h0 _) (fun n => h1 _) c L hc1 hdvd hL N
  have hm_lo := harmonic_scale_shift_sub_nat_lower φ h0 h1 c L hc1 hdvd hL N
  have hm_hi := harmonic_scale_shift_sub_nat_upper φ h0 h1 c L hc1 hdvd hL N
  rw [abs_le]
  constructor <;> linarith

/-- Product over the finite generator box `Fin ms.length → Fin E`. -/
def powProd (ms : List ℕ) {E : ℕ} (e : Fin ms.length → Fin E) : ℕ :=
  ∏ j : Fin ms.length, (ms[j]) ^ (e j : ℕ)

private theorem powProd_pos (ms : List ℕ) (hms : ∀ j : Fin ms.length, 0 < ms[j]) {E : ℕ}
    (e : Fin ms.length → Fin E) : 0 < powProd ms e := by
  unfold powProd
  apply Finset.prod_pos
  intro j _
  exact Nat.pow_pos (hms j)

/-- Finite multiplicative-grid harmonic average over `(e, r, w) ∈ (Fin m → Fin E) × [0, L) × Zbox N`. -/
noncomputable def GridAvg (ms : List ℕ) (E L N : ℕ) (F : ℤ → ℤ → ℝ) : ℝ :=
  (1 / (((E ^ ms.length : ℕ) : ℝ) * (L : ℝ))) *
    ∑ e : Fin ms.length → Fin E, ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
      F (r : ℤ) (w * (powProd ms e : ℤ)) / (w.natAbs : ℝ)

private theorem GridAvg_add (ms : List ℕ) (E L N : ℕ) (F G : ℤ → ℤ → ℝ) :
    GridAvg ms E L N (fun r u => F r u + G r u) = GridAvg ms E L N F + GridAvg ms E L N G := by
  unfold GridAvg
  simp_rw [add_div, Finset.sum_add_distrib, mul_add]

private theorem GridAvg_sub (ms : List ℕ) (E L N : ℕ) (F G : ℤ → ℤ → ℝ) :
    GridAvg ms E L N (fun r u => F r u - G r u) = GridAvg ms E L N F - GridAvg ms E L N G := by
  unfold GridAvg
  simp_rw [sub_div, Finset.sum_sub_distrib, mul_sub]

private theorem GridAvg_const_mul (ms : List ℕ) (E L N : ℕ) (c : ℝ) (F : ℤ → ℤ → ℝ) :
    GridAvg ms E L N (fun r u => c * F r u) = c * GridAvg ms E L N F := by
  unfold GridAvg
  simp_rw [mul_div_assoc, ← Finset.mul_sum]; ring

private theorem GridAvg_const (ms : List ℕ) (E L N : ℕ) (hE : 1 ≤ E) (hL : 1 ≤ L) (c : ℝ) :
    GridAvg ms E L N (fun _ _ => c) = c * (2 * (harmonic N : ℝ)) := by
  unfold GridAvg
  have hEpos : (0 : ℝ) < ((E ^ ms.length : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < E)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hzw : ∑ w ∈ Zbox N, c / (w.natAbs : ℝ) = c * (2 * (harmonic N : ℝ)) := by
    have hmul : ∑ w ∈ Zbox N, c / (w.natAbs : ℝ) = c * ∑ w ∈ Zbox N, (1 : ℝ) / (w.natAbs : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
    rw [hmul, Zbox_weight, harm_Icc_eq]
  simp_rw [hzw]
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem GridAvg_mono (ms : List ℕ) (E L N : ℕ) (F G : ℤ → ℤ → ℝ)
    (hFG : ∀ r u, F r u ≤ G r u) : GridAvg ms E L N F ≤ GridAvg ms E L N G := by
  unfold GridAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro e _
  apply Finset.sum_le_sum; intro r _
  apply Finset.sum_le_sum; intro w _
  exact div_le_div_of_nonneg_right (hFG _ _) (Nat.cast_nonneg _)

private theorem GridAvg_abs_le (ms : List ℕ) (E L N : ℕ) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (F : ℤ → ℤ → ℝ) (M : ℝ) (hM : ∀ r u, |F r u| ≤ M) :
    |GridAvg ms E L N F| ≤ M * (2 * (harmonic N : ℝ)) := by
  have hlo : GridAvg ms E L N (fun _ _ => -M) ≤ GridAvg ms E L N F :=
    GridAvg_mono ms E L N _ _ (fun r u => (abs_le.mp (hM r u)).1)
  have hhi : GridAvg ms E L N F ≤ GridAvg ms E L N (fun _ _ => M) :=
    GridAvg_mono ms E L N _ _ (fun r u => (abs_le.mp (hM r u)).2)
  rw [GridAvg_const ms E L N hE hL (-M)] at hlo
  rw [GridAvg_const ms E L N hE hL M] at hhi
  rw [abs_le]; constructor <;> linarith

private theorem GridAvg_neg (ms : List ℕ) (E L N : ℕ) (F : ℤ → ℤ → ℝ) :
    GridAvg ms E L N (fun r u => F r (-u)) = GridAvg ms E L N F := by
  unfold GridAvg
  congr 1
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro r _
  have := sum_Zbox_neg N (fun w => F (r : ℤ) (w * (powProd ms e : ℤ)))
  simpa [neg_mul] using this

/-- Exact telescoping scale-invariance along a single generator `ms[j₀]`. -/
private theorem GridAvg_mul_mem (ms : List ℕ) (E L N : ℕ) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (j₀ : Fin ms.length) (F : ℤ → ℤ → ℝ) (M : ℝ) (hM : ∀ r u, |F r u| ≤ M) :
    |GridAvg ms E L N (fun r u => F r ((ms[j₀] : ℤ) * u)) - GridAvg ms E L N F| ≤
      (4 * M / (E : ℝ)) * (harmonic N : ℝ) := by
  unfold GridAvg
  rw [← mul_sub, abs_mul]
  have hden_pos : (0 : ℝ) < ((E ^ ms.length : ℕ) : ℝ) * (L : ℝ) := by
    have h1 : (0 : ℝ) < ((E ^ ms.length : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < E)
    have h2 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    positivity
  rw [abs_of_pos (one_div_pos.mpr hden_pos)]
  set inner : ℕ → ℝ := fun p =>
    ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N, F (r : ℤ) (w * (p : ℤ)) / (w.natAbs : ℝ)
  have hinner_bd : ∀ p : ℕ, |inner p| ≤ M * (L : ℝ) * (2 * (harmonic N : ℝ)) := by
    intro p
    calc |inner p|
        ≤ ∑ r ∈ Finset.range L, |∑ w ∈ Zbox N, F (r : ℤ) (w * (p : ℤ)) / (w.natAbs : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range L, (M * (2 * (harmonic N : ℝ))) := by
          apply Finset.sum_le_sum; intro r _
          calc |∑ w ∈ Zbox N, F (r : ℤ) (w * (p : ℤ)) / (w.natAbs : ℝ)|
              ≤ ∑ w ∈ Zbox N, |F (r : ℤ) (w * (p : ℤ)) / (w.natAbs : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ w ∈ Zbox N, M * (1 / (w.natAbs : ℝ)) := by
                apply Finset.sum_le_sum; intro w _
                have hw0 : |(w.natAbs : ℝ)| = (w.natAbs : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
                rw [abs_div, hw0, mul_one_div]
                exact div_le_div_of_nonneg_right (hM _ _) (Nat.cast_nonneg _)
            _ = M * (2 * (harmonic N : ℝ)) := by
                rw [← Finset.mul_sum, Zbox_weight, harm_Icc_eq]
      _ = M * (L : ℝ) * (2 * (harmonic N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrew1 : ∑ e : Fin ms.length → Fin E, ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
      F (r : ℤ) ((ms[j₀] : ℤ) * (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ) =
      ∑ e : Fin ms.length → Fin E, inner (ms[j₀] * powProd ms e) := by
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro w _
    have : (ms[j₀] : ℤ) * (w * (powProd ms e : ℤ)) = w * ((ms[j₀] * powProd ms e : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]
  have hrew2 : ∑ e : Fin ms.length → Fin E, ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
      F (r : ℤ) (w * (powProd ms e : ℤ)) / (w.natAbs : ℝ) =
      ∑ e : Fin ms.length → Fin E, inner (powProd ms e) := rfl
  rw [hrew1, hrew2]
  -- Split `Fin ms.length → Fin E` at coordinate `j₀` via `Equiv.piSplitAt`
  let sp := Equiv.piSplitAt j₀ (fun _ : Fin ms.length => Fin E)
  have hsplit_sum : ∀ G : (Fin ms.length → Fin E) → ℝ,
      ∑ e : Fin ms.length → Fin E, G e =
      ∑ e' : {j : Fin ms.length // j ≠ j₀} → Fin E, ∑ i : Fin E, G (sp.symm (i, e')) := by
    intro G
    rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type_right]
  rw [hsplit_sum (fun e => inner (ms[j₀] * powProd ms e)),
      hsplit_sum (fun e => inner (powProd ms e)), ← Finset.sum_sub_distrib]
  have hprod_split : ∀ (e' : {j : Fin ms.length // j ≠ j₀} → Fin E) (i : Fin E),
      powProd ms (sp.symm (i, e')) =
        (ms[j₀]) ^ (i : ℕ) * ∏ j : {j : Fin ms.length // j ≠ j₀}, (ms[j.1]) ^ (e' j : ℕ) := by
    intro e' i
    unfold powProd
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin ms.length => (ms[j]) ^ ((sp.symm (i, e') j : ℕ)))
      (Finset.mem_univ j₀)]
    have h0 : sp.symm (i, e') j₀ = i := by simp [sp]
    rw [h0]
    congr 1
    apply Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
    · intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hval : sp.symm (i, e') j = e' ⟨j, hne⟩ := by
        simp [sp, hne]
      rw [hval]
  have htele : ∀ e' : {j : Fin ms.length // j ≠ j₀} → Fin E,
      |∑ i : Fin E, inner (ms[j₀] * powProd ms (sp.symm (i, e'))) -
       ∑ i : Fin E, inner (powProd ms (sp.symm (i, e')))| ≤
      2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ))) := by
    intro e'
    set P' : ℕ := ∏ j : {j : Fin ms.length // j ≠ j₀}, (ms[j.1]) ^ (e' j : ℕ)
    let g : ℕ → ℝ := fun k => inner ((ms[j₀]) ^ k * P')
    have hg1 : ∑ i : Fin E, inner (ms[j₀] * powProd ms (sp.symm (i, e'))) =
        ∑ k ∈ Finset.range E, g (k + 1) := by
      trans (∑ i : Fin E, g ((i : ℕ) + 1))
      · apply Finset.sum_congr rfl; intro i _
        rw [hprod_split e' i]
        dsimp only [g, P']
        have : ms[j₀] * ((ms[j₀]) ^ (i : ℕ) * P') = (ms[j₀]) ^ ((i : ℕ) + 1) * P' := by
          rw [pow_succ']; ring
        rw [this]
      · exact Fin.sum_univ_eq_sum_range (fun k => g (k + 1)) E
    have hg0 : ∑ i : Fin E, inner (powProd ms (sp.symm (i, e'))) =
        ∑ k ∈ Finset.range E, g k := by
      trans (∑ i : Fin E, g (i : ℕ))
      · apply Finset.sum_congr rfl; intro i _
        rw [hprod_split e' i]
      · exact Fin.sum_univ_eq_sum_range g E
    rw [hg1, hg0, ← Finset.sum_sub_distrib, Finset.sum_range_sub g E]
    calc |g E - g 0| ≤ |g E| + |g 0| := abs_sub _ _
      _ ≤ M * (L : ℝ) * (2 * (harmonic N : ℝ)) + M * (L : ℝ) * (2 * (harmonic N : ℝ)) :=
          add_le_add (hinner_bd _) (hinner_bd _)
      _ = 2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ))) := by ring
  let D : ({j : Fin ms.length // j ≠ j₀} → Fin E) → ℝ := fun e' =>
    ∑ i : Fin E, inner (ms[j₀] * powProd ms (sp.symm (i, e'))) -
      ∑ i : Fin E, inner (powProd ms (sp.symm (i, e')))
  have hsum_bd : |∑ e', D e'| ≤
      ((E ^ (ms.length - 1) : ℕ) : ℝ) * (2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ)))) := by
    calc |∑ e', D e'|
        ≤ ∑ e', |D e'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e' : {j : Fin ms.length // j ≠ j₀} → Fin E, (2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ)))) :=
          Finset.sum_le_sum (fun e' _ => htele e')
      _ = ((Fintype.card ({j : Fin ms.length // j ≠ j₀} → Fin E) : ℕ) : ℝ) *
          (2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((E ^ (ms.length - 1) : ℕ) : ℝ) * (2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ)))) := by
          congr 2
          rw [Fintype.card_fun, Fintype.card_fin]
          have hsub_card : Fintype.card {j : Fin ms.length // j ≠ j₀} = ms.length - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin]
            have : Fintype.card {j : Fin ms.length // j = j₀} = 1 := Fintype.card_unique
            omega
          rw [hsub_card]
  have hm_pos : 1 ≤ ms.length := Fin.pos j₀
  have hEpow : ((E ^ ms.length : ℕ) : ℝ) = (E : ℝ) * ((E ^ (ms.length - 1) : ℕ) : ℝ) := by
    have : E ^ ms.length = E * E ^ (ms.length - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    exact_mod_cast this
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hEm1_pos : (0 : ℝ) < ((E ^ (ms.length - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (by omega : 0 < E)
  have hmul := mul_le_mul_of_nonneg_left hsum_bd (le_of_lt (one_div_pos.mpr hden_pos))
  have hsimp : (1 / (((E ^ ms.length : ℕ) : ℝ) * (L : ℝ))) *
      (((E ^ (ms.length - 1) : ℕ) : ℝ) * (2 * (M * (L : ℝ) * (2 * (harmonic N : ℝ))))) =
      (4 * M / (E : ℝ)) * (harmonic N : ℝ) := by
    rw [hEpow]; field_simp; ring
  dsimp only [D] at hmul
  linarith

/-- Canonical pair equivalence on `GridAvg`: if `a * b₀ = b * a₀` (`a, a₀ ≠ 0`, `|a|, |a₀| ∈ ms`),
then `(a, b)` and `(a₀, b₀)` have the same pair average up to `8 / E * H_N`. -/
private theorem GridAvg_pair_canon (ms : List ℕ) (E L N : ℕ) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (a b a₀ b₀ : ℤ) (ha : a ≠ 0) (hrel : a * b₀ = b * a₀)
    (ja : Fin ms.length) (hja : ms[ja] = a.natAbs)
    (ja₀ : Fin ms.length) (hja₀ : ms[ja₀] = a₀.natAbs)
    (φ₁ φ₂ : ℤ → ℝ) (hφ₁ : ∀ z, |φ₁ z| ≤ 1) (hφ₂ : ∀ z, |φ₂ z| ≤ 1) :
    |GridAvg ms E L N (fun r u => φ₁ (r + a * u) * φ₂ (r + b * u)) -
     GridAvg ms E L N (fun r u => φ₁ (r + a₀ * u) * φ₂ (r + b₀ * u))| ≤
      (8 / (E : ℝ)) * (harmonic N : ℝ) := by
  let F : ℤ → ℤ → ℝ := fun r u => φ₁ (r + a * u) * φ₂ (r + b * u)
  let G : ℤ → ℤ → ℝ := fun r u => φ₁ (r + a₀ * u) * φ₂ (r + b₀ * u)
  have hF1 : ∀ r u, |F r u| ≤ 1 := fun r u => by
    dsimp only [F]; rw [abs_mul]
    calc |φ₁ (r + a * u)| * |φ₂ (r + b * u)| ≤ 1 * 1 :=
          mul_le_mul (hφ₁ _) (hφ₂ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hG1 : ∀ r u, |G r u| ≤ 1 := fun r u => by
    dsimp only [G]; rw [abs_mul]
    calc |φ₁ (r + a₀ * u)| * |φ₂ (r + b₀ * u)| ≤ 1 * 1 :=
          mul_le_mul (hφ₁ _) (hφ₂ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h1 := GridAvg_mul_mem ms E L N hE hL ja₀ F 1 hF1
  have h2 := GridAvg_mul_mem ms E L N hE hL ja G 1 hG1
  -- Show scaled `F` and scaled `G` match identically (up to `u ↦ -u` if `a` and `a₀` have opposite signs)
  have hmatch : GridAvg ms E L N (fun r u => F r ((ms[ja₀] : ℤ) * u)) =
      GridAvg ms E L N (fun r u => G r ((ms[ja] : ℤ) * u)) := by
    rw [hja₀, hja]
    by_cases hsame : (0 ≤ a ∧ 0 ≤ a₀) ∨ (a < 0 ∧ a₀ < 0)
    · have ha_eq : a * (a₀.natAbs : ℤ) = a₀ * (a.natAbs : ℤ) := by
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg h2]; ring
        · have e1 : (a.natAbs : ℤ) = -a := by omega
          have e2 : (a₀.natAbs : ℤ) = -a₀ := by omega
          rw [e1, e2]; ring
      have hb_eq : b * (a₀.natAbs : ℤ) = b₀ * (a.natAbs : ℤ) := by
        have hmul : a * (b * (a₀.natAbs : ℤ)) = a * (b₀ * (a.natAbs : ℤ)) := by
          calc a * (b * (a₀.natAbs : ℤ)) = b * (a * (a₀.natAbs : ℤ)) := by ring
            _ = b * (a₀ * (a.natAbs : ℤ)) := by rw [ha_eq]
            _ = (b * a₀) * (a.natAbs : ℤ) := by ring
            _ = (a * b₀) * (a.natAbs : ℤ) := by rw [hrel]
            _ = a * (b₀ * (a.natAbs : ℤ)) := by ring
        exact mul_left_cancel₀ ha hmul
      congr 1; ext r u
      dsimp only [F, G]
      have ea : a * ((a₀.natAbs : ℤ) * u) = a₀ * ((a.natAbs : ℤ) * u) := by
        calc a * ((a₀.natAbs : ℤ) * u) = (a * (a₀.natAbs : ℤ)) * u := by ring
          _ = (a₀ * (a.natAbs : ℤ)) * u := by rw [ha_eq]
          _ = a₀ * ((a.natAbs : ℤ) * u) := by ring
      have eb : b * ((a₀.natAbs : ℤ) * u) = b₀ * ((a.natAbs : ℤ) * u) := by
        calc b * ((a₀.natAbs : ℤ) * u) = (b * (a₀.natAbs : ℤ)) * u := by ring
          _ = (b₀ * (a.natAbs : ℤ)) * u := by rw [hb_eq]
          _ = b₀ * ((a.natAbs : ℤ) * u) := by ring
      rw [ea, eb]
    · have hopp : (0 ≤ a ∧ a₀ < 0) ∨ (a < 0 ∧ 0 ≤ a₀) := by omega
      have ha_eq : a * (a₀.natAbs : ℤ) = -(a₀ * (a.natAbs : ℤ)) := by
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg h1
          have e2 : (a₀.natAbs : ℤ) = -a₀ := by omega
          rw [e1, e2]; ring
        · have e1 : (a.natAbs : ℤ) = -a := by omega
          have e2 : (a₀.natAbs : ℤ) = a₀ := Int.natAbs_of_nonneg h2
          rw [e1, e2]; ring
      have hb_eq : b * (a₀.natAbs : ℤ) = -(b₀ * (a.natAbs : ℤ)) := by
        have hmul : a * (b * (a₀.natAbs : ℤ)) = a * (-(b₀ * (a.natAbs : ℤ))) := by
          calc a * (b * (a₀.natAbs : ℤ)) = b * (a * (a₀.natAbs : ℤ)) := by ring
            _ = b * -(a₀ * (a.natAbs : ℤ)) := by rw [ha_eq]
            _ = -((b * a₀) * (a.natAbs : ℤ)) := by ring
            _ = -((a * b₀) * (a.natAbs : ℤ)) := by rw [hrel]
            _ = a * -(b₀ * (a.natAbs : ℤ)) := by ring
        exact mul_left_cancel₀ ha hmul
      rw [← GridAvg_neg ms E L N (fun r u => G r ((a.natAbs : ℤ) * u))]
      congr 1; ext r u
      dsimp only [F, G]
      have ea : a * ((a₀.natAbs : ℤ) * u) = a₀ * ((a.natAbs : ℤ) * -u) := by
        calc a * ((a₀.natAbs : ℤ) * u) = (a * (a₀.natAbs : ℤ)) * u := by ring
          _ = -(a₀ * (a.natAbs : ℤ)) * u := by rw [ha_eq]
          _ = a₀ * ((a.natAbs : ℤ) * -u) := by ring
      have eb : b * ((a₀.natAbs : ℤ) * u) = b₀ * ((a.natAbs : ℤ) * -u) := by
        calc b * ((a₀.natAbs : ℤ) * u) = (b * (a₀.natAbs : ℤ)) * u := by ring
          _ = -(b₀ * (a.natAbs : ℤ)) * u := by rw [hb_eq]
          _ = b₀ * ((a.natAbs : ℤ) * -u) := by ring
      rw [ea, eb]
  have htri : |GridAvg ms E L N F - GridAvg ms E L N G| ≤
      |GridAvg ms E L N (fun r u => F r ((ms[ja₀] : ℤ) * u)) - GridAvg ms E L N F| +
      |GridAvg ms E L N (fun r u => G r ((ms[ja] : ℤ) * u)) - GridAvg ms E L N G| := by
    have hsplit : GridAvg ms E L N F - GridAvg ms E L N G =
        -(GridAvg ms E L N (fun r u => F r ((ms[ja₀] : ℤ) * u)) - GridAvg ms E L N F) +
        (GridAvg ms E L N (fun r u => G r ((ms[ja] : ℤ) * u)) - GridAvg ms E L N G) := by
      rw [hmatch]; ring
    rw [hsplit]
    calc |-(GridAvg ms E L N (fun r u => F r ((ms[ja₀] : ℤ) * u)) - GridAvg ms E L N F) +
          (GridAvg ms E L N (fun r u => G r ((ms[ja] : ℤ) * u)) - GridAvg ms E L N G)|
        ≤ |-(GridAvg ms E L N (fun r u => F r ((ms[ja₀] : ℤ) * u)) - GridAvg ms E L N F)| +
          |GridAvg ms E L N (fun r u => G r ((ms[ja] : ℤ) * u)) - GridAvg ms E L N G| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have h8 : 4 * (1 : ℝ) / (E : ℝ) * (harmonic N : ℝ) + 4 * (1 : ℝ) / (E : ℝ) * (harmonic N : ℝ) =
      8 / (E : ℝ) * (harmonic N : ℝ) := by ring
  have hcomb : |GridAvg ms E L N F - GridAvg ms E L N G| ≤ (8 / (E : ℝ)) * (harmonic N : ℝ) := by
    linarith
  exact hcomb

/-- 1D marginal equivalence on `GridAvg`: for `L = ∏ j, ms[j]^E` and any `a ≠ 0` with `|a| ∈ ms`,
`GridAvg (fun r u => φ (r + a * u))` equals `∑_{z ∈ Zbox N} φ z / |z|` up to `3 * L`. -/
private theorem GridAvg_marginal (ms : List ℕ) (hms : ∀ j : Fin ms.length, 0 < ms[j])
    (E N : ℕ) (hE : 1 ≤ E) (a : ℤ) (ha : a ≠ 0) (ja : Fin ms.length) (hja : ms[ja] = a.natAbs)
    (φ : ℤ → ℝ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) :
    let L : ℕ := ∏ j : Fin ms.length, (ms[j]) ^ E
    |GridAvg ms E L N (fun r u => φ (r + a * u)) - ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ)| ≤
      3 * (L : ℝ) := by
  intro L
  have hLpos_nat : 0 < L := Finset.prod_pos (fun j _ => Nat.pow_pos (hms j))
  have hL1 : 1 ≤ L := hLpos_nat
  have hEpow_pos : (0 : ℝ) < ((E ^ ms.length : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < E)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos_nat
  -- For every `e : Fin ms.length → Fin E`, `(a * powProd ms e).natAbs ∣ L`
  have hdvd : ∀ e : Fin ms.length → Fin E, (a * (powProd ms e : ℤ)).natAbs ∣ L := by
    intro e
    have hnat : (a * (powProd ms e : ℤ)).natAbs = ms[ja] * powProd ms e := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, hja]
    rw [hnat]
    unfold powProd
    have heq : ms[ja] * ∏ j : Fin ms.length, (ms[j]) ^ (e j : ℕ) =
        ∏ j : Fin ms.length, (ms[j]) ^ (if j = ja then (e j : ℕ) + 1 else (e j : ℕ)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin ms.length => (ms[j]) ^ (e j : ℕ)) (Finset.mem_univ ja),
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin ms.length => (ms[j]) ^ (if j = ja then (e j : ℕ) + 1 else (e j : ℕ))) (Finset.mem_univ ja)]
      simp only [↓reduceIte, ← mul_assoc, pow_succ']
      congr 1
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ ja := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [heq]
    apply Finset.prod_dvd_prod_of_dvd
    intro j _
    apply Nat.pow_dvd_pow
    split_ifs
    · exact Nat.succ_le_of_lt (e j).isLt
    · exact le_of_lt (e j).isLt
  have hrew : GridAvg ms E L N (fun r u => φ (r + a * u)) - ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ) =
      (1 / ((E ^ ms.length : ℕ) : ℝ)) *
        ∑ e : Fin ms.length → Fin E,
          ((1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
            φ ((r : ℤ) + (a * (powProd ms e : ℤ)) * w) / (w.natAbs : ℝ) -
           ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ)) := by
    unfold GridAvg
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
    have hmul_eq : ∀ e : Fin ms.length → Fin E,
        ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N, φ ((r : ℤ) + a * (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ) =
        ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N, φ ((r : ℤ) + (a * (powProd ms e : ℤ)) * w) / (w.natAbs : ℝ) := by
      intro e; apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro w _
      have : a * (w * (powProd ms e : ℤ)) = (a * (powProd ms e : ℤ)) * w := by ring
      rw [this]
    simp_rw [hmul_eq]; simp only [Fintype.card_fin]; field_simp
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hEpow_pos)]
  let D : (Fin ms.length → Fin E) → ℝ := fun e =>
    (1 / (L : ℝ)) * ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
      φ ((r : ℤ) + (a * (powProd ms e : ℤ)) * w) / (w.natAbs : ℝ) -
    ∑ z ∈ Zbox N, φ z / (z.natAbs : ℝ)
  have hsum_le : |∑ e, D e| ≤ ((E ^ ms.length : ℕ) : ℝ) * (3 * (L : ℝ)) := by
    calc |∑ e, D e|
        ≤ ∑ e, |D e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin ms.length → Fin E, (3 * (L : ℝ)) := by
          apply Finset.sum_le_sum; intro e _
          have hae : a * (powProd ms e : ℤ) ≠ 0 :=
            mul_ne_zero ha (by exact_mod_cast (ne_of_gt (powProd_pos ms hms e)))
          exact harmonic_affine_shift_Zbox φ h0 h1 (a * (powProd ms e : ℤ)) hae L (hdvd e) hL1 N
      _ = ((E ^ ms.length : ℕ) : ℝ) * (3 * (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (one_div_pos.mpr hEpow_pos))
  have hcancel : (1 / ((E ^ ms.length : ℕ) : ℝ)) * (((E ^ ms.length : ℕ) : ℝ) * (3 * (L : ℝ))) = 3 * (L : ℝ) := by
    field_simp
  dsimp only [D] at hmul
  linarith


/-! ## Scaled Thresholds, Bad Band, & Pointwise Soundness of `F3a`, `AP4`, `Fork6`, `Glue` -/

/-- Canonical nonzero ratio `a / b` (`a ≠ 0`, `b > 0`, `a ≠ b`). -/
structure MGRat where
  a : ℤ
  b : ℕ
  deriving DecidableEq

/-- 2D marginal potential table for one canonical ratio. -/
structure RatPot where
  xs : List ℕ
  ys : List ℕ
  potA : List ℤ
  potB : List ℤ
  weights : List (ℕ × ℕ × ℤ)
  deriving DecidableEq

/-- Unified 4-kind multi-scale constraint (`F3a`, `AP4`, `Fork6`, `Glue`). -/
inductive MSCon where
  | f3a (p q U3i r2i f3i f4i y : ℕ)
  | ap4 (M : ℕ) (x d : ℤ) (loi hi twi loxi vi loyi ui lozi y : ℕ)
        (rw rx ry rz : ℕ × Bool)
  | fork6 (M : ℕ) (a d : ℤ) (loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y : ℕ)
          (ra rp1 rp2 rd rq1 rq2 : ℕ × Bool)
  | glue (M : ℕ) (a b : ℤ) (pi qi : ℕ) (sgn : Bool) (bins : List (ℕ × ℕ × Bool)) (y : ℕ)
         (rab rma rmb : ℕ × Bool)
  deriving DecidableEq

/-- Multiscale dual certificate for the four supported constraint families. -/
structure MSCert where
  D : ℕ
  VNum : ℕ
  bps : List FFrac
  rats : List MGRat
  pots : List RatPot
  consChunks : List (List MSCon)

def bpAt (bps : List FFrac) (i : ℕ) : FFrac :=
  bps.getD i ⟨0, 1⟩

def checkBpsStrictAux : FFrac → List FFrac → Bool
  | prev, [] => prev.num == prev.den && Nat.blt 0 prev.den
  | prev, x :: rest =>
      Nat.blt 0 x.den && Nat.blt (prev.num * x.den) (x.num * prev.den) && checkBpsStrictAux x rest

def checkBpsStrict (bps : List FFrac) : Bool :=
  match bps with
  | b0 :: b1 :: rest =>
      b0.num == 0 && Nat.blt 0 b0.den &&
      Nat.blt 0 b1.den && Nat.blt 0 b1.num &&
      Nat.blt (b0.num * b1.den) (b1.num * b0.den) &&
      checkBpsStrictAux b1 rest
  | _ => false

private theorem checkBpsStrictAux_props : ∀ (prev : FFrac) (l : List FFrac),
    0 < prev.den → checkBpsStrictAux prev l = true →
    (∀ x ∈ l, 0 < x.den) ∧
    (∀ i j, i < j → j ≤ l.length →
      ((prev :: l).getD i ⟨0, 1⟩).toReal < ((prev :: l).getD j ⟨0, 1⟩).toReal) ∧
    (((prev :: l).getD l.length ⟨0, 1⟩).toReal = 1) := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro hpd h
    simp only [checkBpsStrictAux, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
    refine ⟨by simp, ?_, ?_⟩
    · intro i j hij hj; simp at hj; omega
    · simp only [List.length_nil, List.getD_cons_zero, FFrac.toReal, h.1]
      exact div_self (by exact_mod_cast (ne_of_gt hpd))
  | cons x rest ih =>
    intro hpd h
    simp only [checkBpsStrictAux, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hxd, hlt_nat⟩, hrest⟩ := h
    have hlt_real : prev.toReal < x.toReal := by
      unfold FFrac.toReal
      rw [div_lt_div_iff₀ (by exact_mod_cast hpd) (by exact_mod_cast hxd)]
      exact_mod_cast hlt_nat
    obtain ⟨hden_rest, hmono_rest, hlast_rest⟩ := ih x hxd hrest
    refine ⟨?_, ?_, ?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxd
      · exact hden_rest y hy'
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          cases j' with
          | zero => simpa using hlt_real
          | succ j'' =>
            have hstep := hmono_rest 0 (j'' + 1) (by omega) (by simp at hj; omega)
            simp only [List.getD_cons_zero] at hstep
            exact lt_trans hlt_real hstep
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getD_cons_succ]
          exact hmono_rest i' j' (by omega) (by simp at hj; omega)
    · simpa [List.length_cons, List.getD_cons_succ] using hlast_rest

private theorem checkBpsStrict_props {bps : List FFrac} (h : checkBpsStrict bps = true) :
    2 ≤ bps.length ∧
    (bpAt bps 0).toReal = 0 ∧
    (bpAt bps (bps.length - 1)).toReal = 1 ∧
    (∀ i, i < bps.length → 0 < (bpAt bps i).den) ∧
    (∀ i j, i < j → j < bps.length → (bpAt bps i).toReal < (bpAt bps j).toReal) := by
  cases bps with
  | nil => simp [checkBpsStrict] at h
  | cons b0 t1 =>
    cases t1 with
    | nil => simp [checkBpsStrict] at h
    | cons b1 rest =>
      simp only [checkBpsStrict, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
      obtain ⟨⟨⟨⟨⟨hb0n, hb0d⟩, hb1d⟩, hb1n⟩, h01⟩, haux⟩ := h
      obtain ⟨hden_r, hmono_r, hlast_r⟩ := checkBpsStrictAux_props b1 rest hb1d haux
      have hb0_0 : b0.toReal = 0 := by unfold FFrac.toReal; simp [hb0n]
      have hb1_pos : (0 : ℝ) < b1.toReal := by unfold FFrac.toReal; positivity
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · simp [bpAt, hb0_0]
      · simpa [bpAt, List.length_cons] using hlast_r
      · intro i hi
        cases i with
        | zero => simpa [bpAt] using hb0d
        | succ i' =>
          cases i' with
          | zero => simpa [bpAt] using hb1d
          | succ i'' =>
            have hlt : i'' < rest.length := by simp at hi; omega
            have hmem : rest.getD i'' ⟨0, 1⟩ ∈ rest := by
              rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
            simpa [bpAt] using hden_r _ hmem
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [bpAt, List.getD_cons_zero, List.getD_cons_succ, hb0_0]
            cases j' with
            | zero => simpa using hb1_pos
            | succ j'' =>
              have hstep := hmono_r 0 (j'' + 1) (by omega) (by simp at hj; omega)
              simp only [List.getD_cons_zero] at hstep
              exact lt_trans hb1_pos hstep
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [bpAt, List.getD_cons_succ]
            exact hmono_r i' j' (by omega) (by simp at hj; omega)

/-- Scaled breakpoint threshold (`0 ↦ 0`, `B ↦ 1`, interior `i ↦ λ * bp[i]`). -/
noncomputable def scaledBp (bps : List FFrac) (lam : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if bps.length - 1 ≤ i then 1 else lam * (bpAt bps i).toReal

/-- Scaled strict tail indicator `1[xZ f z > scaledBp bps lam i]` (`i = 0 ↦ 1`, `i ≥ B ↦ 0`). -/
noncomputable def indGt (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) (i : ℕ) (z : ℤ) : ℝ :=
  if i = 0 then 1 else if bps.length - 1 ≤ i then 0 else if scaledBp bps lam i < xZ f z then 1 else 0

/-- Bad-band indicator around `0` (`xZ ≤ ρ`) and every scaled interior breakpoint `λ * bp[i]`. -/
noncomputable def badInd (f : ℕ ≃ ℤ) (bps : List FFrac) (lam ρ : ℝ) (z : ℤ) : ℝ :=
  by classical
     exact if xZ f z ≤ ρ ∨ ∃ i : ℕ, 0 < i ∧ i < bps.length - 1 ∧
       |xZ f z - lam * (bpAt bps i).toReal| ≤ ρ then 1 else 0

private theorem indGt_bounds (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) (i : ℕ) (z : ℤ) :
    0 ≤ indGt f bps lam i z ∧ indGt f bps lam i z ≤ 1 := by
  unfold indGt; split_ifs <;> norm_num

private theorem indGt_abs_le (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) (i : ℕ) (z : ℤ) :
    |indGt f bps lam i z| ≤ 1 := by
  have ⟨h0, h1⟩ := indGt_bounds f bps lam i z
  rw [abs_of_nonneg h0]; exact h1

private theorem indGt_zero (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) (z : ℤ) :
    indGt f bps lam 0 z = 1 := by simp [indGt]

private theorem indGt_top (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) {i : ℕ}
    (hi : bps.length - 1 ≤ i) (h2 : 2 ≤ bps.length) (z : ℤ) :
    indGt f bps lam i z = 0 := by
  unfold indGt
  have hne : i ≠ 0 := by omega
  simp [hne, hi]

private theorem badInd_bounds (f : ℕ ≃ ℤ) (bps : List FFrac) (lam ρ : ℝ) (z : ℤ) :
    0 ≤ badInd f bps lam ρ z ∧ badInd f bps lam ρ z ≤ 1 := by
  unfold badInd; split_ifs <;> norm_num

private theorem scaledBp_mono {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    {i j : ℕ} (hij : i < j) (hj : j ≤ bps.length - 1) :
    scaledBp bps lam i < scaledBp bps lam j := by
  obtain ⟨hlen, h0, _, _, hmono⟩ := checkBpsStrict_props hbps
  unfold scaledBp
  by_cases hi0 : i = 0
  · subst hi0
    have hj0 : j ≠ 0 := by omega
    simp only [↓reduceIte, hj0]
    split_ifs with hjt
    · norm_num
    · have hpos : (0 : ℝ) < (bpAt bps j).toReal := by
        rw [← h0]; exact hmono 0 j (by omega) (by omega)
      nlinarith
  · have hj0 : j ≠ 0 := by omega
    have hit : ¬ (bps.length - 1 ≤ i) := by omega
    simp only [hi0, hj0, hit, ↓reduceIte]
    split_ifs with hjt
    · have hle : (bpAt bps i).toReal ≤ (bpAt bps (bps.length - 2)).toReal := by
        by_cases heq : i = bps.length - 2
        · rw [heq]
        · exact le_of_lt (hmono i (bps.length - 2) (by omega) (by omega))
      nlinarith
    · have hlt := hmono i j hij (by omega)
      nlinarith

private theorem indGt_antitone (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ bps.length - 1) (z : ℤ) :
    indGt f bps lam j z ≤ indGt f bps lam i z := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
    by_cases hi0 : i = 0
    · rw [hi0, indGt_zero]; exact (indGt_bounds f bps lam j z).2
    · by_cases hjt : bps.length - 1 ≤ j
      · rw [indGt_top f bps lam hjt hlen]; exact (indGt_bounds f bps lam i z).1
      · have hit : ¬ (bps.length - 1 ≤ i) := by omega
        have hj0 : j ≠ 0 := by omega
        unfold indGt
        simp only [hi0, hj0, hit, hjt, ↓reduceIte]
        have hs := scaledBp_mono hbps hlam1 hlam_top hlt hj
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; linarith
        · norm_num
        · exact le_rfl

private theorem indGt_eq_one_imp {f : ℕ ≃ ℤ} {bps : List FFrac} {lam : ℝ} {j : ℕ} {z : ℤ}
    (hj0 : j ≠ 0) (hjt : ¬ bps.length - 1 ≤ j) (h : indGt f bps lam j z = 1) :
    lam * (bpAt bps j).toReal < xZ f z := by
  unfold indGt at h
  simp only [hj0, hjt, ↓reduceIte] at h
  split_ifs at h with hlt
  · simpa [scaledBp, hj0, hjt] using hlt
  · norm_num at h

private theorem indGt_eq_zero_imp {f : ℕ ≃ ℤ} {bps : List FFrac} {lam : ℝ} {i : ℕ} {z : ℤ}
    (hi0 : i ≠ 0) (hit : ¬ bps.length - 1 ≤ i) (h : indGt f bps lam i z = 0) :
    xZ f z ≤ lam * (bpAt bps i).toReal := by
  unfold indGt at h
  simp only [hi0, hit, ↓reduceIte] at h
  split_ifs at h with hlt
  · norm_num at h
  · push Not at hlt; simpa [scaledBp, hi0, hit] using hlt

private theorem natAbs_add_mul_ge (r L : ℕ) (hr : r < L) (b u : ℤ) :
    (b.natAbs : ℝ) * (u.natAbs : ℝ) - (L : ℝ) ≤ (((r : ℤ) + b * u).natAbs : ℝ) := by
  have h1 : (b * u).natAbs = b.natAbs * u.natAbs := Int.natAbs_mul b u
  have h2 : b.natAbs * u.natAbs ≤ ((r : ℤ) + b * u).natAbs + L := by omega
  have h3 : ((b.natAbs * u.natAbs : ℕ) : ℝ) ≤ ((((r : ℤ) + b * u).natAbs + L : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3; linarith

private theorem natAbs_add_mul_le (r L : ℕ) (hr : r < L) (a u : ℤ) :
    (((r : ℤ) + a * u).natAbs : ℝ) ≤ (a.natAbs : ℝ) * (u.natAbs : ℝ) + (L : ℝ) := by
  have h1 : (a * u).natAbs = a.natAbs * u.natAbs := Int.natAbs_mul a u
  have h2 : ((r : ℤ) + a * u).natAbs ≤ a.natAbs * u.natAbs + L := by omega
  have h3 : (((r : ℤ) + a * u).natAbs : ℝ) ≤ ((a.natAbs * u.natAbs + L : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3; linarith

private theorem exists_cutoff_pRad_lt_top (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (L : ℕ) (a b : ℤ) (hb : b ≠ 0) (j : ℕ) (hj_pos : 0 < j) (hj_lt : j < bps.length - 1)
    (hle_B : (a.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (bpAt bps j).toReal) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      indGt f bps lam j (r + b * u) = 1 →
      pRad f ((r : ℤ) + a * u) < pRad f ((r : ℤ) + b * u) := by
  obtain ⟨hlen, hbp0, _, _, hmono⟩ := checkBpsStrict_props hbps
  have hbpj_pos : (0 : ℝ) < (bpAt bps j).toReal := by rw [← hbp0]; exact hmono 0 j hj_pos (by omega)
  have hb1 : (1 : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  set g : ℝ := (b.natAbs : ℝ) * (lam - 1) * (bpAt bps j).toReal
  have hg : 0 < g := by positivity
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max ((L : ℝ) + 1 + 1 / (lam * (bpAt bps j).toReal)) ((2 * (L : ℝ) + 2) / g))
  refine ⟨T₀, fun r hr u hu hj1 => ?_⟩
  have hu_gt : (T₀ : ℝ) < (u.natAbs : ℝ) := by exact_mod_cast hu
  have hbu_abs := natAbs_add_mul_ge r L hr b u
  have hau_abs := natAbs_add_mul_le r L hr a u
  have hL2 : (L : ℝ) + 1 + 1 / (lam * (bpAt bps j).toReal) < (u.natAbs : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_left _ _) hT₀) hu_gt
  have hbu_ge : 1 / (lam * (bpAt bps j).toReal) < (((r : ℤ) + b * u).natAbs : ℝ) := by
    have hmul : (u.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (u.natAbs : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hb1
    linarith
  have hbu_ne : (r : ℤ) + b * u ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at hbu_ge
    have hpos : (0 : ℝ) < 1 / (lam * (bpAt bps j).toReal) := by positivity
    simp only [Nat.cast_zero] at hbu_ge; linarith
  have hxj := indGt_eq_one_imp (by omega : j ≠ 0) (by omega : ¬ bps.length - 1 ≤ j) hj1
  have h1lt : 1 < (lam * (bpAt bps j).toReal) * (((r : ℤ) + b * u).natAbs : ℝ) := by
    have hpos : (0 : ℝ) < lam * (bpAt bps j).toReal := by positivity
    have := mul_lt_mul_of_pos_left hbu_ge hpos
    rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
  have hp_b := pRad_gt_of_xZ_gt f hbu_ne hxj h1lt
  have hp_a : (pRad f ((r : ℤ) + a * u) : ℝ) ≤ (((r : ℤ) + a * u).natAbs : ℝ) := by
    exact_mod_cast pRad_le_natAbs f _
  have hlam_j_le : lam * (bpAt bps j).toReal ≤ 1 := by
    have : (bpAt bps j).toReal ≤ (bpAt bps (bps.length - 2)).toReal := by
      by_cases hje : j = bps.length - 2
      · rw [hje]
      · exact le_of_lt (hmono j (bps.length - 2) (by omega) (by omega))
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ lam)
    linarith
  have hgu : 2 * (L : ℝ) + 2 < g * (u.natAbs : ℝ) := by
    have h := (div_lt_iff₀ hg).mp (lt_trans (lt_of_le_of_lt (le_max_right _ _) hT₀) hu_gt)
    linarith
  have hmul_a : (a.natAbs : ℝ) * (u.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (bpAt bps j).toReal * (u.natAbs : ℝ) :=
    mul_le_mul_of_nonneg_right hle_B (Nat.cast_nonneg _)
  have hLlam : (lam * (bpAt bps j).toReal) * (L : ℝ) ≤ (L : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg L) hlam_j_le
  have hdiff : (lam * (bpAt bps j).toReal) * ((b.natAbs : ℝ) * (u.natAbs : ℝ)) -
      (b.natAbs : ℝ) * (bpAt bps j).toReal * (u.natAbs : ℝ) = g * (u.natAbs : ℝ) := by
    dsimp only [g]; ring
  have hstep2 : (lam * (bpAt bps j).toReal) * ((b.natAbs : ℝ) * (u.natAbs : ℝ) - (L : ℝ)) ≤
      (lam * (bpAt bps j).toReal) * (((r : ℤ) + b * u).natAbs : ℝ) :=
    mul_le_mul_of_nonneg_left hbu_abs (by positivity)
  have hmul_sub : (lam * (bpAt bps j).toReal) * ((b.natAbs : ℝ) * (u.natAbs : ℝ) - (L : ℝ)) =
      (lam * (bpAt bps j).toReal) * ((b.natAbs : ℝ) * (u.natAbs : ℝ)) - (lam * (bpAt bps j).toReal) * (L : ℝ) := by ring
  have hfin : (pRad f ((r : ℤ) + a * u) : ℝ) < (pRad f ((r : ℤ) + b * u) : ℝ) := by linarith
  exact_mod_cast hfin

private theorem exists_cutoff_pRad_lt_mid (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam ρ : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (L : ℕ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (i j : ℕ)
    (hi_pos : 0 < i) (hi_lt : i < bps.length - 1) (hj_pos : 0 < j) (hj_lt : j < bps.length - 1)
    (hle' : (a.natAbs : ℝ) * (bpAt bps i).toReal ≤ (b.natAbs : ℝ) * (bpAt bps j).toReal) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      badInd f bps lam ρ (r + b * u) = 0 →
      badInd f bps lam ρ (r + a * u) = 0 →
      indGt f bps lam i (r + a * u) = 0 →
      indGt f bps lam j (r + b * u) = 1 →
      pRad f ((r : ℤ) + a * u) < pRad f ((r : ℤ) + b * u) := by
  obtain ⟨hlen, _, _, _, hmono⟩ := checkBpsStrict_props hbps
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hb1 : (1 : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  set g : ℝ := ((a.natAbs : ℝ) + (b.natAbs : ℝ)) * ρ
  have hg : 0 < g := by positivity
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max ((L : ℝ) + 1 + 1 / ρ) ((3 * (L : ℝ) + 2) / g))
  refine ⟨T₀, fun r hr u hu hbad_b hbad_a hia0 hj1 => ?_⟩
  have hu_gt : (T₀ : ℝ) < (u.natAbs : ℝ) := by exact_mod_cast hu
  have hbu_abs := natAbs_add_mul_ge r L hr b u
  have hau_abs := natAbs_add_mul_le r L hr a u
  have hau_ge := natAbs_add_mul_ge r L hr a u
  have hL1 : (L : ℝ) + 1 + 1 / ρ < (u.natAbs : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_left _ _) hT₀) hu_gt
  have hbu_ge : 1 / ρ < (((r : ℤ) + b * u).natAbs : ℝ) := by
    have hmul : (u.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (u.natAbs : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hb1
    linarith
  have hbu_ne : (r : ℤ) + b * u ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at hbu_ge
    have hpos : (0 : ℝ) < 1 / ρ := by positivity
    simp only [Nat.cast_zero] at hbu_ge; linarith
  have hau_ne : (r : ℤ) + a * u ≠ 0 := by
    have hmul : (u.natAbs : ℝ) ≤ (a.natAbs : ℝ) * (u.natAbs : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) ha1
    intro h0; rw [h0, Int.natAbs_zero] at hau_ge
    have hpos : (0 : ℝ) < 1 / ρ := by positivity
    simp only [Nat.cast_zero] at hau_ge; linarith
  have hxa_le := indGt_eq_zero_imp (by omega : i ≠ 0) (by omega : ¬ bps.length - 1 ≤ i) hia0
  have hxb_gt := indGt_eq_one_imp (by omega : j ≠ 0) (by omega : ¬ bps.length - 1 ≤ j) hj1
  have hxa_strict : xZ f (r + a * u) < lam * (bpAt bps i).toReal - ρ := by
    by_contra hge; push Not at hge
    have habs : |xZ f (r + a * u) - lam * (bpAt bps i).toReal| ≤ ρ := by
      rw [abs_le]; constructor <;> linarith
    have : badInd f bps lam ρ (r + a * u) = 1 := by
      unfold badInd
      have hex : ∃ k : ℕ, 0 < k ∧ k < bps.length - 1 ∧
          |xZ f (r + a * u) - lam * (bpAt bps k).toReal| ≤ ρ := ⟨i, hi_pos, hi_lt, habs⟩
      simp [hex]
    linarith
  have hxb_strict : lam * (bpAt bps j).toReal + ρ < xZ f (r + b * u) := by
    by_contra hle_b; push Not at hle_b
    have habs : |xZ f (r + b * u) - lam * (bpAt bps j).toReal| ≤ ρ := by
      rw [abs_le]; constructor <;> linarith
    have : badInd f bps lam ρ (r + b * u) = 1 := by
      unfold badInd
      have hex : ∃ k : ℕ, 0 < k ∧ k < bps.length - 1 ∧
          |xZ f (r + b * u) - lam * (bpAt bps k).toReal| ≤ ρ := ⟨j, hj_pos, hj_lt, habs⟩
      simp [hex]
    linarith
  have h1lt_b : 1 < (lam * (bpAt bps j).toReal + ρ) * (((r : ℤ) + b * u).natAbs : ℝ) := by
    have h1ρ : 1 < ρ * (((r : ℤ) + b * u).natAbs : ℝ) := by
      have := mul_lt_mul_of_pos_left hbu_ge hρ
      rwa [mul_one_div_cancel (ne_of_gt hρ)] at this
    have hbpj_nn : 0 ≤ (bpAt bps j).toReal := by unfold FFrac.toReal; positivity
    have hnn : 0 ≤ lam * (bpAt bps j).toReal * (((r : ℤ) + b * u).natAbs : ℝ) := by positivity
    have hexp : (lam * (bpAt bps j).toReal + ρ) * (((r : ℤ) + b * u).natAbs : ℝ) =
        lam * (bpAt bps j).toReal * (((r : ℤ) + b * u).natAbs : ℝ) + ρ * (((r : ℤ) + b * u).natAbs : ℝ) := by ring
    linarith
  have hp_b := pRad_gt_of_xZ_gt f hbu_ne hxb_strict h1lt_b
  have hp_a := pRad_le_of_xZ_le f hau_ne (le_of_lt hxa_strict)
  have hlam_i_le : lam * (bpAt bps i).toReal - ρ ≤ 1 := by
    have : (bpAt bps i).toReal ≤ (bpAt bps (bps.length - 2)).toReal := by
      by_cases hie : i = bps.length - 2
      · rw [hie]
      · exact le_of_lt (hmono i (bps.length - 2) (by omega) (by omega))
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ lam)
    linarith
  have hlam_j_le : lam * (bpAt bps j).toReal + ρ ≤ 2 := by
    have h1j : (bpAt bps j).toReal ≤ (bpAt bps (bps.length - 2)).toReal := by
      by_cases hje : j = bps.length - 2
      · rw [hje]
      · exact le_of_lt (hmono j (bps.length - 2) (by omega) (by omega))
    have h2j := mul_le_mul_of_nonneg_left h1j (by linarith : (0 : ℝ) ≤ lam)
    have hρ1 : ρ ≤ 1 := by
      by_contra hρgt; push Not at hρgt
      have hx1 : xZ f (r + b * u) ≤ 1 := by
        unfold xZ; rw [div_le_one (by exact_mod_cast Int.natAbs_pos.mpr hbu_ne)]
        exact_mod_cast max_le (pRad_le_natAbs f _) (Int.natAbs_pos.mpr hbu_ne)
      have : badInd f bps lam ρ (r + b * u) = 1 := by
        unfold badInd; have hle_ρ : xZ f (r + b * u) ≤ ρ := by linarith
        simp [hle_ρ]
      linarith
    linarith
  have hgu : 3 * (L : ℝ) + 2 < g * (u.natAbs : ℝ) := by
    have h := (div_lt_iff₀ hg).mp (lt_trans (lt_of_le_of_lt (le_max_right _ _) hT₀) hu_gt)
    linarith
  have hprod_le : (a.natAbs : ℝ) * (lam * (bpAt bps i).toReal) ≤ (b.natAbs : ℝ) * (lam * (bpAt bps j).toReal) := by
    have := mul_le_mul_of_nonneg_left hle' (by linarith : (0 : ℝ) ≤ lam)
    linarith
  have hstep_a : (lam * (bpAt bps i).toReal - ρ) * (((r : ℤ) + a * u).natAbs : ℝ) ≤
      (lam * (bpAt bps i).toReal - ρ) * ((a.natAbs : ℝ) * (u.natAbs : ℝ)) + (L : ℝ) := by
    have hxa_pos : 0 ≤ xZ f (r + a * u) := by unfold xZ; positivity
    have hnn : 0 ≤ lam * (bpAt bps i).toReal - ρ := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hau_abs hnn
    have hm2 : (lam * (bpAt bps i).toReal - ρ) * (L : ℝ) ≤ (L : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg L) hlam_i_le
    have hexp : (lam * (bpAt bps i).toReal - ρ) * ((a.natAbs : ℝ) * (u.natAbs : ℝ) + (L : ℝ)) =
        (lam * (bpAt bps i).toReal - ρ) * ((a.natAbs : ℝ) * (u.natAbs : ℝ)) +
        (lam * (bpAt bps i).toReal - ρ) * (L : ℝ) := by ring
    linarith
  have hstep_b : (lam * (bpAt bps j).toReal + ρ) * ((b.natAbs : ℝ) * (u.natAbs : ℝ)) - 2 * (L : ℝ) ≤
      (lam * (bpAt bps j).toReal + ρ) * (((r : ℤ) + b * u).natAbs : ℝ) := by
    have hbpj_nn : 0 ≤ (bpAt bps j).toReal := by unfold FFrac.toReal; positivity
    have hm1 := mul_le_mul_of_nonneg_left hbu_abs (by positivity : 0 ≤ lam * (bpAt bps j).toReal + ρ)
    have hm2 : (lam * (bpAt bps j).toReal + ρ) * (L : ℝ) ≤ 2 * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlam_j_le (Nat.cast_nonneg L); linarith
    have hexp : (lam * (bpAt bps j).toReal + ρ) * ((b.natAbs : ℝ) * (u.natAbs : ℝ) - (L : ℝ)) =
        (lam * (bpAt bps j).toReal + ρ) * ((b.natAbs : ℝ) * (u.natAbs : ℝ)) -
        (lam * (bpAt bps j).toReal + ρ) * (L : ℝ) := by ring
    linarith
  have hmul_u := mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg u.natAbs)
  have hdiff_id : (lam * (bpAt bps j).toReal + ρ) * ((b.natAbs : ℝ) * (u.natAbs : ℝ)) -
      (lam * (bpAt bps i).toReal - ρ) * ((a.natAbs : ℝ) * (u.natAbs : ℝ)) =
      ((b.natAbs : ℝ) * (lam * (bpAt bps j).toReal) * (u.natAbs : ℝ) -
       (a.natAbs : ℝ) * (lam * (bpAt bps i).toReal) * (u.natAbs : ℝ)) + g * (u.natAbs : ℝ) := by
    dsimp only [g]; ring
  have hxa_lt_xb : (pRad f ((r : ℤ) + a * u) : ℝ) < (pRad f ((r : ℤ) + b * u) : ℝ) := by linarith
  exact_mod_cast hxa_lt_xb

/-- Strict `pRad` ordering lemma outside the bad band (handles `a = 0`, `i = B`, and `0 < i < B`). -/
private theorem exists_cutoff_pRad_lt (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam ρ : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (L : ℕ) (a b : ℤ) (hb : b ≠ 0) (i j : ℕ) (hi : i ≤ bps.length - 1) (hj : j ≤ bps.length - 1)
    (hle : a ≠ 0 → (a.natAbs : ℝ) * (bpAt bps i).toReal ≤ (b.natAbs : ℝ) * (bpAt bps j).toReal) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      badInd f bps lam ρ (r + b * u) = 0 →
      (a ≠ 0 → badInd f bps lam ρ (r + a * u) = 0) →
      (a ≠ 0 → indGt f bps lam i (r + a * u) = 0) →
      (j = 0 ∨ indGt f bps lam j (r + b * u) = 1) →
      pRad f ((r : ℤ) + a * u) < pRad f ((r : ℤ) + b * u) := by
  obtain ⟨hlen, hbp0, hbpB, _, hmono⟩ := checkBpsStrict_props hbps
  set B : ℕ := bps.length - 1
  by_cases ha0 : a = 0
  · subst ha0
    set M₀ : ℕ := (Finset.range (L + 1)).sup (fun k : ℕ => pRad f (k : ℤ))
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt ((L : ℝ) + ((M₀ : ℝ) + 2) / ρ)
    refine ⟨T₀, fun r hr u hu hbad_b _ _ _ => ?_⟩
    simp only [zero_mul, add_zero]
    have hbu_abs := natAbs_add_mul_ge r L hr b u
    have hu_gt_L : (L : ℝ) + ((M₀ : ℝ) + 2) / ρ < (u.natAbs : ℝ) := lt_trans hT₀ (by exact_mod_cast hu)
    have hb1 : (1 : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
    have hmul_b : (u.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (u.natAbs : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hb1
    have hbu_pos : ((M₀ : ℝ) + 2) / ρ < (((r : ℤ) + b * u).natAbs : ℝ) := by linarith
    have hbu_ne : (r : ℤ) + b * u ≠ 0 := by
      intro h0; rw [h0, Int.natAbs_zero] at hbu_pos
      have : (0 : ℝ) < ((M₀ : ℝ) + 2) / ρ := by positivity
      simp only [Nat.cast_zero] at hbu_pos; linarith
    have hnot_bad : ¬ (xZ f (r + b * u) ≤ ρ) := by
      intro hle_ρ
      have : badInd f bps lam ρ (r + b * u) = 1 := by unfold badInd; simp [hle_ρ]
      linarith
    have hx_gt : ρ < xZ f (r + b * u) := lt_of_not_ge hnot_bad
    have hmul_gt : (M₀ : ℝ) + 2 < ρ * (((r : ℤ) + b * u).natAbs : ℝ) := by
      have := mul_lt_mul_of_pos_left hbu_pos hρ
      rwa [mul_div_cancel₀ _ (ne_of_gt hρ)] at this
    have hp_gt : ρ * (((r : ℤ) + b * u).natAbs : ℝ) < (pRad f (r + b * u) : ℝ) :=
      pRad_gt_of_xZ_gt f hbu_ne hx_gt (by linarith)
    have hr_le : pRad f (r : ℤ) ≤ M₀ :=
      Finset.le_sup (f := fun k : ℕ => pRad f (k : ℤ)) (Finset.mem_range.mpr (by omega))
    have : (pRad f (r : ℤ) : ℝ) < (pRad f (r + b * u) : ℝ) := by
      have : (pRad f (r : ℤ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hr_le
      linarith
    exact_mod_cast this
  · have hle' := hle ha0
    by_cases hj0 : j = 0
    · subst hj0
      have hi0 : i = 0 := by
        by_contra hne
        have hpos : (0 : ℝ) < (bpAt bps i).toReal := by rw [← hbp0]; exact hmono 0 i (by omega) (by omega)
        have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha0
        rw [hbp0, mul_zero] at hle'
        have : (0 : ℝ) < (a.natAbs : ℝ) * (bpAt bps i).toReal := mul_pos (by linarith) hpos
        linarith
      refine ⟨0, fun r _ u _ _ _ hia _ => ?_⟩
      have hia0 := hia ha0
      rw [hi0, indGt_zero] at hia0; norm_num at hia0
    · by_cases hjB : j = B
      · refine ⟨0, fun r _ u _ _ _ _ hjv => ?_⟩
        rcases hjv with h0 | h1
        · exact False.elim (hj0 h0)
        · rw [hjB, indGt_top f bps lam le_rfl hlen] at h1; norm_num at h1
      · by_cases hi0 : i = 0
        · refine ⟨0, fun r _ u _ _ _ hia _ => ?_⟩
          have hia0 := hia ha0
          rw [hi0, indGt_zero] at hia0; norm_num at hia0
        · by_cases hiB : i = B
          · have hle_B : (a.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (bpAt bps j).toReal := by
              rwa [hiB, hbpB, mul_one] at hle'
            obtain ⟨T₀, hT₀⟩ := exists_cutoff_pRad_lt_top f hbps hlam1 hlam_top L a b hb j (by omega) (by omega) hle_B
            exact ⟨T₀, fun r hr u hu _ _ _ hjv => hT₀ r hr u hu (hjv.resolve_left hj0)⟩
          · obtain ⟨T₀, hT₀⟩ := exists_cutoff_pRad_lt_mid f hbps hlam1 hlam_top hρ L a b ha0 hb i j
              (by omega) (by omega) (by omega) (by omega) hle'
            exact ⟨T₀, fun r hr u hu hb_b hb_a hia hjv =>
              hT₀ r hr u hu hb_b (hb_a ha0) (hia ha0) (hjv.resolve_left hj0)⟩


/-! ## Unified Atomic Emission & Pointwise/`GridAvg` Soundness for `F3a`, `AP4`, `Fork6`, `Glue` -/

/-- Check ratio slot `(k, flip)` for pair `(u_lab, v_lab)` against `rats`. -/
def checkRatRef (rats : List MGRat) (u v : ℤ) (ref : ℕ × Bool) : Bool :=
  match rats[ref.1]? with
  | none => false
  | some rg =>
      rg.a != 0 && Nat.blt 0 rg.b && (rg.a != (rg.b : ℤ)) &&
      (if ref.2 then v * rg.a == u * (rg.b : ℤ) else u * rg.a == v * (rg.b : ℤ))

/-- Atomic emission of a single pair term `w * 1[xZ(r+u*t) > hi] * 1[xZ(r+v*t) > ti]`.
Returns `(1D terms as (label, bp_idx, coeff), 2D terms as (u, v, hi, ti, coeff, ref))`. -/
def emitPair (B : ℕ) (u v : ℤ) (hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool) :
    List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)) :=
  if w == 0 || Nat.ble B hi || Nat.ble B ti then ([], [])
  else if hi == 0 then ([(v, ti, w)], [])
  else if ti == 0 || u == v then ([(u, max hi ti, w)], [])
  else ([], [(u, v, hi, ti, w, ref)])

def emitCond (B : ℕ) (M : ℕ) (lab : ℤ) (loi hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool) :
    List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)) :=
  if Nat.ble B ti then ([], [])
  else
    let p1 := emitPair B (M : ℤ) lab loi ti w ref
    let p2 := emitPair B (M : ℤ) lab hi ti (-w) ref
    (p1.1 ++ p2.1, p1.2 ++ p2.2)

def concatTerms (xs : List (List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)))) :
    List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)) :=
  (xs.flatMap Prod.fst, xs.flatMap Prod.snd)

def effHiIdx (M : ℕ) (lab : ℤ) (hi idx : ℕ) : ℕ :=
  if lab == (M : ℤ) then min hi idx else idx

def effLoIdx (M : ℕ) (lab : ℤ) (loi idx : ℕ) : ℕ :=
  if lab == (M : ℤ) then max loi idx else idx

def checkStepLe (bps : List FFrac) (a b : ℤ) (i j : ℕ) : Bool :=
  let bi := bpAt bps i
  let bj := bpAt bps j
  Nat.ble (a.natAbs * bi.num * bj.den) (b.natAbs * bj.num * bi.den)

def checkGlueBins (B : ℕ) (cur : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => cur == B
  | (lo, hi, _) :: rest => (lo == cur) && Nat.blt lo hi && Nat.ble hi B && checkGlueBins B hi rest

/-- Emitted `(1D terms, 2D terms, rhs penalty)` for one `MSCon`. -/
def conTerms (B : ℕ) : MSCon → List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)) × ℕ
  | .f3a p q U3i r2i f3i f4i y =>
      let yz : ℤ := (y : ℤ)
      let t1 : List (ℤ × ℕ × ℤ) :=
        [((q : ℤ), r2i, yz), (((p + q : ℕ) : ℤ), f3i, yz)] ++
        (if Nat.blt U3i B then [(((p + q : ℕ) : ℤ), U3i, -yz)] else []) ++
        [(((2 * p + q : ℕ) : ℤ), f4i, yz)]
      (t1, [], 2 * y)
  | .ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz =>
      let yz : ℤ := (y : ℤ)
      let w := x - d
      let yl := x + d
      let z := x + 2 * d
      let parts :=
        (if w != 0 && Nat.blt twi B then [emitCond B M w loi hi twi (-yz) rw] else []) ++
        [emitCond B M x loi hi loxi yz rx,
         emitCond B M x loi hi vi (-yz) rx,
         emitCond B M yl loi hi loyi yz ry,
         emitCond B M yl loi hi ui (-yz) ry,
         emitCond B M z loi hi lozi yz rz,
         emitCond B M (M : ℤ) loi hi 0 (-2 * yz) (0, false)]
      let ct := concatTerms parts
      (ct.1, ct.2, 0)
  | .fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2 =>
      let yz : ℤ := (y : ℤ)
      let p1 := 2 * a - d; let p2 := 3 * a - 2 * d
      let q1 := 2 * d - a; let q2 := 3 * d - 2 * a
      let parts :=
        (if Nat.blt tai B then [emitCond B M a loi hi tai (-yz) ra] else []) ++
        [emitCond B M p1 loi hi lop1i yz rp1,
         emitCond B M p1 loi hi vi (-yz) rp1,
         emitCond B M p2 loi hi lop2i yz rp2] ++
        (if Nat.blt tdi B then [emitCond B M d loi hi tdi (-yz) rd] else []) ++
        [emitCond B M q1 loi hi loq1i yz rq1,
         emitCond B M q1 loi hi ui (-yz) rq1,
         emitCond B M q2 loi hi loq2i yz rq2,
         emitCond B M (M : ℤ) loi hi 0 (-3 * yz) (0, false)]
      let ct := concatTerms parts
      (ct.1, ct.2, 0)
  | .glue M a b pi qi sgn bins y rab rma rmb =>
      let yz : ℤ := (y : ℤ)
      let headParts :=
        if sgn then [emitPair B a b pi qi yz rab]
        else [emitPair B a b pi 0 yz rab, emitPair B a b pi qi (-yz) rab]
      let binParts := bins.flatMap fun (lo, hi, side) =>
        if side then [emitCond B M a lo hi pi (-yz) rma]
        else if sgn then [emitCond B M b lo hi qi (-yz) rmb]
        else [emitCond B M b lo hi 0 (-yz) rmb, emitCond B M b lo hi qi yz rmb]
      let ct := concatTerms (headParts ++ binParts)
      (ct.1, ct.2, 0)

/-- Decidable validity checker for one `MSCon` (checks the side conditions and each emitted ratio reference). -/
def checkCon (bps : List FFrac) (rats : List MGRat) (c : MSCon) : Bool :=
  let B := bps.length - 1
  let (_, pterms, _) := conTerms B c
  let refsOk := pterms.all fun (u, v, _, _, _, ref) => checkRatRef rats u v ref
  let geomOk := match c with
    | .f3a p q U3i r2i f3i f4i _ =>
        Nat.blt 0 q && Nat.blt q p && Nat.blt p (2 * q) &&
        Nat.blt 0 r2i && Nat.blt r2i B &&
        Nat.blt 0 f3i && Nat.blt f3i U3i && Nat.ble U3i B &&
        Nat.blt 0 f4i && Nat.blt f4i B &&
        checkStepLe bps ((p - q : ℕ) : ℤ) (q : ℤ) B r2i &&
        checkStepLe bps (q : ℤ) ((p + q : ℕ) : ℤ) B f3i &&
        checkStepLe bps ((p + q : ℕ) : ℤ) ((2 * p + q : ℕ) : ℤ) U3i f4i
    | .ap4 M x d loi hi twi loxi vi loyi ui lozi _ _ _ _ _ =>
        let w := x - d; let yl := x + d; let z := x + 2 * d
        Nat.blt 0 M && d != 0 && x != 0 && yl != 0 && z != 0 &&
        Nat.blt loi hi && Nat.ble hi B &&
        Nat.blt loxi vi && Nat.ble vi B &&
        Nat.blt loyi ui && Nat.ble ui B && Nat.ble lozi B &&
        (w == 0 || (Nat.blt 0 twi && Nat.ble twi B &&
          checkStepLe bps w x (effHiIdx M w hi twi) (effLoIdx M x loi loxi))) &&
        checkStepLe bps x yl (effHiIdx M x hi vi) (effLoIdx M yl loi loyi) &&
        checkStepLe bps yl z (effHiIdx M yl hi ui) (effLoIdx M z loi lozi)
    | .fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i _ _ _ _ _ _ _ =>
        let p1 := 2 * a - d; let p2 := 3 * a - 2 * d
        let q1 := 2 * d - a; let q2 := 3 * d - 2 * a
        Nat.blt 0 M && a != 0 && d != 0 && a != d &&
        p1 != 0 && p2 != 0 && q1 != 0 && q2 != 0 &&
        Nat.blt loi hi && Nat.ble hi B &&
        Nat.blt 0 tai && Nat.ble tai B && Nat.blt lop1i vi && Nat.ble vi B && Nat.ble lop2i B &&
        Nat.blt 0 tdi && Nat.ble tdi B && Nat.blt loq1i ui && Nat.ble ui B && Nat.ble loq2i B &&
        checkStepLe bps a p1 (effHiIdx M a hi tai) (effLoIdx M p1 loi lop1i) &&
        checkStepLe bps p1 p2 (effHiIdx M p1 hi vi) (effLoIdx M p2 loi lop2i) &&
        checkStepLe bps d q1 (effHiIdx M d hi tdi) (effLoIdx M q1 loi loq1i) &&
        checkStepLe bps q1 q2 (effHiIdx M q1 hi ui) (effLoIdx M q2 loi loq2i)
    | .glue M a b pi qi _ bins _ _ _ _ =>
        Nat.blt 0 M && a != 0 && b != 0 &&
        Nat.blt 0 pi && Nat.blt pi B && Nat.blt 0 qi && Nat.blt qi B &&
        checkGlueBins B 0 bins
  refsOk && geomOk

/-- Real pointwise evaluation of an emitted `(1D, 2D)` term list at `(r, u)`. -/
noncomputable def eval1DTerms (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ)
    (ts : List (ℤ × ℕ × ℤ)) (r u : ℤ) : ℝ :=
  (ts.map fun (lab, idx, w) => (w : ℝ) * indGt f bps lam idx (r + lab * u)).sum

noncomputable def eval2DTerms (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ)
    (ts : List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool))) (r u : ℤ) : ℝ :=
  (ts.map fun (ul, vl, hi, ti, w, _) =>
    (w : ℝ) * indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)).sum

private theorem eval1DTerms_append (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) (a b : List (ℤ × ℕ × ℤ)) (r u : ℤ) :
    eval1DTerms f bps lam (a ++ b) r u = eval1DTerms f bps lam a r u + eval1DTerms f bps lam b r u := by
  simp [eval1DTerms, List.map_append, List.sum_append]

private theorem eval2DTerms_append (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ)
    (a b : List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool))) (r u : ℤ) :
    eval2DTerms f bps lam (a ++ b) r u = eval2DTerms f bps lam a r u + eval2DTerms f bps lam b r u := by
  simp [eval2DTerms, List.map_append, List.sum_append]

private theorem checkStepLe_toReal {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {a b : ℤ} {i j : ℕ} (hi : i ≤ bps.length - 1) (hj : j ≤ bps.length - 1)
    (h : checkStepLe bps a b i j = true) :
    (a.natAbs : ℝ) * (bpAt bps i).toReal ≤ (b.natAbs : ℝ) * (bpAt bps j).toReal := by
  obtain ⟨hlen, _, _, hden, _⟩ := checkBpsStrict_props hbps
  have hdi : (0 : ℝ) < ((bpAt bps i).den : ℝ) := by exact_mod_cast hden i (by omega)
  have hdj : (0 : ℝ) < ((bpAt bps j).den : ℝ) := by exact_mod_cast hden j (by omega)
  unfold checkStepLe at h
  simp only [Nat.ble_eq] at h
  have hreal : ((a.natAbs * (bpAt bps i).num * (bpAt bps j).den : ℕ) : ℝ) ≤
      ((b.natAbs * (bpAt bps j).num * (bpAt bps i).den : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hreal
  unfold FFrac.toReal
  have h1 : (a.natAbs : ℝ) * (((bpAt bps i).num : ℝ) / ((bpAt bps i).den : ℝ)) *
      (((bpAt bps i).den : ℝ) * ((bpAt bps j).den : ℝ)) =
      (a.natAbs : ℝ) * ((bpAt bps i).num : ℝ) * ((bpAt bps j).den : ℝ) := by field_simp
  have h2 : (b.natAbs : ℝ) * (((bpAt bps j).num : ℝ) / ((bpAt bps j).den : ℝ)) *
      (((bpAt bps i).den : ℝ) * ((bpAt bps j).den : ℝ)) =
      (b.natAbs : ℝ) * ((bpAt bps j).num : ℝ) * ((bpAt bps i).den : ℝ) := by field_simp
  exact le_of_mul_le_mul_right (by linarith) (mul_pos hdi hdj)

private theorem indGt_max_eq_mul {f : ℕ ≃ ℤ} {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    {i j : ℕ} (hi : i ≤ bps.length - 1) (hj : j ≤ bps.length - 1) (z : ℤ) :
    indGt f bps lam (max i j) z = indGt f bps lam i z * indGt f bps lam j z := by
  have h01 : ∀ k, indGt f bps lam k z = 0 ∨ indGt f bps lam k z = 1 := by
    intro k; unfold indGt; split_ifs <;> simp
  by_cases hij : i ≤ j
  · rw [max_eq_right hij]
    have hant := indGt_antitone f hbps hlam1 hlam_top hij hj z
    rcases h01 i with hi0 | hi1 <;> rcases h01 j with hj0 | hj1
    · rw [hi0, hj0]; ring
    · exfalso; linarith
    · rw [hi1, hj0]; ring
    · rw [hi1, hj1]; ring
  · push Not at hij
    rw [max_eq_left (le_of_lt hij)]
    have hant := indGt_antitone f hbps hlam1 hlam_top (le_of_lt hij) hi z
    rcases h01 i with hi0 | hi1 <;> rcases h01 j with hj0 | hj1
    · rw [hi0, hj0]; ring
    · rw [hi0, hj1]; ring
    · exfalso; linarith
    · rw [hi1, hj1]; ring

/-- Exact pointwise identity for `emitPair`. -/
private theorem emitPair_sound (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (u v : ℤ) (hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool) (r t : ℤ) :
    let B := bps.length - 1
    let p := emitPair B u v hi ti w ref
    eval1DTerms f bps lam p.1 r t + eval2DTerms f bps lam p.2 r t =
      (w : ℝ) * indGt f bps lam hi (r + u * t) * indGt f bps lam ti (r + v * t) := by
  obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
  dsimp only [emitPair]
  split_ifs with h0 hhi0 hti0
  · simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h0
    simp only [eval1DTerms, eval2DTerms, List.map_nil, List.sum_nil, add_zero]
    rcases h0 with (rfl | hhiB) | htiB
    · simp
    · rw [indGt_top f bps lam hhiB hlen]; ring
    · rw [indGt_top f bps lam htiB hlen]; ring
  · simp only [beq_iff_eq] at hhi0
    subst hhi0
    simp [eval1DTerms, eval2DTerms, indGt_zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, not_or] at h0
    simp only [Bool.or_eq_true, beq_iff_eq] at hti0
    rcases hti0 with rfl | huv
    · simp [eval1DTerms, eval2DTerms, indGt_zero]
    · subst huv
      simp only [eval1DTerms, eval2DTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [indGt_max_eq_mul hbps hlam1 hlam_top (by omega) (by omega), mul_assoc]
  · simp [eval1DTerms, eval2DTerms]

/-- Exact pointwise identity for `emitCond`. -/
private theorem emitCond_sound (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (M : ℕ) (lab : ℤ) (loi hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool) (r t : ℤ) :
    let B := bps.length - 1
    let p := emitCond B M lab loi hi ti w ref
    eval1DTerms f bps lam p.1 r t + eval2DTerms f bps lam p.2 r t =
      (w : ℝ) * (indGt f bps lam loi (r + (M : ℤ) * t) - indGt f bps lam hi (r + (M : ℤ) * t)) *
        indGt f bps lam ti (r + lab * t) := by
  obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
  dsimp only [emitCond]
  split_ifs with htiB
  · simp only [Nat.ble_eq] at htiB
    simp only [eval1DTerms, eval2DTerms, List.map_nil, List.sum_nil, add_zero]
    rw [indGt_top f bps lam htiB hlen]; ring
  · rw [eval1DTerms_append, eval2DTerms_append]
    have h1 := emitPair_sound f hbps hlam1 hlam_top (M : ℤ) lab loi ti w ref r t
    have h2 := emitPair_sound f hbps hlam1 hlam_top (M : ℤ) lab hi ti (-w) ref r t
    dsimp only at h1 h2
    push_cast at h2
    linarith

private theorem concatTerms_eval (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ)
    (xs : List (List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)))) (r t : ℤ) :
    eval1DTerms f bps lam (concatTerms xs).1 r t + eval2DTerms f bps lam (concatTerms xs).2 r t =
      (xs.map fun p => eval1DTerms f bps lam p.1 r t + eval2DTerms f bps lam p.2 r t).sum := by
  induction xs with
  | nil => simp [concatTerms, eval1DTerms, eval2DTerms]
  | cons p rest ih =>
    simp only [concatTerms, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval1DTerms_append, eval2DTerms_append]
    linarith

/-- Pointwise telescoping sum of contiguous `Glue` bins equals `1`. -/
private theorem glueBins_telescoping (f : ℕ ≃ ℤ) {bps : List FFrac}
    (hbps : checkBpsStrict bps = true) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (z : ℤ) :
    ∀ (cur : ℕ) (bins : List (ℕ × ℕ × Bool)),
      checkGlueBins (bps.length - 1) cur bins = true →
      (bins.map fun (lo, hi, _) => indGt f bps lam lo z - indGt f bps lam hi z).sum =
        indGt f bps lam cur z ∧
      ∀ b ∈ bins, 0 ≤ indGt f bps lam b.1 z - indGt f bps lam b.2.1 z := by
  obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
  intro cur bins
  induction bins generalizing cur with
  | nil =>
    intro h
    simp only [checkGlueBins, beq_iff_eq] at h
    subst h
    refine ⟨?_, by simp⟩
    simp [indGt_top f bps lam le_rfl hlen]
  | cons b rest ih =>
    rcases b with ⟨lo, hi, side⟩
    intro h
    simp only [checkGlueBins, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨rfl, hlohi⟩, hhiB⟩, hrest⟩ := h
    obtain ⟨hsum, hnn⟩ := ih hi hrest
    refine ⟨by simp [hsum], ?_⟩
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb''
    · have hant := indGt_antitone f hbps hlam1 hlam_top (le_of_lt hlohi) hhiB z
      linarith
    · exact hnn b' hb''

/-- Pointwise soundness of `conTerms` for ANY valid `MSCon`:
for all `r < L` and `|u| > T₀`, `eval(conTerms) ≤ rhs + C_bad * ∑ badInd(r + lab * u)`. -/
def conLabels : MSCon → List ℤ
  | .f3a p q _ _ _ _ _ => [((q - p : ℤ)), (q : ℤ), ((p + q : ℕ) : ℤ), ((2 * p + q : ℕ) : ℤ)]
  | .ap4 M x d _ _ _ _ _ _ _ _ _ _ _ _ _ => [(M : ℤ), x - d, x, x + d, x + 2 * d]
  | .fork6 M a d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      [(M : ℤ), a, d, 2 * a - d, 3 * a - 2 * d, 2 * d - a, 3 * d - 2 * a]
  | .glue M a b _ _ _ _ _ _ _ _ => [(M : ℤ), a, b]

def conY : MSCon → ℕ
  | .f3a _ _ _ _ _ _ y => y
  | .ap4 _ _ _ _ _ _ _ _ _ _ _ y _ _ _ _ => y
  | .fork6 _ _ _ _ _ _ _ _ _ _ _ _ _ y _ _ _ _ _ _ => y
  | .glue _ _ _ _ _ _ _ y _ _ _ => y

private theorem con_pointwise_bound_glue (f : ℕ ≃ ℤ)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam ρ : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (L M : ℕ) (a b : ℤ) (pi qi : ℕ) (sgn : Bool) (bins : List (ℕ × ℕ × Bool))
    (y : ℕ) (rab rma rmb : ℕ × Bool)
    (hbins : checkGlueBins (bps.length - 1) 0 bins = true) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      let ct := conTerms (bps.length - 1) (.glue M a b pi qi sgn bins y rab rma rmb)
      eval1DTerms f bps lam ct.1 (r : ℤ) u + eval2DTerms f bps lam ct.2.1 (r : ℤ) u ≤
        (ct.2.2 : ℝ) +
          (8 * (y : ℝ)) *
            (([(M : ℤ), a, b].filter (· != 0)).map (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
  set B : ℕ := bps.length - 1
  have hind01 : ∀ i z, indGt f bps lam i z = 0 ∨ indGt f bps lam i z = 1 := by
    intro i z; unfold indGt; split_ifs <;> simp
  refine ⟨0, fun r _ u _ => ?_⟩
  dsimp only [conTerms]
  rw [concatTerms_eval]
  set P : ℝ := indGt f bps lam pi ((r : ℤ) + a * u)
  set Qv : ℝ := if sgn then indGt f bps lam qi ((r : ℤ) + b * u) else 1 - indGt f bps lam qi ((r : ℤ) + b * u)
  have hP01 : P = 0 ∨ P = 1 := hind01 _ _
  have hQ01 : Qv = 0 ∨ Qv = 1 := by
    dsimp only [Qv]; split_ifs
    · exact hind01 _ _
    · rcases hind01 qi ((r : ℤ) + b * u) with h0 | h1 <;> [right; left] <;> linarith
  have hhead : (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
      (if sgn then [emitPair B a b pi qi (y : ℤ) rab]
       else [emitPair B a b pi 0 (y : ℤ) rab, emitPair B a b pi qi (-(y : ℤ)) rab])).sum =
      (y : ℝ) * (P * Qv) := by
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 := emitPair_sound f hbps hlam1 hlam_top a b pi 0 (y : ℤ) rab (r : ℤ) u
      have e2 := emitPair_sound f hbps hlam1 hlam_top a b pi qi (-(y : ℤ)) rab (r : ℤ) u
      dsimp only at e1 e2; rw [e1, e2, indGt_zero]; dsimp only [P, Qv]; simp; ring
    · simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 := emitPair_sound f hbps hlam1 hlam_top a b pi qi (y : ℤ) rab (r : ℤ) u
      dsimp only at e1; rw [e1]; dsimp only [P, Qv]; simp; ring
  have hbin_term : ∀ b0 : ℕ × ℕ × Bool,
      (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
        (if b0.2.2 then [emitCond B M a b0.1 b0.2.1 pi (-(y : ℤ)) rma]
         else if sgn then [emitCond B M b b0.1 b0.2.1 qi (-(y : ℤ)) rmb]
         else [emitCond B M b b0.1 b0.2.1 0 (-(y : ℤ)) rmb, emitCond B M b b0.1 b0.2.1 qi (y : ℤ) rmb])).sum =
      -(y : ℝ) * (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) *
        (if b0.2.2 then P else Qv) := by
    rintro ⟨lo, hi, side⟩
    cases side <;> cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 := emitCond_sound f hbps hlam1 hlam_top M b lo hi 0 (-(y : ℤ)) rmb (r : ℤ) u
      have e2 := emitCond_sound f hbps hlam1 hlam_top M b lo hi qi (y : ℤ) rmb (r : ℤ) u
      dsimp only at e1 e2; rw [e1, e2, indGt_zero]; dsimp only [Qv]; simp; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 := emitCond_sound f hbps hlam1 hlam_top M b lo hi qi (-(y : ℤ)) rmb (r : ℤ) u
      dsimp only at e1; rw [e1]; dsimp only [Qv]; simp
    · simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 := emitCond_sound f hbps hlam1 hlam_top M a lo hi pi (-(y : ℤ)) rma (r : ℤ) u
      dsimp only at e1; rw [e1]; dsimp only [P]; simp
    · simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 := emitCond_sound f hbps hlam1 hlam_top M a lo hi pi (-(y : ℤ)) rma (r : ℤ) u
      dsimp only at e1; rw [e1]; dsimp only [P]; simp
  rw [List.map_append, List.sum_append, hhead]
  have hflat_eq : ∀ bs : List (ℕ × ℕ × Bool),
      (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
        (bs.flatMap fun (lo, hi, side) =>
          if side then [emitCond B M a lo hi pi (-(y : ℤ)) rma]
          else if sgn then [emitCond B M b lo hi qi (-(y : ℤ)) rmb]
          else [emitCond B M b lo hi 0 (-(y : ℤ)) rmb, emitCond B M b lo hi qi (y : ℤ) rmb])).sum =
      (bs.map fun b0 => -(y : ℝ) *
        (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) *
        (if b0.2.2 then P else Qv)).sum := by
    intro bs; induction bs with
    | nil => simp
    | cons b0 rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [hbin_term b0, ih]
  rw [hflat_eq bins]
  obtain ⟨hsum1, hnn_b⟩ := glueBins_telescoping f hbps hlam1 hlam_top ((r : ℤ) + (M : ℤ) * u) 0 bins hbins
  rw [indGt_zero] at hsum1
  have hle_bins : (bins.map fun b0 =>
      -(y : ℝ) * (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) *
        (if b0.2.2 then P else Qv)).sum ≤
      (bins.map fun b0 =>
      -(y : ℝ) * (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) *
        (P * Qv)).sum := by
    apply List.sum_le_sum
    intro b0 hb0
    have hbd := hnn_b b0 hb0
    have hPQ : P * Qv ≤ if b0.2.2 then P else Qv := by
      rcases hP01 with hP | hP <;> rcases hQ01 with hQ | hQ <;> split_ifs <;> simp [hP, hQ]
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    have hm1 : 0 ≤ (y : ℝ) * (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) :=
      mul_nonneg hy0 hbd
    have hm2 := mul_le_mul_of_nonneg_left hPQ hm1
    linarith
  have hsum_PQ : (bins.map fun b0 =>
      -(y : ℝ) * (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) *
        (P * Qv)).sum = -(y : ℝ) * (P * Qv) := by
    have hfac : ∀ bs : List (ℕ × ℕ × Bool),
        (bs.map fun b0 => -(y : ℝ) * (indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)) * (P * Qv)).sum =
        (-(y : ℝ) * (P * Qv)) * (bs.map fun b0 => indGt f bps lam b0.1 ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam b0.2.1 ((r : ℤ) + (M : ℤ) * u)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons b0 rest ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
    rw [hfac, hsum1, mul_one]
  have hbad_nn : 0 ≤ (8 * (y : ℝ)) *
      (([(M : ℤ), a, b].filter (· != 0)).map (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
    apply mul_nonneg (by positivity)
    apply List.sum_nonneg
    intro x hx; rcases List.mem_map.mp hx with ⟨lab, _, rfl⟩
    exact (badInd_bounds f bps lam ρ _).1
  simp only [Nat.cast_zero]
  linarith

private theorem con_pointwise_bound_f3a (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam ρ : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (L p q U3i r2i f3i f4i y : ℕ)
    (hgeom :
      (Nat.blt 0 q && Nat.blt q p && Nat.blt p (2 * q) &&
       Nat.blt 0 r2i && Nat.blt r2i (bps.length - 1) &&
       Nat.blt 0 f3i && Nat.blt f3i U3i && Nat.ble U3i (bps.length - 1) &&
       Nat.blt 0 f4i && Nat.blt f4i (bps.length - 1) &&
       checkStepLe bps ((p - q : ℕ) : ℤ) (q : ℤ) (bps.length - 1) r2i &&
       checkStepLe bps (q : ℤ) ((p + q : ℕ) : ℤ) (bps.length - 1) f3i &&
       checkStepLe bps ((p + q : ℕ) : ℤ) ((2 * p + q : ℕ) : ℤ) U3i f4i) = true) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      let ct := conTerms (bps.length - 1) (.f3a p q U3i r2i f3i f4i y)
      eval1DTerms f bps lam ct.1 (r : ℤ) u + eval2DTerms f bps lam ct.2.1 (r : ℤ) u ≤
        (ct.2.2 : ℝ) +
          (8 * (y : ℝ)) *
            (([((q - p : ℤ)), (q : ℤ), ((p + q : ℕ) : ℤ), ((2 * p + q : ℕ) : ℤ)].filter (· != 0)).map
              (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
  obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
  set B : ℕ := bps.length - 1
  have hind01 : ∀ i z, indGt f bps lam i z = 0 ∨ indGt f bps lam i z = 1 := by
    intro i z; unfold indGt; split_ifs <;> simp
  have hbad01 : ∀ z, badInd f bps lam ρ z = 0 ∨ badInd f bps lam ρ z = 1 := by
    intro z; unfold badInd; split_ifs <;> simp
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgeom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hqp⟩, hp2q⟩, hr20⟩, hr2B⟩, hf30⟩, hf3U⟩, hUB⟩, hf40⟩, hf4B⟩, hs1⟩, hs2⟩, hs3⟩ := hgeom
  set l0 : ℤ := (q : ℤ) - (p : ℤ)
  set l1 : ℤ := (q : ℤ)
  set l2 : ℤ := ((p + q : ℕ) : ℤ)
  set l3 : ℤ := ((2 * p + q : ℕ) : ℤ)
  have hl0_abs : l0.natAbs = p - q := by omega
  have h1 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L l0 l1 (by omega) B r2i le_rfl (by omega)
    (fun _ => by have := checkStepLe_toReal hbps le_rfl (by omega) hs1; simpa [hl0_abs, l1] using this)
  have h2 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L l1 l2 (by omega) B f3i le_rfl (by omega)
    (fun _ => checkStepLe_toReal hbps le_rfl (by omega) hs2)
  have h3 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L l2 l3 (by omega) U3i f4i (by omega) (by omega)
    (fun _ => checkStepLe_toReal hbps (by omega) (by omega) hs3)
  obtain ⟨T1, hT1⟩ := h1; obtain ⟨T2, hT2⟩ := h2; obtain ⟨T3, hT3⟩ := h3
  refine ⟨max T1 (max T2 T3), fun r hr u hu => ?_⟩
  have hu1 : T1 < u.natAbs := lt_of_le_of_lt (le_max_left _ _) hu
  have hu2 : T2 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu3 : T3 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hu0 : u ≠ 0 := by intro h; rw [h, Int.natAbs_zero] at hu; omega
  dsimp only [conTerms]
  set s1 := indGt f bps lam r2i ((r : ℤ) + l1 * u)
  set s2a := indGt f bps lam f3i ((r : ℤ) + l2 * u)
  set s2b := indGt f bps lam U3i ((r : ℤ) + l2 * u)
  set s3 := indGt f bps lam f4i ((r : ℤ) + l3 * u)
  have hlhs_eq : eval1DTerms f bps lam
      ([(l1, r2i, (y : ℤ)), (l2, f3i, (y : ℤ))] ++
        (if Nat.blt U3i B then [(l2, U3i, -(y : ℤ))] else []) ++ [(l3, f4i, (y : ℤ))]) (r : ℤ) u +
      eval2DTerms f bps lam [] (r : ℤ) u =
      (y : ℝ) * (s1 + (s2a - s2b) + s3) := by
    simp only [eval1DTerms, eval2DTerms, List.map_nil, List.sum_nil, add_zero]
    split_ifs with hU
    · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Int.cast_neg, Int.cast_natCast]
      dsimp only [s1, s2a, s2b, s3]; ring
    · simp only [Nat.blt_eq] at hU
      have hs2b0 : s2b = 0 := indGt_top f bps lam (by omega) hlen _
      simp only [List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Int.cast_natCast]
      dsimp only [s1, s2a, s3]; rw [hs2b0]; ring
  rw [hlhs_eq]
  have hfilt : ([l0, l1, l2, l3].filter (· != 0)) = [l0, l1, l2, l3] := by
    have h0 : (l0 != 0) = true := bne_iff_ne.mpr (by omega)
    have h1' : (l1 != 0) = true := bne_iff_ne.mpr (by omega)
    have h2' : (l2 != 0) = true := bne_iff_ne.mpr (by omega)
    have h3' : (l3 != 0) = true := bne_iff_ne.mpr (by omega)
    simp only [List.filter, h0, h1', h2', h3']
  change (y : ℝ) * (s1 + (s2a - s2b) + s3) ≤ ((2 * y : ℕ) : ℝ) +
    (8 * (y : ℝ)) * (([l0, l1, l2, l3].filter (· != 0)).map (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum
  rw [hfilt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set b0 := badInd f bps lam ρ ((r : ℤ) + l0 * u)
  set b1 := badInd f bps lam ρ ((r : ℤ) + l1 * u)
  set b2 := badInd f bps lam ρ ((r : ℤ) + l2 * u)
  set b3 := badInd f bps lam ρ ((r : ℤ) + l3 * u)
  have hb_s1 := indGt_bounds f bps lam r2i ((r : ℤ) + l1 * u)
  have hb_s2a := indGt_bounds f bps lam f3i ((r : ℤ) + l2 * u)
  have hb_s2b := indGt_bounds f bps lam U3i ((r : ℤ) + l2 * u)
  have hb_s3 := indGt_bounds f bps lam f4i ((r : ℤ) + l3 * u)
  have hsum_bd : s1 + (s2a - s2b) + s3 ≤ 3 := by dsimp only [s1, s2a, s2b, s3]; linarith
  by_cases hall_ok : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0
  · obtain ⟨hb0, hb1, hb2, hb3⟩ := hall_ok
    have hle2 : s1 + (s2a - s2b) + s3 ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hs1 : s1 = 1 := by rcases hind01 r2i ((r : ℤ) + l1 * u) with h | h <;> [linarith; exact h]
      have hs2a : s2a = 1 := by rcases hind01 f3i ((r : ℤ) + l2 * u) with h | h <;> [linarith; exact h]
      have hs2b : s2b = 0 := by rcases hind01 U3i ((r : ℤ) + l2 * u) with h | h <;> [exact h; linarith]
      have hs3 : s3 = 1 := by rcases hind01 f4i ((r : ℤ) + l3 * u) with h | h <;> [linarith; exact h]
      have hp1 := hT1 r hr u hu1 hb1 (fun _ => hb0) (fun _ => indGt_top f bps lam le_rfl hlen _) (Or.inr hs1)
      have hp2 := hT2 r hr u hu2 hb2 (fun _ => hb1) (fun _ => indGt_top f bps lam le_rfl hlen _) (Or.inr hs2a)
      have hp3 := hT3 r hr u hu3 hb3 (fun _ => hb2) (fun _ => hs2b) (Or.inr hs3)
      apply hfree
      have hd_ne : (p : ℤ) * u ≠ 0 := mul_ne_zero (by omega) hu0
      have he1 : ((r : ℤ) + l0 * u) + (p : ℤ) * u = (r : ℤ) + l1 * u := by dsimp only [l0, l1]; ring
      have he2 : ((r : ℤ) + l0 * u) + 2 * ((p : ℤ) * u) = (r : ℤ) + l2 * u := by dsimp only [l0, l2]; push_cast; ring
      have he3 : ((r : ℤ) + l0 * u) + 3 * ((p : ℤ) * u) = (r : ℤ) + l3 * u := by dsimp only [l0, l3]; push_cast; ring
      exact hasMonotoneAP_four_of_symm_pRad_chain f (a := (r : ℤ) + l0 * u) (d := (p : ℤ) * u) hd_ne
        (symm_lt_of_pRad_lt (by rwa [he1])) (by rwa [he1, he2]) (by rwa [he2, he3])
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    have := mul_le_mul_of_nonneg_left hle2 hy0
    rw [hb0, hb1, hb2, hb3]; push_cast; linarith
  · have hge1 : 1 ≤ b0 + b1 + b2 + b3 := by
      have hnn0 := (badInd_bounds f bps lam ρ ((r : ℤ) + l0 * u)).1
      have hnn1 := (badInd_bounds f bps lam ρ ((r : ℤ) + l1 * u)).1
      have hnn2 := (badInd_bounds f bps lam ρ ((r : ℤ) + l2 * u)).1
      have hnn3 := (badInd_bounds f bps lam ρ ((r : ℤ) + l3 * u)).1
      by_contra hlt; push Not at hlt
      apply hall_ok
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hbad01 ((r : ℤ) + l0 * u) with h | h <;> [exact h; linarith]
      · rcases hbad01 ((r : ℤ) + l1 * u) with h | h <;> [exact h; linarith]
      · rcases hbad01 ((r : ℤ) + l2 * u) with h | h <;> [exact h; linarith]
      · rcases hbad01 ((r : ℤ) + l3 * u) with h | h <;> [exact h; linarith]
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    have h1 := mul_le_mul_of_nonneg_left hsum_bd hy0
    have h2 := mul_le_mul_of_nonneg_left hge1 hy0
    push_cast; linarith

private theorem con_pointwise_bound_ap4 (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam ρ : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (L M : ℕ) (x d : ℤ) (loi hi twi loxi vi loyi ui lozi y : ℕ)
    (rw rx ry rz : ℕ × Bool)
    (hgeom :
      (let w := x - d; let yl := x + d; let z := x + 2 * d
       let B := bps.length - 1
       Nat.blt 0 M && d != 0 && x != 0 && yl != 0 && z != 0 &&
       Nat.blt loi hi && Nat.ble hi B &&
       Nat.blt loxi vi && Nat.ble vi B &&
       Nat.blt loyi ui && Nat.ble ui B && Nat.ble lozi B &&
       (w == 0 || (Nat.blt 0 twi && Nat.ble twi B &&
         checkStepLe bps w x (effHiIdx M w hi twi) (effLoIdx M x loi loxi))) &&
       checkStepLe bps x yl (effHiIdx M x hi vi) (effLoIdx M yl loi loyi) &&
       checkStepLe bps yl z (effHiIdx M yl hi ui) (effLoIdx M z loi lozi)) = true) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      let ct := conTerms (bps.length - 1) (.ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz)
      eval1DTerms f bps lam ct.1 (r : ℤ) u + eval2DTerms f bps lam ct.2.1 (r : ℤ) u ≤
        (ct.2.2 : ℝ) +
          (8 * (y : ℝ)) *
            (([(M : ℤ), x - d, x, x + d, x + 2 * d].filter (· != 0)).map
              (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
  obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
  set B : ℕ := bps.length - 1
  have hind01 : ∀ i z, indGt f bps lam i z = 0 ∨ indGt f bps lam i z = 1 := by
    intro i z; unfold indGt; split_ifs <;> simp
  have hbad01 : ∀ z, badInd f bps lam ρ z = 0 ∨ badInd f bps lam ρ z = 1 := by
    intro z; unfold badInd; split_ifs <;> simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.blt_eq, Nat.ble_eq] at hgeom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM0, hd0⟩, hx0⟩, hyl0⟩, hz0⟩, hlohi⟩, hhiB⟩, hloxv⟩, hvB⟩, hloyu⟩, huB⟩, hlozB⟩, hw_ok⟩, hs2⟩, hs3⟩ := hgeom
  set w : ℤ := x - d
  set yl : ℤ := x + d
  set z : ℤ := x + 2 * d
  set i1 : ℕ := if w = 0 then 0 else effHiIdx M w hi twi
  have hi1B : i1 ≤ B := by
    dsimp only [i1]; split_ifs with hw0
    · omega
    · unfold effHiIdx; split_ifs
      · omega
      · rcases hw_ok with h0 | ⟨⟨_, htwB⟩, _⟩
        · exact False.elim (hw0 h0)
        · exact htwB
  have hw_le : w ≠ 0 → (w.natAbs : ℝ) * (bpAt bps i1).toReal ≤
      (x.natAbs : ℝ) * (bpAt bps (effLoIdx M x loi loxi)).toReal := by
    intro hwn
    dsimp only [i1]; simp only [hwn, ↓reduceIte]
    rcases hw_ok with hw0 | ⟨⟨_, htwB⟩, hs1⟩
    · exact False.elim (hwn hw0)
    · exact checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
        (by unfold effLoIdx; split_ifs <;> omega) hs1
  have h1 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L w x hx0
    i1 (effLoIdx M x loi loxi) hi1B (by unfold effLoIdx; split_ifs <;> omega) hw_le
  have h2 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L x yl hyl0
    (effHiIdx M x hi vi) (effLoIdx M yl loi loyi)
    (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)
    (fun _ => checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
      (by unfold effLoIdx; split_ifs <;> omega) hs2)
  have h3 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L yl z hz0
    (effHiIdx M yl hi ui) (effLoIdx M z loi lozi)
    (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)
    (fun _ => checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
      (by unfold effLoIdx; split_ifs <;> omega) hs3)
  obtain ⟨T1, hT1⟩ := h1; obtain ⟨T2, hT2⟩ := h2; obtain ⟨T3, hT3⟩ := h3
  refine ⟨max T1 (max T2 T3), fun r hr u hu => ?_⟩
  have hu1 : T1 < u.natAbs := lt_of_le_of_lt (le_max_left _ _) hu
  have hu2 : T2 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu3 : T3 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hu0 : u ≠ 0 := by intro h; rw [h, Int.natAbs_zero] at hu; omega
  dsimp only [conTerms]
  rw [concatTerms_eval]
  set cM : ℝ := indGt f bps lam loi ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam hi ((r : ℤ) + (M : ℤ) * u)
  set sw : ℝ := if w = 0 then 0 else indGt f bps lam twi ((r : ℤ) + w * u)
  set sx_lo : ℝ := indGt f bps lam loxi ((r : ℤ) + x * u)
  set sx_v : ℝ := indGt f bps lam vi ((r : ℤ) + x * u)
  set sy_lo : ℝ := indGt f bps lam loyi ((r : ℤ) + yl * u)
  set sy_u : ℝ := indGt f bps lam ui ((r : ℤ) + yl * u)
  set sz_lo : ℝ := indGt f bps lam lozi ((r : ℤ) + z * u)
  have hsw_part : (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
      (if w != 0 && Nat.blt twi B then [emitCond B M w loi hi twi (-(y : ℤ)) rw] else [])).sum =
      -(y : ℝ) * cM * sw := by
    split_ifs with hwt
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at hwt
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e := emitCond_sound f hbps hlam1 hlam_top M w loi hi twi (-(y : ℤ)) rw (r : ℤ) u
      dsimp only at e; rw [e]; dsimp only [cM, sw]; simp only [hwt.1, ↓reduceIte]; push_cast; ring
    · simp only [List.map_nil, List.sum_nil]
      dsimp only [sw]; split_ifs with hw0
      · ring
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq, not_and] at hwt
        have htw_ge : B ≤ twi := by have := hwt hw0; omega
        rw [indGt_top f bps lam htw_ge hlen]; ring
  have hlhs_eq :
      (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
        ((if w != 0 && Nat.blt twi B then [emitCond B M w loi hi twi (-(y : ℤ)) rw] else []) ++
         [emitCond B M x loi hi loxi (y : ℤ) rx,
          emitCond B M x loi hi vi (-(y : ℤ)) rx,
          emitCond B M yl loi hi loyi (y : ℤ) ry,
          emitCond B M yl loi hi ui (-(y : ℤ)) ry,
          emitCond B M z loi hi lozi (y : ℤ) rz,
          emitCond B M (M : ℤ) loi hi 0 (-2 * (y : ℤ)) (0, false)])).sum =
      (y : ℝ) * cM * (-sw + (sx_lo - sx_v) + (sy_lo - sy_u) + sz_lo - 2) := by
    rw [List.map_append, List.sum_append, hsw_part]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e1 := emitCond_sound f hbps hlam1 hlam_top M x loi hi loxi (y : ℤ) rx (r : ℤ) u
    have e2 := emitCond_sound f hbps hlam1 hlam_top M x loi hi vi (-(y : ℤ)) rx (r : ℤ) u
    have e3 := emitCond_sound f hbps hlam1 hlam_top M yl loi hi loyi (y : ℤ) ry (r : ℤ) u
    have e4 := emitCond_sound f hbps hlam1 hlam_top M yl loi hi ui (-(y : ℤ)) ry (r : ℤ) u
    have e5 := emitCond_sound f hbps hlam1 hlam_top M z loi hi lozi (y : ℤ) rz (r : ℤ) u
    have e6 := emitCond_sound f hbps hlam1 hlam_top M (M : ℤ) loi hi 0 (-2 * (y : ℤ)) (0, false) (r : ℤ) u
    dsimp only at e1 e2 e3 e4 e5 e6
    rw [e1, e2, e3, e4, e5, e6, indGt_zero]
    dsimp only [cM, sx_lo, sx_v, sy_lo, sy_u, sz_lo]; push_cast; ring
  rw [hlhs_eq]
  have hbad_sum_nn : 0 ≤ ((([(M : ℤ), w, x, yl, z].filter (· != 0)).map
      (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum) := by
    apply List.sum_nonneg; intro v hv; rcases List.mem_map.mp hv with ⟨lab, _, rfl⟩
    exact (badInd_bounds f bps lam ρ _).1
  have hbad_mem_le : ∀ lab ∈ [(M : ℤ), w, x, yl, z], lab ≠ 0 →
      badInd f bps lam ρ ((r : ℤ) + lab * u) ≤
        (([(M : ℤ), w, x, yl, z].filter (· != 0)).map
          (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
    intro lab hmem hne
    have hfm : lab ∈ [(M : ℤ), w, x, yl, z].filter (· != 0) :=
      List.mem_filter.mpr ⟨hmem, bne_iff_ne.mpr hne⟩
    exact List.single_le_sum (fun v hv => by
      rcases List.mem_map.mp hv with ⟨l', _, rfl⟩; exact (badInd_bounds f bps lam ρ _).1)
      _ (List.mem_map.mpr ⟨lab, hfm, rfl⟩)
  have hcM01 : cM = 0 ∨ cM = 1 := by
    have hant := indGt_antitone f hbps hlam1 hlam_top (le_of_lt hlohi) hhiB ((r : ℤ) + (M : ℤ) * u)
    rcases hind01 loi ((r : ℤ) + (M : ℤ) * u) with h0 | h1 <;>
    rcases hind01 hi ((r : ℤ) + (M : ℤ) * u) with h0' | h1' <;>
    dsimp only [cM] at * <;> [left; (exfalso; linarith); right; left] <;> linarith
  have hsw_b : 0 ≤ sw ∧ sw ≤ 1 := by
    dsimp only [sw]
    split_ifs
    · constructor <;> norm_num
    · exact indGt_bounds _ _ _ _ _
  have hxlo_b := indGt_bounds f bps lam loxi ((r : ℤ) + x * u)
  have hxv_b := indGt_bounds f bps lam vi ((r : ℤ) + x * u)
  have hylo_b := indGt_bounds f bps lam loyi ((r : ℤ) + yl * u)
  have hyu_b := indGt_bounds f bps lam ui ((r : ℤ) + yl * u)
  have hzlo_b := indGt_bounds f bps lam lozi ((r : ℤ) + z * u)
  have hval_le1 : -sw + (sx_lo - sx_v) + (sy_lo - sy_u) + sz_lo - 2 ≤ 1 := by
    dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo]; linarith
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  simp only [Nat.cast_zero, zero_add]
  rcases hcM01 with hcM0 | hcM1
  · rw [hcM0]; simp; positivity
  · rw [hcM1, mul_one]
    have hloi1 : indGt f bps lam loi ((r : ℤ) + (M : ℤ) * u) = 1 := by
      rcases hind01 loi ((r : ℤ) + (M : ℤ) * u) with h0 | h1 <;>
      rcases hind01 hi ((r : ℤ) + (M : ℤ) * u) with h0' | h1' <;>
      dsimp only [cM] at hcM1 <;> linarith
    have hhi0 : indGt f bps lam hi ((r : ℤ) + (M : ℤ) * u) = 0 := by
      dsimp only [cM] at hcM1; linarith
    by_cases hall_ok :
        badInd f bps lam ρ ((r : ℤ) + (M : ℤ) * u) = 0 ∧
        (w ≠ 0 → badInd f bps lam ρ ((r : ℤ) + w * u) = 0) ∧
        badInd f bps lam ρ ((r : ℤ) + x * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + yl * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + z * u) = 0
    · obtain ⟨hbM, hbw, hbx, hbyl, hbz⟩ := hall_ok
      have hval_le0 : -sw + (sx_lo - sx_v) + (sy_lo - sy_u) + sz_lo - 2 ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hsw01 : sw = 0 ∨ sw = 1 := by
          dsimp only [sw]
          split_ifs
          · exact Or.inl rfl
          · exact hind01 _ _
        have hsw : sw = 0 := by rcases hsw01 with h | h <;> [exact h; (dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo] at hgt; linarith)]
        have hsxlo : sx_lo = 1 := by rcases hind01 loxi ((r : ℤ) + x * u) with h | h <;> [ (dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo] at hgt; linarith); exact h]
        have hsxv : sx_v = 0 := by rcases hind01 vi ((r : ℤ) + x * u) with h | h <;> [exact h; (dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo] at hgt; linarith)]
        have hsylo : sy_lo = 1 := by rcases hind01 loyi ((r : ℤ) + yl * u) with h | h <;> [ (dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo] at hgt; linarith); exact h]
        have hsyu : sy_u = 0 := by rcases hind01 ui ((r : ℤ) + yl * u) with h | h <;> [exact h; (dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo] at hgt; linarith)]
        have hszlo : sz_lo = 1 := by rcases hind01 lozi ((r : ℤ) + z * u) with h | h <;> [ (dsimp only [sx_lo, sx_v, sy_lo, sy_u, sz_lo] at hgt; linarith); exact h]
        have heffHi : ∀ (lab : ℤ) (idx : ℕ), indGt f bps lam idx ((r : ℤ) + lab * u) = 0 →
            indGt f bps lam (effHiIdx M lab hi idx) ((r : ℤ) + lab * u) = 0 := by
          intro lab idx h0; unfold effHiIdx; split_ifs with heq
          · simp only [beq_iff_eq] at heq; subst heq
            rcases min_cases hi idx with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rwa [hmin]
          · exact h0
        have heffLo : ∀ (lab : ℤ) (idx : ℕ), indGt f bps lam idx ((r : ℤ) + lab * u) = 1 →
            indGt f bps lam (effLoIdx M lab loi idx) ((r : ℤ) + lab * u) = 1 := by
          intro lab idx h1; unfold effLoIdx; split_ifs with heq
          · simp only [beq_iff_eq] at heq; subst heq
            rcases max_cases loi idx with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rwa [hmax]
          · exact h1
        have hi1_0 : w ≠ 0 → indGt f bps lam i1 ((r : ℤ) + w * u) = 0 := by
          intro hwn; dsimp only [i1]; simp only [hwn, ↓reduceIte]
          apply heffHi; dsimp only [sw] at hsw; simp only [hwn, ↓reduceIte] at hsw; exact hsw
        have hp1 := hT1 r hr u hu1 hbx hbw hi1_0 (Or.inr (heffLo x loxi hsxlo))
        have hp2 := hT2 r hr u hu2 hbyl (fun _ => hbx) (fun _ => heffHi x vi hsxv) (Or.inr (heffLo yl loyi hsylo))
        have hp3 := hT3 r hr u hu3 hbz (fun _ => hbyl) (fun _ => heffHi yl ui hsyu) (Or.inr (heffLo z lozi hszlo))
        apply hfree
        have hd_ne : d * u ≠ 0 := mul_ne_zero hd0 hu0
        have he1 : ((r : ℤ) + w * u) + d * u = (r : ℤ) + x * u := by dsimp only [w]; ring
        have he2 : ((r : ℤ) + w * u) + 2 * (d * u) = (r : ℤ) + yl * u := by dsimp only [w, yl]; ring
        have he3 : ((r : ℤ) + w * u) + 3 * (d * u) = (r : ℤ) + z * u := by dsimp only [w, z]; ring
        exact hasMonotoneAP_four_of_symm_pRad_chain f (a := (r : ℤ) + w * u) (d := d * u) hd_ne
          (symm_lt_of_pRad_lt (by rwa [he1])) (by rwa [he1, he2]) (by rwa [he2, he3])
      have h1 := mul_le_mul_of_nonneg_left hval_le0 hy0
      have h2 : 0 ≤ 8 * (y : ℝ) * ((([(M : ℤ), w, x, yl, z].filter (· != 0)).map
          (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum) := by positivity
      linarith
    · have hge1 : 1 ≤ (([(M : ℤ), w, x, yl, z].filter (· != 0)).map
          (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
        by_contra hlt; push Not at hlt
        apply hall_ok
        have hzero : ∀ lab ∈ [(M : ℤ), w, x, yl, z], lab ≠ 0 →
            badInd f bps lam ρ ((r : ℤ) + lab * u) = 0 := by
          intro lab hm hne
          have hle := hbad_mem_le lab hm hne
          rcases hbad01 ((r : ℤ) + lab * u) with h0 | h1
          · exact h0
          · linarith
        refine ⟨hzero (M : ℤ) (by simp) (by omega),
                fun hwn => hzero w (by simp) hwn,
                hzero x (by simp) hx0,
                hzero yl (by simp) hyl0,
                hzero z (by simp) hz0⟩
      have h1 := mul_le_mul_of_nonneg_left hval_le1 hy0
      have h2 := mul_le_mul_of_nonneg_left hge1 hy0
      linarith

private theorem con_pointwise_bound_fork6 (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam ρ : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (L M : ℕ) (a d : ℤ) (loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y : ℕ)
    (ra rp1 rp2 rd rq1 rq2 : ℕ × Bool)
    (hgeom :
      (let p1 := 2 * a - d; let p2 := 3 * a - 2 * d
       let q1 := 2 * d - a; let q2 := 3 * d - 2 * a
       let B := bps.length - 1
       Nat.blt 0 M && a != 0 && d != 0 && a != d &&
       p1 != 0 && p2 != 0 && q1 != 0 && q2 != 0 &&
       Nat.blt loi hi && Nat.ble hi B &&
       Nat.blt 0 tai && Nat.ble tai B && Nat.blt lop1i vi && Nat.ble vi B && Nat.ble lop2i B &&
       Nat.blt 0 tdi && Nat.ble tdi B && Nat.blt loq1i ui && Nat.ble ui B && Nat.ble loq2i B &&
       checkStepLe bps a p1 (effHiIdx M a hi tai) (effLoIdx M p1 loi lop1i) &&
       checkStepLe bps p1 p2 (effHiIdx M p1 hi vi) (effLoIdx M p2 loi lop2i) &&
       checkStepLe bps d q1 (effHiIdx M d hi tdi) (effLoIdx M q1 loi loq1i) &&
       checkStepLe bps q1 q2 (effHiIdx M q1 hi ui) (effLoIdx M q2 loi loq2i)) = true) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      let ct := conTerms (bps.length - 1) (.fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2)
      eval1DTerms f bps lam ct.1 (r : ℤ) u + eval2DTerms f bps lam ct.2.1 (r : ℤ) u ≤
        (ct.2.2 : ℝ) +
          (8 * (y : ℝ)) *
            (([(M : ℤ), a, d, 2 * a - d, 3 * a - 2 * d, 2 * d - a, 3 * d - 2 * a].filter (· != 0)).map
              (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
  obtain ⟨hlen, _, _, _, _⟩ := checkBpsStrict_props hbps
  set B : ℕ := bps.length - 1
  have hind01 : ∀ i z, indGt f bps lam i z = 0 ∨ indGt f bps lam i z = 1 := by
    intro i z; unfold indGt; split_ifs <;> simp
  have hbad01 : ∀ z, badInd f bps lam ρ z = 0 ∨ badInd f bps lam ρ z = 1 := by
    intro z; unfold badInd; split_ifs <;> simp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq, Nat.ble_eq] at hgeom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM0, ha0⟩, hd0⟩, had⟩, hp10⟩, hp20⟩, hq10⟩, hq20⟩,
      hlohi⟩, hhiB⟩, hta0⟩, htaB⟩, hlop1v⟩, hvB⟩, hlop2B⟩, htd0⟩, htdB⟩, hloq1u⟩, huB⟩, hloq2B⟩,
      hs1⟩, hs2⟩, hs3⟩, hs4⟩ := hgeom
  set p1 : ℤ := 2 * a - d
  set p2 : ℤ := 3 * a - 2 * d
  set q1 : ℤ := 2 * d - a
  set q2 : ℤ := 3 * d - 2 * a
  have h1 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L a p1 hp10
    (effHiIdx M a hi tai) (effLoIdx M p1 loi lop1i)
    (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)
    (fun _ => checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
      (by unfold effLoIdx; split_ifs <;> omega) hs1)
  have h2 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L p1 p2 hp20
    (effHiIdx M p1 hi vi) (effLoIdx M p2 loi lop2i)
    (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)
    (fun _ => checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
      (by unfold effLoIdx; split_ifs <;> omega) hs2)
  have h3 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L d q1 hq10
    (effHiIdx M d hi tdi) (effLoIdx M q1 loi loq1i)
    (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)
    (fun _ => checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
      (by unfold effLoIdx; split_ifs <;> omega) hs3)
  have h4 := exists_cutoff_pRad_lt f hbps hlam1 hlam_top hρ L q1 q2 hq20
    (effHiIdx M q1 hi ui) (effLoIdx M q2 loi loq2i)
    (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)
    (fun _ => checkStepLe_toReal hbps (by unfold effHiIdx; split_ifs <;> omega)
      (by unfold effLoIdx; split_ifs <;> omega) hs4)
  obtain ⟨T1, hT1⟩ := h1; obtain ⟨T2, hT2⟩ := h2
  obtain ⟨T3, hT3⟩ := h3; obtain ⟨T4, hT4⟩ := h4
  refine ⟨max (max T1 T2) (max T3 T4), fun r hr u hu => ?_⟩
  have hu1 : T1 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu2 : T2 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu3 : T3 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu4 : T4 < u.natAbs := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hu0 : u ≠ 0 := by intro h; rw [h, Int.natAbs_zero] at hu; omega
  dsimp only [conTerms]
  rw [concatTerms_eval]
  set cM : ℝ := indGt f bps lam loi ((r : ℤ) + (M : ℤ) * u) - indGt f bps lam hi ((r : ℤ) + (M : ℤ) * u)
  set sa : ℝ := indGt f bps lam tai ((r : ℤ) + a * u)
  set sp1_lo : ℝ := indGt f bps lam lop1i ((r : ℤ) + p1 * u)
  set sp1_v : ℝ := indGt f bps lam vi ((r : ℤ) + p1 * u)
  set sp2_lo : ℝ := indGt f bps lam lop2i ((r : ℤ) + p2 * u)
  set sd : ℝ := indGt f bps lam tdi ((r : ℤ) + d * u)
  set sq1_lo : ℝ := indGt f bps lam loq1i ((r : ℤ) + q1 * u)
  set sq1_u : ℝ := indGt f bps lam ui ((r : ℤ) + q1 * u)
  set sq2_lo : ℝ := indGt f bps lam loq2i ((r : ℤ) + q2 * u)
  have hopt_eval : ∀ (lab : ℤ) (ti : ℕ) (ref : ℕ × Bool), ti ≤ B →
      (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
        (if Nat.blt ti B then [emitCond B M lab loi hi ti (-(y : ℤ)) ref] else [])).sum =
      -(y : ℝ) * cM * indGt f bps lam ti ((r : ℤ) + lab * u) := by
    intro lab ti ref htiB
    split_ifs with hlt
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e := emitCond_sound f hbps hlam1 hlam_top M lab loi hi ti (-(y : ℤ)) ref (r : ℤ) u
      dsimp only at e; rw [e]; dsimp only [cM]; push_cast; ring
    · simp only [Nat.blt_eq] at hlt
      simp only [List.map_nil, List.sum_nil]
      rw [indGt_top f bps lam (by omega) hlen]; ring
  have hlhs_eq :
      (List.map (fun p => eval1DTerms f bps lam p.1 (r : ℤ) u + eval2DTerms f bps lam p.2 (r : ℤ) u)
        ((if Nat.blt tai B then [emitCond B M a loi hi tai (-(y : ℤ)) ra] else []) ++
         [emitCond B M p1 loi hi lop1i (y : ℤ) rp1,
          emitCond B M p1 loi hi vi (-(y : ℤ)) rp1,
          emitCond B M p2 loi hi lop2i (y : ℤ) rp2] ++
         (if Nat.blt tdi B then [emitCond B M d loi hi tdi (-(y : ℤ)) rd] else []) ++
         [emitCond B M q1 loi hi loq1i (y : ℤ) rq1,
          emitCond B M q1 loi hi ui (-(y : ℤ)) rq1,
          emitCond B M q2 loi hi loq2i (y : ℤ) rq2,
          emitCond B M (M : ℤ) loi hi 0 (-3 * (y : ℤ)) (0, false)])).sum =
      (y : ℝ) * cM * ((-sa + (sp1_lo - sp1_v) + sp2_lo) + (-sd + (sq1_lo - sq1_u) + sq2_lo) - 3) := by
    simp only [List.map_append, List.sum_append]
    rw [hopt_eval a tai ra htaB, hopt_eval d tdi rd htdB]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e1 := emitCond_sound f hbps hlam1 hlam_top M p1 loi hi lop1i (y : ℤ) rp1 (r : ℤ) u
    have e2 := emitCond_sound f hbps hlam1 hlam_top M p1 loi hi vi (-(y : ℤ)) rp1 (r : ℤ) u
    have e3 := emitCond_sound f hbps hlam1 hlam_top M p2 loi hi lop2i (y : ℤ) rp2 (r : ℤ) u
    have e4 := emitCond_sound f hbps hlam1 hlam_top M q1 loi hi loq1i (y : ℤ) rq1 (r : ℤ) u
    have e5 := emitCond_sound f hbps hlam1 hlam_top M q1 loi hi ui (-(y : ℤ)) rq1 (r : ℤ) u
    have e6 := emitCond_sound f hbps hlam1 hlam_top M q2 loi hi loq2i (y : ℤ) rq2 (r : ℤ) u
    have e7 := emitCond_sound f hbps hlam1 hlam_top M (M : ℤ) loi hi 0 (-3 * (y : ℤ)) (0, false) (r : ℤ) u
    dsimp only at e1 e2 e3 e4 e5 e6 e7
    rw [e1, e2, e3, e4, e5, e6, e7, indGt_zero]
    dsimp only [cM, sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo]; push_cast; ring
  rw [hlhs_eq]
  set labs : List ℤ := [(M : ℤ), a, d, p1, p2, q1, q2]
  have hbad_sum_nn : 0 ≤ ((labs.filter (· != 0)).map
      (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
    apply List.sum_nonneg; intro v hv; rcases List.mem_map.mp hv with ⟨lab, _, rfl⟩
    exact (badInd_bounds f bps lam ρ _).1
  have hbad_mem_le : ∀ lab ∈ labs, lab ≠ 0 →
      badInd f bps lam ρ ((r : ℤ) + lab * u) ≤
        ((labs.filter (· != 0)).map (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
    intro lab hmem hne
    have hfm : lab ∈ labs.filter (· != 0) := List.mem_filter.mpr ⟨hmem, bne_iff_ne.mpr hne⟩
    exact List.single_le_sum (fun v hv => by
      rcases List.mem_map.mp hv with ⟨l', _, rfl⟩; exact (badInd_bounds f bps lam ρ _).1)
      _ (List.mem_map.mpr ⟨lab, hfm, rfl⟩)
  have hcM01 : cM = 0 ∨ cM = 1 := by
    have hant := indGt_antitone f hbps hlam1 hlam_top (le_of_lt hlohi) hhiB ((r : ℤ) + (M : ℤ) * u)
    rcases hind01 loi ((r : ℤ) + (M : ℤ) * u) with h0 | h1 <;>
    rcases hind01 hi ((r : ℤ) + (M : ℤ) * u) with h0' | h1' <;>
    dsimp only [cM] at * <;> [left; (exfalso; linarith); right; left] <;> linarith
  have b1 := indGt_bounds f bps lam tai ((r : ℤ) + a * u)
  have b2 := indGt_bounds f bps lam lop1i ((r : ℤ) + p1 * u)
  have b3 := indGt_bounds f bps lam vi ((r : ℤ) + p1 * u)
  have b4 := indGt_bounds f bps lam lop2i ((r : ℤ) + p2 * u)
  have b5 := indGt_bounds f bps lam tdi ((r : ℤ) + d * u)
  have b6 := indGt_bounds f bps lam loq1i ((r : ℤ) + q1 * u)
  have b7 := indGt_bounds f bps lam ui ((r : ℤ) + q1 * u)
  have b8 := indGt_bounds f bps lam loq2i ((r : ℤ) + q2 * u)
  have hval_le1 : (-sa + (sp1_lo - sp1_v) + sp2_lo) + (-sd + (sq1_lo - sq1_u) + sq2_lo) - 3 ≤ 1 := by
    dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo]; linarith
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  simp only [Nat.cast_zero, zero_add]
  rcases hcM01 with hcM0 | hcM1
  · rw [hcM0]; simp; positivity
  · rw [hcM1, mul_one]
    have hloi1 : indGt f bps lam loi ((r : ℤ) + (M : ℤ) * u) = 1 := by
      rcases hind01 loi ((r : ℤ) + (M : ℤ) * u) with h0 | h1 <;>
      rcases hind01 hi ((r : ℤ) + (M : ℤ) * u) with h0' | h1' <;>
      dsimp only [cM] at hcM1 <;> linarith
    have hhi0 : indGt f bps lam hi ((r : ℤ) + (M : ℤ) * u) = 0 := by
      dsimp only [cM] at hcM1; linarith
    by_cases hall_ok :
        badInd f bps lam ρ ((r : ℤ) + (M : ℤ) * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + a * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + d * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + p1 * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + p2 * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + q1 * u) = 0 ∧
        badInd f bps lam ρ ((r : ℤ) + q2 * u) = 0
    · obtain ⟨hbM, hba, hbd, hbp1, hbp2, hbq1, hbq2⟩ := hall_ok
      have hval_le0 : (-sa + (sp1_lo - sp1_v) + sp2_lo) + (-sd + (sq1_lo - sq1_u) + sq2_lo) - 3 ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hsa : sa = 0 := by rcases hind01 tai ((r : ℤ) + a * u) with h | h <;> [exact h; (dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith)]
        have hsp1lo : sp1_lo = 1 := by rcases hind01 lop1i ((r : ℤ) + p1 * u) with h | h <;> [(dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith); exact h]
        have hsp1v : sp1_v = 0 := by rcases hind01 vi ((r : ℤ) + p1 * u) with h | h <;> [exact h; (dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith)]
        have hsp2lo : sp2_lo = 1 := by rcases hind01 lop2i ((r : ℤ) + p2 * u) with h | h <;> [(dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith); exact h]
        have hsd : sd = 0 := by rcases hind01 tdi ((r : ℤ) + d * u) with h | h <;> [exact h; (dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith)]
        have hsq1lo : sq1_lo = 1 := by rcases hind01 loq1i ((r : ℤ) + q1 * u) with h | h <;> [(dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith); exact h]
        have hsq1u : sq1_u = 0 := by rcases hind01 ui ((r : ℤ) + q1 * u) with h | h <;> [exact h; (dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith)]
        have hsq2lo : sq2_lo = 1 := by rcases hind01 loq2i ((r : ℤ) + q2 * u) with h | h <;> [(dsimp only [sa, sp1_lo, sp1_v, sp2_lo, sd, sq1_lo, sq1_u, sq2_lo] at hgt; linarith); exact h]
        have heffHi : ∀ (lab : ℤ) (idx : ℕ), indGt f bps lam idx ((r : ℤ) + lab * u) = 0 →
            indGt f bps lam (effHiIdx M lab hi idx) ((r : ℤ) + lab * u) = 0 := by
          intro lab idx h0; unfold effHiIdx; split_ifs with heq
          · simp only [beq_iff_eq] at heq; subst heq
            rcases min_cases hi idx with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rwa [hmin]
          · exact h0
        have heffLo : ∀ (lab : ℤ) (idx : ℕ), indGt f bps lam idx ((r : ℤ) + lab * u) = 1 →
            indGt f bps lam (effLoIdx M lab loi idx) ((r : ℤ) + lab * u) = 1 := by
          intro lab idx h1; unfold effLoIdx; split_ifs with heq
          · simp only [beq_iff_eq] at heq; subst heq
            rcases max_cases loi idx with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rwa [hmax]
          · exact h1
        have hp1_lt := hT1 r hr u hu1 hbp1 (fun _ => hba) (fun _ => heffHi a tai hsa) (Or.inr (heffLo p1 lop1i hsp1lo))
        have hp2_lt := hT2 r hr u hu2 hbp2 (fun _ => hbp1) (fun _ => heffHi p1 vi hsp1v) (Or.inr (heffLo p2 lop2i hsp2lo))
        have hq1_lt := hT3 r hr u hu3 hbq1 (fun _ => hbd) (fun _ => heffHi d tdi hsd) (Or.inr (heffLo q1 loq1i hsq1lo))
        have hq2_lt := hT4 r hr u hu4 hbq2 (fun _ => hbq1) (fun _ => heffHi q1 ui hsq1u) (Or.inr (heffLo q2 loq2i hsq2lo))
        have hne_ad : (r : ℤ) + d * u ≠ (r : ℤ) + a * u := by
          intro heq
          have : (d - a) * u = 0 := by linarith
          rcases mul_eq_zero.mp this with hda | hu'
          · exact had (by linarith)
          · exact hu0 hu'
        have hsymm_ne : f.symm ((r : ℤ) + d * u) ≠ f.symm ((r : ℤ) + a * u) :=
          fun h => hne_ad (f.symm.injective h)
        rcases lt_or_gt_of_ne hsymm_ne with hda_lt | had_lt
        · apply hfree
          have hd1 : (a - d) * u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr had) hu0
          have he1 : ((r : ℤ) + d * u) + (a - d) * u = (r : ℤ) + a * u := by ring
          have he2 : ((r : ℤ) + d * u) + 2 * ((a - d) * u) = (r : ℤ) + p1 * u := by dsimp only [p1]; ring
          have he3 : ((r : ℤ) + d * u) + 3 * ((a - d) * u) = (r : ℤ) + p2 * u := by dsimp only [p2]; ring
          exact hasMonotoneAP_four_of_symm_pRad_chain f (a := (r : ℤ) + d * u) (d := (a - d) * u) hd1
            (by rwa [he1]) (by rwa [he1, he2]) (by rwa [he2, he3])
        · apply hfree
          have hd2 : (d - a) * u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm had)) hu0
          have he1 : ((r : ℤ) + a * u) + (d - a) * u = (r : ℤ) + d * u := by ring
          have he2 : ((r : ℤ) + a * u) + 2 * ((d - a) * u) = (r : ℤ) + q1 * u := by dsimp only [q1]; ring
          have he3 : ((r : ℤ) + a * u) + 3 * ((d - a) * u) = (r : ℤ) + q2 * u := by dsimp only [q2]; ring
          exact hasMonotoneAP_four_of_symm_pRad_chain f (a := (r : ℤ) + a * u) (d := (d - a) * u) hd2
            (by rwa [he1]) (by rwa [he1, he2]) (by rwa [he2, he3])
      have h1 := mul_le_mul_of_nonneg_left hval_le0 hy0
      have h2 : 0 ≤ 8 * (y : ℝ) * ((labs.filter (· != 0)).map
          (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by positivity
      linarith
    · have hge1 : 1 ≤ ((labs.filter (· != 0)).map
          (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
        by_contra hlt; push Not at hlt
        apply hall_ok
        have hzero : ∀ lab ∈ labs, lab ≠ 0 →
            badInd f bps lam ρ ((r : ℤ) + lab * u) = 0 := by
          intro lab hm hne
          have hle := hbad_mem_le lab hm hne
          rcases hbad01 ((r : ℤ) + lab * u) with h0 | h1
          · exact h0
          · linarith
        refine ⟨hzero (M : ℤ) (by simp [labs]) (by omega),
                hzero a (by simp [labs]) ha0,
                hzero d (by simp [labs]) hd0,
                hzero p1 (by simp [labs]) hp10,
                hzero p2 (by simp [labs]) hp20,
                hzero q1 (by simp [labs]) hq10,
                hzero q2 (by simp [labs]) hq20⟩
      have h1 := mul_le_mul_of_nonneg_left hval_le1 hy0
      have h2 := mul_le_mul_of_nonneg_left hge1 hy0
      linarith

private theorem con_pointwise_bound (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {rats : List MGRat} {lam ρ : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (L : ℕ) (c : MSCon) (hc : checkCon bps rats c = true) :
    ∃ T₀ : ℕ, ∀ (r : ℕ), r < L → ∀ (u : ℤ), T₀ < u.natAbs →
      let ct := conTerms (bps.length - 1) c
      eval1DTerms f bps lam ct.1 (r : ℤ) u + eval2DTerms f bps lam ct.2.1 (r : ℤ) u ≤
        (ct.2.2 : ℝ) +
          (8 * (conY c : ℝ)) *
            (((conLabels c).filter (· != 0)).map (fun lab => badInd f bps lam ρ ((r : ℤ) + lab * u))).sum := by
  unfold checkCon at hc
  simp only [Bool.and_eq_true] at hc
  have hgeom := hc.2
  cases c with
  | glue M a b pi qi sgn bins y rab rma rmb =>
    simp only [Bool.and_eq_true] at hgeom
    exact con_pointwise_bound_glue f hbps hlam1 hlam_top L M a b pi qi sgn bins y rab rma rmb hgeom.2
  | f3a p q U3i r2i f3i f4i y =>
    exact con_pointwise_bound_f3a f hfree hbps hlam1 hlam_top hρ L p q U3i r2i f3i f4i y hgeom
  | ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz =>
    exact con_pointwise_bound_ap4 f hfree hbps hlam1 hlam_top hρ L M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz hgeom
  | fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2 =>
    exact con_pointwise_bound_fork6 f hfree hbps hlam1 hlam_top hρ L M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2 hgeom


/-! ## `BMap.get`, Eventual `GridAvg` Comparison, & Canonical `con_gridAvg_bound` -/

def BMap.get : ℕ → ℕ → BMap → ℤ
  | _, _, .empty => 0
  | 0, _, .leaf v => v
  | _ + 1, _, .leaf _ => 0
  | 0, _, .node _ _ => 0
  | d + 1, k, .node l r =>
      if k % 2 == 0 then BMap.get d (k / 2) l else BMap.get d (k / 2) r

private theorem sum_range_two_mul (M : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * M), g k = ∑ n ∈ Finset.range M, (g (2 * n) + g (2 * n + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem BMap.eval_eq_sum_get (d : ℕ) (f : ℕ → ℝ) :
    ∀ (m : BMap), BMap.eval d f m = ∑ k ∈ Finset.range (2 ^ d), (BMap.get d k m : ℝ) * f k := by
  induction d generalizing f with
  | zero =>
    intro m; cases m <;> simp [BMap.eval, BMap.get]
  | succ d ih =>
    intro m
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    cases m with
    | empty => simp [BMap.eval, BMap.get]
    | leaf _ => simp [BMap.eval, BMap.get]
    | node l r =>
      rw [hpow, sum_range_two_mul]
      simp only [BMap.eval, BMap.get]
      rw [ih (fun n => f (2 * n)) l, ih (fun n => f (2 * n + 1)) r, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      have he : (2 * n) % 2 = 0 := by omega
      have ho : (2 * n + 1) % 2 = 1 := by omega
      have hde : (2 * n) / 2 = n := by omega
      have hdo : (2 * n + 1) / 2 = n := by omega
      simp [he, ho, hde, hdo]

private theorem Zbox_card_le (T : ℕ) : ((Zbox T).card : ℝ) ≤ 2 * (T : ℝ) := by
  have hsub : Zbox T ⊆ (Finset.Icc (-(T : ℤ)) (T : ℤ)).erase 0 := by
    intro w hw
    simp only [Zbox, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase] at hw ⊢
    exact ⟨hw.2, hw.1⟩
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(T : ℤ)) (T : ℤ) := by simp
  have hcard : (Zbox T).card ≤ ((Finset.Icc (-(T : ℤ)) (T : ℤ)).erase 0).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem0, Int.card_Icc] at hcard
  have hnat : (Zbox T).card ≤ 2 * T := by omega
  exact_mod_cast hnat

private theorem GridAvg_le_of_eventually (ms : List ℕ) (hms : ∀ j : Fin ms.length, 0 < ms[j])
    (E L N T₀ : ℕ) (hE : 1 ≤ E) (hL : 1 ≤ L) (F G : ℤ → ℤ → ℝ) (M_bd : ℝ) (hM : 0 ≤ M_bd)
    (hev : ∀ r : ℕ, r < L → ∀ u : ℤ, T₀ < u.natAbs → F (r : ℤ) u ≤ G (r : ℤ) u)
    (hbd : ∀ r : ℕ, r < L → ∀ u : ℤ, F (r : ℤ) u - G (r : ℤ) u ≤ M_bd) :
    GridAvg ms E L N F ≤ GridAvg ms E L N G + 2 * M_bd * (T₀ : ℝ) := by
  have hEpow_pos : (0 : ℝ) < ((E ^ ms.length : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < E)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hdiff : GridAvg ms E L N F - GridAvg ms E L N G = GridAvg ms E L N (fun r u => F r u - G r u) :=
    (GridAvg_sub ms E L N F G).symm
  suffices h : GridAvg ms E L N (fun r u => F r u - G r u) ≤ 2 * M_bd * (T₀ : ℝ) by linarith
  unfold GridAvg
  have hinner : ∀ (e : Fin ms.length → Fin E) (r : ℕ), r < L →
      ∑ w ∈ Zbox N, (F (r : ℤ) (w * (powProd ms e : ℤ)) - G (r : ℤ) (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ) ≤
        2 * M_bd * (T₀ : ℝ) := by
    intro e r hr
    have hP1 : 1 ≤ powProd ms e := powProd_pos ms hms e
    calc ∑ w ∈ Zbox N, (F (r : ℤ) (w * (powProd ms e : ℤ)) - G (r : ℤ) (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ)
        ≤ ∑ w ∈ Zbox N, (if w.natAbs ≤ T₀ then M_bd else 0) := by
          apply Finset.sum_le_sum; intro w hw
          have hw0 : w ≠ 0 := (Finset.mem_filter.mp hw).2
          have hwa1 : (1 : ℝ) ≤ (w.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hw0
          split_ifs with hle
          · have h1 := hbd r hr (w * (powProd ms e : ℤ))
            calc (F (r : ℤ) (w * (powProd ms e : ℤ)) - G (r : ℤ) (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ)
                ≤ M_bd / (w.natAbs : ℝ) := div_le_div_of_nonneg_right h1 (by linarith)
              _ ≤ M_bd / 1 := by
                  by_cases hM0 : M_bd = 0
                  · simp [hM0]
                  · exact div_le_div_of_nonneg_left hM zero_lt_one hwa1
              _ = M_bd := div_one M_bd
          · push Not at hle
            have hu_gt : T₀ < (w * (powProd ms e : ℤ)).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              calc T₀ < w.natAbs := hle
                _ = w.natAbs * 1 := (mul_one _).symm
                _ ≤ w.natAbs * powProd ms e := Nat.mul_le_mul_left _ hP1
            have hle0 : F (r : ℤ) (w * (powProd ms e : ℤ)) - G (r : ℤ) (w * (powProd ms e : ℤ)) ≤ 0 :=
              sub_nonpos.mpr (hev r hr _ hu_gt)
            exact div_nonpos_of_nonpos_of_nonneg hle0 (by linarith)
      _ = ∑ _w ∈ (Zbox N).filter (fun w => w.natAbs ≤ T₀), M_bd := by
          rw [Finset.sum_filter]
      _ = (((Zbox N).filter (fun w => w.natAbs ≤ T₀)).card : ℝ) * M_bd := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Zbox T₀).card : ℝ) * M_bd := by
          apply mul_le_mul_of_nonneg_right _ hM
          exact_mod_cast Finset.card_le_card (by
            intro w hw
            simp only [Zbox, Finset.mem_filter, Finset.mem_Icc] at hw ⊢
            exact ⟨⟨by omega, by omega⟩, hw.1.2⟩)
      _ ≤ (2 * (T₀ : ℝ)) * M_bd := mul_le_mul_of_nonneg_right (Zbox_card_le T₀) hM
      _ = 2 * M_bd * (T₀ : ℝ) := by ring
  have hsum_r : ∀ e : Fin ms.length → Fin E,
      ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
        (F (r : ℤ) (w * (powProd ms e : ℤ)) - G (r : ℤ) (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ) ≤
      (L : ℝ) * (2 * M_bd * (T₀ : ℝ)) := by
    intro e
    calc _ ≤ ∑ _r ∈ Finset.range L, (2 * M_bd * (T₀ : ℝ)) :=
          Finset.sum_le_sum (fun r hr => hinner e r (Finset.mem_range.mp hr))
      _ = (L : ℝ) * (2 * M_bd * (T₀ : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_e : ∑ e : Fin ms.length → Fin E, ∑ r ∈ Finset.range L, ∑ w ∈ Zbox N,
        (F (r : ℤ) (w * (powProd ms e : ℤ)) - G (r : ℤ) (w * (powProd ms e : ℤ))) / (w.natAbs : ℝ) ≤
      ((E ^ ms.length : ℕ) : ℝ) * ((L : ℝ) * (2 * M_bd * (T₀ : ℝ))) := by
    calc _ ≤ ∑ _e : Fin ms.length → Fin E, ((L : ℝ) * (2 * M_bd * (T₀ : ℝ))) :=
          Finset.sum_le_sum (fun e _ => hsum_r e)
      _ = ((E ^ ms.length : ℕ) : ℝ) * ((L : ℝ) * (2 * M_bd * (T₀ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_e (le_of_lt (one_div_pos.mpr (mul_pos hEpow_pos hLpos)))
  have hcancel : (1 / (((E ^ ms.length : ℕ) : ℝ) * (L : ℝ))) *
      (((E ^ ms.length : ℕ) : ℝ) * ((L : ℝ) * (2 * M_bd * (T₀ : ℝ)))) = 2 * M_bd * (T₀ : ℝ) := by
    field_simp
  linarith

noncomputable def marg1D (f : ℕ ≃ ℤ) (bps : List FFrac) (lam : ℝ) (N : ℕ) (i : ℕ) : ℝ :=
  ∑ z ∈ Zbox N, indGt f bps lam i z / (z.natAbs : ℝ)

noncomputable def canonPairAvg (f : ℕ ≃ ℤ) (bps : List FFrac) (rats : List MGRat)
    (lam : ℝ) (ms : List ℕ) (E L N : ℕ) (k hi ti : ℕ) : ℝ :=
  match rats[k]? with
  | none => 0
  | some rg =>
      GridAvg ms E L N (fun r t =>
        indGt f bps lam hi (r + (rg.b : ℤ) * t) * indGt f bps lam ti (r + rg.a * t))

def conCE (B : ℕ) (c : MSCon) : ℝ :=
  (((conTerms B c).2.1).map fun (_, _, _, _, w, _) => 8 * (w.natAbs : ℝ)).sum

def conCBad (c : MSCon) : ℝ :=
  (8 * (conY c : ℝ)) * (((conLabels c).filter (· != 0)).length : ℝ)

private theorem emitPair_labels_ok (B : ℕ) (u v : ℤ) (hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool) :
    let p := emitPair B u v hi ti w ref
    (∀ t ∈ p.1, (t.1 = u ∨ t.1 = v) ∧ t.2.1 < B) ∧
    (∀ t ∈ p.2, t.1 = u ∧ t.2.1 = v ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
  dsimp only [emitPair]
  split_ifs with h0 hhi0 hti0
  · simp
  · simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, not_or] at h0
    simp only [List.mem_singleton, List.not_mem_nil, false_implies, forall_const, and_true]
    intro t ht; subst ht; exact ⟨Or.inr rfl, by dsimp; omega⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, not_or] at h0
    simp only [List.mem_singleton, List.not_mem_nil, false_implies, forall_const, and_true]
    intro t ht; subst ht; exact ⟨Or.inl rfl, by dsimp; omega⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, not_or] at h0
    simp only [List.not_mem_nil, false_implies, forall_const, List.mem_singleton, true_and]
    intro t ht; subst ht; exact ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩

private theorem emitCond_labels_ok (B M : ℕ) (lab : ℤ) (loi hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool) :
    let p := emitCond B M lab loi hi ti w ref
    (∀ t ∈ p.1, (t.1 = (M : ℤ) ∨ t.1 = lab) ∧ t.2.1 < B) ∧
    (∀ t ∈ p.2, t.1 = (M : ℤ) ∧ t.2.1 = lab ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
  dsimp only [emitCond]
  split_ifs
  · simp
  · have h1 := emitPair_labels_ok B (M : ℤ) lab loi ti w ref
    have h2 := emitPair_labels_ok B (M : ℤ) lab hi ti (-w) ref
    constructor
    · intro t ht; rcases List.mem_append.mp ht with h | h
      · exact h1.1 t h
      · exact h2.1 t h
    · intro t ht; rcases List.mem_append.mp ht with h | h
      · exact h1.2 t h
      · exact h2.2 t h

private theorem conTerms_labels_ok {bps : List FFrac} {rats : List MGRat} {c : MSCon}
    (hc : checkCon bps rats c = true) :
    let B := bps.length - 1
    let ct := conTerms B c
    (∀ t ∈ ct.1, t.1 ∈ conLabels c ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
    (∀ t ∈ ct.2.1, t.1 ∈ conLabels c ∧ t.2.1 ∈ conLabels c ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
      t.2.2.1 < B ∧ t.2.2.2.1 < B ∧ checkRatRef rats t.1 t.2.1 t.2.2.2.2.2 = true) := by
  set B := bps.length - 1
  unfold checkCon at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hrefs, hgeom⟩ := hc
  have hpart_cond : ∀ (M : ℕ) (lab : ℤ) (loi hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool)
      (S : List ℤ), (M : ℤ) ∈ S → lab ∈ S → (M : ℤ) ≠ 0 → lab ≠ 0 →
      (∀ t ∈ (emitCond B M lab loi hi ti w ref).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
      (∀ t ∈ (emitCond B M lab loi hi ti w ref).2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
    intro M lab loi hi ti w ref S hMS hlabS hM0 hlab0
    have h := emitCond_labels_ok B M lab loi hi ti w ref
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨hor, hlt⟩ := h.1 t ht
      rcases hor with heq | heq <;> rw [heq] <;> exact ⟨by assumption, by assumption, hlt⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
      rw [h1, h2]; exact ⟨hMS, hlabS, hM0, hlab0, h3, h4⟩
  cases c with
  | f3a p q U3i r2i f3i f4i y =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgeom
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hqp⟩, _⟩, _⟩, hr2B⟩, _⟩, hf3U⟩, hUB⟩, _⟩, hf4B⟩, _⟩, _⟩, _⟩ := hgeom
    refine ⟨fun t ht => ?_, fun t ht => by simp [conTerms] at ht⟩
    dsimp only [conTerms, conLabels] at ht ⊢
    split_ifs at ht with hU
    · simp only [Nat.blt_eq] at hU
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ((rfl | rfl) | rfl) | rfl <;> refine ⟨by simp, by dsimp; omega, by dsimp; omega⟩
    · simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | rfl) | rfl <;> refine ⟨by simp, by dsimp; omega, by dsimp; omega⟩
  | ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.blt_eq, Nat.ble_eq] at hgeom
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM0, _⟩, hx0⟩, hyl0⟩, hz0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hgeom
    have hMne : (M : ℤ) ≠ 0 := by omega
    set S : List ℤ := [(M : ℤ), x - d, x, x + d, x + 2 * d]
    have hflat : ∀ (ps : List (List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)))),
        (∀ p ∈ ps, (∀ t ∈ p.1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
                   (∀ t ∈ p.2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B)) →
        (∀ t ∈ (concatTerms ps).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (concatTerms ps).2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
      intro ps hps; constructor
      · intro t ht; rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩; exact (hps p hp).1 t htp
      · intro t ht; rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩; exact (hps p hp).2 t htp
    suffices hall :
        (∀ t ∈ (conTerms B (.ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz)).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (conTerms B (.ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz)).2.1,
          t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) by
      refine ⟨hall.1, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall.2 t ht
      exact ⟨h1, h2, h3, h4, h5, h6, hrefs t ht⟩
    dsimp only [conTerms]
    apply hflat; intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hw | rfl | rfl | rfl | rfl | rfl | rfl
    · split_ifs at hw with hwt
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hwt
        simp only [List.mem_singleton] at hw; subst hw
        exact hpart_cond M (x - d) loi hi twi (-(y : ℤ)) rw S (by simp [S]) (by simp [S]) hMne hwt.1
      · simp at hw
    · exact hpart_cond M x loi hi loxi (y : ℤ) rx S (by simp [S]) (by simp [S]) hMne hx0
    · exact hpart_cond M x loi hi vi (-(y : ℤ)) rx S (by simp [S]) (by simp [S]) hMne hx0
    · exact hpart_cond M (x + d) loi hi loyi (y : ℤ) ry S (by simp [S]) (by simp [S]) hMne hyl0
    · exact hpart_cond M (x + d) loi hi ui (-(y : ℤ)) ry S (by simp [S]) (by simp [S]) hMne hyl0
    · exact hpart_cond M (x + 2 * d) loi hi lozi (y : ℤ) rz S (by simp [S]) (by simp [S]) hMne hz0
    · exact hpart_cond M (M : ℤ) loi hi 0 (-2 * (y : ℤ)) (0, false) S (by simp [S]) (by simp [S]) hMne hMne
  | fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2 =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq, Nat.ble_eq] at hgeom
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM0, ha0⟩, hd0⟩, _⟩, hp10⟩, hp20⟩, hq10⟩, hq20⟩,
        _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hgeom
    have hMne : (M : ℤ) ≠ 0 := by omega
    set S : List ℤ := [(M : ℤ), a, d, 2 * a - d, 3 * a - 2 * d, 2 * d - a, 3 * d - 2 * a]
    have hflat : ∀ (ps : List (List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)))),
        (∀ p ∈ ps, (∀ t ∈ p.1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
                   (∀ t ∈ p.2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B)) →
        (∀ t ∈ (concatTerms ps).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (concatTerms ps).2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
      intro ps hps; constructor
      · intro t ht; rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩; exact (hps p hp).1 t htp
      · intro t ht; rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩; exact (hps p hp).2 t htp
    suffices hall :
        (∀ t ∈ (conTerms B (.fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2)).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (conTerms B (.fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2)).2.1,
          t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) by
      refine ⟨hall.1, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall.2 t ht
      exact ⟨h1, h2, h3, h4, h5, h6, hrefs t ht⟩
    dsimp only [conTerms]
    apply hflat; intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((ha_p | rfl | rfl | rfl) | hd_p) | rfl | rfl | rfl | rfl
    · split_ifs at ha_p
      · simp only [List.mem_singleton] at ha_p; subst ha_p
        exact hpart_cond M a loi hi tai (-(y : ℤ)) ra S (by simp [S]) (by simp [S]) hMne ha0
      · simp at ha_p
    · exact hpart_cond M (2 * a - d) loi hi lop1i (y : ℤ) rp1 S (by simp [S]) (by simp [S]) hMne hp10
    · exact hpart_cond M (2 * a - d) loi hi vi (-(y : ℤ)) rp1 S (by simp [S]) (by simp [S]) hMne hp10
    · exact hpart_cond M (3 * a - 2 * d) loi hi lop2i (y : ℤ) rp2 S (by simp [S]) (by simp [S]) hMne hp20
    · split_ifs at hd_p
      · simp only [List.mem_singleton] at hd_p; subst hd_p
        exact hpart_cond M d loi hi tdi (-(y : ℤ)) rd S (by simp [S]) (by simp [S]) hMne hd0
      · simp at hd_p
    · exact hpart_cond M (2 * d - a) loi hi loq1i (y : ℤ) rq1 S (by simp [S]) (by simp [S]) hMne hq10
    · exact hpart_cond M (2 * d - a) loi hi ui (-(y : ℤ)) rq1 S (by simp [S]) (by simp [S]) hMne hq10
    · exact hpart_cond M (3 * d - 2 * a) loi hi loq2i (y : ℤ) rq2 S (by simp [S]) (by simp [S]) hMne hq20
    · exact hpart_cond M (M : ℤ) loi hi 0 (-3 * (y : ℤ)) (0, false) S (by simp [S]) (by simp [S]) hMne hMne
  | glue M a b pi qi sgn bins y rab rma rmb =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at hgeom
    obtain ⟨⟨⟨⟨⟨⟨⟨hM0, ha0⟩, hb0⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hgeom
    have hMne : (M : ℤ) ≠ 0 := by omega
    set S : List ℤ := [(M : ℤ), a, b]
    have hpart_pair : ∀ (u v : ℤ) (hi ti : ℕ) (w : ℤ) (ref : ℕ × Bool),
        u ∈ S → v ∈ S → u ≠ 0 → v ≠ 0 →
        (∀ t ∈ (emitPair B u v hi ti w ref).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (emitPair B u v hi ti w ref).2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
      intro u v hi ti w ref huS hvS hu0 hv0
      have h := emitPair_labels_ok B u v hi ti w ref
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨hor, hlt⟩ := h.1 t ht
        rcases hor with heq | heq <;> rw [heq] <;> exact ⟨by assumption, by assumption, hlt⟩
      · obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
        rw [h1, h2]; exact ⟨huS, hvS, hu0, hv0, h3, h4⟩
    have hflat : ∀ (ps : List (List (ℤ × ℕ × ℤ) × List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool)))),
        (∀ p ∈ ps, (∀ t ∈ p.1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
                   (∀ t ∈ p.2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B)) →
        (∀ t ∈ (concatTerms ps).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (concatTerms ps).2, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) := by
      intro ps hps; constructor
      · intro t ht; rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩; exact (hps p hp).1 t htp
      · intro t ht; rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩; exact (hps p hp).2 t htp
    suffices hall :
        (∀ t ∈ (conTerms B (.glue M a b pi qi sgn bins y rab rma rmb)).1, t.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 < B) ∧
        (∀ t ∈ (conTerms B (.glue M a b pi qi sgn bins y rab rma rmb)).2.1,
          t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 < B ∧ t.2.2.2.1 < B) by
      refine ⟨hall.1, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall.2 t ht
      exact ⟨h1, h2, h3, h4, h5, h6, hrefs t ht⟩
    dsimp only [conTerms]
    apply hflat; intro p hp
    rcases List.mem_append.mp hp with hhead | hbins
    · split_ifs at hhead
      · simp only [List.mem_singleton] at hhead; subst hhead
        exact hpart_pair a b pi qi (y : ℤ) rab (by simp [S]) (by simp [S]) ha0 hb0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl
        · exact hpart_pair a b pi 0 (y : ℤ) rab (by simp [S]) (by simp [S]) ha0 hb0
        · exact hpart_pair a b pi qi (-(y : ℤ)) rab (by simp [S]) (by simp [S]) ha0 hb0
    · rcases List.mem_flatMap.mp hbins with ⟨⟨lo, hi, side⟩, _, hmem⟩
      split_ifs at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact hpart_cond M a lo hi pi (-(y : ℤ)) rma S (by simp [S]) (by simp [S]) hMne ha0
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact hpart_cond M b lo hi qi (-(y : ℤ)) rmb S (by simp [S]) (by simp [S]) hMne hb0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact hpart_cond M b lo hi 0 (-(y : ℤ)) rmb S (by simp [S]) (by simp [S]) hMne hb0
        · exact hpart_cond M b lo hi qi (y : ℤ) rmb S (by simp [S]) (by simp [S]) hMne hb0

private theorem GridAvg_list_sum (ms : List ℕ) (E L N : ℕ) {α : Type*}
    (xs : List α) (g : α → ℤ → ℤ → ℝ) :
    GridAvg ms E L N (fun r u => (xs.map fun a => g a r u).sum) =
      (xs.map fun a => GridAvg ms E L N (g a)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    unfold GridAvg; simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [GridAvg_add, ih]

private theorem con_gridAvg_bound (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {rats : List MGRat} {lam ρ : ℝ} (hlam1 : 1 < lam)
    (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1) (hρ : 0 < ρ)
    (ms : List ℕ) (hms : ∀ j : Fin ms.length, 0 < ms[j])
    (E : ℕ) (hE : 1 ≤ E) (c : MSCon) (hc : checkCon bps rats c = true)
    (hms_labs : ∀ lab ∈ conLabels c, lab ≠ 0 → ∃ j : Fin ms.length, ms[j] = lab.natAbs)
    (hms_rats : ∀ rg ∈ rats, rg.a ≠ 0 → 0 < rg.b →
      (∃ j : Fin ms.length, ms[j] = rg.a.natAbs) ∧ (∃ j : Fin ms.length, ms[j] = rg.b)) :
    let L : ℕ := ∏ j : Fin ms.length, (ms[j]) ^ E
    let B : ℕ := bps.length - 1
    let ct := conTerms B c
    ∃ C_c : ℝ, ∀ N : ℕ,
      (ct.1.map fun (_, idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum +
      (ct.2.1.map fun (_, _, hi, ti, w, ref) =>
        (w : ℝ) * canonPairAvg f bps rats lam ms E L N ref.1 (if ref.2 then ti else hi) (if ref.2 then hi else ti)).sum ≤
        (ct.2.2 : ℝ) * (2 * (harmonic N : ℝ)) +
        conCBad c * (∑ z ∈ Zbox N, badInd f bps lam ρ z / (z.natAbs : ℝ)) +
        (conCE B c / (E : ℝ)) * (harmonic N : ℝ) + C_c := by
  intro L B ct
  have hLpos : 1 ≤ L := Finset.prod_pos (fun j _ => Nat.pow_pos (hms j))
  obtain ⟨T₀, hT₀⟩ := con_pointwise_bound f hfree hbps hlam1 hlam_top hρ L c hc
  obtain ⟨h1d_ok, h2d_ok⟩ := conTerms_labels_ok hc
  set M_bd : ℝ := (ct.1.map fun (_, _, w) => (w.natAbs : ℝ)).sum +
                  (ct.2.1.map fun (_, _, _, _, w, _) => (w.natAbs : ℝ)).sum
  have hM_nn : 0 ≤ M_bd := by
    apply add_nonneg <;> (apply List.sum_nonneg; intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity)
  set C_1d : ℝ := (ct.1.map fun (_, _, w) => (w.natAbs : ℝ) * (3 * (L : ℝ))).sum
  set C_bad_L : ℝ := conCBad c * (3 * (L : ℝ))
  refine ⟨2 * M_bd * (T₀ : ℝ) + C_1d + C_bad_L, fun N => ?_⟩
  -- Step 1: Apply `GridAvg_le_of_eventually` to `con_pointwise_bound`
  let F : ℤ → ℤ → ℝ := fun r u => eval1DTerms f bps lam ct.1 r u + eval2DTerms f bps lam ct.2.1 r u
  let G : ℤ → ℤ → ℝ := fun r u =>
    (ct.2.2 : ℝ) + (8 * (conY c : ℝ)) *
      (((conLabels c).filter (· != 0)).map (fun lab => badInd f bps lam ρ (r + lab * u))).sum
  have hFG_bd : ∀ r : ℕ, r < L → ∀ u : ℤ, F (r : ℤ) u - G (r : ℤ) u ≤ M_bd := by
    intro r _ u
    have hG_nn : 0 ≤ G (r : ℤ) u := by
      dsimp only [G]
      apply add_nonneg (Nat.cast_nonneg _)
      apply mul_nonneg (by positivity)
      apply List.sum_nonneg; intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact (badInd_bounds f bps lam ρ _).1
    have hF1 : eval1DTerms f bps lam ct.1 (r : ℤ) u ≤ (ct.1.map fun (_, _, w) => (w.natAbs : ℝ)).sum := by
      unfold eval1DTerms
      apply List.sum_le_sum; intro t _
      rcases t with ⟨lab, idx, w⟩
      have hb := indGt_bounds f bps lam idx ((r : ℤ) + lab * u)
      calc (w : ℝ) * indGt f bps lam idx ((r : ℤ) + lab * u)
          ≤ |(w : ℝ) * indGt f bps lam idx ((r : ℤ) + lab * u)| := le_abs_self _
        _ = |(w : ℝ)| * |indGt f bps lam idx ((r : ℤ) + lab * u)| := abs_mul _ _
        _ = (w.natAbs : ℝ) * indGt f bps lam idx ((r : ℤ) + lab * u) := by
            rw [← Int.cast_abs, abs_of_nonneg hb.1, Int.abs_eq_natAbs, Int.cast_natCast]
        _ ≤ (w.natAbs : ℝ) * 1 := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)
        _ = (w.natAbs : ℝ) := mul_one _
    have hF2 : eval2DTerms f bps lam ct.2.1 (r : ℤ) u ≤
        (ct.2.1.map fun (_, _, _, _, w, _) => (w.natAbs : ℝ)).sum := by
      unfold eval2DTerms
      apply List.sum_le_sum; intro t _
      rcases t with ⟨ul, vl, hi, ti, w, ref⟩
      have hb1 := indGt_bounds f bps lam hi ((r : ℤ) + ul * u)
      have hb2 := indGt_bounds f bps lam ti ((r : ℤ) + vl * u)
      have hprod_nn : 0 ≤ indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u) :=
        mul_nonneg hb1.1 hb2.1
      have hprod_le : indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hb1.2 hb2.2 hb2.1 zero_le_one
          _ = 1 := one_mul 1
      calc (w : ℝ) * indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u)
          = (w : ℝ) * (indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u)) := by ring
        _ ≤ |(w : ℝ) * (indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u))| := le_abs_self _
        _ = |(w : ℝ)| * |indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u)| := abs_mul _ _
        _ = (w.natAbs : ℝ) * (indGt f bps lam hi ((r : ℤ) + ul * u) * indGt f bps lam ti ((r : ℤ) + vl * u)) := by
            rw [← Int.cast_abs, abs_of_nonneg hprod_nn, Int.abs_eq_natAbs, Int.cast_natCast]
        _ ≤ (w.natAbs : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (w.natAbs : ℝ) := mul_one _
    dsimp only [F, M_bd]; linarith
  have hgrid := GridAvg_le_of_eventually ms hms E L N T₀ hE hLpos F G M_bd hM_nn hT₀ hFG_bd
  -- Step 2: Bound `GridAvg G`
  have hG_le : GridAvg ms E L N G ≤ (ct.2.2 : ℝ) * (2 * (harmonic N : ℝ)) +
      conCBad c * (∑ z ∈ Zbox N, badInd f bps lam ρ z / (z.natAbs : ℝ)) + C_bad_L := by
    dsimp only [G]
    rw [GridAvg_add, GridAvg_const ms E L N hE hLpos, GridAvg_const_mul, GridAvg_list_sum]
    have hbad_sum_le :
        (((conLabels c).filter (· != 0)).map fun lab =>
          GridAvg ms E L N (fun r u => badInd f bps lam ρ (r + lab * u))).sum ≤
        (((conLabels c).filter (· != 0)).length : ℝ) *
          ((∑ z ∈ Zbox N, badInd f bps lam ρ z / (z.natAbs : ℝ)) + 3 * (L : ℝ)) := by
      calc _ ≤ (((conLabels c).filter (· != 0)).map fun _ =>
              (∑ z ∈ Zbox N, badInd f bps lam ρ z / (z.natAbs : ℝ)) + 3 * (L : ℝ)).sum := by
            apply List.sum_le_sum; intro lab hlab
            have ⟨hmem, hne_b⟩ := List.mem_filter.mp hlab
            have hne : lab ≠ 0 := bne_iff_ne.mp hne_b
            obtain ⟨j, hj⟩ := hms_labs lab hmem hne
            have hmarg := GridAvg_marginal ms hms E N hE lab hne j hj
              (badInd f bps lam ρ) (fun z => (badInd_bounds f bps lam ρ z).1)
              (fun z => (badInd_bounds f bps lam ρ z).2)
            exact (abs_le.mp hmarg).2 |> fun h => by linarith
        _ = _ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hbad_sum_le (by positivity : (0 : ℝ) ≤ 8 * (conY c : ℝ))
    dsimp only [conCBad, C_bad_L]; linarith
  -- Step 3: Expand `GridAvg F = GridAvg eval1D + GridAvg eval2D` and compare to canonical sums
  have hF_eq : GridAvg ms E L N F =
      (ct.1.map fun (lab, idx, w) =>
        (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u))).sum +
      (ct.2.1.map fun (ul, vl, hi, ti, w, _) =>
        (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u))).sum := by
    dsimp only [F]; rw [GridAvg_add]
    congr 1
    · unfold eval1DTerms
      rw [GridAvg_list_sum]
      congr 1; apply List.map_congr_left; rintro ⟨lab, idx, w⟩ _
      exact GridAvg_const_mul ms E L N (w : ℝ) _
    · unfold eval2DTerms
      rw [GridAvg_list_sum]
      congr 1; apply List.map_congr_left; rintro ⟨ul, vl, hi, ti, w, ref⟩ _
      have hmul_eq : (fun r u => (w : ℝ) * indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) =
          (fun r u => (w : ℝ) * (indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u))) := by
        ext r u; ring
      rw [hmul_eq]
      exact GridAvg_const_mul ms E L N (w : ℝ) _
  -- Step 4: Compare 1D terms to `marg1D`
  have h1d_diff :
      (ct.1.map fun (_, idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum -
      (ct.1.map fun (lab, idx, w) =>
        (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u))).sum ≤ C_1d := by
    dsimp only [C_1d]
    have hsub : ∀ (xs : List (ℤ × ℕ × ℤ)),
        (∀ t ∈ xs, t.1 ∈ conLabels c ∧ t.1 ≠ 0 ∧ t.2.1 < B) →
        (xs.map fun (_, idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum -
        (xs.map fun (lab, idx, w) =>
          (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u))).sum ≤
        (xs.map fun (_, _, w) => (w.natAbs : ℝ) * (3 * (L : ℝ))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hxs
        rcases t with ⟨lab, idx, w⟩
        have ht := hxs (lab, idx, w) (by simp)
        obtain ⟨j, hj⟩ := hms_labs lab ht.1 ht.2.1
        have hmarg := GridAvg_marginal ms hms E N hE lab ht.2.1 j hj
          (indGt f bps lam idx) (fun z => (indGt_bounds f bps lam idx z).1)
          (fun z => (indGt_bounds f bps lam idx z).2)
        have hstep : (w : ℝ) * marg1D f bps lam N idx -
            (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u)) ≤
            (w.natAbs : ℝ) * (3 * (L : ℝ)) := by
          have habs : |(w : ℝ) * marg1D f bps lam N idx -
              (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u))| ≤
              (w.natAbs : ℝ) * (3 * (L : ℝ)) := by
            have heq : (w : ℝ) * marg1D f bps lam N idx -
                (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u)) =
                -(w : ℝ) * (GridAvg ms E L N (fun r u => indGt f bps lam idx (r + lab * u)) -
                  marg1D f bps lam N idx) := by ring
            rw [heq, abs_mul, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact mul_le_mul_of_nonneg_left hmarg (Nat.cast_nonneg _)
          exact le_trans (le_abs_self _) habs
        have hrest := ih (fun t' ht' => hxs t' (by simp [ht']))
        simp only [List.map_cons, List.sum_cons]
        linarith
    exact hsub ct.1 h1d_ok
  -- Step 5: Compare 2D terms to `canonPairAvg`
  have h2d_diff :
      (ct.2.1.map fun (_, _, hi, ti, w, ref) =>
        (w : ℝ) * canonPairAvg f bps rats lam ms E L N ref.1 (if ref.2 then ti else hi) (if ref.2 then hi else ti)).sum -
      (ct.2.1.map fun (ul, vl, hi, ti, w, _) =>
        (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u))).sum ≤
      (conCE B c / (E : ℝ)) * (harmonic N : ℝ) := by
    have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
    have hsub : ∀ (xs : List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool))),
        (∀ t ∈ xs, t.1 ∈ conLabels c ∧ t.2.1 ∈ conLabels c ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
          t.2.2.1 < B ∧ t.2.2.2.1 < B ∧ checkRatRef rats t.1 t.2.1 t.2.2.2.2.2 = true) →
        (xs.map fun (_, _, hi, ti, w, ref) =>
          (w : ℝ) * canonPairAvg f bps rats lam ms E L N ref.1 (if ref.2 then ti else hi) (if ref.2 then hi else ti)).sum -
        (xs.map fun (ul, vl, hi, ti, w, _) =>
          (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u))).sum ≤
        ((xs.map fun (_, _, _, _, w, _) => 8 * (w.natAbs : ℝ)).sum / (E : ℝ)) * (harmonic N : ℝ) := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hxs
        rcases t with ⟨ul, vl, hi, ti, w, k, fl⟩
        have ht := hxs (ul, vl, hi, ti, w, k, fl) (by simp)
        obtain ⟨huL, hvL, hu0, hv0, _, _, href⟩ := ht
        unfold checkRatRef at href
        cases hrat : rats[k]? with
        | none => rw [hrat] at href; simp at href
        | some rg =>
          rw [hrat] at href
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at href
          obtain ⟨⟨⟨hrga0, hrgb0⟩, _⟩, hrel_b⟩ := href
          have hrg_mem : rg ∈ rats := List.mem_of_getElem? hrat
          obtain ⟨⟨_, _⟩, ⟨jrb, hjrb⟩⟩ := hms_rats rg hrg_mem hrga0 hrgb0
          have hpair_abs :
              |GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) -
               canonPairAvg f bps rats lam ms E L N k (if fl then ti else hi) (if fl then hi else ti)| ≤
              (8 / (E : ℝ)) * (harmonic N : ℝ) := by
            unfold canonPairAvg; rw [hrat]
            cases fl
            · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hrel_b ⊢
              obtain ⟨ju, hju⟩ := hms_labs ul huL hu0
              exact GridAvg_pair_canon ms E L N hE hLpos ul vl (rg.b : ℤ) rg.a hu0 hrel_b
                ju hju jrb (by simpa [Int.natAbs_natCast] using hjrb)
                (indGt f bps lam hi) (indGt f bps lam ti)
                (indGt_abs_le f bps lam hi) (indGt_abs_le f bps lam ti)
            · simp only [↓reduceIte, beq_iff_eq] at hrel_b ⊢
              obtain ⟨jv, hjv⟩ := hms_labs vl hvL hv0
              have hswap : (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) =
                  (fun r u => indGt f bps lam ti (r + vl * u) * indGt f bps lam hi (r + ul * u)) := by
                ext r u; ring
              rw [hswap]
              exact GridAvg_pair_canon ms E L N hE hLpos vl ul (rg.b : ℤ) rg.a hv0 hrel_b
                jv hjv jrb (by simpa [Int.natAbs_natCast] using hjrb)
                (indGt f bps lam ti) (indGt f bps lam hi)
                (indGt_abs_le f bps lam ti) (indGt_abs_le f bps lam hi)
          have hstep : (w : ℝ) * canonPairAvg f bps rats lam ms E L N k (if fl then ti else hi) (if fl then hi else ti) -
              (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) ≤
              (8 * (w.natAbs : ℝ) / (E : ℝ)) * (harmonic N : ℝ) := by
            have heq : (w : ℝ) * canonPairAvg f bps rats lam ms E L N k (if fl then ti else hi) (if fl then hi else ti) -
                (w : ℝ) * GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) =
                -(w : ℝ) * (GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) -
                  canonPairAvg f bps rats lam ms E L N k (if fl then ti else hi) (if fl then hi else ti)) := by ring
            have habs : |-(w : ℝ) * (GridAvg ms E L N (fun r u => indGt f bps lam hi (r + ul * u) * indGt f bps lam ti (r + vl * u)) -
                canonPairAvg f bps rats lam ms E L N k (if fl then ti else hi) (if fl then hi else ti))| ≤
                (w.natAbs : ℝ) * ((8 / (E : ℝ)) * (harmonic N : ℝ)) := by
              rw [abs_mul, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact mul_le_mul_of_nonneg_left hpair_abs (Nat.cast_nonneg _)
            have hle := le_trans (le_abs_self _) habs
            rw [← heq] at hle
            have hrw : (w.natAbs : ℝ) * ((8 / (E : ℝ)) * (harmonic N : ℝ)) =
                (8 * (w.natAbs : ℝ) / (E : ℝ)) * (harmonic N : ℝ) := by ring
            linarith
          have hrest := ih (fun t' ht' => hxs t' (by simp [ht']))
          simp only [List.map_cons, List.sum_cons, add_div, add_mul]
          linarith
    exact hsub ct.2.1 h2d_ok
  linarith


/-! ## 2D `RatPot` Checkers, Mod-16 Sharded Pair Cancellation, 1D Dual Sweep, and transfer theorem -/

def checkRats (rats : List MGRat) : Bool :=
  rats.all fun rg => rg.a != 0 && Nat.blt 0 rg.b

def checkAxesAux (B : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => prev == B
  | prev, x :: rest => Nat.blt prev x && Nat.ble x B && checkAxesAux B x rest

def checkAxes (B : ℕ) : List ℕ → Bool
  | 0 :: x :: rest => Nat.blt 0 x && Nat.ble x B && checkAxesAux B x rest
  | _ => false

def diff1DTerms : List ℕ → List ℤ → List (ℕ × ℤ)
  | _ :: x :: xs, a0 :: a1 :: as => (x, a1 - a0) :: diff1DTerms (x :: xs) (a1 :: as)
  | _, _ => []

def pot1DTerms (p : RatPot) : List (ℕ × ℤ) :=
  (0, p.potA.headD 0 + p.potB.headD 0) :: (diff1DTerms p.xs p.potA ++ diff1DTerms p.ys p.potB)

def consumeW (ix iy : ℕ) (acc : ℤ) : List (ℕ × ℕ × ℤ) → ℤ × List (ℕ × ℕ × ℤ)
  | [] => (acc, [])
  | (x, y, w) :: rest =>
      if x == ix && y == iy then consumeW ix iy (acc + w) rest
      else (acc, (x, y, w) :: rest)

def checkPotRow (ix : ℕ) (aVal : ℤ) : ℕ → ℤ → List (ℕ × ℕ × ℤ) → List ℤ → List ℤ →
    Option (List ℤ × List (ℕ × ℕ × ℤ))
  | _, _, ws, [], [] => some ([], ws)
  | iy, rowRun, ws, b :: bRest, cs :: csRest =>
      let (rowRun', ws') := consumeW ix iy rowRun ws
      let cs' := cs + rowRun'
      if decide (aVal + b ≤ cs') then
        match checkPotRow ix aVal (iy + 1) rowRun' ws' bRest csRest with
        | none => none
        | some (csTail, wsOut) => some (cs' :: csTail, wsOut)
      else none
  | _, _, _, _, _ => none

def checkPotRows (potB : List ℤ) : ℕ → List ℤ → List (ℕ × ℕ × ℤ) → List ℤ → Bool
  | _, _, ws, [] => ws.isEmpty
  | ix, colSum, ws, a :: aRest =>
      match checkPotRow ix a 0 0 ws potB colSum with
      | none => false
      | some (colSum', ws') => checkPotRows potB (ix + 1) colSum' ws' aRest

def checkRatPot (B : ℕ) (p : RatPot) : Bool :=
  checkAxes B p.xs && checkAxes B p.ys &&
  (p.potA.length == p.xs.length - 1) && (p.potB.length == p.ys.length - 1) &&
  checkPotRows p.potB 0 (List.replicate p.potB.length 0) p.weights p.potA

inductive QMap where
  | empty : QMap
  | leaf (v : ℤ) : QMap
  | node (c0 c1 c2 c3 : QMap) : QMap

def QMap.wf : ℕ → QMap → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ _ _ => False
  | d + 1, .node c0 c1 c2 c3 => c0.wf d ∧ c1.wf d ∧ c2.wf d ∧ c3.wf d

def QMap.add : ℕ → ℕ → ℤ → QMap → QMap
  | 0, _, v, .empty => .leaf v
  | 0, _, v, .leaf w => .leaf (w + v)
  | 0, _, v, .node _ _ _ _ => .leaf v
  | d + 1, k, v, .empty =>
      match k % 4 with
      | 0 => .node (QMap.add d (k / 4) v .empty) .empty .empty .empty
      | 1 => .node .empty (QMap.add d (k / 4) v .empty) .empty .empty
      | 2 => .node .empty .empty (QMap.add d (k / 4) v .empty) .empty
      | _ => .node .empty .empty .empty (QMap.add d (k / 4) v .empty)
  | _ + 1, _, _, .leaf _ => .empty
  | d + 1, k, v, .node c0 c1 c2 c3 =>
      match k % 4 with
      | 0 => .node (QMap.add d (k / 4) v c0) c1 c2 c3
      | 1 => .node c0 (QMap.add d (k / 4) v c1) c2 c3
      | 2 => .node c0 c1 (QMap.add d (k / 4) v c2) c3
      | _ => .node c0 c1 c2 (QMap.add d (k / 4) v c3)

def QMap.merge : QMap → QMap → QMap
  | .empty, m => m
  | m, .empty => m
  | .leaf a, .leaf b => .leaf (a + b)
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
      .node (a0.merge b0) (a1.merge b1) (a2.merge b2) (a3.merge b3)
  | m, _ => m

def QMap.allZero : QMap → Bool
  | .empty => true
  | .leaf v => v == 0
  | .node c0 c1 c2 c3 => c0.allZero && c1.allZero && c2.allZero && c3.allZero

def QMap.eval : ℕ → (ℕ → ℝ) → QMap → ℝ
  | _, _, .empty => 0
  | 0, f, .leaf v => (v : ℝ) * f 0
  | _ + 1, _, .leaf _ => 0
  | 0, _, .node _ _ _ _ => 0
  | d + 1, f, .node c0 c1 c2 c3 =>
      QMap.eval d (fun n => f (4 * n)) c0 + QMap.eval d (fun n => f (4 * n + 1)) c1 +
      QMap.eval d (fun n => f (4 * n + 2)) c2 + QMap.eval d (fun n => f (4 * n + 3)) c3

/-- Nested 2D radix-4 map (`4^4 = 256` on `h`, holding a depth-4 `QMap` on `t < 256`):
Each coordinate occupies four levels. -/
inductive BMap2D where
  | empty : BMap2D
  | leaf (inner : QMap) : BMap2D
  | node (c0 c1 c2 c3 : BMap2D) : BMap2D

def BMap2D.wf : ℕ → BMap2D → Prop
  | _, .empty => True
  | 0, .leaf m => m.wf 4
  | _ + 1, .leaf _ => False
  | 0, .node _ _ _ _ => False
  | d + 1, .node c0 c1 c2 c3 => c0.wf d ∧ c1.wf d ∧ c2.wf d ∧ c3.wf d

def BMap2D.add : ℕ → ℕ → ℕ → ℤ → BMap2D → BMap2D
  | 0, _, t, v, .empty => .leaf (QMap.add 4 t v .empty)
  | 0, _, t, v, .leaf inner => .leaf (QMap.add 4 t v inner)
  | 0, _, t, v, .node _ _ _ _ => .leaf (QMap.add 4 t v .empty)
  | d + 1, h, t, v, .empty =>
      match h % 4 with
      | 0 => .node (BMap2D.add d (h / 4) t v .empty) .empty .empty .empty
      | 1 => .node .empty (BMap2D.add d (h / 4) t v .empty) .empty .empty
      | 2 => .node .empty .empty (BMap2D.add d (h / 4) t v .empty) .empty
      | _ => .node .empty .empty .empty (BMap2D.add d (h / 4) t v .empty)
  | _ + 1, _, _, _, .leaf _ => .empty
  | d + 1, h, t, v, .node c0 c1 c2 c3 =>
      match h % 4 with
      | 0 => .node (BMap2D.add d (h / 4) t v c0) c1 c2 c3
      | 1 => .node c0 (BMap2D.add d (h / 4) t v c1) c2 c3
      | 2 => .node c0 c1 (BMap2D.add d (h / 4) t v c2) c3
      | _ => .node c0 c1 c2 (BMap2D.add d (h / 4) t v c3)

def BMap2D.merge : BMap2D → BMap2D → BMap2D
  | .empty, m => m
  | m, .empty => m
  | .leaf a, .leaf b => .leaf (a.merge b)
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
      .node (a0.merge b0) (a1.merge b1) (a2.merge b2) (a3.merge b3)
  | m, _ => m

def BMap2D.allZero : BMap2D → Bool
  | .empty => true
  | .leaf m => m.allZero
  | .node c0 c1 c2 c3 => c0.allZero && c1.allZero && c2.allZero && c3.allZero

def BMap2D.eval : ℕ → (ℕ → ℕ → ℝ) → BMap2D → ℝ
  | _, _, .empty => 0
  | 0, g, .leaf m => QMap.eval 4 (g 0) m
  | _ + 1, _, .leaf _ => 0
  | 0, _, .node _ _ _ _ => 0
  | d + 1, g, .node c0 c1 c2 c3 =>
      BMap2D.eval d (fun h => g (4 * h)) c0 + BMap2D.eval d (fun h => g (4 * h + 1)) c1 +
      BMap2D.eval d (fun h => g (4 * h + 2)) c2 + BMap2D.eval d (fun h => g (4 * h + 3)) c3

def BMap2D.mergePairwise : List BMap2D → List BMap2D
  | a :: b :: rest => a.merge b :: BMap2D.mergePairwise rest
  | xs => xs

def BMap2D.mergeTree : ℕ → List BMap2D → BMap2D
  | 0, ms => ms.foldl BMap2D.merge .empty
  | _, [] => .empty
  | _, [m] => m
  | fuel + 1, ms => BMap2D.mergeTree fuel (BMap2D.mergePairwise ms)

def splitAcc {α : Type} : List α → List α → List α → List α × List α
  | [], l, r => (l, r)
  | [a], l, r => (a :: l, r)
  | a :: b :: rest, l, r => splitAcc rest (a :: l) (b :: r)

def BMap2D.ofBal : ℕ → List (ℕ × ℕ × ℤ) → BMap2D
  | _, [] => .empty
  | _, [(h, t, v)] => BMap2D.add 4 h t v .empty
  | 0, xs => xs.foldl (fun acc (h, t, v) => BMap2D.add 4 h t v acc) .empty
  | fuel + 1, xs =>
      let p := splitAcc xs [] []
      (BMap2D.ofBal fuel p.1).merge (BMap2D.ofBal fuel p.2)

def chunkCon2DRat (B k : ℕ) (ch : List MSCon) : BMap2D :=
  BMap2D.mergeTree 5 (ch.map fun c =>
    BMap2D.ofBal 5 (((conTerms B c).2.1.filter fun t => t.2.2.2.2.2.1 == k).map fun (_, _, hi, ti, w, _, fl) =>
      (if fl then ti else hi, if fl then hi else ti, w)))

def pot2DRat (p : RatPot) : BMap2D :=
  BMap2D.ofBal 7 (p.weights.map fun (ix, iy, w) => (p.xs.getD ix 0, p.ys.getD iy 0, -w))

def pairRatMap (B k : ℕ) (consChunks : List (List MSCon)) (p : RatPot) : BMap2D :=
  (BMap2D.mergeTree 6 (consChunks.map (chunkCon2DRat B k))).merge (pot2DRat p)

def BMap.merge : BMap → BMap → BMap
  | .empty, m => m
  | m, .empty => m
  | .leaf v1, .leaf v2 => .leaf (v1 + v2)
  | .node l1 r1, .node l2 r2 => .node (l1.merge l2) (r1.merge r2)
  | m, _ => m

def BMap.mergePairwise : List BMap → List BMap
  | a :: b :: rest => a.merge b :: BMap.mergePairwise rest
  | xs => xs

def BMap.mergeTree : ℕ → List BMap → BMap
  | 0, ms => ms.foldl BMap.merge .empty
  | _, [] => .empty
  | _, [m] => m
  | fuel + 1, ms => BMap.mergeTree fuel (BMap.mergePairwise ms)

def splitAlt {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest => let p := splitAlt rest; (a :: p.1, b :: p.2)

def BMap.ofList (d : ℕ) : ℕ → List (ℕ × ℤ) → BMap
  | 0, xs => xs.foldl (fun acc (k, v) => BMap.add d k v acc) .empty
  | _, [] => .empty
  | _, [(k, v)] => BMap.add d k v .empty
  | fuel + 1, xs =>
      let p := splitAlt xs
      (BMap.ofList d fuel p.1).merge (BMap.ofList d fuel p.2)

def chunkCon1D (B : ℕ) (ch : List MSCon) : BMap :=
  BMap.mergeTree 5 (ch.map fun c =>
    BMap.ofList 8 3 ((conTerms B c).1.map fun (_, idx, w) => (idx, w)))

def pot1DMap (p : RatPot) : BMap :=
  BMap.ofList 8 4 (pot1DTerms p)

def build1DMap (B : ℕ) (consChunks : List (List MSCon)) (pots : List RatPot) : BMap :=
  (BMap.mergeTree 6 (consChunks.map (chunkCon1D B))).merge
    (BMap.mergeTree 6 (pots.map pot1DMap))

def totalPen (B : ℕ) (consChunks : List (List MSCon)) : ℕ :=
  (consChunks.map fun ch => (ch.map fun c => (conTerms B c).2.2).sum).sum

def check1DSweepAux (D VNum : ℕ) (m1d : BMap) : ℕ → ℤ → List FFrac → Bool
  | _, _, [] => true
  | idx, tot, p :: rest =>
      decide ((VNum : ℤ) * (p.num : ℤ) ≤ 2 * (D : ℤ) * (p.den : ℤ) + tot * (p.num : ℤ)) &&
      check1DSweepAux D VNum m1d (idx + 1) (tot + BMap.get 8 idx m1d) rest

def check1DSweep (D VNum : ℕ) (bps : List FFrac) (m1d : BMap) (pen : ℕ) : Bool :=
  match bps with
  | _ :: rest => check1DSweepAux D VNum m1d 1 (BMap.get 8 0 m1d - (pen : ℤ)) rest
  | [] => false

private theorem exists_last_true : ∀ (n : ℕ) (P : ℕ → Prop),
    0 < n → P 0 → (∀ i j, i ≤ j → j < n → P j → P i) →
    ∃ ix < n, ∀ p < n, P p ↔ p ≤ ix := by
  intro n
  induction n with
  | zero => intro _ h0; omega
  | succ m ih =>
    intro P _ hP0 hmono
    by_cases hm : m = 0
    · subst hm
      refine ⟨0, by omega, fun p hp => ?_⟩
      have hp0 : p = 0 := by omega
      rw [hp0]; simp [hP0]
    · by_cases hPm : P m
      · refine ⟨m, by omega, fun p hp => ⟨fun _ => by omega, fun hle => hmono p m hle (by omega) hPm⟩⟩
      · obtain ⟨ix, hix, hiff⟩ := ih P (by omega) hP0 (fun i j hij hj => hmono i j hij (by omega))
        refine ⟨ix, by omega, fun p hp => ?_⟩
        by_cases hpm : p = m
        · subst hpm; simp only [hPm, false_iff]; omega
        · exact hiff p (by omega)

private theorem checkAxesAux_props (B : ℕ) : ∀ (prev : ℕ) (l : List ℕ),
    prev ≤ B → checkAxesAux B prev l = true →
    ((prev :: l).getD l.length 0 = B) ∧
    (∀ i j, i < j → j ≤ l.length → (prev :: l).getD i 0 < (prev :: l).getD j 0) := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ h; simp only [checkAxesAux, beq_iff_eq] at h
    exact ⟨by simp [h], fun i j hij hj => by simp at hj; omega⟩
  | cons x rest ih =>
    intro _ h
    simp only [checkAxesAux, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨hpx, hxB⟩, hrest⟩ := h
    obtain ⟨hlast, hmono⟩ := ih x hxB hrest
    refine ⟨by simpa [List.length_cons, List.getD_cons_succ] using hlast, ?_⟩
    intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        cases j' with
        | zero => simpa using hpx
        | succ j'' =>
          have hs := hmono 0 (j'' + 1) (by omega) (by simp at hj; omega)
          simp only [List.getD_cons_zero] at hs; omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact hmono i' j' (by omega) (by simp at hj; omega)

private theorem checkAxes_props {B : ℕ} {xs : List ℕ} (h : checkAxes B xs = true) :
    2 ≤ xs.length ∧ xs.getD 0 0 = 0 ∧ xs.getD (xs.length - 1) 0 = B ∧
    (∀ i j, i < j → j < xs.length → xs.getD i 0 < xs.getD j 0) ∧
    (∀ i, i < xs.length - 1 → xs.getD i 0 < B) := by
  cases xs with
  | nil => simp [checkAxes] at h
  | cons a t1 =>
    cases a with
    | succ _ => simp [checkAxes] at h
    | zero =>
      cases t1 with
      | nil => simp [checkAxes] at h
      | cons x rest =>
        simp only [checkAxes, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
        obtain ⟨⟨h0x, hxB⟩, haux⟩ := h
        obtain ⟨hlast, hmono⟩ := checkAxesAux_props B x rest hxB haux
        have hstrict : ∀ i j, i < j → j < (0 :: x :: rest).length →
            (0 :: x :: rest).getD i 0 < (0 :: x :: rest).getD j 0 := by
          intro i j hij hj
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getD_cons_zero, List.getD_cons_succ]
              cases j' with
              | zero => simpa using h0x
              | succ j'' =>
                have hs := hmono 0 (j'' + 1) (by omega) (by simp at hj; omega)
                simp only [List.getD_cons_zero] at hs; omega
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getD_cons_succ]
              exact hmono i' j' (by omega) (by simp at hj; omega)
        have hlast' : (0 :: x :: rest).getD ((0 :: x :: rest).length - 1) 0 = B := by
          simpa [List.length_cons, List.getD_cons_succ] using hlast
        refine ⟨by simp, rfl, hlast', hstrict, ?_⟩
        intro i hi
        have := hstrict i ((0 :: x :: rest).length - 1) hi (by simp)
        omega

private theorem diff1DTerms_zero : ∀ (xs : List ℕ) (potA : List ℤ) (g : ℕ → ℝ),
    xs.length = potA.length + 1 →
    (∀ p, 1 ≤ p → p < potA.length → g (xs.getD p 0) = 0) →
    ((diff1DTerms xs potA).map fun (idx, w) => (w : ℝ) * g idx).sum = 0 := by
  intro xs potA g
  induction potA generalizing xs with
  | nil => intro _ _; cases xs <;> simp [diff1DTerms]
  | cons a0 rest ih =>
    intro hlen hzero
    cases rest with
    | nil => cases xs <;> simp [diff1DTerms]
    | cons a1 rest' =>
      cases xs with
      | nil => simp at hlen
      | cons x0 xrest =>
        cases xrest with
        | nil => simp at hlen
        | cons x1 xrest' =>
          simp only [diff1DTerms, List.map_cons, List.sum_cons]
          have h1 : g x1 = 0 := by simpa using hzero 1 le_rfl (by simp)
          have hrest_z : ((diff1DTerms (x1 :: xrest') (a1 :: rest')).map fun (idx, w) => (w : ℝ) * g idx).sum = 0 := by
            apply ih (x1 :: xrest') (by simp at hlen ⊢; omega)
            intro p hp1 hp2
            simpa [List.getD_cons_succ] using hzero (p + 1) (by omega) (by simp at hp2 ⊢; omega)
          rw [h1, hrest_z]; ring

private theorem diff1DTerms_eval : ∀ (potA : List ℤ) (xs : List ℕ) (g : ℕ → ℝ) (ix : ℕ),
    xs.length = potA.length + 1 → ix < potA.length →
    (∀ p < potA.length, g (xs.getD p 0) = if p ≤ ix then 1 else 0) →
    (potA.headD 0 : ℝ) + ((diff1DTerms xs potA).map fun (idx, w) => (w : ℝ) * g idx).sum =
      (potA.getD ix 0 : ℝ) := by
  intro potA
  induction potA with
  | nil => intro _ _ _ _ hix; simp at hix
  | cons a0 rest ih =>
    intro xs g ix hlen hix hg
    cases rest with
    | nil =>
      have hix0 : ix = 0 := by simp at hix; omega
      subst hix0
      cases xs <;> simp [diff1DTerms]
    | cons a1 rest' =>
      cases xs with
      | nil => simp at hlen
      | cons x0 xrest =>
        cases xrest with
        | nil => simp at hlen
        | cons x1 xrest' =>
          cases ix with
          | zero =>
            have hz : ((diff1DTerms (x0 :: x1 :: xrest') (a0 :: a1 :: rest')).map fun (idx, w) => (w : ℝ) * g idx).sum = 0 := by
              apply diff1DTerms_zero _ _ _ hlen
              intro p hp1 hp2
              have hgp := hg p hp2
              have hnot : ¬ (p ≤ 0) := by omega
              simpa [hnot] using hgp
            simp [hz]
          | succ ix' =>
            simp only [diff1DTerms, List.map_cons, List.sum_cons, List.headD_cons, List.getD_cons_succ]
            have hg1 : g x1 = 1 := by
              have := hg 1 (by simp)
              simpa using this
            have hrec := ih (x1 :: xrest') g ix' (by simp at hlen ⊢; omega) (by simp at hix ⊢; omega) (by
              intro p hp
              have := hg (p + 1) (by simp at hp ⊢; omega)
              simpa [List.getD_cons_succ] using this)
            simp only [List.headD_cons] at hrec
            rw [hg1]; push_cast; linarith

private theorem diff1DTerms_idx_lt : ∀ (B : ℕ) (xs : List ℕ) (potA : List ℤ),
    xs.length = potA.length + 1 →
    (∀ i < xs.length - 1, xs.getD i 0 < B) →
    ∀ t ∈ diff1DTerms xs potA, t.1 < B := by
  intro B xs potA
  induction potA generalizing xs with
  | nil => intro _ _ t ht; cases xs <;> simp [diff1DTerms] at ht
  | cons a0 rest ih =>
    intro hlen hlt t ht
    cases rest with
    | nil => cases xs <;> simp [diff1DTerms] at ht
    | cons a1 rest' =>
      cases xs with
      | nil => simp at hlen
      | cons x0 xrest =>
        cases xrest with
        | nil => simp at hlen
        | cons x1 xrest' =>
          simp only [diff1DTerms, List.mem_cons] at ht
          rcases ht with rfl | hmem
          · simpa using hlt 1 (by simp at hlen ⊢; omega)
          · exact ih (x1 :: xrest') (by simp at hlen ⊢; omega)
              (fun i hi => by simpa [List.getD_cons_succ] using hlt (i + 1) (by simp at hi ⊢; omega))
              t hmem

private def sumW (ws : List (ℕ × ℕ × ℤ)) : ℤ :=
  (ws.map fun (_, _, w) => w).sum

private theorem sumW_append (a b : List (ℕ × ℕ × ℤ)) : sumW (a ++ b) = sumW a + sumW b := by
  simp [sumW, List.map_append, List.sum_append]

private theorem consumeW_spec (ix iy : ℕ) : ∀ (acc : ℤ) (ws : List (ℕ × ℕ × ℤ)),
    let res := consumeW ix iy acc ws
    ∃ eaten, ws = eaten ++ res.2 ∧ (∀ e ∈ eaten, e.1 = ix ∧ e.2.1 = iy) ∧ res.1 = acc + sumW eaten := by
  intro acc ws
  induction ws generalizing acc with
  | nil => exact ⟨[], by simp [consumeW, sumW]⟩
  | cons e rest ih =>
    rcases e with ⟨x, y, w⟩
    dsimp only [consumeW]
    split_ifs with hxy
    · simp only [Bool.and_eq_true, beq_iff_eq] at hxy
      obtain ⟨eaten, hsplit, hmem, hacc⟩ := ih (acc + w)
      refine ⟨(x, y, w) :: eaten, by simpa using hsplit, ?_, ?_⟩
      · intro e' he'; rcases List.mem_cons.mp he' with rfl | h'; exact hxy; exact hmem e' h'
      · simp only [sumW, List.map_cons, List.sum_cons] at hacc ⊢; linarith
    · exact ⟨[], by simp [sumW]⟩

private theorem checkPotRow_spec (ix : ℕ) (aVal : ℤ) :
    ∀ (potB colSum : List ℤ) (iy : ℕ) (rowRun : ℤ) (ws : List (ℕ × ℕ × ℤ)) (colSum' : List ℤ) (ws' : List (ℕ × ℕ × ℤ)),
    colSum.length = potB.length →
    checkPotRow ix aVal iy rowRun ws potB colSum = some (colSum', ws') →
    ∃ eaten, ws = eaten ++ ws' ∧
      (∀ e ∈ eaten, e.1 = ix ∧ iy ≤ e.2.1 ∧ e.2.1 < iy + potB.length) ∧
      colSum'.length = potB.length ∧
      (∀ j < potB.length,
        colSum'.getD j 0 = colSum.getD j 0 + rowRun + sumW (eaten.filter fun e => decide (e.2.1 ≤ iy + j)) ∧
        aVal + potB.getD j 0 ≤ colSum'.getD j 0) := by
  intro potB
  induction potB with
  | nil =>
    intro colSum iy rowRun ws colSum' ws' hlen hok
    cases colSum with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [checkPotRow, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨[], by simp, by simp, rfl, fun j hj => by simp at hj⟩
  | cons b bRest ih =>
    intro colSum iy rowRun ws colSum' ws' hlen hok
    cases colSum with
    | nil => simp at hlen
    | cons cs csRest =>
      simp only [checkPotRow] at hok
      set res := consumeW ix iy rowRun ws
      have hcw := consumeW_spec ix iy rowRun ws
      dsimp only at hcw
      obtain ⟨eaten0, hsp0, hmem0, hacc0⟩ := hcw
      cases hdec : decide (aVal + b ≤ res.1 + cs)
      · rw [show cs + res.1 = res.1 + cs by ring] at hok; rw [hdec] at hok; simp at hok
      · rw [show cs + res.1 = res.1 + cs by ring] at hok; rw [hdec] at hok
        have hle : aVal + b ≤ cs + res.1 := by
          have := of_decide_eq_true hdec; linarith
        simp only [↓reduceIte] at hok
        cases hrec : checkPotRow ix aVal (iy + 1) res.1 res.2 bRest csRest with
        | none => rw [hrec] at hok; simp at hok
        | some p =>
          rcases p with ⟨csTail, wsOut⟩
          rw [hrec] at hok
          simp only [Option.some.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          obtain ⟨eaten1, hsp1, hmem1, hlen1, hcol1⟩ := ih csRest (iy + 1) res.1 res.2 csTail wsOut
            (by simp at hlen; omega) hrec
          refine ⟨eaten0 ++ eaten1, by rw [hsp0, hsp1, List.append_assoc], ?_, by simp [hlen1], ?_⟩
          · intro e he; rcases List.mem_append.mp he with h0 | h1
            · obtain ⟨hx, hy⟩ := hmem0 e h0; exact ⟨hx, by omega, by simp; omega⟩
            · obtain ⟨hx, hy1, hy2⟩ := hmem1 e h1; exact ⟨hx, by omega, by simp; omega⟩
          · intro j hj
            cases j with
            | zero =>
              have hf0 : eaten0.filter (fun e => decide (e.2.1 ≤ iy + 0)) = eaten0 := by
                apply List.filter_eq_self.mpr; intro e he
                have := (hmem0 e he).2; simp only [decide_eq_true_eq]; omega
              have hf1 : eaten1.filter (fun e => decide (e.2.1 ≤ iy + 0)) = [] := by
                apply List.filter_eq_nil_iff.mpr; intro e he
                have := (hmem1 e he).2.1; simp only [decide_eq_true_eq]; omega
              simp only [List.getD_cons_zero, List.filter_append, hf0, hf1, List.append_nil]
              refine ⟨by linarith, by linarith⟩
            | succ j' =>
              have hj' : j' < bRest.length := by simp at hj; omega
              obtain ⟨heq', hle'⟩ := hcol1 j' hj'
              have hf0 : eaten0.filter (fun e => decide (e.2.1 ≤ iy + (j' + 1))) = eaten0 := by
                apply List.filter_eq_self.mpr; intro e he
                have := (hmem0 e he).2; simp only [decide_eq_true_eq]; omega
              have hfeq : eaten1.filter (fun e => decide (e.2.1 ≤ iy + (j' + 1))) =
                  eaten1.filter (fun e => decide (e.2.1 ≤ iy + 1 + j')) := by
                congr 1; ext e; simp only [decide_eq_decide]; omega
              simp only [List.getD_cons_succ, List.filter_append, hf0, hfeq, sumW_append]
              refine ⟨by linarith, hle'⟩

private theorem checkPotRows_spec (potB : List ℤ) :
    ∀ (potA : List ℤ) (ix : ℕ) (colSum : List ℤ) (ws : List (ℕ × ℕ × ℤ)),
    colSum.length = potB.length →
    checkPotRows potB ix colSum ws potA = true →
    (∀ e ∈ ws, ix ≤ e.1 ∧ e.1 < ix + potA.length ∧ e.2.1 < potB.length) ∧
    (∀ i < potA.length, ∀ j < potB.length,
      potA.getD i 0 + potB.getD j 0 ≤
        colSum.getD j 0 + sumW (ws.filter fun e => decide (e.1 ≤ ix + i ∧ e.2.1 ≤ j))) := by
  intro potA
  induction potA with
  | nil =>
    intro ix colSum ws _ hok
    simp only [checkPotRows, List.isEmpty_iff] at hok
    subst hok
    exact ⟨by simp, fun i hi => by simp at hi⟩
  | cons a aRest ih =>
    intro ix colSum ws hlen hok
    simp only [checkPotRows] at hok
    cases hrow : checkPotRow ix a 0 0 ws potB colSum with
    | none => rw [hrow] at hok; simp at hok
    | some p =>
      rcases p with ⟨colSum', ws'⟩
      rw [hrow] at hok
      obtain ⟨eaten, hsp, hmem_e, hlen', hcol'⟩ := checkPotRow_spec ix a potB colSum 0 0 ws colSum' ws' hlen hrow
      obtain ⟨hmem_w, hrows'⟩ := ih (ix + 1) colSum' ws' hlen' hok
      refine ⟨?_, ?_⟩
      · intro e he; rw [hsp] at he; rcases List.mem_append.mp he with h0 | h1
        · obtain ⟨hx, _, hy⟩ := hmem_e e h0; exact ⟨by omega, by simp; omega, by omega⟩
        · obtain ⟨hx1, hx2, hy⟩ := hmem_w e h1; exact ⟨by omega, by simp; omega, hy⟩
      · intro i hi j hj
        obtain ⟨hcs_eq, ha_le⟩ := hcol' j hj
        rw [hsp, List.filter_append, sumW_append]
        cases i with
        | zero =>
          have hf_e : eaten.filter (fun e => decide (e.1 ≤ ix ∧ e.2.1 ≤ j)) =
              eaten.filter (fun e => decide (e.2.1 ≤ 0 + j)) := by
            apply List.filter_congr; intro e he
            have hx := (hmem_e e he).1
            simp only [decide_eq_decide]; omega
          have hf_w : ws'.filter (fun e => decide (e.1 ≤ ix ∧ e.2.1 ≤ j)) = [] := by
            apply List.filter_eq_nil_iff.mpr; intro e he
            have hx := (hmem_w e he).1
            simp only [decide_eq_true_eq]; omega
          simp only [List.getD_cons_zero, Nat.add_zero]
          rw [hf_e, hf_w]
          simp only [sumW, List.map_nil, List.sum_nil, add_zero] at hcs_eq ⊢
          linarith
        | succ i' =>
          have hf_e : eaten.filter (fun e => decide (e.1 ≤ ix + (i' + 1) ∧ e.2.1 ≤ j)) =
              eaten.filter (fun e => decide (e.2.1 ≤ 0 + j)) := by
            apply List.filter_congr; intro e he
            have hx := (hmem_e e he).1
            simp only [decide_eq_decide]; omega
          have hf_w : ws'.filter (fun e => decide (e.1 ≤ ix + (i' + 1) ∧ e.2.1 ≤ j)) =
              ws'.filter (fun e => decide (e.1 ≤ ix + 1 + i' ∧ e.2.1 ≤ j)) := by
            congr 1; ext e; simp only [decide_eq_decide]; omega
          have hrec := hrows' i' (by simp at hi; omega) j hj
          simp only [List.getD_cons_succ, hf_e, hf_w]
          linarith

private theorem checkRatPot_weights_ok {B : ℕ} {p : RatPot} (hp : checkRatPot B p = true) :
    (∀ e ∈ p.weights, e.1 < p.xs.length - 1 ∧ e.2.1 < p.ys.length - 1 ∧
      p.xs.getD e.1 0 < B ∧ p.ys.getD e.2.1 0 < B) ∧
    (∀ t ∈ pot1DTerms p, t.1 < B) := by
  unfold checkRatPot at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨hxs, hys⟩, hAlen⟩, hBlen⟩, hrows⟩ := hp
  obtain ⟨hxs2, _, _, _, hxs_lt⟩ := checkAxes_props hxs
  obtain ⟨hys2, _, _, _, hys_lt⟩ := checkAxes_props hys
  obtain ⟨hmem, _⟩ := checkPotRows_spec p.potB p.potA 0 (List.replicate p.potB.length 0) p.weights
    (by simp) hrows
  refine ⟨fun e he => ?_, fun t ht => ?_⟩
  · obtain ⟨_, h1, h2⟩ := hmem e he
    have hx : e.1 < p.xs.length - 1 := by omega
    have hy : e.2.1 < p.ys.length - 1 := by omega
    exact ⟨hx, hy, hxs_lt e.1 hx, hys_lt e.2.1 hy⟩
  · simp only [pot1DTerms, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · have := hxs_lt 0 (by omega); simp at this ⊢; omega
    · exact diff1DTerms_idx_lt B p.xs p.potA (by omega) hxs_lt t hA
    · exact diff1DTerms_idx_lt B p.ys p.potB (by omega) hys_lt t hB

private theorem checkRatPot_pointwise (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (p : RatPot) (hp : checkRatPot (bps.length - 1) p = true) (z1 z2 : ℤ) :
    (((pot1DTerms p).headD (0, 0)).2 : ℝ) +
      ((diff1DTerms p.xs p.potA).map fun (idx, w) => (w : ℝ) * indGt f bps lam idx z1).sum +
      ((diff1DTerms p.ys p.potB).map fun (idx, w) => (w : ℝ) * indGt f bps lam idx z2).sum ≤
    (p.weights.map fun (ix, iy, w) =>
      (w : ℝ) * indGt f bps lam (p.xs.getD ix 0) z1 * indGt f bps lam (p.ys.getD iy 0) z2).sum := by
  set B := bps.length - 1
  unfold checkRatPot at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨hxs, hys⟩, hAlen⟩, hBlen⟩, hrows⟩ := hp
  obtain ⟨hxs2, hxs0, _, hxs_mono, hxs_lt⟩ := checkAxes_props hxs
  obtain ⟨hys2, hys0, _, hys_mono, hys_lt⟩ := checkAxes_props hys
  obtain ⟨hmem_w, hineq⟩ := checkPotRows_spec p.potB p.potA 0 (List.replicate p.potB.length 0) p.weights
    (by simp) hrows
  have hbin : ∀ (ax : List ℕ) (hax : checkAxes B ax = true) (z : ℤ),
      ∃ idx < ax.length - 1, ∀ q < ax.length - 1,
        indGt f bps lam (ax.getD q 0) z = if q ≤ idx then 1 else 0 := by
    intro ax hax z
    obtain ⟨hax2, hax0, _, hax_mono, hax_lt⟩ := checkAxes_props hax
    have hind01 : ∀ i, indGt f bps lam i z = 0 ∨ indGt f bps lam i z = 1 := by
      intro i; unfold indGt; split_ifs <;> simp
    obtain ⟨idx, hidx, hiff⟩ := exists_last_true (ax.length - 1)
      (fun q => indGt f bps lam (ax.getD q 0) z = 1) (by omega)
      (by rw [hax0, indGt_zero])
      (fun i j hij hj h1 => by
        have hle_ax : ax.getD i 0 ≤ ax.getD j 0 := by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hax_mono i j hlt (by omega))
        have hant := indGt_antitone f hbps hlam1 hlam_top hle_ax (le_of_lt (hax_lt j hj)) z
        rcases hind01 (ax.getD i 0) with h0 | h1' <;> linarith)
    refine ⟨idx, hidx, fun q hq => ?_⟩
    split_ifs with hle
    · exact (hiff q hq).mpr hle
    · rcases hind01 (ax.getD q 0) with h0 | h1
      · exact h0
      · exact False.elim (hle ((hiff q hq).mp h1))
  obtain ⟨ix, hix, hx_ind⟩ := hbin p.xs hxs z1
  obtain ⟨iy, hiy, hy_ind⟩ := hbin p.ys hys z2
  have hA_eq := diff1DTerms_eval p.potA p.xs (fun k => indGt f bps lam k z1) ix
    (by omega) (by omega) (fun q hq => hx_ind q (by omega))
  have hB_eq := diff1DTerms_eval p.potB p.ys (fun k => indGt f bps lam k z2) iy
    (by omega) (by omega) (fun q hq => hy_ind q (by omega))
  have hW_eq : (p.weights.map fun (x, y, w) =>
      (w : ℝ) * indGt f bps lam (p.xs.getD x 0) z1 * indGt f bps lam (p.ys.getD y 0) z2).sum =
      ((sumW (p.weights.filter fun e => decide (e.1 ≤ 0 + ix ∧ e.2.1 ≤ iy)) : ℤ) : ℝ) := by
    have haux : ∀ (ws : List (ℕ × ℕ × ℤ)),
        (∀ e ∈ ws, e.1 < p.xs.length - 1 ∧ e.2.1 < p.ys.length - 1) →
        (ws.map fun (x, y, w) =>
          (w : ℝ) * indGt f bps lam (p.xs.getD x 0) z1 * indGt f bps lam (p.ys.getD y 0) z2).sum =
        ((sumW (ws.filter fun e => decide (e.1 ≤ 0 + ix ∧ e.2.1 ≤ iy)) : ℤ) : ℝ) := by
      intro ws; induction ws with
      | nil => intro _; simp [sumW]
      | cons e rest ih =>
        intro hws
        rcases e with ⟨x, y, w⟩
        have he := hws (x, y, w) (by simp)
        have hrec := ih (fun e' he' => hws e' (by simp [he']))
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hx_ind x he.1, hy_ind y he.2, Nat.zero_add]
        simp only [Nat.zero_add] at hrec
        by_cases hx : x ≤ ix <;> by_cases hy : y ≤ iy
        · have hd : decide (x ≤ ix ∧ y ≤ iy) = true := decide_eq_true ⟨hx, hy⟩
          rw [hd]
          simp only [hx, hy, ↓reduceIte, sumW, List.map_cons, List.sum_cons, Int.cast_add]
          unfold sumW at hrec
          linarith
        · have hd : decide (x ≤ ix ∧ y ≤ iy) = false := decide_eq_false (by omega)
          rw [hd]
          simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]
          linarith
        · have hd : decide (x ≤ ix ∧ y ≤ iy) = false := decide_eq_false (by omega)
          rw [hd]
          simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]
          linarith
        · have hd : decide (x ≤ ix ∧ y ≤ iy) = false := decide_eq_false (by omega)
          rw [hd]
          simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]
          linarith
    exact haux p.weights (fun e he => by obtain ⟨_, h1, h2⟩ := hmem_w e he; exact ⟨by omega, by omega⟩)
  have hcell := hineq ix (by omega) iy (by omega)
  have hrep0 : (List.replicate p.potB.length (0 : ℤ)).getD iy 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  rw [hrep0, zero_add] at hcell
  have hcell_r : (p.potA.getD ix 0 : ℝ) + (p.potB.getD iy 0 : ℝ) ≤
      ((sumW (p.weights.filter fun e => decide (e.1 ≤ 0 + ix ∧ e.2.1 ≤ iy)) : ℤ) : ℝ) := by
    exact_mod_cast hcell
  rw [hW_eq]
  simp only [pot1DTerms, List.headD_cons, Int.cast_add]
  linarith

private theorem checkRatPot_gridAvg (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    {rats : List MGRat} (hrats : checkRats rats = true)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (ms : List ℕ) (hms : ∀ j : Fin ms.length, 0 < ms[j])
    (E : ℕ) (hE : 1 ≤ E)
    (hms_rats : ∀ rg ∈ rats, rg.a ≠ 0 → 0 < rg.b →
      (∃ j : Fin ms.length, ms[j] = rg.a.natAbs) ∧ (∃ j : Fin ms.length, ms[j] = rg.b))
    (k : ℕ) (hk : k < rats.length) (p : RatPot) (hp : checkRatPot (bps.length - 1) p = true) :
    let L : ℕ := ∏ j : Fin ms.length, (ms[j]) ^ E
    ∃ C_p : ℝ, ∀ N : ℕ,
      ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum ≤
      (p.weights.map fun (ix, iy, w) =>
        (w : ℝ) * canonPairAvg f bps rats lam ms E L N k (p.xs.getD ix 0) (p.ys.getD iy 0)).sum + C_p := by
  intro L
  have hLpos : 1 ≤ L := Finset.prod_pos (fun j _ => Nat.pow_pos (hms j))
  cases hrat : rats[k]? with
  | none => exact False.elim ((List.getElem?_eq_none_iff.mp hrat).not_gt hk)
  | some rg =>
    have hrg_mem : rg ∈ rats := List.mem_of_getElem? hrat
    have hrg_ok := (List.all_eq_true.mp hrats) rg hrg_mem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at hrg_ok
    obtain ⟨hrga0, hrgb0⟩ := hrg_ok
    obtain ⟨⟨ja, hja⟩, ⟨jb, hjb⟩⟩ := hms_rats rg hrg_mem hrga0 hrgb0
    have hrgb_ne : (rg.b : ℤ) ≠ 0 := by omega
    set C_p : ℝ := (((diff1DTerms p.xs p.potA).map fun (_, w) => (w.natAbs : ℝ) * (3 * (L : ℝ))).sum) +
                   (((diff1DTerms p.ys p.potB).map fun (_, w) => (w.natAbs : ℝ) * (3 * (L : ℝ))).sum)
    refine ⟨C_p, fun N => ?_⟩
    have hmono := GridAvg_mono ms E L N (fun r t =>
        ((pot1DTerms p).headD (0, 0)).2 +
        ((diff1DTerms p.xs p.potA).map fun (idx, w) => (w : ℝ) * indGt f bps lam idx (r + (rg.b : ℤ) * t)).sum +
        ((diff1DTerms p.ys p.potB).map fun (idx, w) => (w : ℝ) * indGt f bps lam idx (r + rg.a * t)).sum)
      (fun r t =>
        (p.weights.map fun (ix, iy, w) =>
          (w : ℝ) * indGt f bps lam (p.xs.getD ix 0) (r + (rg.b : ℤ) * t) *
            indGt f bps lam (p.ys.getD iy 0) (r + rg.a * t)).sum)
      (fun r t => checkRatPot_pointwise f hbps hlam1 hlam_top p hp (r + (rg.b : ℤ) * t) (r + rg.a * t))
    -- Expand RHS `GridAvg`
    have hrhs_eq : GridAvg ms E L N (fun r t =>
        (p.weights.map fun (ix, iy, w) =>
          (w : ℝ) * indGt f bps lam (p.xs.getD ix 0) (r + (rg.b : ℤ) * t) *
            indGt f bps lam (p.ys.getD iy 0) (r + rg.a * t)).sum) =
        (p.weights.map fun (ix, iy, w) =>
          (w : ℝ) * canonPairAvg f bps rats lam ms E L N k (p.xs.getD ix 0) (p.ys.getD iy 0)).sum := by
      rw [GridAvg_list_sum]
      congr 1; apply List.map_congr_left; rintro ⟨ix, iy, w⟩ _
      unfold canonPairAvg; rw [hrat]
      have : (fun r t => (w : ℝ) * indGt f bps lam (p.xs.getD ix 0) (r + (rg.b : ℤ) * t) *
          indGt f bps lam (p.ys.getD iy 0) (r + rg.a * t)) =
          (fun r t => (w : ℝ) * (indGt f bps lam (p.xs.getD ix 0) (r + (rg.b : ℤ) * t) *
            indGt f bps lam (p.ys.getD iy 0) (r + rg.a * t))) := by ext r t; ring
      rw [this, GridAvg_const_mul]
    -- Expand LHS `GridAvg` and shift to `marg1D`
    have hlhs_eq : GridAvg ms E L N (fun r t =>
        ((pot1DTerms p).headD (0, 0)).2 +
        ((diff1DTerms p.xs p.potA).map fun (idx, w) => (w : ℝ) * indGt f bps lam idx (r + (rg.b : ℤ) * t)).sum +
        ((diff1DTerms p.ys p.potB).map fun (idx, w) => (w : ℝ) * indGt f bps lam idx (r + rg.a * t)).sum) =
        (((pot1DTerms p).headD (0, 0)).2 : ℝ) * marg1D f bps lam N 0 +
        ((diff1DTerms p.xs p.potA).map fun (idx, w) =>
          (w : ℝ) * GridAvg ms E L N (fun r t => indGt f bps lam idx (r + (rg.b : ℤ) * t))).sum +
        ((diff1DTerms p.ys p.potB).map fun (idx, w) =>
          (w : ℝ) * GridAvg ms E L N (fun r t => indGt f bps lam idx (r + rg.a * t))).sum := by
      rw [GridAvg_add, GridAvg_add, GridAvg_const ms E L N hE hLpos]
      have hm0 : marg1D f bps lam N 0 = 2 * (harmonic N : ℝ) := by
        unfold marg1D; simp_rw [indGt_zero, Zbox_weight, harm_Icc_eq]
      rw [hm0]
      congr 1; congr 1
      · rw [GridAvg_list_sum]; congr 1; apply List.map_congr_left; rintro ⟨idx, w⟩ _
        exact GridAvg_const_mul ms E L N (w : ℝ) _
      · rw [GridAvg_list_sum]; congr 1; apply List.map_congr_left; rintro ⟨idx, w⟩ _
        exact GridAvg_const_mul ms E L N (w : ℝ) _
    have hshift : ∀ (lab : ℤ) (hlab : lab ≠ 0) (j : Fin ms.length) (hj : ms[j] = lab.natAbs)
        (ts : List (ℕ × ℤ)),
        (ts.map fun (idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum -
        (ts.map fun (idx, w) => (w : ℝ) * GridAvg ms E L N (fun r t => indGt f bps lam idx (r + lab * t))).sum ≤
        (ts.map fun (_, w) => (w.natAbs : ℝ) * (3 * (L : ℝ))).sum := by
      intro lab hlab j hj ts; induction ts with
      | nil => simp
      | cons t rest ih =>
        rcases t with ⟨idx, w⟩
        have hm := GridAvg_marginal ms hms E N hE lab hlab j hj (indGt f bps lam idx)
          (fun z => (indGt_bounds f bps lam idx z).1) (fun z => (indGt_bounds f bps lam idx z).2)
        have hstep : (w : ℝ) * marg1D f bps lam N idx -
            (w : ℝ) * GridAvg ms E L N (fun r t => indGt f bps lam idx (r + lab * t)) ≤
            (w.natAbs : ℝ) * (3 * (L : ℝ)) := by
          have heq : (w : ℝ) * marg1D f bps lam N idx -
              (w : ℝ) * GridAvg ms E L N (fun r t => indGt f bps lam idx (r + lab * t)) =
              -(w : ℝ) * (GridAvg ms E L N (fun r t => indGt f bps lam idx (r + lab * t)) - marg1D f bps lam N idx) := by ring
          have habs : |-(w : ℝ) * (GridAvg ms E L N (fun r t => indGt f bps lam idx (r + lab * t)) - marg1D f bps lam N idx)| ≤
              (w.natAbs : ℝ) * (3 * (L : ℝ)) := by
            rw [abs_mul, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
          have := le_trans (le_abs_self _) habs; rwa [← heq] at this
        simp only [List.map_cons, List.sum_cons]; linarith
    have hsA := hshift (rg.b : ℤ) hrgb_ne jb (by simpa [Int.natAbs_natCast] using hjb) (diff1DTerms p.xs p.potA)
    have hsB := hshift rg.a hrga0 ja hja (diff1DTerms p.ys p.potB)
    have hpot_split : ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum =
        (((pot1DTerms p).headD (0, 0)).2 : ℝ) * marg1D f bps lam N 0 +
        ((diff1DTerms p.xs p.potA).map fun (idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum +
        ((diff1DTerms p.ys p.potB).map fun (idx, w) => (w : ℝ) * marg1D f bps lam N idx).sum := by
      simp only [pot1DTerms, List.headD_cons, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      ring
    rw [hpot_split]; rw [hlhs_eq, hrhs_eq] at hmono
    dsimp only [C_p]; linarith

private theorem QMap.wf_empty (d : ℕ) : QMap.wf d .empty := by cases d <;> trivial

private theorem QMap.wf_add (d k : ℕ) (v : ℤ) : ∀ (m : QMap), m.wf d → (QMap.add d k v m).wf d := by
  induction d generalizing k with
  | zero => intro m _; cases m <;> simp [QMap.add, QMap.wf]
  | succ d ih =>
    intro m hm
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    cases m with
    | empty =>
      rcases h4 with h | h | h | h <;>
        simp [QMap.add, h, QMap.wf, QMap.wf_empty d, ih (k / 4) .empty (QMap.wf_empty d)]
    | leaf _ => exact False.elim hm
    | node c0 c1 c2 c3 =>
      rcases h4 with h | h | h | h <;>
        simp [QMap.add, h, QMap.wf, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
          ih (k / 4) c0 hm.1, ih (k / 4) c1 hm.2.1, ih (k / 4) c2 hm.2.2.1, ih (k / 4) c3 hm.2.2.2]

private theorem QMap.wf_merge : ∀ (d : ℕ) (m1 m2 : QMap), m1.wf d → m2.wf d → (m1.merge m2).wf d := by
  intro d; induction d with
  | zero => intro m1 m2 h1 h2; cases m1 <;> cases m2 <;> simp [QMap.merge, QMap.wf] at h1 h2 ⊢
  | succ d ih =>
    intro m1 m2 h1 h2
    cases m1 with
    | empty => simpa [QMap.merge] using h2
    | leaf _ => exact False.elim h1
    | node a0 a1 a2 a3 =>
      cases m2 with
      | empty => simpa [QMap.merge] using h1
      | leaf _ => exact False.elim h2
      | node b0 b1 b2 b3 =>
        exact ⟨ih a0 b0 h1.1 h2.1, ih a1 b1 h1.2.1 h2.2.1,
               ih a2 b2 h1.2.2.1 h2.2.2.1, ih a3 b3 h1.2.2.2 h2.2.2.2⟩

private theorem QMap.eval_allZero (d : ℕ) (f : ℕ → ℝ) :
    ∀ (m : QMap), m.allZero = true → QMap.eval d f m = 0 := by
  induction d generalizing f with
  | zero =>
    intro m hz; cases m with
    | empty => rfl
    | leaf v => simp only [QMap.allZero, beq_iff_eq] at hz; simp [QMap.eval, hz]
    | node _ _ _ _ => rfl
  | succ d ih =>
    intro m hz; cases m with
    | empty => rfl
    | leaf _ => rfl
    | node c0 c1 c2 c3 =>
      simp only [QMap.allZero, Bool.and_eq_true] at hz
      simp [QMap.eval, ih (fun n => f (4 * n)) c0 hz.1.1.1, ih (fun n => f (4 * n + 1)) c1 hz.1.1.2,
            ih (fun n => f (4 * n + 2)) c2 hz.1.2, ih (fun n => f (4 * n + 3)) c3 hz.2]

private theorem QMap.eval_merge : ∀ (d : ℕ) (f : ℕ → ℝ) (m1 m2 : QMap),
    m1.wf d → m2.wf d → QMap.eval d f (m1.merge m2) = QMap.eval d f m1 + QMap.eval d f m2 := by
  intro d; induction d with
  | zero =>
    intro f m1 m2 h1 h2
    cases m1 <;> cases m2 <;> simp [QMap.merge, QMap.eval, QMap.wf] at h1 h2 ⊢; ring
  | succ d ih =>
    intro f m1 m2 h1 h2
    cases m1 with
    | empty => simp [QMap.merge, QMap.eval]
    | leaf _ => exact False.elim h1
    | node a0 a1 a2 a3 =>
      cases m2 with
      | empty => simp [QMap.merge, QMap.eval]
      | leaf _ => exact False.elim h2
      | node b0 b1 b2 b3 =>
        simp only [QMap.merge, QMap.eval]
        rw [ih (fun n => f (4 * n)) a0 b0 h1.1 h2.1, ih (fun n => f (4 * n + 1)) a1 b1 h1.2.1 h2.2.1,
            ih (fun n => f (4 * n + 2)) a2 b2 h1.2.2.1 h2.2.2.1, ih (fun n => f (4 * n + 3)) a3 b3 h1.2.2.2 h2.2.2.2]
        ring

private theorem QMap.eval_add (d k : ℕ) (v : ℤ) (f : ℕ → ℝ) (hk : k < 4 ^ d) :
    ∀ (m : QMap), m.wf d → QMap.eval d f (QMap.add d k v m) = QMap.eval d f m + (v : ℝ) * f k := by
  induction d generalizing k f with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; intro m _; cases m <;> simp [QMap.add, QMap.eval]; ring
  | succ d ih =>
    intro m hm
    have hkd : k / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
      omega
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    cases m with
    | empty =>
      rcases h4 with h | h | h | h
      · have heq : 4 * (k / 4) = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n)) hkd .empty (QMap.wf_empty d)]; simp [QMap.eval, heq]
      · have heq : 4 * (k / 4) + 1 = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n + 1)) hkd .empty (QMap.wf_empty d)]; simp [QMap.eval, heq]
      · have heq : 4 * (k / 4) + 2 = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n + 2)) hkd .empty (QMap.wf_empty d)]; simp [QMap.eval, heq]
      · have heq : 4 * (k / 4) + 3 = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n + 3)) hkd .empty (QMap.wf_empty d)]; simp [QMap.eval, heq]
    | leaf _ => exact False.elim hm
    | node c0 c1 c2 c3 =>
      rcases h4 with h | h | h | h
      · have heq : 4 * (k / 4) = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n)) hkd c0 hm.1, heq]; ring
      · have heq : 4 * (k / 4) + 1 = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n + 1)) hkd c1 hm.2.1, heq]; ring
      · have heq : 4 * (k / 4) + 2 = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n + 2)) hkd c2 hm.2.2.1, heq]; ring
      · have heq : 4 * (k / 4) + 3 = k := by omega
        simp only [QMap.add, h, QMap.eval]
        rw [ih (k / 4) (fun n => f (4 * n + 3)) hkd c3 hm.2.2.2, heq]; ring

private theorem BMap2D.wf_empty (d : ℕ) : BMap2D.wf d .empty := by cases d <;> trivial

private theorem BMap2D.wf_add (d h t : ℕ) (v : ℤ) :
    ∀ (m : BMap2D), m.wf d → (BMap2D.add d h t v m).wf d := by
  induction d generalizing h with
  | zero =>
    intro m hm; cases m with
    | empty => exact QMap.wf_add 4 t v .empty (QMap.wf_empty 4)
    | leaf inner => exact QMap.wf_add 4 t v inner hm
    | node _ _ _ _ => exact QMap.wf_add 4 t v .empty (QMap.wf_empty 4)
  | succ d ih =>
    intro m hm
    have h4 : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
    cases m with
    | empty =>
      rcases h4 with hr | hr | hr | hr <;>
        simp [BMap2D.add, hr, BMap2D.wf, BMap2D.wf_empty d, ih (h / 4) .empty (BMap2D.wf_empty d)]
    | leaf _ => exact False.elim hm
    | node c0 c1 c2 c3 =>
      rcases h4 with hr | hr | hr | hr <;>
        simp [BMap2D.add, hr, BMap2D.wf, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
          ih (h / 4) c0 hm.1, ih (h / 4) c1 hm.2.1, ih (h / 4) c2 hm.2.2.1, ih (h / 4) c3 hm.2.2.2]

private theorem BMap2D.wf_merge : ∀ (d : ℕ) (m1 m2 : BMap2D),
    m1.wf d → m2.wf d → (m1.merge m2).wf d := by
  intro d; induction d with
  | zero =>
    intro m1 m2 h1 h2
    cases m1 with
    | empty => simpa [BMap2D.merge] using h2
    | leaf a =>
      cases m2 with
      | empty => simpa [BMap2D.merge] using h1
      | leaf b => exact QMap.wf_merge 4 a b h1 h2
      | node _ _ _ _ => exact False.elim h2
    | node _ _ _ _ => exact False.elim h1
  | succ d ih =>
    intro m1 m2 h1 h2
    cases m1 with
    | empty => simpa [BMap2D.merge] using h2
    | leaf _ => exact False.elim h1
    | node a0 a1 a2 a3 =>
      cases m2 with
      | empty => simpa [BMap2D.merge] using h1
      | leaf _ => exact False.elim h2
      | node b0 b1 b2 b3 =>
        exact ⟨ih a0 b0 h1.1 h2.1, ih a1 b1 h1.2.1 h2.2.1,
               ih a2 b2 h1.2.2.1 h2.2.2.1, ih a3 b3 h1.2.2.2 h2.2.2.2⟩

private theorem BMap2D.eval_allZero (d : ℕ) (g : ℕ → ℕ → ℝ) :
    ∀ (m : BMap2D), m.allZero = true → BMap2D.eval d g m = 0 := by
  induction d generalizing g with
  | zero =>
    intro m hz; cases m with
    | empty => rfl
    | leaf inner => exact QMap.eval_allZero 4 (g 0) inner hz
    | node _ _ _ _ => rfl
  | succ d ih =>
    intro m hz; cases m with
    | empty => rfl
    | leaf _ => rfl
    | node c0 c1 c2 c3 =>
      simp only [BMap2D.allZero, Bool.and_eq_true] at hz
      simp [BMap2D.eval, ih (fun h => g (4 * h)) c0 hz.1.1.1, ih (fun h => g (4 * h + 1)) c1 hz.1.1.2,
            ih (fun h => g (4 * h + 2)) c2 hz.1.2, ih (fun h => g (4 * h + 3)) c3 hz.2]

private theorem BMap2D.eval_merge : ∀ (d : ℕ) (g : ℕ → ℕ → ℝ) (m1 m2 : BMap2D),
    m1.wf d → m2.wf d → BMap2D.eval d g (m1.merge m2) = BMap2D.eval d g m1 + BMap2D.eval d g m2 := by
  intro d; induction d with
  | zero =>
    intro g m1 m2 h1 h2
    cases m1 with
    | empty => simp [BMap2D.merge, BMap2D.eval]
    | leaf a =>
      cases m2 with
      | empty => simp [BMap2D.merge, BMap2D.eval]
      | leaf b => exact QMap.eval_merge 4 (g 0) a b h1 h2
      | node _ _ _ _ => exact False.elim h2
    | node _ _ _ _ => exact False.elim h1
  | succ d ih =>
    intro g m1 m2 h1 h2
    cases m1 with
    | empty => simp [BMap2D.merge, BMap2D.eval]
    | leaf _ => exact False.elim h1
    | node a0 a1 a2 a3 =>
      cases m2 with
      | empty => simp [BMap2D.merge, BMap2D.eval]
      | leaf _ => exact False.elim h2
      | node b0 b1 b2 b3 =>
        simp only [BMap2D.merge, BMap2D.eval]
        rw [ih (fun h => g (4 * h)) a0 b0 h1.1 h2.1, ih (fun h => g (4 * h + 1)) a1 b1 h1.2.1 h2.2.1,
            ih (fun h => g (4 * h + 2)) a2 b2 h1.2.2.1 h2.2.2.1, ih (fun h => g (4 * h + 3)) a3 b3 h1.2.2.2 h2.2.2.2]
        ring

private theorem BMap2D.eval_add (d h t : ℕ) (v : ℤ) (g : ℕ → ℕ → ℝ)
    (hh : h < 4 ^ d) (ht : t < 256) :
    ∀ (m : BMap2D), m.wf d → BMap2D.eval d g (BMap2D.add d h t v m) = BMap2D.eval d g m + (v : ℝ) * g h t := by
  induction d generalizing h g with
  | zero =>
    have hh0 : h = 0 := by omega
    subst hh0; intro m hm; cases m with
    | empty =>
      simp only [BMap2D.add, BMap2D.eval]
      rw [QMap.eval_add 4 t v (g 0) (by omega) .empty (QMap.wf_empty 4)]; simp [QMap.eval]
    | leaf inner =>
      simp only [BMap2D.add, BMap2D.eval]
      exact QMap.eval_add 4 t v (g 0) (by omega) inner hm
    | node _ _ _ _ => exact False.elim hm
  | succ d ih =>
    intro m hm
    have hhd : h / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
      omega
    have h4 : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
    cases m with
    | empty =>
      rcases h4 with hr | hr | hr | hr
      · have heq : 4 * (h / 4) = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x)) hhd .empty (BMap2D.wf_empty d)]; simp [BMap2D.eval, heq]
      · have heq : 4 * (h / 4) + 1 = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x + 1)) hhd .empty (BMap2D.wf_empty d)]; simp [BMap2D.eval, heq]
      · have heq : 4 * (h / 4) + 2 = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x + 2)) hhd .empty (BMap2D.wf_empty d)]; simp [BMap2D.eval, heq]
      · have heq : 4 * (h / 4) + 3 = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x + 3)) hhd .empty (BMap2D.wf_empty d)]; simp [BMap2D.eval, heq]
    | leaf _ => exact False.elim hm
    | node c0 c1 c2 c3 =>
      rcases h4 with hr | hr | hr | hr
      · have heq : 4 * (h / 4) = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x)) hhd c0 hm.1, heq]; ring
      · have heq : 4 * (h / 4) + 1 = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x + 1)) hhd c1 hm.2.1, heq]; ring
      · have heq : 4 * (h / 4) + 2 = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x + 2)) hhd c2 hm.2.2.1, heq]; ring
      · have heq : 4 * (h / 4) + 3 = h := by omega
        simp only [BMap2D.add, hr, BMap2D.eval]
        rw [ih (h / 4) (fun x => g (4 * x + 3)) hhd c3 hm.2.2.2, heq]; ring

private theorem BMap2D.mergePairwise_spec (g : ℕ → ℕ → ℝ) :
    ∀ (ms : List BMap2D), (∀ m ∈ ms, m.wf 4) →
    (∀ m ∈ BMap2D.mergePairwise ms, m.wf 4) ∧
    ((BMap2D.mergePairwise ms).map (BMap2D.eval 4 g)).sum = (ms.map (BMap2D.eval 4 g)).sum := by
  intro ms
  match ms with
  | [] => intro _; simp [BMap2D.mergePairwise]
  | [a] => intro h; exact ⟨h, by simp [BMap2D.mergePairwise]⟩
  | a :: b :: rest =>
    intro h
    have ha := h a (by simp); have hb := h b (by simp)
    obtain ⟨hwf_r, hev_r⟩ := BMap2D.mergePairwise_spec g rest (fun m hm => h m (by simp [hm]))
    refine ⟨?_, ?_⟩
    · intro m hm; simp only [BMap2D.mergePairwise, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact BMap2D.wf_merge 4 a b ha hb
      · exact hwf_r m hm'
    · simp only [BMap2D.mergePairwise, List.map_cons, List.sum_cons]
      rw [BMap2D.eval_merge 4 g a b ha hb, hev_r]; ring

private theorem BMap2D.mergeTree_spec (g : ℕ → ℕ → ℝ) :
    ∀ (fuel : ℕ) (ms : List BMap2D), (∀ m ∈ ms, m.wf 4) →
    (BMap2D.mergeTree fuel ms).wf 4 ∧
    BMap2D.eval 4 g (BMap2D.mergeTree fuel ms) = (ms.map (BMap2D.eval 4 g)).sum := by
  intro fuel; induction fuel with
  | zero =>
    intro ms hms
    have hfold : ∀ (xs : List BMap2D) (acc : BMap2D), acc.wf 4 → (∀ m ∈ xs, m.wf 4) →
        (xs.foldl BMap2D.merge acc).wf 4 ∧
        BMap2D.eval 4 g (xs.foldl BMap2D.merge acc) = BMap2D.eval 4 g acc + (xs.map (BMap2D.eval 4 g)).sum := by
      intro xs; induction xs with
      | nil => intro acc hacc _; simp [hacc]
      | cons a rest ih =>
        intro acc hacc hxs
        have hw1 := BMap2D.wf_merge 4 acc a hacc (hxs a (by simp))
        obtain ⟨hw2, he2⟩ := ih _ hw1 (fun m hm => hxs m (by simp [hm]))
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [he2, BMap2D.eval_merge 4 g acc a hacc (hxs a (by simp))]
        exact ⟨hw2, by ring⟩
    obtain ⟨hw, he⟩ := hfold ms .empty (BMap2D.wf_empty 4) hms
    simp only [BMap2D.mergeTree, BMap2D.eval, zero_add] at he ⊢
    exact ⟨hw, he⟩
  | succ fuel ih =>
    intro ms hms
    cases ms with
    | nil => exact ⟨BMap2D.wf_empty 4, by simp [BMap2D.mergeTree, BMap2D.eval]⟩
    | cons a rest =>
      cases rest with
      | nil => exact ⟨hms a (by simp), by simp [BMap2D.mergeTree]⟩
      | cons b rest' =>
        obtain ⟨hw_p, he_p⟩ := BMap2D.mergePairwise_spec g (a :: b :: rest') hms
        obtain ⟨hw_t, he_t⟩ := ih (BMap2D.mergePairwise (a :: b :: rest')) hw_p
        exact ⟨hw_t, by simp only [BMap2D.mergeTree]; linarith⟩

private theorem splitAcc_props {α : Type} (f : α → ℝ) :
    ∀ (xs l r : List α),
    (∀ x ∈ (splitAcc xs l r).1, x ∈ xs ∨ x ∈ l ∨ x ∈ r) ∧
    (∀ x ∈ (splitAcc xs l r).2, x ∈ xs ∨ x ∈ l ∨ x ∈ r) ∧
    ((splitAcc xs l r).1.map f).sum + ((splitAcc xs l r).2.map f).sum =
      (xs.map f).sum + (l.map f).sum + (r.map f).sum := by
  intro xs
  match xs with
  | [] =>
    intro l r
    exact ⟨fun _ hx => Or.inr (Or.inl hx), fun _ hx => Or.inr (Or.inr hx), by simp [splitAcc]⟩
  | [a] =>
    intro l r
    refine ⟨fun x hx => ?_, fun _ hx => Or.inr (Or.inr hx), by simp [splitAcc]⟩
    simp only [splitAcc, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl hx)
  | a :: b :: rest =>
    intro l r
    obtain ⟨h1, h2, hs⟩ := splitAcc_props f rest (a :: l) (b :: r)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases h1 x hx with hm | hm | hm
      · exact Or.inl (by simp [hm])
      · rcases List.mem_cons.mp hm with rfl | hl
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl hl)
      · rcases List.mem_cons.mp hm with rfl | hr
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr hr)
    · intro x hx; rcases h2 x hx with hm | hm | hm
      · exact Or.inl (by simp [hm])
      · rcases List.mem_cons.mp hm with rfl | hl
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl hl)
      · rcases List.mem_cons.mp hm with rfl | hr
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr hr)
    · simp only [splitAcc, List.map_cons, List.sum_cons] at hs ⊢; linarith

private theorem BMap2D.ofBal_spec (g : ℕ → ℕ → ℝ) :
    ∀ (fuel : ℕ) (xs : List (ℕ × ℕ × ℤ)),
    (∀ p ∈ xs, p.1 < 256 ∧ p.2.1 < 256) →
    (BMap2D.ofBal fuel xs).wf 4 ∧
    BMap2D.eval 4 g (BMap2D.ofBal fuel xs) = (xs.map fun (h, t, v) => (v : ℝ) * g h t).sum := by
  intro fuel; induction fuel with
  | zero =>
    intro xs hxs
    cases xs with
    | nil => exact ⟨BMap2D.wf_empty 4, by simp [BMap2D.ofBal, BMap2D.eval]⟩
    | cons a rest =>
      cases rest with
      | nil =>
        rcases a with ⟨h, t, v⟩
        have hht := hxs (h, t, v) (by simp)
        refine ⟨BMap2D.wf_add 4 h t v .empty (BMap2D.wf_empty 4), ?_⟩
        simp only [BMap2D.ofBal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [BMap2D.eval_add 4 h t v g (by omega) hht.2 .empty (BMap2D.wf_empty 4)]
        simp [BMap2D.eval]
      | cons b rest' =>
        have hfold : ∀ (ys : List (ℕ × ℕ × ℤ)) (acc : BMap2D), acc.wf 4 →
            (∀ p ∈ ys, p.1 < 256 ∧ p.2.1 < 256) →
            (ys.foldl (fun acc (h, t, v) => BMap2D.add 4 h t v acc) acc).wf 4 ∧
            BMap2D.eval 4 g (ys.foldl (fun acc (h, t, v) => BMap2D.add 4 h t v acc) acc) =
              BMap2D.eval 4 g acc + (ys.map fun (h, t, v) => (v : ℝ) * g h t).sum := by
          intro ys; induction ys with
          | nil => intro acc hacc _; simp [hacc]
          | cons p r ih =>
            intro acc hacc hys; rcases p with ⟨h, t, v⟩
            have hp := hys (h, t, v) (by simp)
            have hw1 := BMap2D.wf_add 4 h t v acc hacc
            obtain ⟨hw2, he2⟩ := ih _ hw1 (fun q hq => hys q (by simp [hq]))
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [he2, BMap2D.eval_add 4 h t v g (by omega) hp.2 acc hacc]
            exact ⟨hw2, by ring⟩
        obtain ⟨hw, he⟩ := hfold (a :: b :: rest') .empty (BMap2D.wf_empty 4) hxs
        simp only [BMap2D.ofBal, BMap2D.eval, zero_add] at he ⊢
        exact ⟨hw, he⟩
  | succ fuel ih =>
    intro xs hxs
    cases xs with
    | nil => exact ⟨BMap2D.wf_empty 4, by simp [BMap2D.ofBal, BMap2D.eval]⟩
    | cons a rest =>
      cases rest with
      | nil =>
        rcases a with ⟨h, t, v⟩
        have hht := hxs (h, t, v) (by simp)
        refine ⟨BMap2D.wf_add 4 h t v .empty (BMap2D.wf_empty 4), ?_⟩
        simp only [BMap2D.ofBal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [BMap2D.eval_add 4 h t v g (by omega) hht.2 .empty (BMap2D.wf_empty 4)]
        simp [BMap2D.eval]
      | cons b rest' =>
        obtain ⟨hm1, hm2, hsum⟩ := splitAcc_props (fun (h, t, v) => (v : ℝ) * g h t) (a :: b :: rest') [] []
        have hxs1 : ∀ p ∈ (splitAcc (a :: b :: rest') [] []).1, p.1 < 256 ∧ p.2.1 < 256 := by
          intro p hp; rcases hm1 p hp with h | h | h
          · exact hxs p h
          · simp at h
          · simp at h
        have hxs2 : ∀ p ∈ (splitAcc (a :: b :: rest') [] []).2, p.1 < 256 ∧ p.2.1 < 256 := by
          intro p hp; rcases hm2 p hp with h | h | h
          · exact hxs p h
          · simp at h
          · simp at h
        obtain ⟨hw1, he1⟩ := ih _ hxs1
        obtain ⟨hw2, he2⟩ := ih _ hxs2
        simp only [BMap2D.ofBal]
        refine ⟨BMap2D.wf_merge 4 _ _ hw1 hw2, ?_⟩
        rw [BMap2D.eval_merge 4 g _ _ hw1 hw2, he1, he2]
        simp only [List.map_nil, List.sum_nil, add_zero] at hsum
        exact hsum

private theorem BMap.wf_merge : ∀ (d : ℕ) (m1 m2 : BMap), m1.wf d → m2.wf d → (m1.merge m2).wf d := by
  intro d; induction d with
  | zero =>
    intro m1 m2 h1 h2
    cases m1 <;> cases m2 <;> simp [BMap.merge, BMap.wf] at h1 h2 ⊢
  | succ d ih =>
    intro m1 m2 h1 h2
    cases m1 with
    | empty => simpa [BMap.merge] using h2
    | leaf _ => exact False.elim h1
    | node l1 r1 =>
      cases m2 with
      | empty => simpa [BMap.merge] using h1
      | leaf _ => exact False.elim h2
      | node l2 r2 =>
        exact ⟨ih l1 l2 h1.1 h2.1, ih r1 r2 h1.2 h2.2⟩

private theorem BMap.eval_merge : ∀ (d : ℕ) (f : ℕ → ℝ) (m1 m2 : BMap),
    m1.wf d → m2.wf d → BMap.eval d f (m1.merge m2) = BMap.eval d f m1 + BMap.eval d f m2 := by
  intro d; induction d with
  | zero =>
    intro f m1 m2 h1 h2
    cases m1 <;> cases m2 <;> simp [BMap.merge, BMap.eval, BMap.wf] at h1 h2 ⊢; ring
  | succ d ih =>
    intro f m1 m2 h1 h2
    cases m1 with
    | empty => simp [BMap.merge, BMap.eval]
    | leaf _ => exact False.elim h1
    | node l1 r1 =>
      cases m2 with
      | empty => simp [BMap.merge, BMap.eval]
      | leaf _ => exact False.elim h2
      | node l2 r2 =>
        simp only [BMap.merge, BMap.eval]
        rw [ih (fun n => f (2 * n)) l1 l2 h1.1 h2.1, ih (fun n => f (2 * n + 1)) r1 r2 h1.2 h2.2]
        ring

private theorem BMap.mergePairwise_spec (d : ℕ) (f : ℕ → ℝ) :
    ∀ (ms : List BMap), (∀ m ∈ ms, m.wf d) →
    (∀ m ∈ BMap.mergePairwise ms, m.wf d) ∧
    ((BMap.mergePairwise ms).map (BMap.eval d f)).sum = (ms.map (BMap.eval d f)).sum := by
  intro ms
  match ms with
  | [] => intro _; simp [BMap.mergePairwise]
  | [a] => intro h; exact ⟨h, by simp [BMap.mergePairwise]⟩
  | a :: b :: rest =>
    intro h
    have ha := h a (by simp)
    have hb := h b (by simp)
    obtain ⟨hwf_r, hev_r⟩ := BMap.mergePairwise_spec d f rest (fun m hm => h m (by simp [hm]))
    refine ⟨?_, ?_⟩
    · intro m hm; simp only [BMap.mergePairwise, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact BMap.wf_merge d a b ha hb
      · exact hwf_r m hm'
    · simp only [BMap.mergePairwise, List.map_cons, List.sum_cons]
      rw [BMap.eval_merge d f a b ha hb, hev_r]; ring

private theorem BMap.mergeTree_spec (d : ℕ) (f : ℕ → ℝ) :
    ∀ (fuel : ℕ) (ms : List BMap), (∀ m ∈ ms, m.wf d) →
    (BMap.mergeTree fuel ms).wf d ∧
    BMap.eval d f (BMap.mergeTree fuel ms) = (ms.map (BMap.eval d f)).sum := by
  intro fuel; induction fuel with
  | zero =>
    intro ms hms
    have hfold : ∀ (xs : List BMap) (acc : BMap), acc.wf d → (∀ m ∈ xs, m.wf d) →
        (xs.foldl BMap.merge acc).wf d ∧
        BMap.eval d f (xs.foldl BMap.merge acc) = BMap.eval d f acc + (xs.map (BMap.eval d f)).sum := by
      intro xs; induction xs with
      | nil => intro acc hacc _; simp [hacc]
      | cons a rest ih =>
        intro acc hacc hxs
        have hw1 := BMap.wf_merge d acc a hacc (hxs a (by simp))
        obtain ⟨hw2, he2⟩ := ih _ hw1 (fun m hm => hxs m (by simp [hm]))
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [he2, BMap.eval_merge d f acc a hacc (hxs a (by simp))]
        exact ⟨hw2, by ring⟩
    obtain ⟨hw, he⟩ := hfold ms .empty (BMap.wf_empty d) hms
    simp only [BMap.mergeTree, BMap.eval, zero_add] at he ⊢
    exact ⟨hw, he⟩
  | succ fuel ih =>
    intro ms hms
    cases ms with
    | nil => exact ⟨BMap.wf_empty d, by simp [BMap.mergeTree, BMap.eval]⟩
    | cons a rest =>
      cases rest with
      | nil => exact ⟨hms a (by simp), by simp [BMap.mergeTree]⟩
      | cons b rest' =>
        obtain ⟨hw_p, he_p⟩ := BMap.mergePairwise_spec d f (a :: b :: rest') hms
        obtain ⟨hw_t, he_t⟩ := ih (BMap.mergePairwise (a :: b :: rest')) hw_p
        exact ⟨hw_t, by simp only [BMap.mergeTree]; linarith⟩

private theorem splitAlt_props {α : Type} (g : α → ℝ) :
    ∀ (xs : List α),
    (∀ x ∈ (splitAlt xs).1, x ∈ xs) ∧
    (∀ x ∈ (splitAlt xs).2, x ∈ xs) ∧
    ((splitAlt xs).1.map g).sum + ((splitAlt xs).2.map g).sum = (xs.map g).sum := by
  intro xs
  match xs with
  | [] => simp [splitAlt]
  | [a] => simp [splitAlt]
  | a :: b :: rest =>
    obtain ⟨h1, h2, hsum⟩ := splitAlt_props g rest
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; simp only [splitAlt, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'; exact Or.inl rfl; exact Or.inr (Or.inr (h1 x hx'))
    · intro x hx; simp only [splitAlt, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (h2 x hx'))
    · simp only [splitAlt, List.map_cons, List.sum_cons]; linarith

private theorem BMap.ofList_spec (d : ℕ) (f : ℕ → ℝ) :
    ∀ (fuel : ℕ) (xs : List (ℕ × ℤ)), (∀ t ∈ xs, t.1 < 2 ^ d) →
    (BMap.ofList d fuel xs).wf d ∧
    BMap.eval d f (BMap.ofList d fuel xs) = (xs.map fun (k, v) => (v : ℝ) * f k).sum := by
  intro fuel; induction fuel with
  | zero =>
    intro xs hxs
    have hfold : ∀ (ys : List (ℕ × ℤ)) (acc : BMap), acc.wf d → (∀ t ∈ ys, t.1 < 2 ^ d) →
        (ys.foldl (fun a (k, v) => BMap.add d k v a) acc).wf d ∧
        BMap.eval d f (ys.foldl (fun a (k, v) => BMap.add d k v a) acc) =
          BMap.eval d f acc + (ys.map fun (k, v) => (v : ℝ) * f k).sum := by
      intro ys; induction ys with
      | nil => intro acc hacc _; simp [hacc]
      | cons t rest ih =>
        intro acc hacc hys; rcases t with ⟨k, v⟩
        have hk : k < 2 ^ d := hys (k, v) (by simp)
        have hw1 := BMap.wf_add d k v acc hacc
        obtain ⟨hw2, he2⟩ := ih _ hw1 (fun t' ht' => hys t' (by simp [ht']))
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [he2, BMap.eval_add d k v f hk acc hacc]
        exact ⟨hw2, by ring⟩
    obtain ⟨hw, he⟩ := hfold xs .empty (BMap.wf_empty d) hxs
    simp only [BMap.ofList, BMap.eval, zero_add] at he ⊢
    exact ⟨hw, he⟩
  | succ fuel ih =>
    intro xs hxs
    cases xs with
    | nil => exact ⟨BMap.wf_empty d, by simp [BMap.ofList, BMap.eval]⟩
    | cons t rest =>
      cases rest with
      | nil =>
        rcases t with ⟨k, v⟩
        have hk : k < 2 ^ d := hxs (k, v) (by simp)
        refine ⟨BMap.wf_add d k v .empty (BMap.wf_empty d), ?_⟩
        simp only [BMap.ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [BMap.eval_add d k v f hk .empty (BMap.wf_empty d)]
        simp [BMap.eval]
      | cons t2 rest' =>
        obtain ⟨hm1, hm2, hsum⟩ := splitAlt_props (fun (k, v) => (v : ℝ) * f k) (t :: t2 :: rest')
        obtain ⟨hw1, he1⟩ := ih (splitAlt (t :: t2 :: rest')).1 (fun x hx => hxs x (hm1 x hx))
        obtain ⟨hw2, he2⟩ := ih (splitAlt (t :: t2 :: rest')).2 (fun x hx => hxs x (hm2 x hx))
        simp only [BMap.ofList]
        refine ⟨BMap.wf_merge d _ _ hw1 hw2, ?_⟩
        rw [BMap.eval_merge d f _ _ hw1 hw2, he1, he2, hsum]

private theorem pairRatMap_sound {bps : List FFrac} {rats : List MGRat}
    {consChunks : List (List MSCon)} {pots : List RatPot}
    (hB : bps.length - 1 < 256) (hpots_len : pots.length = rats.length)
    (hcons : ∀ ch ∈ consChunks, ∀ c ∈ ch, checkCon bps rats c = true)
    (hpots : ∀ p ∈ pots, checkRatPot (bps.length - 1) p = true)
    (hrats2d : ∀ pk ∈ pots.zipIdx 0, (pairRatMap (bps.length - 1) pk.2 consChunks pk.1).allZero = true)
    (g : ℕ → ℕ → ℕ → ℝ) :
    (consChunks.map fun ch => (ch.map fun c =>
      ((conTerms (bps.length - 1) c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
        (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti)).sum).sum).sum =
    ((pots.zipIdx 0).map fun pk =>
      (pk.1.weights.map fun t => (t.2.2 : ℝ) * g pk.2 (pk.1.xs.getD t.1 0) (pk.1.ys.getD t.2.1 0)).sum).sum := by
  set B := bps.length - 1
  have hcon_ok : ∀ ch ∈ consChunks, ∀ c ∈ ch,
      ∀ t ∈ (conTerms B c).2.1, t.2.2.1 < B ∧ t.2.2.2.1 < B ∧ t.2.2.2.2.2.1 < rats.length := by
    intro ch hch c hc t ht
    obtain ⟨_, _, _, _, h1, h2, href⟩ := (conTerms_labels_ok (hcons ch hch c hc)).2 t ht
    unfold checkRatRef at href
    cases hget : rats[t.2.2.2.2.2.1]? with
    | none => rw [hget] at href; simp at href
    | some _ =>
      have hlt : t.2.2.2.2.2.1 < rats.length := by
        by_contra hge; push Not at hge
        rw [List.getElem?_eq_none hge] at hget; simp at hget
      exact ⟨h1, h2, hlt⟩
  have hpot_ok : ∀ p ∈ pots, ∀ e ∈ p.weights, p.xs.getD e.1 0 < B ∧ p.ys.getD e.2.1 0 < B := by
    intro p hp e he
    have := (checkRatPot_weights_ok (hpots p hp)).1 e he
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hrat_eq : ∀ pk ∈ pots.zipIdx 0,
      (consChunks.map fun ch => (ch.map fun c =>
        ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
          if k = pk.2 then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum).sum).sum =
      (pk.1.weights.map fun t => (t.2.2 : ℝ) * g pk.2 (pk.1.xs.getD t.1 0) (pk.1.ys.getD t.2.1 0)).sum := by
    rintro ⟨p, kr⟩ hmem
    have hzip := List.mem_zipIdx hmem
    have hp_mem : p ∈ pots := by
      have hp_eq : p = pots[kr - 0]'(by omega) := hzip.2.2
      rw [hp_eq]; exact List.getElem_mem _
    have hzero := BMap2D.eval_allZero 4 (g kr) (pairRatMap B kr consChunks p) (hrats2d (p, kr) hmem)
    -- 1. Evaluate `consChunks` tree for ratio `kr`
    have hch_spec : ∀ ch ∈ consChunks, (chunkCon2DRat B kr ch).wf 4 ∧
        BMap2D.eval 4 (g kr) (chunkCon2DRat B kr ch) =
          (ch.map fun c => ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
            if k = kr then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum).sum := by
      intro ch hch
      have hc_spec : ∀ c ∈ ch,
          let pairs := ((conTerms B c).2.1.filter fun t => t.2.2.2.2.2.1 == kr).map fun (_, _, hi, ti, w, _, fl) =>
            (if fl then ti else hi, if fl then hi else ti, w)
          (BMap2D.ofBal 5 pairs).wf 4 ∧
          BMap2D.eval 4 (g kr) (BMap2D.ofBal 5 pairs) =
            ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
              if k = kr then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum := by
        intro c hc
        have hlt_p : ∀ q ∈ ((conTerms B c).2.1.filter fun t => t.2.2.2.2.2.1 == kr).map
            (fun (_, _, hi, ti, w, _, fl) => (if fl then ti else hi, if fl then hi else ti, w)),
            q.1 < 256 ∧ q.2.1 < 256 := by
          intro q hq
          rcases List.mem_map.mp hq with ⟨⟨_, _, hi, ti, w, k, fl⟩, hm, rfl⟩
          have ht := hcon_ok ch hch c hc _ (List.mem_filter.mp hm).1
          dsimp only at ht ⊢
          exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
        obtain ⟨hw, he⟩ := BMap2D.ofBal_spec (g kr) 5 _ hlt_p
        refine ⟨hw, ?_⟩
        rw [he]
        have hfilt_sum : ∀ (ts : List (ℤ × ℤ × ℕ × ℕ × ℤ × (ℕ × Bool))),
            (((ts.filter fun t => t.2.2.2.2.2.1 == kr).map fun (_, _, hi, ti, w, _, fl) =>
              (if fl then ti else hi, if fl then hi else ti, w)).map fun (hi', ti', w) => (w : ℝ) * g kr hi' ti').sum =
            (ts.map fun (_, _, hi, ti, w, k, fl) =>
              if k = kr then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum := by
          intro ts; induction ts with
          | nil => simp
          | cons t rest ih =>
            rcases t with ⟨ul, vl, hi, ti, w, k, fl⟩
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hk : k = kr
            · rw [beq_iff_eq.mpr hk]; simp only [↓reduceIte, hk, List.map_cons, List.sum_cons, ih]
            · rw [beq_false_of_ne hk]; simp only [Bool.false_eq_true, ↓reduceIte, hk, zero_add, ih]
        exact hfilt_sum (conTerms B c).2.1
      unfold chunkCon2DRat
      obtain ⟨hw_t, he_t⟩ := BMap2D.mergeTree_spec (g kr) 5 _ (fun m hm => by
        rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact (hc_spec c hc).1)
      refine ⟨hw_t, ?_⟩
      rw [he_t, List.map_map]
      congr 1; apply List.map_congr_left; intro c hc; exact (hc_spec c hc).2
    obtain ⟨hw_cons, he_cons⟩ := BMap2D.mergeTree_spec (g kr) 6 (consChunks.map (chunkCon2DRat B kr)) (fun m hm => by
      rcases List.mem_map.mp hm with ⟨ch, hch, rfl⟩; exact (hch_spec ch hch).1)
    rw [List.map_map] at he_cons
    have he_cons' : BMap2D.eval 4 (g kr) (BMap2D.mergeTree 6 (consChunks.map (chunkCon2DRat B kr))) =
        (consChunks.map fun ch => (ch.map fun c =>
          ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
            if k = kr then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum).sum).sum := by
      rw [he_cons]; congr 1; apply List.map_congr_left; intro ch hch; exact (hch_spec ch hch).2
    -- 2. Evaluate `pot2DRat p`
    have hlt_pot : ∀ q ∈ p.weights.map (fun (ix, iy, w) => (p.xs.getD ix 0, p.ys.getD iy 0, -w)),
        q.1 < 256 ∧ q.2.1 < 256 := by
      intro q hq; rcases List.mem_map.mp hq with ⟨⟨ix, iy, w⟩, hew, rfl⟩
      have hok := hpot_ok p hp_mem (ix, iy, w) hew; dsimp only at hok ⊢
      exact ⟨by omega, by omega⟩
    obtain ⟨hw_pot, he_pot⟩ := BMap2D.ofBal_spec (g kr) 7 _ hlt_pot
    have he_pot' : BMap2D.eval 4 (g kr) (pot2DRat p) =
        -(p.weights.map fun t => (t.2.2 : ℝ) * g kr (p.xs.getD t.1 0) (p.ys.getD t.2.1 0)).sum := by
      unfold pot2DRat; rw [he_pot, List.map_map]
      have hneg_sum : ∀ (ws : List (ℕ × ℕ × ℤ)),
          (ws.map ((fun (htv : ℕ × ℕ × ℤ) => (htv.2.2 : ℝ) * g kr htv.1 htv.2.1) ∘
            fun (ix, iy, w) => (p.xs.getD ix 0, p.ys.getD iy 0, -w))).sum =
          -(ws.map fun t => (t.2.2 : ℝ) * g kr (p.xs.getD t.1 0) (p.ys.getD t.2.1 0)).sum := by
        intro ws; induction ws with
        | nil => simp
        | cons e rest ih =>
          rcases e with ⟨ix, iy, w⟩
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, Int.cast_neg]
          linarith
      exact hneg_sum p.weights
    have hw_pot' : (pot2DRat p).wf 4 := hw_pot
    unfold pairRatMap at hzero
    rw [BMap2D.eval_merge 4 (g kr) _ _ hw_cons hw_pot', he_cons', he_pot'] at hzero
    linarith
  -- Sum `hrat_eq` over `pk ∈ pots.zipIdx 0`
  have hsum_zip :
      ((pots.zipIdx 0).map fun pk =>
        (consChunks.map fun ch => (ch.map fun c =>
          ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
            if k = pk.2 then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum).sum).sum).sum =
      ((pots.zipIdx 0).map fun pk =>
        (pk.1.weights.map fun t => (t.2.2 : ℝ) * g pk.2 (pk.1.xs.getD t.1 0) (pk.1.ys.getD t.2.1 0)).sum).sum := by
    congr 1; apply List.map_congr_left; exact hrat_eq
  have hzip_map : ∀ {α : Type} (xs : List α) (h : ℕ → ℝ) (k0 : ℕ),
      ((xs.zipIdx k0).map fun pk => h pk.2).sum = ((List.range xs.length).map fun i => h (k0 + i)).sum := by
    intro α xs h; induction xs with
    | nil => intro k0; simp
    | cons a rest ih =>
      intro k0
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ih (k0 + 1), Nat.add_zero]
      congr 2; apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]; congr 1; omega
  have hswap : ∀ {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℝ),
      (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
    intro α β xs ys f; induction xs with
    | nil => induction ys with | nil => simp | cons _ _ _ => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hadd : ∀ (zs : List β) (u v : β → ℝ),
          (zs.map u).sum + (zs.map v).sum = (zs.map fun b => u b + v b).sum := by
        intro zs u v; induction zs with
        | nil => simp
        | cons z rz ihz => simp only [List.map_cons, List.sum_cons]; linarith
      exact hadd ys _ _
  have hrange_single : ∀ (n k : ℕ) (v : ℝ), k < n →
      ((List.range n).map fun i => if k = i then v else 0).sum = v := by
    intro n; induction n with
    | zero => intro k _ hk; omega
    | succ n ih =>
      intro k v hk
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hkn : k = n
      · subst hkn
        have h0 : ((List.range k).map fun i => if k = i then v else 0).sum = 0 := by
          have : (List.range k).map (fun i => if k = i then v else 0) = (List.range k).map (fun _ => (0 : ℝ)) := by
            apply List.map_congr_left; intro i hi
            have := List.mem_range.mp hi
            have : k ≠ i := by omega
            simp [this]
          rw [this]; induction (List.range k) with | nil => simp | cons _ _ _ => simp
        simp [h0]
      · simp only [hkn, ↓reduceIte, add_zero]
        exact ih k v (by omega)
  have hz_lhs := hzip_map pots (fun kr => (consChunks.map fun ch => (ch.map fun c =>
      ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
        if k = kr then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum).sum).sum) 0
  rw [hz_lhs] at hsum_zip
  simp only [Nat.zero_add, hpots_len] at hsum_zip
  rw [hswap (List.range rats.length) consChunks] at hsum_zip
  have hL : (consChunks.map fun ch => ((List.range rats.length).map fun i =>
        (ch.map fun c => ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
          if k = i then (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti) else 0).sum).sum).sum).sum =
      (consChunks.map fun ch => (ch.map fun c =>
        ((conTerms B c).2.1.map fun (_, _, hi, ti, w, k, fl) =>
          (w : ℝ) * g k (if fl then ti else hi) (if fl then hi else ti)).sum).sum).sum := by
    congr 1; apply List.map_congr_left; intro ch hch
    rw [hswap (List.range rats.length) ch]; congr 1; apply List.map_congr_left; intro c hc
    rw [hswap (List.range rats.length) (conTerms B c).2.1]; congr 1; apply List.map_congr_left
    rintro ⟨ul, vl, hi, ti, w, k, fl⟩ ht
    exact hrange_single rats.length k _ (hcon_ok ch hch c hc _ ht).2.2
  rw [hL] at hsum_zip
  exact hsum_zip

private theorem build1DMap_eval {bps : List FFrac} {rats : List MGRat}
    {consChunks : List (List MSCon)} {pots : List RatPot}
    (hB : bps.length - 1 < 256)
    (hcons : ∀ ch ∈ consChunks, ∀ c ∈ ch, checkCon bps rats c = true)
    (hpots : ∀ p ∈ pots, checkRatPot (bps.length - 1) p = true)
    (g : ℕ → ℝ) :
    BMap.eval 8 g (build1DMap (bps.length - 1) consChunks pots) =
      (consChunks.map fun ch => (ch.map fun c =>
        ((conTerms (bps.length - 1) c).1.map fun (_, idx, w) => (w : ℝ) * g idx).sum).sum).sum +
      (pots.map fun p => ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * g idx).sum).sum := by
  set B := bps.length - 1
  have hch_spec : ∀ ch ∈ consChunks, (chunkCon1D B ch).wf 8 ∧
      BMap.eval 8 g (chunkCon1D B ch) =
        (ch.map fun c => ((conTerms B c).1.map fun (_, idx, w) => (w : ℝ) * g idx).sum).sum := by
    intro ch hch
    have hc_spec : ∀ c ∈ ch,
        (BMap.ofList 8 3 ((conTerms B c).1.map fun (_, idx, w) => (idx, w))).wf 8 ∧
        BMap.eval 8 g (BMap.ofList 8 3 ((conTerms B c).1.map fun (_, idx, w) => (idx, w))) =
          ((conTerms B c).1.map fun (_, idx, w) => (w : ℝ) * g idx).sum := by
      intro c hc
      have hlt : ∀ t ∈ (conTerms B c).1.map (fun (_, idx, w) => (idx, w)), t.1 < 2 ^ 8 := by
        intro t ht; rcases List.mem_map.mp ht with ⟨⟨lab, idx, w⟩, hm, rfl⟩
        have hok := ((conTerms_labels_ok (hcons ch hch c hc)).1 (lab, idx, w) hm).2.2
        dsimp only at hok ⊢; omega
      obtain ⟨hw, he⟩ := BMap.ofList_spec 8 g 3 _ hlt
      refine ⟨hw, ?_⟩
      rw [he, List.map_map]
      congr 1
    unfold chunkCon1D
    obtain ⟨hw_t, he_t⟩ := BMap.mergeTree_spec 8 g 5 _ (fun m hm => by
      rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact (hc_spec c hc).1)
    refine ⟨hw_t, ?_⟩
    rw [he_t, List.map_map]
    congr 1; apply List.map_congr_left; intro c hc; exact (hc_spec c hc).2
  obtain ⟨hw1, he1⟩ := BMap.mergeTree_spec 8 g 6 (consChunks.map (chunkCon1D B)) (fun m hm => by
    rcases List.mem_map.mp hm with ⟨ch, hch, rfl⟩; exact (hch_spec ch hch).1)
  rw [List.map_map] at he1
  have he1' : BMap.eval 8 g (BMap.mergeTree 6 (consChunks.map (chunkCon1D B))) =
      (consChunks.map fun ch => (ch.map fun c =>
        ((conTerms B c).1.map fun (_, idx, w) => (w : ℝ) * g idx).sum).sum).sum := by
    rw [he1]; congr 1; apply List.map_congr_left; intro ch hch; exact (hch_spec ch hch).2
  have hp_spec : ∀ p ∈ pots, (pot1DMap p).wf 8 ∧
      BMap.eval 8 g (pot1DMap p) = ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * g idx).sum := by
    intro p hp
    unfold pot1DMap
    exact BMap.ofList_spec 8 g 4 (pot1DTerms p) (fun t ht => by
      have := (checkRatPot_weights_ok (hpots p hp)).2 t ht; omega)
  obtain ⟨hw2, he2⟩ := BMap.mergeTree_spec 8 g 6 (pots.map pot1DMap) (fun m hm => by
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; exact (hp_spec p hp).1)
  rw [List.map_map] at he2
  have he2' : BMap.eval 8 g (BMap.mergeTree 6 (pots.map pot1DMap)) =
      (pots.map fun p => ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * g idx).sum).sum := by
    rw [he2]; congr 1; apply List.map_congr_left; intro p hp; exact (hp_spec p hp).2
  unfold build1DMap
  rw [BMap.eval_merge 8 g _ _ hw1 hw2, he1', he2']

private theorem totalPen_eq (B : ℕ) (consChunks : List (List MSCon)) :
    (totalPen B consChunks : ℝ) =
      (consChunks.map fun ch => (ch.map fun c => ((conTerms B c).2.2 : ℝ)).sum).sum := by
  unfold totalPen
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]

private theorem check1DSweepAux_props (D VNum : ℕ) (m1d : BMap) :
    ∀ (rest : List FFrac) (idx : ℕ) (tot : ℤ),
    check1DSweepAux D VNum m1d idx tot rest = true →
    ∀ j < rest.length,
      let p := rest.getD j ⟨0, 1⟩
      (VNum : ℤ) * (p.num : ℤ) ≤ 2 * (D : ℤ) * (p.den : ℤ) +
        (tot + ∑ k ∈ Finset.range j, BMap.get 8 (idx + k) m1d) * (p.num : ℤ) := by
  intro rest; induction rest with
  | nil => intro _ _ _ j hj; simp at hj
  | cons p rrest ih =>
    intro idx tot hok j hj
    simp only [check1DSweepAux, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases j with
    | zero => simpa using hok.1
    | succ j' =>
      have hrec := ih (idx + 1) (tot + BMap.get 8 idx m1d) hok.2 j' (by simp at hj; omega)
      have hsum_eq : ∑ k ∈ Finset.range (j' + 1), BMap.get 8 (idx + k) m1d =
          BMap.get 8 idx m1d + ∑ k ∈ Finset.range j', BMap.get 8 (idx + 1 + k) m1d := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        have hcongr : ∑ k ∈ Finset.range j', BMap.get 8 (idx + (k + 1)) m1d =
            ∑ k ∈ Finset.range j', BMap.get 8 (idx + 1 + k) m1d := by
          apply Finset.sum_congr rfl; intro k _; congr 1; omega
        rw [hcongr]; ring
      simpa only [List.getD_cons_succ, hsum_eq, add_assoc] using hrec

private theorem check1DSweep_sound (f : ℕ ≃ ℤ) {D VNum : ℕ} (hD : 0 < D)
    {bps : List FFrac} (hbps : checkBpsStrict bps = true) (hB : bps.length - 1 < 256)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_top : lam * (bpAt bps (bps.length - 2)).toReal < 1)
    (m1d : BMap) (pen : ℕ) (hsweep : check1DSweep D VNum bps m1d pen = true)
    (z : ℤ) (hz : z ≠ 0) :
    (VNum : ℝ) / (D : ℝ) ≤ lam * (2 / xZ f z) +
      (BMap.eval 8 (fun k => indGt f bps lam k z) m1d - (pen : ℝ)) / (D : ℝ) := by
  obtain ⟨hlen, hbp0, hbpB, hden, hmono⟩ := checkBpsStrict_props hbps
  set B := bps.length - 1
  have hind01 : ∀ i, indGt f bps lam i z = 0 ∨ indGt f bps lam i z = 1 := by
    intro i; unfold indGt; split_ifs <;> simp
  obtain ⟨m0, hm0, hiff⟩ := exists_last_true B (fun i => indGt f bps lam i z = 1) (by omega)
    (indGt_zero f bps lam z)
    (fun i j hij hj h1 => by
      have hant := indGt_antitone f hbps hlam1 hlam_top hij (by omega) z
      rcases hind01 i with h0 | h1' <;> linarith)
  set idx := m0 + 1
  have hidx_pos : 1 ≤ idx := by omega
  have hidx_le : idx ≤ B := by omega
  -- Evaluate `BMap.eval 8` using `eval_eq_sum_get`
  have heval : BMap.eval 8 (fun k => indGt f bps lam k z) m1d =
      ∑ k ∈ Finset.range idx, (BMap.get 8 k m1d : ℝ) := by
    rw [BMap.eval_eq_sum_get]
    have hsplit : ∑ k ∈ Finset.range (2 ^ 8), (BMap.get 8 k m1d : ℝ) * indGt f bps lam k z =
        ∑ k ∈ Finset.range (2 ^ 8), if k < idx then (BMap.get 8 k m1d : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k < idx
      · have h1 : indGt f bps lam k z = 1 := (hiff k (by omega)).mpr (by omega)
        simp [hk, h1]
      · by_cases hkB : k < B
        · have h0 : indGt f bps lam k z = 0 := by
            rcases hind01 k with h0 | h1
            · exact h0
            · exact False.elim (hk (by have := (hiff k hkB).mp h1; omega))
          simp [hk, h0]
        · have h0 : indGt f bps lam k z = 0 := indGt_top f bps lam (by omega) hlen z
          simp [hk, h0]
    rw [hsplit, ← Finset.sum_filter]
    have hfilt : (Finset.range (2 ^ 8)).filter (· < idx) = Finset.range idx := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  -- Extract sweep inequality at `idx`
  cases bps with
  | nil => simp at hlen
  | cons b0 rest =>
    simp only [check1DSweep] at hsweep
    have hrest_len : rest.length = B := by simp [B]
    have hsw := check1DSweepAux_props D VNum m1d rest 1 (BMap.get 8 0 m1d - (pen : ℤ)) hsweep
      m0 (by omega)
    dsimp only at hsw
    have hsum_int : BMap.get 8 0 m1d - (pen : ℤ) + ∑ k ∈ Finset.range m0, BMap.get 8 (1 + k) m1d =
        (∑ k ∈ Finset.range idx, BMap.get 8 k m1d) - (pen : ℤ) := by
      have : ∑ k ∈ Finset.range (m0 + 1), BMap.get 8 k m1d =
          BMap.get 8 0 m1d + ∑ k ∈ Finset.range m0, BMap.get 8 (k + 1) m1d := by
        rw [Finset.sum_range_succ']; ring
      have hcongr : ∑ k ∈ Finset.range m0, BMap.get 8 (1 + k) m1d =
          ∑ k ∈ Finset.range m0, BMap.get 8 (k + 1) m1d := by
        apply Finset.sum_congr rfl; intro k _; congr 1; omega
      dsimp only [idx]; rw [this, hcongr]; ring
    rw [hsum_int] at hsw
    set p := rest.getD m0 ⟨0, 1⟩
    have hp_eq : p = bpAt (b0 :: rest) idx := by simp [p, bpAt, idx]
    have hp_pos : (0 : ℝ) < p.toReal := by
      rw [hp_eq, ← hbp0]; exact hmono 0 idx (by omega) (by simp [B] at hidx_le ⊢; omega)
    have hpd_pos : (0 : ℝ) < (p.den : ℝ) := by
      rw [hp_eq]; exact_mod_cast hden idx (by simp [B] at hidx_le ⊢; omega)
    have hpn_pos : (0 : ℝ) < (p.num : ℝ) := by
      unfold FFrac.toReal at hp_pos
      exact (div_pos_iff_of_pos_right hpd_pos).mp hp_pos
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hsw_r : (VNum : ℝ) * (p.num : ℝ) ≤ 2 * (D : ℝ) * (p.den : ℝ) +
        ((∑ k ∈ Finset.range idx, (BMap.get 8 k m1d : ℝ)) - (pen : ℝ)) * (p.num : ℝ) := by
      have : ((VNum : ℤ) * (p.num : ℤ) : ℝ) ≤
          ((2 * (D : ℤ) * (p.den : ℤ) + ((∑ k ∈ Finset.range idx, BMap.get 8 k m1d) - (pen : ℤ)) * (p.num : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hsw
      push_cast at this; exact this
    have hstep1 : (VNum : ℝ) / (D : ℝ) ≤ 2 / p.toReal +
        ((∑ k ∈ Finset.range idx, (BMap.get 8 k m1d : ℝ)) - (pen : ℝ)) / (D : ℝ) := by
      unfold FFrac.toReal
      have hmul : ((VNum : ℝ) / (D : ℝ)) * ((D : ℝ) * (p.num : ℝ)) = (VNum : ℝ) * (p.num : ℝ) := by field_simp
      have hmul2 : (2 / ((p.num : ℝ) / (p.den : ℝ)) +
          ((∑ k ∈ Finset.range idx, (BMap.get 8 k m1d : ℝ)) - (pen : ℝ)) / (D : ℝ)) *
          ((D : ℝ) * (p.num : ℝ)) =
          2 * (D : ℝ) * (p.den : ℝ) +
            ((∑ k ∈ Finset.range idx, (BMap.get 8 k m1d : ℝ)) - (pen : ℝ)) * (p.num : ℝ) := by
        field_simp
      exact le_of_mul_le_mul_right (by linarith) (mul_pos hD_pos hpn_pos)
    -- Show `xZ f z ≤ lam * p.toReal` and `0 < xZ f z`
    have hxpos : 0 < xZ f z := by
      unfold xZ
      have h1 : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz
      have h2 : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
      positivity
    have hxle_lam : xZ f z ≤ lam * p.toReal := by
      rw [hp_eq]
      by_cases htop : idx = B
      · have hx1 : xZ f z ≤ 1 := by
          unfold xZ
          have h1 : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz
          rw [div_le_one h1]
          exact_mod_cast max_le (pRad_le_natAbs f z) (Int.natAbs_pos.mpr hz)
        rw [htop, hbpB, mul_one]; linarith
      · have h0 : indGt f (b0 :: rest) lam idx z = 0 := by
          rcases hind01 idx with h0 | h1
          · exact h0
          · exact False.elim (by have := (hiff idx (by omega)).mp h1; omega)
        exact indGt_eq_zero_imp (by omega) (by simp [B] at hidx_le htop ⊢; omega) h0
    have h2div : 2 / p.toReal ≤ lam * (2 / xZ f z) := by
      have hlam_pos : 0 < lam := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ hp_pos hxpos]
      nlinarith
    rw [heval]
    linarith

private theorem credit_upper_bound (f : ℕ ≃ ℤ) {V ε : ℝ} {R1 : ℕ} (hR1 : 1 ≤ R1)
    (hbound : ∀ r ≥ R1, (T_Z f r : ℝ) < (V - ε) * (r : ℝ)) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ N ≥ R1,
      ∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ) ≤
        2 * C_f + (V - ε) * (2 * (harmonic N : ℝ)) := by
  set C_f : ℝ := ∑ r ∈ Finset.Icc 1 R1, (ERad f r : ℝ) / (r : ℝ) ^ 2
  have hCf_nn : 0 ≤ C_f := Finset.sum_nonneg (fun r _ => by positivity)
  refine ⟨C_f, hCf_nn, fun N hNR => ?_⟩
  have hE : ∀ r ≥ R1, (ERad f r : ℝ) < (V - 2 - ε) * (r : ℝ) := by
    intro r hr
    have hlt := hbound r hr
    have h2 : 2 * r ≤ T_Z f r := two_mul_le_T_Z f r
    have hsub : (ERad f r : ℝ) = (T_Z f r : ℝ) - 2 * (r : ℝ) := by
      unfold ERad; rw [Nat.cast_sub h2]; push_cast; ring
    rw [hsub]; linarith
  have hV2 : 0 ≤ V - 2 - ε := by
    have h0 := hE R1 le_rfl
    have hER : (0 : ℝ) ≤ (ERad f R1 : ℝ) := Nat.cast_nonneg _
    have hR1p : (0 : ℝ) < (R1 : ℝ) := by exact_mod_cast (by omega : 0 < R1)
    nlinarith
  have hsplit : ∑ r ∈ Finset.Icc 1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 ≤
      C_f + (V - 2 - ε) * (harmonic N : ℝ) := by
    have hunion : Finset.Icc 1 N = Finset.Icc 1 R1 ∪ Finset.Ioc R1 N := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 R1) (Finset.Ioc R1 N) :=
      Finset.disjoint_left.mpr (fun r h1 h2 => by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)
    rw [hunion, Finset.sum_union hdisj]
    have htail : ∑ r ∈ Finset.Ioc R1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2 ≤
        (V - 2 - ε) * (harmonic N : ℝ) := by
      calc ∑ r ∈ Finset.Ioc R1 N, (ERad f r : ℝ) / (r : ℝ) ^ 2
          ≤ ∑ r ∈ Finset.Ioc R1 N, (V - 2 - ε) / (r : ℝ) := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_Ioc] at hr
            have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            have hr1 : R1 ≤ r := by omega
            have h1 := hE r hr1
            rw [div_le_div_iff₀ (sq_pos_of_pos hrpos) hrpos]; nlinarith
        _ = (V - 2 - ε) * ∑ r ∈ Finset.Ioc R1 N, (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ (V - 2 - ε) * (harmonic N : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hV2
            rw [← harm_Icc_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr => by rw [Finset.mem_Ioc] at hr; rw [Finset.mem_Icc]; omega)
              (fun _ _ _ => by positivity)
    dsimp only [C_f]; linarith
  have hsum_eq : ∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ) =
      2 * (∑ z ∈ Zbox N, ((1 : ℝ) / ((max (pRad f z) 1 : ℕ) : ℝ) - 1 / (z.natAbs : ℝ))) +
      2 * (2 * (harmonic N : ℝ)) := by
    have hz2 : 2 * (2 * (harmonic N : ℝ)) = ∑ z ∈ Zbox N, (2 : ℝ) / (z.natAbs : ℝ) := by
      have : ∑ z ∈ Zbox N, (2 : ℝ) / (z.natAbs : ℝ) = 2 * ∑ z ∈ Zbox N, (1 : ℝ) / (z.natAbs : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      rw [this, Zbox_weight, harm_Icc_eq]
    rw [hz2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hza : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz0
    have hm : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    unfold xZ; field_simp; ring
  have htel := credit_telescoping f N
  rw [hsum_eq]; linarith

private theorem markov_small_xZ (f : ℕ ≃ ℤ) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∑ z ∈ Zbox N, (if xZ f z ≤ ρ then (1 : ℝ) else 0) / (z.natAbs : ℝ) ≤
      (ρ / 2) * ∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro z hz
  have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
  have hza : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz0
  have hxpos : 0 < xZ f z := by
    unfold xZ
    have hm : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    positivity
  split_ifs with hle
  · have h1 : (1 : ℝ) ≤ (ρ / 2) * (2 / xZ f z) := by
      have : (ρ / 2) * (2 / xZ f z) = ρ / xZ f z := by field_simp
      rw [this, one_le_div hxpos]; exact hle
    have := div_le_div_of_nonneg_right h1 (le_of_lt hza)
    rwa [mul_div_assoc] at this
  · simp only [zero_div]; positivity

private theorem band_pigeonhole (f : ℕ ≃ ℤ) {bps : List FFrac} (hbps : checkBpsStrict bps = true)
    (K : ℕ) (hK : 1 ≤ K) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hdisj : 3 * ρ ≤ (δ / (K : ℝ)) * (bpAt bps 1).toReal) (N : ℕ) :
    let lam : Fin K → ℝ := fun j => 1 + ((j.1 : ℝ) + 1) * (δ / (K : ℝ))
    ∃ j : Fin K,
      ∑ z ∈ Zbox N, badInd f bps (lam j) ρ z / (z.natAbs : ℝ) ≤
        (ρ / 2) * (∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ)) +
        ((bps.length - 1 : ℝ) / (K : ℝ)) * (2 * (harmonic N : ℝ)) := by
  intro lam
  obtain ⟨hlen, hbp0, _, _, hmono⟩ := checkBpsStrict_props hbps
  set B := bps.length - 1
  let badBand : Fin K → ℤ → ℝ := fun j z => by
    classical
    exact if ∃ i : ℕ, 0 < i ∧ i < B ∧ |xZ f z - lam j * (bpAt bps i).toReal| ≤ ρ then 1 else 0
  have hpt_band : ∀ z : ℤ, ∑ j : Fin K, badBand j z ≤ (B : ℝ) := by
    intro z
    let hit : Fin K → ℕ → ℝ := fun j i => by
      classical exact if |xZ f z - lam j * (bpAt bps i).toReal| ≤ ρ then (1 : ℝ) else 0
    have hsplit : ∀ j : Fin K, badBand j z ≤ ∑ i ∈ Finset.Ioo 0 B, hit j i := by
      intro j; dsimp only [badBand]
      split_ifs with hex
      · obtain ⟨i, hi0, hiB, hclose⟩ := hex
        have hmem : i ∈ Finset.Ioo 0 B := Finset.mem_Ioo.mpr ⟨hi0, hiB⟩
        have hle := Finset.single_le_sum (s := Finset.Ioo 0 B) (f := fun i => hit j i)
          (fun _ _ => by dsimp only [hit]; split_ifs <;> norm_num) hmem
        have h1 : hit j i = 1 := by dsimp only [hit]; simp [hclose]
        linarith
      · exact Finset.sum_nonneg (fun _ _ => by dsimp only [hit]; split_ifs <;> norm_num)
    have huniq : ∀ i ∈ Finset.Ioo 0 B, ∑ j : Fin K, hit j i ≤ (1 : ℝ) := by
      intro i hi
      rw [Finset.mem_Ioo] at hi
      have hbp_ge : (bpAt bps 1).toReal ≤ (bpAt bps i).toReal := by
        by_cases hi1 : i = 1
        · rw [hi1]
        · exact le_of_lt (hmono 1 i (by omega) (by omega))
      by_cases hex : ∃ j0 : Fin K, |xZ f z - lam j0 * (bpAt bps i).toReal| ≤ ρ
      · obtain ⟨j0, hj0⟩ := hex
        have hother : ∀ j : Fin K, j ≠ j0 → ¬ (|xZ f z - lam j * (bpAt bps i).toReal| ≤ ρ) := by
          intro j hne hclose
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          have hstep : δ / (K : ℝ) ≤ |lam j - lam j0| := by
            have hdiff : lam j - lam j0 = (((j.1 : ℤ) - (j0.1 : ℤ) : ℤ) : ℝ) * (δ / (K : ℝ)) := by
              dsimp only [lam]; push_cast; ring
            rw [hdiff, abs_mul, abs_of_pos (div_pos hδ hKpos)]
            have hne_z : (j.1 : ℤ) - (j0.1 : ℤ) ≠ 0 := by
              intro h; apply hne; exact Fin.ext (by omega)
            have habs1 : (1 : ℝ) ≤ |(((j.1 : ℤ) - (j0.1 : ℤ) : ℤ) : ℝ)| := by
              rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne_z
            nlinarith [div_pos hδ hKpos]
          have hbp1_pos : 0 < (bpAt bps 1).toReal := by rw [← hbp0]; exact hmono 0 1 (by omega) (by omega)
          have hprod : (δ / (K : ℝ)) * (bpAt bps 1).toReal ≤ |lam j - lam j0| * (bpAt bps i).toReal :=
            mul_le_mul hstep hbp_ge (le_of_lt hbp1_pos) (abs_nonneg _)
          have htri : |lam j - lam j0| * (bpAt bps i).toReal ≤ 2 * ρ := by
            have hbi_pos : 0 < (bpAt bps i).toReal := by linarith
            have halg : (lam j - lam j0) * (bpAt bps i).toReal =
                (xZ f z - lam j0 * (bpAt bps i).toReal) - (xZ f z - lam j * (bpAt bps i).toReal) := by ring
            have heq : |lam j - lam j0| * (bpAt bps i).toReal =
                |(xZ f z - lam j0 * (bpAt bps i).toReal) - (xZ f z - lam j * (bpAt bps i).toReal)| := by
              calc |lam j - lam j0| * (bpAt bps i).toReal
                  = |lam j - lam j0| * |(bpAt bps i).toReal| := by rw [abs_of_pos hbi_pos]
                _ = |(lam j - lam j0) * (bpAt bps i).toReal| := (abs_mul _ _).symm
                _ = _ := by rw [halg]
            rw [heq]
            calc |(xZ f z - lam j0 * (bpAt bps i).toReal) - (xZ f z - lam j * (bpAt bps i).toReal)|
                ≤ |xZ f z - lam j0 * (bpAt bps i).toReal| + |xZ f z - lam j * (bpAt bps i).toReal| := abs_sub _ _
              _ ≤ ρ + ρ := add_le_add hj0 hclose
              _ = 2 * ρ := by ring
          linarith
        calc ∑ j : Fin K, hit j i
            = hit j0 i := by
              rw [Finset.sum_eq_single j0]
              · intro j _ hne; dsimp only [hit]; simp [hother j hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
          _ ≤ 1 := by dsimp only [hit]; simp [hj0]
      · push Not at hex
        have h0 : ∑ j : Fin K, hit j i = 0 :=
          Finset.sum_eq_zero (fun j _ => by dsimp only [hit]; simp [not_le.mpr (hex j)])
        linarith
    calc ∑ j : Fin K, badBand j z
        ≤ ∑ j : Fin K, ∑ i ∈ Finset.Ioo 0 B, hit j i :=
          Finset.sum_le_sum (fun j _ => hsplit j)
      _ = ∑ i ∈ Finset.Ioo 0 B, ∑ j : Fin K, hit j i := Finset.sum_comm
      _ ≤ ∑ _i ∈ Finset.Ioo 0 B, (1 : ℝ) := Finset.sum_le_sum (fun i hi => huniq i hi)
      _ = ((Finset.Ioo 0 B).card : ℝ) := by simp
      _ ≤ (B : ℝ) := by exact_mod_cast (by rw [Nat.card_Ioo]; omega : (Finset.Ioo 0 B).card ≤ B)
  have hsum_all : ∑ j : Fin K, (∑ z ∈ Zbox N, badBand j z / (z.natAbs : ℝ)) ≤
      (B : ℝ) * (2 * (harmonic N : ℝ)) := by
    rw [Finset.sum_comm]
    calc ∑ z ∈ Zbox N, ∑ j : Fin K, badBand j z / (z.natAbs : ℝ)
        = ∑ z ∈ Zbox N, (∑ j : Fin K, badBand j z) / (z.natAbs : ℝ) := by
          apply Finset.sum_congr rfl; intro z _; rw [← Finset.sum_div]
      _ ≤ ∑ z ∈ Zbox N, (B : ℝ) / (z.natAbs : ℝ) := by
          apply Finset.sum_le_sum; intro z _
          exact div_le_div_of_nonneg_right (hpt_band z) (Nat.cast_nonneg _)
      _ = (B : ℝ) * ∑ z ∈ Zbox N, (1 : ℝ) / (z.natAbs : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      _ = (B : ℝ) * (2 * (harmonic N : ℝ)) := by rw [Zbox_weight, harm_Icc_eq]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_le_of_sum_le hne (show ∑ j : Fin K,
      (∑ z ∈ Zbox N, badBand j z / (z.natAbs : ℝ)) ≤
      ∑ _j : Fin K, (((B : ℝ) / (K : ℝ)) * (2 * (harmonic N : ℝ))) by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : (K : ℝ) * (((B : ℝ) / (K : ℝ)) * (2 * (harmonic N : ℝ))) =
        (B : ℝ) * (2 * (harmonic N : ℝ)) := by field_simp
    linarith)
  refine ⟨j0, ?_⟩
  have hdecomp : ∑ z ∈ Zbox N, badInd f bps (lam j0) ρ z / (z.natAbs : ℝ) ≤
      ∑ z ∈ Zbox N, (if xZ f z ≤ ρ then (1 : ℝ) else 0) / (z.natAbs : ℝ) +
      ∑ z ∈ Zbox N, badBand j0 z / (z.natAbs : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro z _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold badInd; dsimp only [badBand]
    by_cases h1 : xZ f z ≤ ρ <;>
    by_cases h2 : ∃ i : ℕ, 0 < i ∧ i < bps.length - 1 ∧ |xZ f z - lam j0 * (bpAt bps i).toReal| ≤ ρ <;>
    simp [B, h1, h2]
  have hB_cast : (B : ℝ) = (bps.length : ℝ) - 1 := by
    dsimp only [B]; rw [Nat.cast_sub (by omega : 1 ≤ bps.length)]; simp
  have hmk := markov_small_xZ f hρ N
  rw [hB_cast] at hj0
  linarith

def collectPosLabs (rats : List MGRat) (consChunks : List (List MSCon)) : List ℕ :=
  1 :: ((rats.flatMap fun rg => [rg.a.natAbs, rg.b]) ++
        (consChunks.flatMap fun ch => ch.flatMap fun c => (conLabels c).map Int.natAbs)).filter (0 < ·)

private theorem collectPosLabs_props (rats : List MGRat) (consChunks : List (List MSCon)) :
    let ms := collectPosLabs rats consChunks
    (∀ j : Fin ms.length, 0 < ms[j]) ∧
    (∀ ch ∈ consChunks, ∀ c ∈ ch, ∀ lab ∈ conLabels c, lab ≠ 0 → ∃ j : Fin ms.length, ms[j] = lab.natAbs) ∧
    (∀ rg ∈ rats, rg.a ≠ 0 → 0 < rg.b →
      (∃ j : Fin ms.length, ms[j] = rg.a.natAbs) ∧ (∃ j : Fin ms.length, ms[j] = rg.b)) := by
  intro ms
  have hmem_idx : ∀ m ∈ ms, ∃ j : Fin ms.length, ms[j] = m := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hj⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hpos_all : ∀ m ∈ ms, 0 < m := by
      intro m hm
      simp only [ms, collectPosLabs, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hm
      rcases hm with rfl | ⟨_, hpos⟩
      · exact Nat.zero_lt_one
      · exact hpos
    exact hpos_all _ (List.getElem_mem j.isLt)
  · intro ch hch c hc lab hlab hne
    apply hmem_idx
    simp only [ms, collectPosLabs, List.mem_cons, List.mem_filter, List.mem_append,
      List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    right
    refine ⟨Or.inr ⟨ch, hch, c, hc, lab, hlab, rfl⟩, Int.natAbs_pos.mpr hne⟩
  · intro rg hrg ha0 hb0
    constructor
    · apply hmem_idx
      simp only [ms, collectPosLabs, List.mem_cons, List.mem_filter, List.mem_append,
        List.mem_flatMap, decide_eq_true_eq]
      right; refine ⟨Or.inl ⟨rg, hrg, by simp⟩, Int.natAbs_pos.mpr ha0⟩
    · apply hmem_idx
      simp only [ms, collectPosLabs, List.mem_cons, List.mem_filter, List.mem_append,
        List.mem_flatMap, decide_eq_true_eq]
      right; refine ⟨Or.inl ⟨rg, hrg, by simp⟩, hb0⟩

/-- Per-`lam` aggregated dual sum bound combining all constraints, 2D potentials, and mod-16 cancellation. -/
private theorem cert_dual_sum_bound (f : ℕ ≃ ℤ) (hfree : ¬ HasMonotoneAP f 4)
    (cert : MSCert)
    (hB_lt : cert.bps.length - 1 < 256)
    (hrats_len : cert.pots.length = cert.rats.length)
    (hbps : checkBpsStrict cert.bps = true)
    (hrats : checkRats cert.rats = true)
    (hcons : ∀ ch ∈ cert.consChunks, ∀ c ∈ ch, checkCon cert.bps cert.rats c = true)
    (hpots : ∀ p ∈ cert.pots, checkRatPot (cert.bps.length - 1) p = true)
    (hrats2d : ∀ pk ∈ cert.pots.zipIdx 0, (pairRatMap (cert.bps.length - 1) pk.2 cert.consChunks pk.1).allZero = true)
    (E : ℕ) (hE1 : 1 ≤ E) {lam ρ : ℝ}
    (hlam1 : 1 < lam) (hlam_top : lam * (bpAt cert.bps (cert.bps.length - 2)).toReal < 1) (hρ : 0 < ρ) :
    let B : ℕ := cert.bps.length - 1
    let m1d := build1DMap B cert.consChunks cert.pots
    let pen := totalPen B cert.consChunks
    let C_bad_tot : ℝ := (cert.consChunks.map fun ch => (ch.map fun c => conCBad c).sum).sum
    let C_E_tot : ℝ := (cert.consChunks.map fun ch => (ch.map fun c => conCE B c).sum).sum
    ∃ C_j : ℝ, ∀ N : ℕ,
      ∑ z ∈ Zbox N, (BMap.eval 8 (fun k => indGt f cert.bps lam k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ) ≤
        C_bad_tot * (∑ z ∈ Zbox N, badInd f cert.bps lam ρ z / (z.natAbs : ℝ)) +
        (C_E_tot / (E : ℝ)) * (harmonic N : ℝ) + C_j := by
  intro B m1d pen C_bad_tot C_E_tot
  set ms := collectPosLabs cert.rats cert.consChunks
  obtain ⟨hms_pos, hms_labs, hms_rats⟩ := collectPosLabs_props cert.rats cert.consChunks
  set L : ℕ := ∏ j : Fin ms.length, (ms[j]) ^ E
  have hcons_all : ∃ C_c : ℝ, ∀ N : ℕ,
      (cert.consChunks.map fun ch => (ch.map fun c =>
        ((conTerms B c).1.map fun (_, idx, w) => (w : ℝ) * marg1D f cert.bps lam N idx).sum).sum).sum +
      (cert.consChunks.map fun ch => (ch.map fun c =>
        ((conTerms B c).2.1.map fun (_, _, hi, ti, w, ref) =>
          (w : ℝ) * canonPairAvg f cert.bps cert.rats lam ms E L N ref.1
            (if ref.2 then ti else hi) (if ref.2 then hi else ti)).sum).sum).sum ≤
      (pen : ℝ) * (2 * (harmonic N : ℝ)) +
      C_bad_tot * (∑ z ∈ Zbox N, badInd f cert.bps lam ρ z / (z.natAbs : ℝ)) +
      (C_E_tot / (E : ℝ)) * (harmonic N : ℝ) + C_c := by
    have hfold_ch : ∀ (chs : List (List MSCon)),
        (∀ ch ∈ chs, ∀ c ∈ ch, checkCon cert.bps cert.rats c = true) →
        (∀ ch ∈ chs, ∀ c ∈ ch, ∀ lab ∈ conLabels c, lab ≠ 0 → ∃ i : Fin ms.length, ms[i] = lab.natAbs) →
        ∃ C_c : ℝ, ∀ N : ℕ,
          (chs.map fun ch => (ch.map fun c =>
            ((conTerms B c).1.map fun (_, idx, w) => (w : ℝ) * marg1D f cert.bps lam N idx).sum).sum).sum +
          (chs.map fun ch => (ch.map fun c =>
            ((conTerms B c).2.1.map fun (_, _, hi, ti, w, ref) =>
              (w : ℝ) * canonPairAvg f cert.bps cert.rats lam ms E L N ref.1
                (if ref.2 then ti else hi) (if ref.2 then hi else ti)).sum).sum).sum ≤
          (chs.map fun ch => (ch.map fun c => ((conTerms B c).2.2 : ℝ)).sum).sum * (2 * (harmonic N : ℝ)) +
          (chs.map fun ch => (ch.map fun c => conCBad c).sum).sum *
            (∑ z ∈ Zbox N, badInd f cert.bps lam ρ z / (z.natAbs : ℝ)) +
          ((chs.map fun ch => (ch.map fun c => conCE B c).sum).sum / (E : ℝ)) * (harmonic N : ℝ) + C_c := by
      intro chs; induction chs with
      | nil => intro _ _; exact ⟨0, fun N => by simp⟩
      | cons ch rest ih =>
        intro hch_ok hch_ms
        have hfold_c : ∀ (cs : List MSCon),
            (∀ c ∈ cs, checkCon cert.bps cert.rats c = true) →
            (∀ c ∈ cs, ∀ lab ∈ conLabels c, lab ≠ 0 → ∃ i : Fin ms.length, ms[i] = lab.natAbs) →
            ∃ C1 : ℝ, ∀ N : ℕ,
              (cs.map fun c => ((conTerms B c).1.map fun (_, idx, w) => (w : ℝ) * marg1D f cert.bps lam N idx).sum).sum +
              (cs.map fun c => ((conTerms B c).2.1.map fun (_, _, hi, ti, w, ref) =>
                (w : ℝ) * canonPairAvg f cert.bps cert.rats lam ms E L N ref.1
                  (if ref.2 then ti else hi) (if ref.2 then hi else ti)).sum).sum ≤
              (cs.map fun c => ((conTerms B c).2.2 : ℝ)).sum * (2 * (harmonic N : ℝ)) +
              (cs.map fun c => conCBad c).sum *
                (∑ z ∈ Zbox N, badInd f cert.bps lam ρ z / (z.natAbs : ℝ)) +
              ((cs.map fun c => conCE B c).sum / (E : ℝ)) * (harmonic N : ℝ) + C1 := by
          intro cs; induction cs with
          | nil => intro _ _; exact ⟨0, fun N => by simp⟩
          | cons c rc ihc =>
            intro hcs_ok hcs_ms
            obtain ⟨Cc, hCc⟩ := con_gridAvg_bound f hfree hbps hlam1 hlam_top hρ
              ms hms_pos E hE1 c (hcs_ok c (by simp)) (hcs_ms c (by simp)) hms_rats
            obtain ⟨Cr, hCr⟩ := ihc (fun c' hc' => hcs_ok c' (by simp [hc'])) (fun c' hc' => hcs_ms c' (by simp [hc']))
            refine ⟨Cc + Cr, fun N => ?_⟩
            have h1 := hCc N; have h2 := hCr N
            simp only [List.map_cons, List.sum_cons, add_div, add_mul]
            linarith
        obtain ⟨C1, hC1⟩ := hfold_c ch (hch_ok ch (by simp)) (hch_ms ch (by simp))
        obtain ⟨C2, hC2⟩ := ih (fun ch' hch' => hch_ok ch' (by simp [hch'])) (fun ch' hch' => hch_ms ch' (by simp [hch']))
        refine ⟨C1 + C2, fun N => ?_⟩
        have h1 := hC1 N; have h2 := hC2 N
        simp only [List.map_cons, List.sum_cons, add_div, add_mul]
        linarith
    obtain ⟨Cc, hCc⟩ := hfold_ch cert.consChunks hcons hms_labs
    refine ⟨Cc, fun N => ?_⟩
    have h1 := hCc N
    rw [← totalPen_eq B cert.consChunks] at h1
    exact h1
  have hpots_all : ∃ C_p : ℝ, ∀ N : ℕ,
      (cert.pots.map fun p => ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * marg1D f cert.bps lam N idx).sum).sum ≤
      ((cert.pots.zipIdx 0).map fun (p, k) =>
        (p.weights.map fun (ix, iy, w) =>
          (w : ℝ) * canonPairAvg f cert.bps cert.rats lam ms E L N k (p.xs.getD ix 0) (p.ys.getD iy 0)).sum).sum + C_p := by
    have hfold_p : ∀ (ps : List RatPot) (k0 : ℕ),
        k0 + ps.length ≤ cert.rats.length →
        (∀ p ∈ ps, checkRatPot B p = true) →
        ∃ Cp : ℝ, ∀ N : ℕ,
          (ps.map fun p => ((pot1DTerms p).map fun (idx, w) => (w : ℝ) * marg1D f cert.bps lam N idx).sum).sum ≤
          ((ps.zipIdx k0).map fun (p, k) =>
            (p.weights.map fun (ix, iy, w) =>
              (w : ℝ) * canonPairAvg f cert.bps cert.rats lam ms E L N k (p.xs.getD ix 0) (p.ys.getD iy 0)).sum).sum + Cp := by
      intro ps; induction ps with
      | nil => intro k0 _ _; exact ⟨0, fun N => by simp⟩
      | cons p rest ih =>
        intro k0 hklen hps_ok
        obtain ⟨C1, hC1⟩ := checkRatPot_gridAvg f hbps hrats hlam1 hlam_top
          ms hms_pos E hE1 hms_rats k0 (by simp at hklen; omega) p (hps_ok p (by simp))
        obtain ⟨C2, hC2⟩ := ih (k0 + 1) (by simp at hklen; omega) (fun p' hp' => hps_ok p' (by simp [hp']))
        refine ⟨C1 + C2, fun N => ?_⟩
        have h1 := hC1 N; have h2 := hC2 N
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
        linarith
    exact hfold_p cert.pots 0 (by omega) hpots
  obtain ⟨Cc, hCc⟩ := hcons_all
  obtain ⟨Cp, hCp⟩ := hpots_all
  refine ⟨Cc + Cp, fun N => ?_⟩
  have h1 := hCc N
  have h2 := hCp N
  have hcancel := pairRatMap_sound hB_lt hrats_len hcons hpots hrats2d
    (fun k h t => canonPairAvg f cert.bps cert.rats lam ms E L N k h t)
  have h1d_sum :
      ∑ z ∈ Zbox N, (BMap.eval 8 (fun k => indGt f cert.bps lam k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ) =
      BMap.eval 8 (fun k => marg1D f cert.bps lam N k) m1d - (pen : ℝ) * (2 * (harmonic N : ℝ)) := by
    have hlin : ∀ (d : ℕ) (m : BMap),
        ∑ z ∈ Zbox N, BMap.eval d (fun k => indGt f cert.bps lam k z) m / (z.natAbs : ℝ) =
        BMap.eval d (fun k => marg1D f cert.bps lam N k) m := by
      intro d m
      simp_rw [BMap.eval_eq_sum_get]
      have hrew : ∑ z ∈ Zbox N, (∑ k ∈ Finset.range (2 ^ d), (BMap.get d k m : ℝ) * indGt f cert.bps lam k z) / (z.natAbs : ℝ) =
          ∑ z ∈ Zbox N, ∑ k ∈ Finset.range (2 ^ d), (BMap.get d k m : ℝ) * (indGt f cert.bps lam k z / (z.natAbs : ℝ)) := by
        apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrew, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.mul_sum]; rfl
    have hsub : ∑ z ∈ Zbox N, (BMap.eval 8 (fun k => indGt f cert.bps lam k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ) =
        (∑ z ∈ Zbox N, BMap.eval 8 (fun k => indGt f cert.bps lam k z) m1d / (z.natAbs : ℝ)) -
        (∑ z ∈ Zbox N, (pen : ℝ) / (z.natAbs : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z _; ring
    rw [hsub, hlin 8 m1d]
    have hpen : ∑ z ∈ Zbox N, (pen : ℝ) / (z.natAbs : ℝ) = (pen : ℝ) * (2 * (harmonic N : ℝ)) := by
      have : ∑ z ∈ Zbox N, (pen : ℝ) / (z.natAbs : ℝ) = (pen : ℝ) * ∑ z ∈ Zbox N, (1 : ℝ) / (z.natAbs : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      rw [this, Zbox_weight, harm_Icc_eq]
    rw [hpen]
  have hm1d_ev := build1DMap_eval hB_lt hcons hpots (fun k => marg1D f cert.bps lam N k)
  dsimp only [m1d] at h1d_sum
  rw [h1d_sum, hm1d_ev]
  linarith

/-- A multiscale certificate that passes the finite checks gives the rank-growth bound
`VNum / D` for every bijection avoiding monotone four-term progressions. -/
theorem uncond_multiscale_rank_growth (cert : MSCert)
    (hD : 0 < cert.D)
    (hB_lt : cert.bps.length - 1 < 256)
    (hrats_len : cert.pots.length = cert.rats.length)
    (hbps : checkBpsStrict cert.bps = true)
    (hrats : checkRats cert.rats = true)
    (hcons : ∀ ch ∈ cert.consChunks, ∀ c ∈ ch, checkCon cert.bps cert.rats c = true)
    (hpots : ∀ p ∈ cert.pots, checkRatPot (cert.bps.length - 1) p = true)
    (hrats2d : ∀ pk ∈ cert.pots.zipIdx 0, (pairRatMap (cert.bps.length - 1) pk.2 cert.consChunks pk.1).allZero = true)
    (h1d : check1DSweep cert.D cert.VNum cert.bps
      (build1DMap (cert.bps.length - 1) cert.consChunks cert.pots)
      (totalPen (cert.bps.length - 1) cert.consChunks) = true) :
    erdos_195_rank_growth_ge_stmt ((cert.VNum : ℚ) / (cert.D : ℚ)) := by
  intro f hfree ε hε R
  by_contra hcon
  push Not at hcon
  obtain ⟨hlen, hbp0, _, _, hmono⟩ := checkBpsStrict_props hbps
  set B : ℕ := cert.bps.length - 1
  set D_r : ℝ := (cert.D : ℝ)
  set V : ℝ := (cert.VNum : ℝ) / D_r
  set ε_r : ℝ := (ε : ℝ)
  have hD_pos : 0 < D_r := by dsimp only [D_r]; exact_mod_cast hD
  have hε_pos : 0 < ε_r := by dsimp only [ε_r]; exact_mod_cast hε
  have hV_nn : 0 ≤ V := by positivity
  set R1 : ℕ := max R 1
  have hR1 : 1 ≤ R1 := le_max_right R 1
  have hTZ_lt : ∀ r ≥ R1, (T_Z f r : ℝ) < (V - ε_r) * (r : ℝ) := by
    intro r hr
    have hq := hcon r (le_trans (le_max_left R 1) hr) (by omega)
    have hreal : (T_Z f r : ℝ) < (((cert.VNum : ℚ) / (cert.D : ℚ) - ε : ℚ) : ℝ) * (r : ℝ) := by
      exact_mod_cast hq
    simpa [V, D_r, ε_r] using hreal
  obtain ⟨C_f, hCf_nn, hcred⟩ := credit_upper_bound f hR1 hTZ_lt
  set C_bad_tot : ℝ := (cert.consChunks.map fun ch => (ch.map fun c => conCBad c).sum).sum
  set C_E_tot : ℝ := (cert.consChunks.map fun ch => (ch.map fun c => conCE B c).sum).sum
  have hCbad_nn : 0 ≤ C_bad_tot := by
    apply List.sum_nonneg; intro x hx; rcases List.mem_map.mp hx with ⟨ch, _, rfl⟩
    apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩
    unfold conCBad; positivity
  have hCE_nn : 0 ≤ C_E_tot := by
    apply List.sum_nonneg; intro x hx; rcases List.mem_map.mp hx with ⟨ch, _, rfl⟩
    apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩
    unfold conCE; apply List.sum_nonneg; intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; positivity
  obtain ⟨E0, hE0⟩ := exists_nat_gt ((8 * C_E_tot) / (2 * D_r * ε_r))
  set E : ℕ := max E0 1
  have hE1 : 1 ≤ E := le_max_right E0 1
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
  have hE_small : C_E_tot / (2 * D_r * (E : ℝ)) ≤ ε_r / 8 := by
    have hE_gt : (8 * C_E_tot) / (2 * D_r * ε_r) < (E : ℝ) :=
      lt_of_lt_of_le hE0 (by exact_mod_cast le_max_left E0 1)
    rw [div_lt_iff₀ (by positivity)] at hE_gt
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    linarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((8 * C_bad_tot * (B : ℝ)) / (D_r * ε_r))
  set K : ℕ := max K0 1
  have hK1 : 1 ≤ K := le_max_right K0 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_small : (C_bad_tot / D_r) * ((B : ℝ) / (K : ℝ)) ≤ ε_r / 8 := by
    have hK_gt : (8 * C_bad_tot * (B : ℝ)) / (D_r * ε_r) < (K : ℝ) :=
      lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1)
    rw [div_lt_iff₀ (by positivity)] at hK_gt
    have hrew : (C_bad_tot / D_r) * ((B : ℝ) / (K : ℝ)) = (C_bad_tot * (B : ℝ)) / (D_r * (K : ℝ)) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hbp_top_lt : (bpAt cert.bps (cert.bps.length - 2)).toReal < 1 := by
    have hlast := (checkBpsStrict_props hbps).2.2.1
    rw [← hlast]; exact hmono (cert.bps.length - 2) (cert.bps.length - 1) (by omega) (by omega)
  have hbp_top_pos : 0 ≤ (bpAt cert.bps (cert.bps.length - 2)).toReal := by
    rw [← hbp0]
    by_cases h2 : cert.bps.length = 2
    · have : cert.bps.length - 2 = 0 := by omega
      rw [this]
    · exact le_of_lt (hmono 0 (cert.bps.length - 2) (by omega) (by omega))
  set δ1 : ℝ := (1 - (bpAt cert.bps (cert.bps.length - 2)).toReal) / 2
  set δ2 : ℝ := ε_r / (8 * (V + 1))
  set δ : ℝ := min δ1 δ2
  have hδ_pos : 0 < δ := lt_min (by dsimp only [δ1]; linarith) (by positivity)
  let lam : Fin K → ℝ := fun j => 1 + ((j.1 : ℝ) + 1) * (δ / (K : ℝ))
  have hlam_gt1 : ∀ j : Fin K, 1 < lam j := fun j => by
    dsimp only [lam]; have : 0 < ((j.1 : ℝ) + 1) * (δ / (K : ℝ)) := by positivity
    linarith
  have hlam_le : ∀ j : Fin K, lam j ≤ 1 + δ := fun j => by
    dsimp only [lam]
    have hj : (j.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have : ((j.1 : ℝ) + 1) * (δ / (K : ℝ)) ≤ (K : ℝ) * (δ / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    rw [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at this
    linarith
  have hlam_top : ∀ j : Fin K, lam j * (bpAt cert.bps (cert.bps.length - 2)).toReal < 1 := fun j => by
    have h1 := hlam_le j
    have hδ1 : δ ≤ δ1 := min_le_left _ _
    have hle : lam j * (bpAt cert.bps (cert.bps.length - 2)).toReal ≤
        (1 + δ1) * (bpAt cert.bps (cert.bps.length - 2)).toReal :=
      mul_le_mul_of_nonneg_right (by linarith) hbp_top_pos
    have hlt2 : (1 + δ1) * (bpAt cert.bps (cert.bps.length - 2)).toReal < 1 := by
      dsimp only [δ1]
      have hprod : (1 - (bpAt cert.bps (cert.bps.length - 2)).toReal) *
          (2 - (bpAt cert.bps (cert.bps.length - 2)).toReal) > 0 :=
        mul_pos (by linarith) (by linarith)
      linarith
    linarith
  have hbp1_pos : 0 < (bpAt cert.bps 1).toReal := by rw [← hbp0]; exact hmono 0 1 (by omega) (by omega)
  set ρ1 : ℝ := ((δ / (K : ℝ)) * (bpAt cert.bps 1).toReal) / 3
  set ρ2 : ℝ := (ε_r * D_r) / (4 * (C_bad_tot + 1) * (V + 1))
  set ρ : ℝ := min ρ1 ρ2
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_disj : 3 * ρ ≤ (δ / (K : ℝ)) * (bpAt cert.bps 1).toReal := by
    have : ρ ≤ ρ1 := min_le_left _ _
    dsimp only [ρ1] at this; linarith
  have hρ_markov : (C_bad_tot / D_r) * ((ρ / 2) * V) ≤ ε_r / 8 := by
    have hle2 : ρ ≤ ρ2 := min_le_right _ _
    have h1 : C_bad_tot * V ≤ (C_bad_tot + 1) * (V + 1) := by
      have : 0 ≤ C_bad_tot + V + 1 := by linarith
      linarith
    have h2 : (C_bad_tot / D_r) * ((ρ / 2) * V) = (C_bad_tot * V * ρ) / (2 * D_r) := by ring
    rw [h2]
    have h3 : C_bad_tot * V * ρ ≤ ((C_bad_tot + 1) * (V + 1)) * ρ2 :=
      mul_le_mul h1 hle2 (le_of_lt hρ_pos) (by positivity)
    have h4 : ((C_bad_tot + 1) * (V + 1)) * ρ2 = (ε_r * D_r) / 4 := by
      dsimp only [ρ2]; field_simp
    rw [h4] at h3
    have h5 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * D_r)
    have h6 : (ε_r * D_r) / 4 / (2 * D_r) = ε_r / 8 := by field_simp; ring
    linarith
  set m1d := build1DMap B cert.consChunks cert.pots
  set pen := totalPen B cert.consChunks
  have hper_j : ∀ j : Fin K, ∃ C_j : ℝ, ∀ N : ℕ,
      ∑ z ∈ Zbox N, (BMap.eval 8 (fun k => indGt f cert.bps (lam j) k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ) ≤
        C_bad_tot * (∑ z ∈ Zbox N, badInd f cert.bps (lam j) ρ z / (z.natAbs : ℝ)) +
        (C_E_tot / (E : ℝ)) * (harmonic N : ℝ) + C_j := fun j =>
    cert_dual_sum_bound f hfree cert hB_lt hrats_len hbps hrats hcons hpots hrats2d E hE1
      (hlam_gt1 j) (hlam_top j) hρ_pos
  choose C_j hC_j using hper_j
  set C_max : ℝ := ∑ j : Fin K, |C_j j|
  have hC_j_le : ∀ j : Fin K, C_j j ≤ C_max := fun j =>
    le_trans (le_abs_self _) (Finset.single_le_sum (fun i _ => abs_nonneg (C_j i)) (Finset.mem_univ j))
  set C_const : ℝ := (1 + δ) * (2 * C_f) + (C_bad_tot / D_r) * (ρ * C_f) + C_max / D_r
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp ((4 * (|C_const| + 1)) / ε_r))
  set N : ℕ := max N0 R1
  have hNR : R1 ≤ N := le_max_right N0 R1
  have hH_pos : 0 < (harmonic N : ℝ) := by
    have : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hR1 hNR)
      linarith)
    linarith [RankGrowth.log_add_one_le_harmonic N]
  have hH_big : |C_const| + 1 < (ε_r / 2) * (2 * (harmonic N : ℝ)) := by
    have hexp : Real.exp ((4 * (|C_const| + 1)) / ε_r) < (N : ℝ) + 1 := by
      have : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 R1
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp, div_lt_iff₀ hε_pos] at hlog
    have hmul : Real.log ((N : ℝ) + 1) * ε_r ≤ (harmonic N : ℝ) * ε_r :=
      mul_le_mul_of_nonneg_right (RankGrowth.log_add_one_le_harmonic N) (le_of_lt hε_pos)
    have hpos_c : 0 < |C_const| + 1 := by positivity
    linarith
  obtain ⟨j0, hj0⟩ := band_pigeonhole f hbps K hK1 hδ_pos hρ_pos hρ_disj N
  have h1d_lower : V * (2 * (harmonic N : ℝ)) ≤
      lam j0 * (∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ)) +
      (1 / D_r) * (∑ z ∈ Zbox N, (BMap.eval 8 (fun k => indGt f cert.bps (lam j0) k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ)) := by
    have hpt : ∑ z ∈ Zbox N, V / (z.natAbs : ℝ) ≤
        ∑ z ∈ Zbox N, (lam j0 * ((2 / xZ f z) / (z.natAbs : ℝ)) +
          (1 / D_r) * ((BMap.eval 8 (fun k => indGt f cert.bps (lam j0) k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ))) := by
      apply Finset.sum_le_sum; intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
      have hsw := check1DSweep_sound f hD hbps hB_lt (hlam_gt1 j0) (hlam_top j0) m1d pen h1d z hz0
      have hdiv := div_le_div_of_nonneg_right hsw (Nat.cast_nonneg z.natAbs)
      have hrew : (lam j0 * (2 / xZ f z) +
          (BMap.eval 8 (fun k => indGt f cert.bps (lam j0) k z) m1d - (pen : ℝ)) / D_r) / (z.natAbs : ℝ) =
          lam j0 * ((2 / xZ f z) / (z.natAbs : ℝ)) +
          (1 / D_r) * ((BMap.eval 8 (fun k => indGt f cert.bps (lam j0) k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ)) := by
        ring
      change V / (z.natAbs : ℝ) ≤ _ at hdiv
      rw [hrew] at hdiv; exact hdiv
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hpt
    have hlhs : ∑ z ∈ Zbox N, V / (z.natAbs : ℝ) = V * (2 * (harmonic N : ℝ)) := by
      have : ∑ z ∈ Zbox N, V / (z.natAbs : ℝ) = V * ∑ z ∈ Zbox N, (1 : ℝ) / (z.natAbs : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      rw [this, Zbox_weight, harm_Icc_eq]
    linarith
  have hcr := hcred N hNR
  have hcr_nn : 0 ≤ ∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ) := by
    apply Finset.sum_nonneg; intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hxpos : 0 < xZ f z := by
      unfold xZ
      have h1 : (0 : ℝ) < (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hz0
      have h2 : (0 : ℝ) < ((max (pRad f z) 1 : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
      positivity
    positivity
  have hVε_nn : 0 ≤ V - ε_r := by
    by_contra hlt; push Not at hlt
    have h1 := hTZ_lt R1 le_rfl
    have hR1p : (0 : ℝ) < (R1 : ℝ) := by exact_mod_cast (by omega : 0 < R1)
    have hTnn : (0 : ℝ) ≤ (T_Z f R1 : ℝ) := Nat.cast_nonneg _
    have hneg : (V - ε_r) * (R1 : ℝ) < 0 := mul_neg_of_neg_of_pos hlt hR1p
    linarith
  have h2H_pos : 0 < 2 * (harmonic N : ℝ) := by linarith
  have hterm1 : lam j0 * (∑ z ∈ Zbox N, (2 / xZ f z) / (z.natAbs : ℝ)) ≤
      (1 + δ) * (2 * C_f) + (V - ε_r + ε_r / 8) * (2 * (harmonic N : ℝ)) := by
    have hm1 := mul_le_mul (hlam_le j0) hcr hcr_nn (by linarith)
    have hδV : δ * (V - ε_r) ≤ ε_r / 8 := by
      have hδ2 : δ ≤ δ2 := min_le_right _ _
      have h1 : δ * (V - ε_r) ≤ δ2 * (V + 1) :=
        mul_le_mul hδ2 (by linarith) hVε_nn (by positivity)
      have h2 : δ2 * (V + 1) = ε_r / 8 := by dsimp only [δ2]; field_simp
      linarith
    have h3 : (1 + δ) * (V - ε_r) ≤ V - ε_r + ε_r / 8 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt h2H_pos)
    have hexp : (1 + δ) * (2 * C_f + (V - ε_r) * (2 * (harmonic N : ℝ))) =
        (1 + δ) * (2 * C_f) + ((1 + δ) * (V - ε_r)) * (2 * (harmonic N : ℝ)) := by ring
    linarith
  have hbad_ub : (C_bad_tot / D_r) * (∑ z ∈ Zbox N, badInd f cert.bps (lam j0) ρ z / (z.natAbs : ℝ)) ≤
      (C_bad_tot / D_r) * (ρ * C_f) + (ε_r / 8 + ε_r / 8) * (2 * (harmonic N : ℝ)) := by
    have h1 : ∑ z ∈ Zbox N, badInd f cert.bps (lam j0) ρ z / (z.natAbs : ℝ) ≤
        ρ * C_f + ((ρ / 2) * V + (B : ℝ) / (K : ℝ)) * (2 * (harmonic N : ℝ)) := by
      have hB_cast : (B : ℝ) = (cert.bps.length : ℝ) - 1 := by
        dsimp only [B]; rw [Nat.cast_sub (by omega : 1 ≤ cert.bps.length)]; simp
      rw [← hB_cast] at hj0
      have hm := mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ ρ / 2)
      have hVε_le : (V - ε_r) * (2 * (harmonic N : ℝ)) ≤ V * (2 * (harmonic N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h2H_pos)
      have hmul_v := mul_le_mul_of_nonneg_left hVε_le (by positivity : (0 : ℝ) ≤ ρ / 2)
      linarith
    have hm2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C_bad_tot / D_r)
    have hcoeff : (C_bad_tot / D_r) * ((ρ / 2) * V + (B : ℝ) / (K : ℝ)) ≤ ε_r / 8 + ε_r / 8 := by
      rw [mul_add]; linarith [hρ_markov, hK_small]
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff (le_of_lt h2H_pos)
    have hexp : (C_bad_tot / D_r) * (ρ * C_f + ((ρ / 2) * V + (B : ℝ) / (K : ℝ)) * (2 * (harmonic N : ℝ))) =
        (C_bad_tot / D_r) * (ρ * C_f) + ((C_bad_tot / D_r) * ((ρ / 2) * V + (B : ℝ) / (K : ℝ))) * (2 * (harmonic N : ℝ)) := by ring
    linarith
  have hdual_ub : (1 / D_r) * (∑ z ∈ Zbox N, (BMap.eval 8 (fun k => indGt f cert.bps (lam j0) k z) m1d - (pen : ℝ)) / (z.natAbs : ℝ)) ≤
      (C_bad_tot / D_r) * (∑ z ∈ Zbox N, badInd f cert.bps (lam j0) ρ z / (z.natAbs : ℝ)) +
      (ε_r / 8) * (2 * (harmonic N : ℝ)) + C_max / D_r := by
    have hj := hC_j j0 N
    have hm := mul_le_mul_of_nonneg_left hj (le_of_lt (one_div_pos.mpr hD_pos))
    have hE_rew : (1 / D_r) * ((C_E_tot / (E : ℝ)) * (harmonic N : ℝ)) =
        (C_E_tot / (2 * D_r * (E : ℝ))) * (2 * (harmonic N : ℝ)) := by ring
    have hE_le : (C_E_tot / (2 * D_r * (E : ℝ))) * (2 * (harmonic N : ℝ)) ≤
        (ε_r / 8) * (2 * (harmonic N : ℝ)) :=
      mul_le_mul_of_nonneg_right hE_small (le_of_lt h2H_pos)
    have hCm : (1 / D_r) * C_j j0 ≤ C_max / D_r := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hC_j_le j0) (le_of_lt hD_pos)
    have hCb_rew : (1 / D_r) * (C_bad_tot * (∑ z ∈ Zbox N, badInd f cert.bps (lam j0) ρ z / (z.natAbs : ℝ))) =
        (C_bad_tot / D_r) * (∑ z ∈ Zbox N, badInd f cert.bps (lam j0) ρ z / (z.natAbs : ℝ)) := by ring
    linarith
  have hCconst_le : C_const ≤ |C_const| := le_abs_self _
  have hcomb : V * (2 * (harmonic N : ℝ)) ≤
      (V - ε_r / 2) * (2 * (harmonic N : ℝ)) + C_const := by
    dsimp only [C_const]; linarith
  have hexp_v : (V - ε_r / 2) * (2 * (harmonic N : ℝ)) =
      V * (2 * (harmonic N : ℝ)) - (ε_r / 2) * (2 * (harmonic N : ℝ)) := by ring
  linarith


/-! ## Depth-8 `FTree` Breakpoint Table & Compositional Range Checkers -/

/-- Depth-8 binary tree storing up to `256` breakpoints (`O(8)` kernel lookup, without traversing the list). -/
inductive FTree where
  | empty : FTree
  | leaf (v : FFrac) : FTree
  | node (l r : FTree) : FTree

def FTree.get : ℕ → ℕ → FTree → FFrac
  | _, _, .empty => ⟨0, 1⟩
  | 0, _, .leaf v => v
  | d + 1, k, .node l r => if k % 2 == 0 then FTree.get d (k / 2) l else FTree.get d (k / 2) r
  | _, _, _ => ⟨0, 1⟩

def FTree.toList (B : ℕ) (t : FTree) : List FFrac :=
  (List.range (B + 1)).map (fun i => t.get 8 i)

def checkBpsStep (t : FTree) (i : ℕ) : Bool :=
  let a := t.get 8 i
  let b := t.get 8 (i + 1)
  Nat.blt 0 b.den && Nat.blt (a.num * b.den) (b.num * a.den)

def checkBpsRange (t : FTree) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, cnt + 1 => checkBpsStep t lo && checkBpsRange t (lo + 1) cnt

def checkStepLeT (t : FTree) (a b : ℤ) (i j : ℕ) : Bool :=
  let bi := t.get 8 i
  let bj := t.get 8 j
  Nat.ble (a.natAbs * bi.num * bj.den) (b.natAbs * bj.num * bi.den)

def checkConT (B : ℕ) (t : FTree) (rats : List MGRat) (c : MSCon) : Bool :=
  let (_, pterms, _) := conTerms B c
  let refsOk := pterms.all fun (u, v, _, _, _, ref) => checkRatRef rats u v ref
  let geomOk := match c with
    | .f3a p q U3i r2i f3i f4i _ =>
        Nat.blt 0 q && Nat.blt q p && Nat.blt p (2 * q) &&
        Nat.blt 0 r2i && Nat.blt r2i B &&
        Nat.blt 0 f3i && Nat.blt f3i U3i && Nat.ble U3i B &&
        Nat.blt 0 f4i && Nat.blt f4i B &&
        checkStepLeT t ((p - q : ℕ) : ℤ) (q : ℤ) B r2i &&
        checkStepLeT t (q : ℤ) ((p + q : ℕ) : ℤ) B f3i &&
        checkStepLeT t ((p + q : ℕ) : ℤ) ((2 * p + q : ℕ) : ℤ) U3i f4i
    | .ap4 M x d loi hi twi loxi vi loyi ui lozi _ _ _ _ _ =>
        let w := x - d; let yl := x + d; let z := x + 2 * d
        Nat.blt 0 M && d != 0 && x != 0 && yl != 0 && z != 0 &&
        Nat.blt loi hi && Nat.ble hi B &&
        Nat.blt loxi vi && Nat.ble vi B &&
        Nat.blt loyi ui && Nat.ble ui B && Nat.ble lozi B &&
        (w == 0 || (Nat.blt 0 twi && Nat.ble twi B &&
          checkStepLeT t w x (effHiIdx M w hi twi) (effLoIdx M x loi loxi))) &&
        checkStepLeT t x yl (effHiIdx M x hi vi) (effLoIdx M yl loi loyi) &&
        checkStepLeT t yl z (effHiIdx M yl hi ui) (effLoIdx M z loi lozi)
    | .fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i _ _ _ _ _ _ _ =>
        let p1 := 2 * a - d; let p2 := 3 * a - 2 * d
        let q1 := 2 * d - a; let q2 := 3 * d - 2 * a
        Nat.blt 0 M && a != 0 && d != 0 && a != d &&
        p1 != 0 && p2 != 0 && q1 != 0 && q2 != 0 &&
        Nat.blt loi hi && Nat.ble hi B &&
        Nat.blt 0 tai && Nat.ble tai B && Nat.blt lop1i vi && Nat.ble vi B && Nat.ble lop2i B &&
        Nat.blt 0 tdi && Nat.ble tdi B && Nat.blt loq1i ui && Nat.ble ui B && Nat.ble loq2i B &&
        checkStepLeT t a p1 (effHiIdx M a hi tai) (effLoIdx M p1 loi lop1i) &&
        checkStepLeT t p1 p2 (effHiIdx M p1 hi vi) (effLoIdx M p2 loi lop2i) &&
        checkStepLeT t d q1 (effHiIdx M d hi tdi) (effLoIdx M q1 loi loq1i) &&
        checkStepLeT t q1 q2 (effHiIdx M q1 hi ui) (effLoIdx M q2 loi loq2i)
    | .glue M a b pi qi _ bins _ _ _ _ =>
        Nat.blt 0 M && a != 0 && b != 0 &&
        Nat.blt 0 pi && Nat.blt pi B && Nat.blt 0 qi && Nat.blt qi B &&
        checkGlueBins B 0 bins
  refsOk && geomOk

def check1DSweepRange (D VNum : ℕ) (t : FTree) (m1d : BMap) : ℕ → ℕ → ℤ → Option ℤ
  | _, 0, tot => some tot
  | idx, cnt + 1, tot =>
      let p := t.get 8 idx
      if decide ((VNum : ℤ) * (p.num : ℤ) ≤ 2 * (D : ℤ) * (p.den : ℤ) + tot * (p.num : ℤ)) then
        check1DSweepRange D VNum t m1d (idx + 1) cnt (tot + BMap.get 8 idx m1d)
      else none

theorem FTree.toList_length (B : ℕ) (t : FTree) : (t.toList B).length = B + 1 := by
  simp [FTree.toList]

private theorem bpAt_toList (B : ℕ) (t : FTree) {i : ℕ} (hi : i ≤ B) :
    bpAt (t.toList B) i = t.get 8 i := by
  unfold bpAt FTree.toList
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

theorem checkBpsRange_add (t : FTree) : ∀ (n1 lo n2 : ℕ),
    checkBpsRange t lo n1 = true → checkBpsRange t (lo + n1) n2 = true →
    checkBpsRange t lo (n1 + n2) = true := by
  intro n1; induction n1 with
  | zero => intro lo n2 _ h2; simpa using h2
  | succ n1 ih =>
    intro lo n2 h1 h2
    simp only [checkBpsRange, Bool.and_eq_true] at h1
    have hr : lo + 1 + n1 = lo + (n1 + 1) := by omega
    rw [← hr] at h2
    have hrec := ih (lo + 1) n2 h1.2 h2
    have hadd : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [hadd]
    simp only [checkBpsRange, Bool.and_eq_true]
    exact ⟨h1.1, hrec⟩

private theorem checkBpsStrictAux_of_range (t : FTree) : ∀ (cnt lo : ℕ),
    checkBpsRange t lo cnt = true →
    (t.get 8 (lo + cnt)).num = (t.get 8 (lo + cnt)).den →
    0 < (t.get 8 (lo + cnt)).den →
    checkBpsStrictAux (t.get 8 lo) ((List.range cnt).map fun k => t.get 8 (lo + 1 + k)) = true := by
  intro cnt; induction cnt with
  | zero =>
    intro lo _ hnum hden
    simp only [List.range_zero, List.map_nil, checkBpsStrictAux, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq]
    exact ⟨by simpa using hnum, by simpa using hden⟩
  | succ c ih =>
    intro lo hr hnum hden
    simp only [checkBpsRange, checkBpsStep, Bool.and_eq_true] at hr
    have hmap : (List.range (c + 1)).map (fun k => t.get 8 (lo + 1 + k)) =
        t.get 8 (lo + 1) :: (List.range c).map (fun k => t.get 8 (lo + 1 + 1 + k)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro k _; dsimp only [Function.comp_apply]; congr 1; omega
    rw [hmap]
    simp only [checkBpsStrictAux, Bool.and_eq_true]
    have hadd : lo + 1 + c = lo + (c + 1) := by omega
    refine ⟨hr.1, ih (lo + 1) hr.2 (by rwa [hadd]) (by rwa [hadd])⟩

theorem checkBpsStrict_of_range (B : ℕ) (t : FTree) (hB1 : 1 ≤ B)
    (h0n : (t.get 8 0).num = 0) (h0d : 0 < (t.get 8 0).den) (h1n : 0 < (t.get 8 1).num)
    (hBn : (t.get 8 B).num = (t.get 8 B).den) (hBd : 0 < (t.get 8 B).den)
    (hr : checkBpsRange t 0 B = true) :
    checkBpsStrict (t.toList B) = true := by
  have hB_eq : B = (B - 1) + 1 := by omega
  have hlist : t.toList B = t.get 8 0 :: t.get 8 1 :: (List.range (B - 1)).map (fun k => t.get 8 (2 + k)) := by
    unfold FTree.toList
    rw [hB_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h1 : (List.range (B - 1 + 1)).map (fun k => t.get 8 (k + 1)) =
        t.get 8 1 :: (List.range (B - 1)).map (fun k => t.get 8 (2 + k)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro k _; dsimp only [Function.comp_apply]; congr 1; omega
    simpa [Function.comp_def] using congrArg (t.get 8 0 :: ·) h1
  rw [hlist]
  rw [hB_eq] at hr
  simp only [checkBpsRange, checkBpsStep, Bool.and_eq_true] at hr
  simp only [checkBpsStrict, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq]
  have h1B : 1 + (B - 1) = B := by omega
  have haux := checkBpsStrictAux_of_range t (B - 1) 1 hr.2
    (by rw [h1B]; exact hBn)
    (by rw [h1B]; exact hBd)
  refine ⟨⟨⟨⟨⟨h0n, h0d⟩, by simp only [Nat.blt_eq] at hr; exact hr.1.1⟩, h1n⟩,
    by simp only [Nat.blt_eq] at hr; exact hr.1.2⟩, haux⟩

private theorem checkStepLe_toList (B : ℕ) (t : FTree) (a b : ℤ) {i j : ℕ}
    (hi : i ≤ B) (hj : j ≤ B) :
    checkStepLe (t.toList B) a b i j = checkStepLeT t a b i j := by
  unfold checkStepLe checkStepLeT
  rw [bpAt_toList B t hi, bpAt_toList B t hj]

theorem checkConT_sound (B : ℕ) (t : FTree) (rats : List MGRat) (c : MSCon)
    (h : checkConT B t rats c = true) : checkCon (t.toList B) rats c = true := by
  unfold checkConT at h
  unfold checkCon
  have hlen : (t.toList B).length - 1 = B := by rw [FTree.toList_length]; omega
  rw [hlen]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hg := h.2
  cases c with
  | f3a p q U3i r2i f3i f4i y =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hg ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hs1⟩, hs2⟩, hs3⟩ := hg
    rw [checkStepLe_toList B t _ _ le_rfl (by omega),
        checkStepLe_toList B t _ _ le_rfl (by omega),
        checkStepLe_toList B t _ _ h8 (by omega)]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hs1⟩, hs2⟩, hs3⟩
  | ap4 M x d loi hi twi loxi vi loyi ui lozi y rw rx ry rz =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.blt_eq, Nat.ble_eq] at hg ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hw⟩, hs2⟩, hs3⟩ := hg
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases hw with hw0 | ⟨⟨htw0, htwB⟩, hs1⟩
      · exact Or.inl hw0
      · right; refine ⟨⟨htw0, htwB⟩, ?_⟩
        rwa [checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)]
    · rwa [checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)]
    · rwa [checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)]
  | fork6 M a d loi hi tai lop1i vi lop2i tdi loq1i ui loq2i y ra rp1 rp2 rd rq1 rq2 =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq, Nat.ble_eq] at hg ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩ := hg
    rw [checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega),
        checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega),
        checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega),
        checkStepLe_toList B t _ _ (by unfold effHiIdx; split_ifs <;> omega) (by unfold effLoIdx; split_ifs <;> omega)]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩
  | glue M a b pi qi sgn bins y rab rma rmb => exact hg

def BMap.getEq : ℕ → BMap → BMap → Bool
  | _, .empty, .empty => true
  | 0, .leaf a, .leaf b => a == b
  | 0, .leaf a, .empty => a == 0
  | 0, .empty, .leaf b => b == 0
  | d + 1, .node l1 r1, .node l2 r2 => BMap.getEq d l1 l2 && BMap.getEq d r1 r2
  | d + 1, .node l1 r1, .empty => BMap.getEq d l1 .empty && BMap.getEq d r1 .empty
  | d + 1, .empty, .node l2 r2 => BMap.getEq d .empty l2 && BMap.getEq d .empty r2
  | _, _, _ => false

private theorem BMap.get_eq_of_getEq : ∀ (d : ℕ) (m1 m2 : BMap),
    BMap.getEq d m1 m2 = true → ∀ k, BMap.get d k m1 = BMap.get d k m2 := by
  intro d; induction d with
  | zero =>
    intro m1 m2 h k
    cases m1 <;> cases m2 <;> simp only [BMap.getEq, BMap.get, beq_iff_eq] at h ⊢
    all_goals first | rfl | exact h | exact h.symm | simp at h
  | succ d ih =>
    intro m1 m2 h k
    cases m1 with
    | empty =>
      cases m2 with
      | empty => rfl
      | leaf _ => simp [BMap.getEq] at h
      | node l2 r2 =>
        simp only [BMap.getEq, Bool.and_eq_true] at h
        simp only [BMap.get]
        split_ifs
        · simpa [BMap.get] using ih .empty l2 h.1 (k / 2)
        · simpa [BMap.get] using ih .empty r2 h.2 (k / 2)
    | leaf _ => cases m2 <;> simp [BMap.getEq] at h
    | node l1 r1 =>
      cases m2 with
      | empty =>
        simp only [BMap.getEq, Bool.and_eq_true] at h
        simp only [BMap.get]
        split_ifs
        · simpa [BMap.get] using ih l1 .empty h.1 (k / 2)
        · simpa [BMap.get] using ih r1 .empty h.2 (k / 2)
      | leaf _ => simp [BMap.getEq] at h
      | node l2 r2 =>
        simp only [BMap.getEq, Bool.and_eq_true] at h
        simp only [BMap.get]
        split_ifs
        · exact ih l1 l2 h.1 (k / 2)
        · exact ih r1 r2 h.2 (k / 2)

theorem check1DSweepRange_add (D VNum : ℕ) (t : FTree) (m1d : BMap) :
    ∀ (n1 lo n2 : ℕ) (tot0 tot1 tot2 : ℤ),
    check1DSweepRange D VNum t m1d lo n1 tot0 = some tot1 →
    check1DSweepRange D VNum t m1d (lo + n1) n2 tot1 = some tot2 →
    check1DSweepRange D VNum t m1d lo (n1 + n2) tot0 = some tot2 := by
  intro n1; induction n1 with
  | zero =>
    intro lo n2 tot0 tot1 tot2 h1 h2
    simp only [check1DSweepRange, Option.some.injEq] at h1; subst h1
    simpa using h2
  | succ n1 ih =>
    intro lo n2 tot0 tot1 tot2 h1 h2
    simp only [check1DSweepRange] at h1
    split_ifs at h1 with hle
    have hr : lo + 1 + n1 = lo + (n1 + 1) := by omega
    rw [← hr] at h2
    have hrec := ih (lo + 1) n2 (tot0 + BMap.get 8 lo m1d) tot1 tot2 h1 h2
    have hadd : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [hadd]; simp only [check1DSweepRange, hle, ↓reduceIte]; exact hrec

private theorem check1DSweepAux_of_range (D VNum : ℕ) (t : FTree) (m1d m1d' : BMap)
    (hget : ∀ k, BMap.get 8 k m1d = BMap.get 8 k m1d') :
    ∀ (cnt idx : ℕ) (tot totOut : ℤ),
    check1DSweepRange D VNum t m1d' idx cnt tot = some totOut →
    check1DSweepAux D VNum m1d idx tot ((List.range cnt).map fun k => t.get 8 (idx + k)) = true := by
  intro cnt; induction cnt with
  | zero => intro _ _ _ _; simp [check1DSweepAux]
  | succ c ih =>
    intro idx tot totOut hr
    simp only [check1DSweepRange] at hr
    split_ifs at hr with hle
    have hmap : (List.range (c + 1)).map (fun k => t.get 8 (idx + k)) =
        t.get 8 idx :: (List.range c).map (fun k => t.get 8 (idx + 1 + k)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro k _; dsimp only [Function.comp_apply]; congr 1; omega
    rw [hmap]; simp only [check1DSweepAux, Bool.and_eq_true, hget idx]
    exact ⟨hle, ih (idx + 1) (tot + BMap.get 8 idx m1d') totOut hr⟩

theorem check1DSweep_of_range (D VNum B : ℕ) (t : FTree) (m1d m1d' : BMap) (pen : ℕ) (totOut : ℤ)
    (heq : BMap.getEq 8 m1d m1d' = true)
    (hr : check1DSweepRange D VNum t m1d' 1 B (BMap.get 8 0 m1d' - (pen : ℤ)) = some totOut) :
    check1DSweep D VNum (t.toList B) m1d pen = true := by
  have hget := BMap.get_eq_of_getEq 8 m1d m1d' heq
  have hlist : t.toList B = t.get 8 0 :: (List.range B).map (fun k => t.get 8 (1 + k)) := by
    unfold FTree.toList
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; dsimp only [Function.comp_apply]; congr 1; omega
  rw [hlist]; simp only [check1DSweep, hget 0]
  exact check1DSweepAux_of_range D VNum t m1d m1d' hget B 1 (BMap.get 8 0 m1d' - (pen : ℤ)) totOut hr

end Erdos195.MultiScale
