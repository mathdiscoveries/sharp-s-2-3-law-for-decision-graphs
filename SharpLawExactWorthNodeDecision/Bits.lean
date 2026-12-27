/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Expectations over independent bits, and a variational lower bound for the explained variance

For `0 < p < 1` the input probabilities are positive and add up to 1. `bitMean_bit` is the independence of one bit from a
function that does not depend on it. `le_explainedVar` replaces the Cauchy–Schwarz step of the written proof: if `E f = 0`
and `L` takes equal values on inputs that end at the same sink, then `2 E[f L] - E[L²]` is at most the explained variance.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators

variable {n : ℕ} {p : ℝ}

theorem bitProb_pos (hp : 0 < p) (hp1 : p < 1) (x : Fin n → Bool) : 0 < bitProb p x :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith

theorem sum_bitProb (p : ℝ) : ∑ x : Fin n → Bool, bitProb p x = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) (fun _ b => if b then p else 1 - p)
  simp only [Fintype.piFinset_univ] at h
  unfold bitProb
  rw [← h]
  simp

theorem bitMean_const (p r : ℝ) : bitMean p (fun _ : Fin n → Bool => r) = r := by
  rw [bitMean, ← Finset.sum_mul, sum_bitProb, one_mul]

theorem bitMean_add (h k : (Fin n → Bool) → ℝ) : bitMean p (fun x => h x + k x) = bitMean p h + bitMean p k := by
  simp only [bitMean, mul_add, Finset.sum_add_distrib]

theorem bitMean_sub (h k : (Fin n → Bool) → ℝ) : bitMean p (fun x => h x - k x) = bitMean p h - bitMean p k := by
  simp only [bitMean, mul_sub, Finset.sum_sub_distrib]

theorem bitMean_mul_left (r : ℝ) (h : (Fin n → Bool) → ℝ) : bitMean p (fun x => r * h x) = r * bitMean p h := by
  simp only [bitMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem bitMean_sum {ι : Type*} (s : Finset ι) (h : ι → (Fin n → Bool) → ℝ) :
    bitMean p (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, bitMean p (h i) := by
  simp only [bitMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem bitMean_mono (hp : 0 < p) (hp1 : p < 1) {h k : (Fin n → Bool) → ℝ} (hk : ∀ x, h x ≤ k x) :
    bitMean p h ≤ bitMean p k :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hk x) (bitProb_pos hp hp1 x).le

theorem bitProb_update (u : Fin n) (x : Fin n → Bool) (b : Bool) :
    bitProb p (Function.update x u b) = (if b then p else 1 - p) * ∏ i ∈ Finset.univ.erase u, if x i then p else 1 - p := by
  rw [bitProb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The feature tested at a node is a fresh bit: this is the source of the recursions (1.1) and (1.2) of the written
proof. -/
theorem bitMean_bit (u : Fin n) (α β : ℝ) (h : (Fin n → Bool) → ℝ) (hu : ∀ x b, h (Function.update x u b) = h x) :
    bitMean p (fun x => (if x u then α else β) * h x) = (p * α + (1 - p) * β) * bitMean p h := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x u (!x u)
      invFun := fun x => Function.update x u (!x u)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hsym (g : (Fin n → Bool) → ℝ) : 2 * ∑ x, g x = ∑ x, (g x + g (e x)) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp e g]; ring
  have h2 : 2 * bitMean p (fun x => (if x u then α else β) * h x) =
      2 * ((p * α + (1 - p) * β) * bitMean p h) := by
    rw [mul_left_comm, bitMean, bitMean, hsym, hsym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : bitProb p x = (if x u then p else 1 - p) * ∏ i ∈ Finset.univ.erase u, if x i then p else 1 - p := by
      conv_lhs => rw [← Function.update_eq_self u x]
      exact bitProb_update u x (x u)
    have he : e x = Function.update x u (!x u) := rfl
    rw [he, hu, bitProb_update, hx, Function.update_self]
    cases x u <;> simp <;> ring
  linarith

/-! ## The variational bound -/

theorem bitMean_prediction_mul (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (f L : (Fin n → Bool) → ℝ)
    (hL : ∀ x y, G.final x = G.final y → L x = L y) :
    bitMean p (fun x => prediction p G f x * L x) = bitMean p (fun x => f x * L x) := by
  classical
  unfold bitMean
  rw [← Finset.sum_fiberwise Finset.univ G.final, ← Finset.sum_fiberwise Finset.univ G.final (fun x => bitProb p x * (f x * L x))]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : ∃ x, G.final x = v
  · obtain ⟨x₀, rfl⟩ := hv
    have h1 : ∀ x ∈ Finset.univ.filter (fun x => G.final x = G.final x₀),
        bitProb p x * (prediction p G f x * L x) = bitProb p x * (prediction p G f x₀ * L x₀) := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rw [hL x x₀ hx', prediction, prediction, hx']
    have h2 : ∀ x ∈ Finset.univ.filter (fun x => G.final x = G.final x₀),
        bitProb p x * (f x * L x) = bitProb p x * f x * L x₀ := by
      intro x hx
      rw [hL x x₀ (Finset.mem_filter.1 hx).2]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_mul, ← Finset.sum_mul, prediction]
    have hpos : 0 < ∑ y with G.final y = G.final x₀, bitProb p y :=
      Finset.sum_pos (fun y _ => bitProb_pos hp hp1 y) ⟨x₀, by simp⟩
    field_simp
  · have : Finset.univ.filter (fun x => G.final x = v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ hx => hv ⟨x, hx⟩
    rw [this]; simp

theorem bitMean_prediction (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (f : (Fin n → Bool) → ℝ) :
    bitMean p (prediction p G f) = bitMean p f := by
  simpa using bitMean_prediction_mul hp hp1 G f (fun _ => 1) fun _ _ _ => rfl

theorem explainedVar_eq (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (f : (Fin n → Bool) → ℝ)
    (hf : bitMean p f = 0) : explainedVar p G f = bitMean p (fun x => prediction p G f x ^ 2) := by
  rw [explainedVar, bitVar, bitMean_prediction hp hp1, hf]
  simp

theorem le_explainedVar (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (f L : (Fin n → Bool) → ℝ)
    (hf : bitMean p f = 0) (hL : ∀ x y, G.final x = G.final y → L x = L y) :
    2 * bitMean p (fun x => f x * L x) - bitMean p (fun x => L x ^ 2) ≤ explainedVar p G f := by
  rw [explainedVar_eq hp hp1 G f hf, ← bitMean_prediction_mul hp hp1 G f L hL, ← bitMean_mul_left, ← bitMean_sub]
  exact bitMean_mono hp hp1 fun x => by nlinarith [sq_nonneg (prediction p G f x - L x)]

theorem bitMean_centred (u : Fin n) : bitMean p (fun x : Fin n → Bool => (if x u then 1 else 0) - p) = 0 := by
  have h := bitMean_bit (p := p) u (1 - p) (-p) (fun _ => 1) fun _ _ => rfl
  rw [show p * (1 - p) + (1 - p) * -p = 0 by ring, zero_mul] at h
  refine Eq.trans ?_ h
  refine congrArg (bitMean p) (funext fun x => ?_)
  split_ifs <;> ring

theorem bitMean_bitSum (w : ℝ) : bitMean p (bitSum (n := n) p w) = 0 := by
  unfold bitSum
  rw [bitMean_mul_left, bitMean_sum]
  simp only [bitMean_centred, Finset.sum_const_zero, mul_zero]

end SharpLawExactWorthNodeDecision
