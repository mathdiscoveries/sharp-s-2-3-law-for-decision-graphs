/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Bits
public import SharpLawExactWorthNodeDecision.Evolution

/-!
# The standardized prediction as a label of the vertices

Let `0 < p < 1`, let `f` have mean zero, and let the explained variance be positive. `exists_labels` extends the
prediction, divided by the square root of the explained variance, from the sinks to a harmonic function on all vertices. `bitMean_bitSum_mul_final` writes the covariance of `bitSum p w` with such labels as a sum over the internal
nodes.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

variable {n : ℕ} {p : ℝ}

theorem Harmonic.bitMean_final (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ} (hU : Harmonic p G U) :
    bitMean p (fun x => U (G.final x)) = U G.root := by
  rw [SharpLawExactWorthNodeDecision.bitMean_final G U, Finset.sum_eq_zero, add_zero]
  intro u _
  rw [hU u]; ring

/-- The first identity of (1.2). -/
theorem Harmonic.bitMean_final_sq (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ} (hU : Harmonic p G U) :
    bitMean p (fun x => U (G.final x) ^ 2) = U G.root ^ 2 +
      ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2 := by
  rw [SharpLawExactWorthNodeDecision.bitMean_final G fun v => U v ^ 2]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hU u]; ring

theorem bitMean_bitSum_mul_final (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ} (hU : Harmonic p G U) (w : ℝ) :
    bitMean p (fun x => bitSum p w x * U (G.final x)) =
      w * ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) := by
  have h1 : ∀ x : Fin n → Bool, bitSum p w x * U (G.final x) =
      w * ∑ i, ((if x i then 1 else 0) - p) * U (G.final x) := fun x => by
    rw [bitSum, ← Finset.sum_mul]; ring
  simp only [h1]
  rw [bitMean_mul_left, bitMean_sum]
  simp only [bitMean_centred_final G hU]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]; simp

theorem exists_labels (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (f : (Fin n → Bool) → ℝ) (hf : bitMean p f = 0)
    (hV : 0 < explainedVar p G f) :
    ∃ U : Fin G.size ⊕ Fin G.sinks → ℝ, Harmonic p G U ∧ U G.root = 0 ∧
      (∀ x, U (G.final x) = prediction p G f x / √(explainedVar p G f)) ∧
      ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2 = 1 ∧
      bitMean p (fun x => f x * U (G.final x)) = √(explainedVar p G f) := by
  set V := explainedVar p G f with hVdef
  have hs : 0 < √V := Real.sqrt_pos.2 hV
  have hsq : √V ^ 2 = V := Real.sq_sqrt hV.le
  obtain ⟨U, hU, hl⟩ := exists_harmonic p G fun t =>
    ((∑ y with G.final y = Sum.inr t, bitProb p y * f y) / ∑ y with G.final y = Sum.inr t, bitProb p y) / √V
  have h1 : ∀ x, U (G.final x) = prediction p G f x / √V := fun x => by
    obtain ⟨t, ht⟩ := path_ends_at_sink n G x
    rw [prediction, ht, hl]
  have h2 : bitMean p (fun x => prediction p G f x ^ 2) = V := (explainedVar_eq hp hp1 G f hf).symm
  have h3 : U G.root = 0 := by
    rw [← hU.bitMean_final]
    have : (fun x => U (G.final x)) = fun x => 1 / √V * prediction p G f x := by
      funext x; rw [h1]; ring
    rw [this, bitMean_mul_left, bitMean_prediction hp hp1, hf, mul_zero]
  refine ⟨U, hU, h3, h1, ?_, ?_⟩
  · have h4 := hU.bitMean_final_sq
    rw [h3] at h4
    have : (fun x => U (G.final x) ^ 2) = fun x => 1 / V * prediction p G f x ^ 2 := by
      funext x; rw [h1, div_pow, hsq]; ring
    rw [this, bitMean_mul_left, h2, one_div_mul_cancel hV.ne'] at h4
    linarith
  · rw [← bitMean_prediction_mul hp hp1 G f (fun x => U (G.final x)) fun x y h => by rw [h]]
    have : (fun x => prediction p G f x * U (G.final x)) = fun x => 1 / √V * prediction p G f x ^ 2 := by
      funext x; rw [h1]; ring
    rw [this, bitMean_mul_left, h2]
    field_simp
    exact hsq.symm

theorem explainedVar_nonneg (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (f : (Fin n → Bool) → ℝ) :
    0 ≤ explainedVar p G f := by
  rw [explainedVar, bitVar, bitMean]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (bitProb_pos hp hp1 x).le (sq_nonneg _)

end SharpLawExactWorthNodeDecision
