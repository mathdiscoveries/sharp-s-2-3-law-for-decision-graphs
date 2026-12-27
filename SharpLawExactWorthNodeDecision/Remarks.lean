/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.RareOnes
public import SharpLawExactWorthNodeDecision.Weights
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Further statements of the written proof

Lemma 1 with its case of equality, Proposition 6, the inequality at the end of the proof of Theorem 3, and the ratio at the
end of the proof of Corollary 4. The compared theorems are proved without them.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

variable {n : ℕ} {p : ℝ}

/-- The variance of the label of the final vertex, for a harmonic extension `U` of the label. -/
theorem Harmonic.bitVar_final (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ} (hU : Harmonic p G U) :
    bitVar p (fun x => U (G.final x)) =
      ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2 := by
  have h1 : ∀ x : Fin n → Bool, (U (G.final x) - U G.root) ^ 2 =
      U (G.final x) ^ 2 - (2 * U G.root * U (G.final x) - U G.root ^ 2) := fun x => by ring
  rw [bitVar, hU.bitMean_final]
  simp only [h1]
  rw [bitMean_sub, bitMean_sub, bitMean_mul_left, bitMean_const, hU.bitMean_final, hU.bitMean_final_sq]
  ring

/-- **Lemma 1**, for the label `x ↦ U (G.final x)` and with the variance on the other side. The inequality holds for every
harmonic `U`, also if the variance is zero. -/
theorem lemma_one (hp : 0 < p) (hp1 : p < 1) (w : ℝ) (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ}
    (hU : Harmonic p G U) :
    (w * ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false))) ^ 2 ≤
      explainedVar p G (bitSum p w) * bitVar p fun x => U (G.final x) := by
  have h0 := bitMean_bitSum (n := n) (p := p) w
  have h1 := bitMean_prediction_mul hp hp1 G (bitSum p w) (fun x => U (G.final x)) fun x y h => by rw [h]
  have h2 : bitMean p (fun x => prediction p G (bitSum p w) x * (U (G.final x) - U G.root)) =
      w * ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) := by
    rw [← bitMean_bitSum_mul_final G hU, ← h1]
    have : ∀ x, prediction p G (bitSum p w) x * (U (G.final x) - U G.root) =
        prediction p G (bitSum p w) x * U (G.final x) - U G.root * prediction p G (bitSum p w) x := fun x => by ring
    simp only [this]
    rw [bitMean_sub, bitMean_mul_left, bitMean_prediction hp hp1, h0]
    ring
  rw [← h2, explainedVar_eq hp hp1 G _ h0, bitVar, hU.bitMean_final]
  exact bitMean_mul_sq_le hp hp1 _ _

/-- **Lemma 1**, the case of equality: the label is the prediction. -/
theorem lemma_one_eq (hp : 0 < p) (hp1 : p < 1) (w : ℝ) (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ}
    (hU : Harmonic p G U) (hL : ∀ x, U (G.final x) = prediction p G (bitSum p w) x) :
    (w * ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false))) ^ 2 =
      explainedVar p G (bitSum p w) * bitVar p fun x => U (G.final x) := by
  have h1 := bitMean_prediction_mul hp hp1 G (bitSum p w) (fun x => U (G.final x)) fun x y h => by rw [h]
  rw [← bitMean_bitSum_mul_final G hU, ← h1]
  simp only [hL]
  rw [← explainedVar, explainedVar_eq hp hp1 G _ (bitMean_bitSum w), sq]
  simp only [sq]

/-- **Proposition 6.** -/
theorem proposition_six {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, ∀ (n S : ℕ) (p : ℝ), 0 < p → p < 1 → M ≤ S * (p * (1 - p)) →
    ∀ G : DecisionGraph n, G.size ≤ S → ∀ U : Fin G.size ⊕ Fin G.sinks → ℝ, Harmonic p G U →
      bitMean p (fun x => U (G.final x)) = 0 → bitVar p (fun x => U (G.final x)) = 1 →
      ∑ u, visitProb p G u * (p * (1 - p)) * |U (G.next u true) - U (G.next u false)| ≤
        (1 + δ) * √kappa * ((S : ℝ) * (p * (1 - p))) ^ ((1 : ℝ) / 3) := by
  have hq : 0 < √kappa := Real.sqrt_pos.2 kappa_pos
  have hε : 0 < δ * √kappa / 2 := by positivity
  obtain ⟨K, hK, h⟩ := flow_le hε le_rfl
  refine ⟨max 1 ((K / (δ * √kappa / 2)) ^ 3), ?_⟩
  intro n S p hp hp1 hM G hG U hU h0 h1
  have hSs : 0 < (S : ℝ) * (p * (1 - p)) := one_pos.trans_le ((le_max_left _ _).trans hM)
  set σ := ((S : ℝ) * (p * (1 - p))) ^ ((1 : ℝ) / 3) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hSs _
  have hσ3 : σ ^ 3 = S * (p * (1 - p)) := rpow_third_pow hSs.le
  rw [hU.bitMean_final] at h0
  rw [hU.bitVar_final] at h1
  have h2 := h hp hp1 G hU h0 h1 hσ0 (by
    rw [hσ3]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (mul_pos hp (by linarith)).le)
  have h3 : K / (δ * √kappa / 2) ≤ σ :=
    le_of_pow_le_pow_left₀ three_ne_zero hσ0.le (by rw [hσ3]; exact (le_max_right _ _).trans hM)
  rw [div_le_iff₀ hε] at h3
  have h4 : 0 ≤ σ * (lossRate 0 * distSq (finalPot p G U) 0) :=
    mul_nonneg hσ0.le (mul_nonneg (lossRate_pos 0).le (distSq_nonneg _ le_rfl))
  linarith

/-- The elementary inequality at the end of the proof of Theorem 3, multiplied by `p`. -/
theorem one_sub_pow_ge_quadratic (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : ℕ) :
    p * (S - p * S * (S - 1) / 2) ≤ 1 - (1 - p) ^ S := by
  induction S with
  | zero => simp
  | succ S ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hp1)
    have h2 : 0 ≤ (S : ℝ) * (S - 1) := by
      rcases Nat.eq_zero_or_pos S with h | h
      · simp [h]
      · exact mul_nonneg (Nat.cast_nonneg S) (sub_nonneg.2 (by exact_mod_cast h))
    have h3 : 0 ≤ p ^ 3 * ((S : ℝ) * (S - 1)) := by positivity
    rw [pow_succ]
    push_cast
    linarith

/-- With all weights 1 and `n ≥ S`, the worth of the `⌈S^(2/3)⌉` heaviest terms is `⌈S^(2/3)⌉`, and `OPT(S)` divided by it
tends to `c*`. -/
theorem equal_weights_ratio (n : ℕ → ℕ) (hn : ∀ S, S ≤ n S) :
    (∀ S : ℕ, linearWorth (fun _ : Fin (n S) => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ = ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊) ∧
      Tendsto (fun S : ℕ => optEV (1 / 2) (signSum fun _ : Fin (n S) => 1) S /
        linearWorth (fun _ : Fin (n S) => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊) atTop (𝓝 cStar) := by
  have h1 : ∀ S : ℕ, linearWorth (fun _ : Fin (n S) => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ =
      ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := fun S => by
    have hS : (S : ℝ) ^ ((2 : ℝ) / 3) ≤ S := by
      rcases Nat.eq_zero_or_pos S with h | h
      · subst h; norm_num
      · have h' : (1 : ℝ) ≤ S := by exact_mod_cast h
        calc (S : ℝ) ^ ((2 : ℝ) / 3) ≤ (S : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h' (by norm_num)
          _ = S := Real.rpow_one _
    rw [linearWorth]
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Fin.card_filter_val_lt, min_eq_right ((Nat.ceil_le.2 hS).trans (hn S))]
  refine ⟨h1, ?_⟩
  simp only [h1]
  have hpow : Tendsto (fun S : ℕ => (S : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp hpow
  have h3 := (fair_sign_limit n hn).1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hpow.eventually_gt_atTop 0] with S hS
  have : (0 : ℝ) < ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hS
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

end SharpLawExactWorthNodeDecision
