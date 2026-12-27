/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Optimum
public import SharpLawExactWorthNodeDecision.Rounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The lower bound

`exists_near_optimal` gives, for a fixed bias `p` with `0 < p < 1` and `δ > 0`, all large `S`, all `n ≥ S` and all weights
`w`, a decision graph on `n` features with at most `S` internal nodes whose explained variance is at least
`(1 - δ) κ g (S/s)^(2/3)`. `lower_bound` follows. `exists_ratio_tendsto` gives, for fixed `p` with `0 < p < 1` and `w > 0`,
decision graphs `G_k` with at most `S_k` internal nodes for which `S_k` tends to infinity and `EV(G_k) / (g (S_k/s)^(2/3))`
tends to `κ`.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

/-! ## The lower bound -/

theorem exists_near_optimal {p δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) :
    ∃ S₀ : ℕ, ∀ (S n : ℕ) (w : ℝ), S₀ ≤ S → S ≤ n → ∃ G : DecisionGraph n, G.size ≤ S ∧
      (1 - δ) * kappa * exchangeScale p w S ≤ explainedVar p G (bitSum p w) := by
  have hs : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  obtain ⟨J₀, hJ₀, h⟩ := exists_relaxed hp hp1 hδ
  refine ⟨⌈3 * J₀ ^ 3 / (8 * (p * (1 - p)))⌉₊, fun S n w hS hn => ?_⟩
  have hS' : 3 * J₀ ^ 3 / (8 * (p * (1 - p))) ≤ S := (Nat.le_ceil _).trans (by exact_mod_cast hS)
  have hx : 0 ≤ 8 * (p * (1 - p)) * S / 3 := by positivity
  have hJ3 := rpow_third_pow hx
  have hJ : J₀ ≤ (8 * (p * (1 - p)) * S / 3) ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [hJ3]
    rw [div_le_iff₀ (by positivity)] at hS'
    linarith
  obtain ⟨N, Q, hQ, hN, a, ha, hm⟩ := h _ hJ
  have hNS : N ≤ S := by
    have e : 3 * (8 * (p * (1 - p)) * S / 3) / (8 * (p * (1 - p))) = (S : ℝ) := by field_simp
    rw [hJ3, e] at hN
    exact_mod_cast hN
  obtain ⟨G, hG, hv⟩ := exists_graph_of_relaxed hp hp1 (hNS.trans hn) hQ hm w
  refine ⟨G, hG.trans hNS, le_trans ?_ hv⟩
  rw [mul_assoc, kappa_mul_scale hp hp1]
  have := mul_le_mul_of_nonneg_left ha (sq_nonneg w)
  linarith

theorem lower_bound (p δ : ℝ) (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) :
    ∃ S₀ : ℕ, ∀ (S n : ℕ) (w : ℝ), S₀ ≤ S → S ≤ n → 0 < w →
      (1 - δ) * kappa * exchangeScale p w S ≤ optEV p (bitSum (n := n) p w) S := by
  obtain ⟨S₀, h⟩ := exists_near_optimal hp hp1 hδ
  refine ⟨S₀, fun S n w hS hn _ => ?_⟩
  obtain ⟨G, hG, hv⟩ := h S n w hS hn
  exact hv.trans ((optimum_attained n p _ S).2 ⟨G, hG, rfl⟩)

/-! ## A sequence whose ratio tends to `κ` -/

/-- For fixed `p` with `0 < p < 1` and `w > 0`: decision graphs `G_k` with at most `S_k` internal nodes, where `S_k → ∞`,
whose ratio `EV(G_k) / (g (S_k/s)^(2/3))` tends to `κ`. -/
theorem exists_ratio_tendsto {p w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hw : 0 < w) :
    ∃ (n S : ℕ → ℕ) (G : ∀ k, DecisionGraph (n k)), (∀ k, (G k).size ≤ S k) ∧ Tendsto S atTop atTop ∧
      Tendsto (fun k => explainedVar p (G k) (bitSum p w) / exchangeScale p w (S k)) atTop (𝓝 kappa) := by
  have key : ∀ k : ℕ, ∃ (n S : ℕ) (G : DecisionGraph n), G.size ≤ S ∧ k ≤ S ∧
      (1 - 1 / ((k : ℝ) + 1)) * kappa ≤ explainedVar p G (bitSum p w) / exchangeScale p w S ∧
      explainedVar p G (bitSum p w) / exchangeScale p w S ≤ kappa := by
    intro k
    obtain ⟨S₀, h⟩ := exists_near_optimal hp hp1 (show 0 < 1 / ((k : ℝ) + 1) by positivity)
    set M := max S₀ (k + 1) with hM
    have hkM : k + 1 ≤ M := le_max_right _ _
    have hle : 1 / (M : ℝ) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkM)
    obtain ⟨G, hG, hv⟩ := h M M w (le_max_left _ _) le_rfl
    obtain ⟨S, hS, h1, h2⟩ := exists_scale hp hp1 hw (by omega) hle hv
    exact ⟨M, S, G, hG.trans hS, by omega, h1, h2⟩
  choose n S G h1 h2 h3 h4 using key
  refine ⟨n, S, G, h1, tendsto_atTop_mono h2 tendsto_id, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds h3 h4
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using this.mul_const kappa

end SharpLawExactWorthNodeDecision
