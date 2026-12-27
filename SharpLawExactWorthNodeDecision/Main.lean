/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.RareOnes
public import SharpLawExactWorthNodeDecision.Uniform
public import SharpLawExactWorthNodeDecision.Weights

/-!
# The main result

`sharp_exchange_law` joins the constants, the two limits, both parts of Theorem 1 and Theorem 2.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology
open scoped BoundedContinuousFunction

/-- **The sharp exchange law.** All features have the same weight and the same bias.

1. The constants are `κ = 4 / 3^(5/3) = 0.640999…` and `c* = (256/243)^(1/3) = 2^(2/3) κ = 1.017523…`, which is 1.0175 to
   four decimals.
2. For fair signs with unit weights and `n ≥ S`, `OPT(S) / S^(2/3)` tends to `c*` as `S → ∞`.
3. For each fixed `p` with `0 < p < 1`, weights `w > 0` and `n ≥ S`, `OPT(S) / (g (S/s)^(2/3))` tends to `κ`
   as `S → ∞`. In 2 and 3 the number `n` of features may depend on `S`, and in 3 so may the weight `w`.
4. For every `δ > 0` there is `M(δ)` such that the upper bound `(1 + δ) κ g (S/s)^(2/3)` holds for all `n`, all
   `0 < p < 1`, all `w > 0` and all `S ≥ 1` with `S p (1 - p) ≥ M(δ)`.
5. For every fixed `0 < p < 1` and every `δ > 0` there is `S₀(p, δ)` such that the lower bound
   `(1 - δ) κ g (S/s)^(2/3)` holds for all `S ≥ S₀(p, δ)`, all `n ≥ S` and all `w > 0`.
6. Take any sequence of parameters `n_k`, `p_k`, `w_k`, `S_k` with `S_k p_k (1 - p_k) → ∞` and any decision graphs `G_k`
   with at most `S_k` internal nodes for which `EV(G_k) / (g_k (S_k/s_k)^(2/3))` tends to `κ`. Then the standardized
   prediction `E[f | sink] / √EV(G_k)` converges in law to the uniform distribution on `[-√3, √3]`: the mean of every
   bounded continuous function `φ` of it tends to the uniform mean of `φ`. -/
theorem sharp_exchange_law :
    ((0.640999 < kappa ∧ kappa < 0.641) ∧ cStar = (2 : ℝ) ^ ((2 : ℝ) / 3) * kappa ∧
      1.017523 < cStar ∧ cStar < 1.017524) ∧
    (∀ n : ℕ → ℕ, (∀ S, S ≤ n S) →
      Tendsto (fun S : ℕ => optEV (1 / 2) (signSum fun _ : Fin (n S) => 1) S / (S : ℝ) ^ ((2 : ℝ) / 3))
        atTop (𝓝 cStar)) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∀ (n : ℕ → ℕ) (w : ℕ → ℝ), (∀ S, S ≤ n S) → (∀ S, 0 < w S) →
      Tendsto (fun S : ℕ => optEV p (bitSum (n := n S) p (w S)) S / exchangeScale p (w S) S) atTop (𝓝 kappa)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (n S : ℕ) (p w : ℝ), 0 < p → p < 1 → 0 < w → 1 ≤ S → M ≤ S * (p * (1 - p)) →
      optEV p (bitSum (n := n) p w) S ≤ (1 + δ) * kappa * exchangeScale p w S) ∧
    (∀ p δ : ℝ, 0 < p → p < 1 → 0 < δ → ∃ S₀ : ℕ, ∀ (S n : ℕ) (w : ℝ), S₀ ≤ S → S ≤ n → 0 < w →
      (1 - δ) * kappa * exchangeScale p w S ≤ optEV p (bitSum (n := n) p w) S) ∧
    (∀ (n S : ℕ → ℕ) (p w : ℕ → ℝ) (G : ∀ k, DecisionGraph (n k)),
      (∀ k, 0 < p k) → (∀ k, p k < 1) → (∀ k, 0 < w k) → (∀ k, (G k).size ≤ S k) →
      Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop →
      Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa) →
      ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun k => bitMean (p k) fun x => φ (prediction (p k) (G k) (bitSum (p k) (w k)) x /
          √(explainedVar (p k) (G k) (bitSum (p k) (w k)))))
        atTop (𝓝 (uniformMean φ))) := by
  exact ⟨⟨kappa_bounds, cStar_eq, cStar_bounds⟩, fun n hn => (fair_sign_limit n hn).1,
    fun p hp hp1 n w hn hw => exchange_rate_limit p hp hp1 n w hn hw, upper_bound,
    fun p δ hp hp1 hδ => lower_bound p δ hp hp1 hδ, near_optimal_uniform.1⟩

end SharpLawExactWorthNodeDecision
