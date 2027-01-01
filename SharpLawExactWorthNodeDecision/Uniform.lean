/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Limits
public import SharpLawExactWorthNodeDecision.UniformLaw

/-!
# Near-optimal graphs have a uniform prediction

Let `0 < p_k < 1` and `w_k > 0`, and let `S_k p_k (1 - p_k)` tend to infinity. Near-optimal graphs are here decision graphs `G_k` with at most `S_k` internal nodes for which `EV(G_k) / (g_k (S_k/s_k)^(2/3))` tends to `κ`. Along them the loss term of `sqrt_explainedVar_le` forces the potential of the standardized prediction to
converge to `uStar` (`tendsto_stdPot`). With `exists_hat_approx` this gives `near_optimal_uniform`.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

/-- The potential of the standardized prediction of a graph. -/
noncomputable def stdPot {n : ℕ} (p w : ℝ) (G : DecisionGraph n) (x : ℝ) : ℝ :=
  bitMean p fun y => |x - prediction p G (bitSum p w) y / √(explainedVar p G (bitSum p w))|

theorem stdPot_sub_le {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w : ℝ) (G : DecisionGraph n) (x y : ℝ) :
    stdPot p w G x - stdPot p w G y ≤ |x - y| := by
  rw [stdPot, stdPot, ← bitMean_sub, ← bitMean_const (n := n) p |x - y|]
  refine bitMean_mono hp hp1 fun t => ?_
  set l := prediction p G (bitSum p w) t / √(explainedVar p G (bitSum p w))
  have := abs_add_le (x - y) (y - l)
  rw [sub_add_sub_cancel] at this
  linarith

theorem continuous_stdPot {n : ℕ} (p w : ℝ) (G : DecisionGraph n) : Continuous (stdPot p w G) := by
  unfold stdPot bitMean; fun_prop

/-- For a function with Lipschitz constant 1, a small squared distance from `uStar` near `x₀` gives a small distance at
`x₀`. -/
theorem abs_sub_lt_of_distSq {u : ℝ → ℝ} (hc : Continuous u) (hL : ∀ x y, u x - u y ≤ |x - y|) {x₀ ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 4) (h : distSq u (|x₀| + 1) < ε ^ 3 / 16) : |u x₀ - uStar x₀| < ε := by
  by_contra hcon
  have hcon := not_lt.1 hcon
  have h1 := neg_abs_le x₀
  have h2 := le_abs_self x₀
  have hc2 : Continuous fun x => (u x - uStar x) ^ 2 := (hc.sub continuous_uStar).pow 2
  have k1 : ∫ x in x₀..(x₀ + ε / 4), (u x - uStar x) ^ 2 ≤ distSq u (|x₀| + 1) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hc2.intervalIntegrable _ _)
  have k2 : ∫ _x in x₀..(x₀ + ε / 4), (ε / 2) ^ 2 ≤ ∫ x in x₀..(x₀ + ε / 4), (u x - uStar x) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun x hx => ?_
    have a1 : |x - x₀| ≤ ε / 4 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have a2 := hL x x₀
    have a3 := hL x₀ x
    have a4 := uStar_sub_le x x₀
    have a5 := uStar_sub_le x₀ x
    rw [abs_sub_comm x₀ x] at a3 a5
    rw [← sq_abs (u x - uStar x)]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    rcases le_abs'.1 hcon with h3 | h3
    · exact le_abs'.2 (Or.inl (by linarith))
    · exact le_abs'.2 (Or.inr (by linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at k2
  have : (x₀ + ε / 4 - x₀) * (ε / 2) ^ 2 = ε ^ 3 / 16 := by ring
  linarith

section Sequence

variable {n S : ℕ → ℕ} {p w : ℕ → ℝ} {G : ∀ k, DecisionGraph (n k)}

theorem eventually_explainedVar_pos (hp : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hr : Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa)) : ∀ᶠ k in atTop, 0 < explainedVar (p k) (G k) (bitSum (p k) (w k)) := by
  filter_upwards [hr.eventually_const_lt kappa_pos] with k hk
  refine (explainedVar_nonneg (hp k) (hp1 k) (G k) _).lt_of_ne fun h => ?_
  rw [← h, zero_div] at hk
  exact lt_irrefl _ hk

/-- Along near-optimal graphs the squared distance of the potential from `uStar` tends to zero on every `[-T, T]`. -/
theorem tendsto_distSq (hp : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hw : ∀ k, 0 < w k) (hS : ∀ k, (G k).size ≤ S k)
    (hSs : Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop)
    (hr : Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa)) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun k => distSq (stdPot (p k) (w k) (G k)) T) atTop (𝓝 0) := by
  have hl := lossRate_pos T
  rw [tendsto_order]
  refine ⟨fun a ha => Filter.Eventually.of_forall fun k => ha.trans_le (distSq_nonneg _ hT), fun ε hε => ?_⟩
  have hδ : 0 < lossRate T * ε / 4 := by positivity
  obtain ⟨K, hK, h⟩ := sqrt_explainedVar_le hδ hT
  have hσ : Tendsto (fun k => ((S k : ℝ) * (p k * (1 - p k))) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hSs
  have hsq : Tendsto (fun k => √(explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k)))
      atTop (𝓝 √kappa) := (Real.continuous_sqrt.tendsto _).comp hr
  filter_upwards [hσ.eventually_ge_atTop (K / (lossRate T * ε / 4)), hσ.eventually_gt_atTop 0,
    hsq.eventually_const_lt (show √kappa - lossRate T * ε / 4 < √kappa by linarith), hSs.eventually_gt_atTop 0,
    eventually_explainedVar_pos hp hp1 hr] with k h1 h2 h3 h4 h5
  have hS1 : 1 ≤ S k := by
    rcases Nat.eq_zero_or_pos (S k) with h0 | h0
    · rw [h0] at h4; simp at h4
    · exact h0
  have h6 := h (hp k) (hp1 k) (hw k) hS1 (G k) (hS k) h5
  change _ ≤ w k * (_ * (_ - _ * distSq (stdPot (p k) (w k) (G k)) T) + K) at h6
  rw [exchangeScale_eq (hp k) (hp1 k), ← mul_pow, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (mul_pos (hw k) h2).le, lt_div_iff₀ (mul_pos (hw k) h2)] at h3
  set σ := ((S k : ℝ) * (p k * (1 - p k))) ^ ((1 : ℝ) / 3)
  set I := distSq (stdPot (p k) (w k) (G k)) T
  rw [div_le_iff₀ hδ] at h1
  have h7 : w k * ((√kappa - lossRate T * ε / 4) * σ) <
      w k * (σ * (√kappa + lossRate T * ε / 4 - lossRate T * I) + K) := by linarith
  have h8 := lt_of_mul_lt_mul_left h7 (hw k).le
  have h9 : σ * (lossRate T * I) < σ * (lossRate T * ε) := by
    have : 0 < σ * (lossRate T * ε) := by positivity
    linarith
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h9 h2.le) hl.le

/-- The potentials converge at every point. -/
theorem tendsto_stdPot (hp : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hw : ∀ k, 0 < w k) (hS : ∀ k, (G k).size ≤ S k)
    (hSs : Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop)
    (hr : Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa)) (x : ℝ) :
    Tendsto (fun k => stdPot (p k) (w k) (G k) x) atTop (𝓝 (uStar x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : 0 < min ε 4 := lt_min hε (by norm_num)
  have h := tendsto_distSq hp hp1 hw hS hSs hr (T := |x| + 1) (by positivity)
  filter_upwards [h.eventually_lt_const (show 0 < min ε 4 ^ 3 / 16 by positivity)] with k hk
  rw [Real.dist_eq]
  exact (abs_sub_lt_of_distSq (continuous_stdPot _ _ _) (stdPot_sub_le (hp k) (hp1 k) _ _) hm (min_le_right _ _)
    hk).trans_le (min_le_left _ _)

/-- The first part of `near_optimal_uniform`. -/
theorem tendsto_uniform (hp : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hw : ∀ k, 0 < w k) (hS : ∀ k, (G k).size ≤ S k)
    (hSs : Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop)
    (hr : Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa)) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun k => bitMean (p k) fun x => φ (prediction (p k) (G k) (bitSum (p k) (w k)) x /
      √(explainedVar (p k) (G k) (bitSum (p k) (w k))))) atTop (𝓝 (uniformMean φ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨N, c, b, h, happ⟩ := exists_hat_approx φ.continuous (fun y => φ.norm_coe_le_norm y) hε8
  set ψ : ℝ → ℝ := fun y => ∑ i ∈ Finset.range N, c i * hat h (b i) y with hψ
  have hhat : ∀ i, Continuous (hat h (b i)) := fun i => by unfold hat; fun_prop
  have hψc : Continuous ψ := continuous_finsetSum _ fun i _ => continuous_const.mul (hhat i)
  have hq : Continuous fun y : ℝ => ε / 8 * (1 + y ^ 2) := by fun_prop
  -- the uniform law
  have uq : uniformMean (fun y => ε / 8 * (1 + y ^ 2)) = ε / 4 := by
    rw [uniformMean_mul, uniformMean_add continuous_const (by fun_prop), uniformMean_const, uniformMean_sq]; ring
  have u1 : uniformMean φ ≤ uniformMean ψ + ε / 4 := by
    rw [← uq, ← uniformMean_add hψc hq]
    exact uniformMean_mono φ.continuous (hψc.add hq) fun y => by linarith [(abs_le.1 (happ y)).2]
  have u2 : uniformMean ψ ≤ uniformMean φ + ε / 4 := by
    rw [← uq, ← uniformMean_add φ.continuous hq]
    exact uniformMean_mono hψc (φ.continuous.add hq) fun y => by linarith [(abs_le.1 (happ y)).1]
  have u3 : uniformMean ψ = ∑ i ∈ Finset.range N, c i * (uStar (b i - h) + uStar (b i + h) - 2 * uStar (b i)) := by
    rw [hψ, uniformMean_sum (ψ := fun i y => c i * hat h (b i) y) fun i => continuous_const.mul (hhat i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [uniformMean_mul, ← uniformMean_abs, ← uniformMean_abs, ← uniformMean_abs]
    have : hat h (b i) = fun y => (|b i - h - y| + |b i + h - y|) + (-2) * |b i - y| := by
      funext y; rw [hat]; ring
    rw [this, uniformMean_add (by fun_prop) (by fun_prop), uniformMean_add (by fun_prop) (by fun_prop), uniformMean_mul]
    ring
  -- the graphs
  have g1 : Tendsto (fun k => bitMean (p k) fun x => ψ (prediction (p k) (G k) (bitSum (p k) (w k)) x /
      √(explainedVar (p k) (G k) (bitSum (p k) (w k))))) atTop (𝓝 (uniformMean ψ)) := by
    have t := tendsto_stdPot hp hp1 hw hS hSs hr
    have s := tendsto_finsetSum (Finset.range N) fun i _ =>
      (((t (b i - h)).add (t (b i + h))).sub ((t (b i)).const_mul 2)).const_mul (c i)
    rw [← u3] at s
    refine s.congr fun k => ?_
    rw [hψ, bitMean_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bitMean_mul_left]
    simp only [hat]
    rw [bitMean_sub, bitMean_add, bitMean_mul_left]
    rfl
  rw [Metric.tendsto_nhds] at g1
  filter_upwards [g1 (ε / 4) (by positivity), eventually_explainedVar_pos hp hp1 hr] with k h1 h2
  set V := explainedVar (p k) (G k) (bitSum (p k) (w k)) with hV
  set L := fun x => prediction (p k) (G k) (bitSum (p k) (w k)) x / √V with hL
  have hL2 : bitMean (p k) (fun x => ε / 8 * (1 + L x ^ 2)) = ε / 4 := by
    have e1 : (fun x => L x ^ 2) = fun x => 1 / V * prediction (p k) (G k) (bitSum (p k) (w k)) x ^ 2 := by
      funext x; simp only [hL, div_pow, Real.sq_sqrt h2.le]; ring
    rw [bitMean_mul_left, bitMean_add, bitMean_const, e1, bitMean_mul_left,
      ← explainedVar_eq (hp k) (hp1 k) (G k) _ (bitMean_bitSum _), ← hV, one_div_mul_cancel h2.ne']
    ring
  have k1 : bitMean (p k) (fun x => φ (L x)) ≤ bitMean (p k) (fun x => ψ (L x)) + ε / 4 := by
    rw [← hL2, ← bitMean_add]
    exact bitMean_mono (hp k) (hp1 k) fun x => by linarith [(abs_le.1 (happ (L x))).2]
  have k2 : bitMean (p k) (fun x => ψ (L x)) ≤ bitMean (p k) (fun x => φ (L x)) + ε / 4 := by
    rw [← hL2, ← bitMean_add]
    exact bitMean_mono (hp k) (hp1 k) fun x => by linarith [(abs_le.1 (happ (L x))).1]
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end Sequence

/-- **Theorem 2.** The first part is the theorem: along every sequence of near-optimal graphs with
`S_k p_k (1 - p_k) → ∞`, the standardized prediction converges in law to the uniform distribution on `[-√3, √3]`. Here
near-optimal means that `EV(G_k) / (g_k (S_k/s_k)^(2/3))` tends to `κ`, and convergence in law is stated with bounded
continuous functions `φ`. Since `κ > 0`, the divisor `√EV(G_k)` is positive for all large `k`.

The second part says that such sequences exist for every fixed `p` with `0 < p < 1`, with `w = 1` and `n = S`. So the first
part is not about an empty class. -/
theorem near_optimal_uniform :
    (∀ (n S : ℕ → ℕ) (p w : ℕ → ℝ) (G : ∀ k, DecisionGraph (n k)),
      (∀ k, 0 < p k) → (∀ k, p k < 1) → (∀ k, 0 < w k) → (∀ k, (G k).size ≤ S k) →
      Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop →
      Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa) →
      ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun k => bitMean (p k) fun x => φ (prediction (p k) (G k) (bitSum (p k) (w k)) x /
          √(explainedVar (p k) (G k) (bitSum (p k) (w k)))))
        atTop (𝓝 (uniformMean φ))) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∃ G : ∀ S : ℕ, DecisionGraph S, (∀ S, (G S).size ≤ S) ∧
      Tendsto (fun S : ℕ => explainedVar p (G S) (bitSum p 1) / exchangeScale p 1 S) atTop (𝓝 kappa)) := by
  refine ⟨fun n S p w G hp hp1 hw hS hSs hr φ => tendsto_uniform hp hp1 hw hS hSs hr φ, fun p hp hp1 => ?_⟩
  choose G hG hGV using fun S : ℕ => (optimum_attained S p (bitSum p 1) S).1
  refine ⟨G, hG, ?_⟩
  simp only [hGV]
  exact exchange_rate_limit p hp hp1 (fun S => S) (fun _ => 1) (fun _ => le_rfl) fun _ => one_pos

end SharpLawExactWorthNodeDecision
