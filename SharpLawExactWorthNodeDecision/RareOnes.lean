/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Labels
public import SharpLawExactWorthNodeDecision.Optimum
public import SharpLawExactWorthNodeDecision.Plays

/-!
# Rare ones

For `0 < p ≤ 1/2`, `w > 0` and `n ≥ S ≥ 1`, `rare_ones_bounds` bounds `optEV` from above by `S` times the variance of one
term, and from below by the graph that tests at most `S` features, one after the other, and stops at the first 1.
`rare_ones_limit` is the limit of `OPT(S) / (g S)` when `S p` tends to zero.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

variable {n : ℕ} {p : ℝ}

/-- The explained variance is at most the number of internal nodes times the variance `w² p (1 - p)` of one term. -/
theorem explainedVar_le_size (hp : 0 < p) (hp1 : p < 1) (w : ℝ) (G : DecisionGraph n) :
    explainedVar p G (bitSum p w) ≤ w ^ 2 * (p * (1 - p)) * G.size := by
  have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
  rcases (explainedVar_nonneg hp hp1 G (bitSum p w)).eq_or_lt with h0 | hV
  · rw [← h0]; positivity
  obtain ⟨U, hU, -, -, h2, h3⟩ := exists_labels hp hp1 G (bitSum p w) (bitMean_bitSum w) hV
  rw [bitMean_bitSum_mul_final G hU] at h3
  have h4 : ∀ u, 0 ≤ visitProb p G u * (p * (1 - p)) := fun u => mul_nonneg (visitProb_nonneg hp hp1 G u) hs.le
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u => √(visitProb p G u * (p * (1 - p))))
    fun u => √(visitProb p G u * (p * (1 - p))) * (U (G.next u true) - U (G.next u false))
  have e1 : ∀ u, √(visitProb p G u * (p * (1 - p))) *
      (√(visitProb p G u * (p * (1 - p))) * (U (G.next u true) - U (G.next u false))) =
      visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) := fun u => by
    rw [← mul_assoc, Real.mul_self_sqrt (h4 u)]
  have e2 : ∀ u, (√(visitProb p G u * (p * (1 - p))) * (U (G.next u true) - U (G.next u false))) ^ 2 =
      visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2 := fun u => by
    rw [mul_pow, Real.sq_sqrt (h4 u)]
  simp only [e1, e2, Real.sq_sqrt (h4 _), h2, mul_one] at cs
  have h5 : ∑ u, visitProb p G u * (p * (1 - p)) ≤ G.size * (p * (1 - p)) := by
    have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (visitProb_le_one hp hp1 G u) hs.le
    simpa using this
  rw [← Real.sq_sqrt hV.le, ← h3, mul_pow]
  calc _ ≤ w ^ 2 * (G.size * (p * (1 - p))) := mul_le_mul_of_nonneg_left (cs.trans h5) (sq_nonneg w)
    _ = _ := by ring

/-- The nodes of the graph that tests `S` features and stops at the first 1, from the last node to the root. -/
theorem realised_first_one (hp : 0 < p) {S : ℕ} (hn : S ≤ n) (i : ℕ) (hi : i ≤ S) :
    ∃ Q, Realised n p 1 i Q ∧ sinkPairs 1 ⊆ Q ∧
      (-(((S : ℝ) - i) * p), -(((S : ℝ) - i) * p) ^ 2 + p * (1 - p) * ((1 - (1 - p) ^ i) / p)) ∈ Q := by
  induction i with
  | zero => exact ⟨sinkPairs 1, realised_sinks n p 1, subset_rfl, -(((S : ℝ) - (0 : ℕ)) * p), by simp⟩
  | succ i ih =>
    obtain ⟨Q, hQ, hs, hz⟩ := ih (by omega)
    have ha : (-(((S : ℝ) - i) * p) + 1, -(1 ^ 2 * (-(((S : ℝ) - i) * p) + 1) ^ 2)) ∈ Q := hs ⟨_, rfl⟩
    refine ⟨_, realised_insert (by omega) hQ ha hz, hs.trans (Set.subset_insert _ _), Set.mem_insert_iff.2 (Or.inl ?_)⟩
    simp only [mix, Prod.mk.injEq]
    push_cast
    constructor
    · ring
    · rw [pow_succ]; field_simp; ring

/-- **Theorem 3, the bounds.** For `0 < p ≤ 1/2`, `w > 0` and `n ≥ S ≥ 1`, with `g = w² p (1 - p)`. -/
theorem rare_ones_bounds (n S : ℕ) (p w : ℝ) (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hw : 0 < w) (hS : 1 ≤ S) (hn : S ≤ n) :
    w ^ 2 * (p * (1 - p)) * ((1 - (1 - p) ^ S) / p) ≤ optEV p (bitSum (n := n) p w) S ∧
      optEV p (bitSum (n := n) p w) S ≤ w ^ 2 * (p * (1 - p)) * S := by
  have hp1 : p < 1 := by linarith
  obtain ⟨⟨G, hG, hGV⟩, hmax⟩ := optimum_attained n p (bitSum p w) S
  constructor
  · obtain ⟨Q, hQ, -, hz⟩ := realised_first_one hp hn S le_rfl
    obtain ⟨G', hG', h⟩ := exists_graph_of_realised hp hp1 hn hQ hz w
    refine le_trans (le_of_eq ?_) (h.trans (hmax ⟨G', hG', rfl⟩))
    simp only [sub_self, zero_mul]
    ring
  · rw [← hGV]
    have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
    exact (explainedVar_le_size hp hp1 w G).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hG) (by positivity))

/-- Bernoulli's inequality in the form that the limit needs. -/
theorem one_sub_pow_ge (hp : 0 < p) (hp1 : p < 1) (S : ℕ) : S * p * (1 - S * p) ≤ 1 - (1 - p) ^ S := by
  have h1 : 1 + (S : ℝ) * p ≤ (1 + p) ^ S := one_add_mul_le_pow (by linarith) S
  have h2 : 1 + (S : ℝ) * (-p) ≤ (1 + -p) ^ S := one_add_mul_le_pow (by linarith) S
  have h3 : (1 - p) ^ S * (1 + p) ^ S ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h4 : 0 ≤ (1 - p) ^ S := pow_nonneg (by linarith) S
  have h5 := mul_le_mul_of_nonneg_left h1 h4
  have h6 : 0 ≤ (S : ℝ) * p := by positivity
  rw [← sub_eq_add_neg] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 h6]

/-- **Theorem 3, the limit.** `OPT(S) / (g S)` tends to 1 along every sequence of parameters with `0 < p ≤ 1/2`, `w > 0`
and `n ≥ S ≥ 1` for which `S p` tends to 0. -/
theorem rare_ones_limit (n S : ℕ → ℕ) (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k) (hp2 : ∀ k, p k ≤ 1 / 2) (hw : ∀ k, 0 < w k)
    (hS : ∀ k, 1 ≤ S k) (hn : ∀ k, S k ≤ n k) (h : Tendsto (fun k => (S k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k => optEV (p k) (bitSum (n := n k) (p k) (w k)) (S k) / (w k ^ 2 * (p k * (1 - p k)) * S k))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => 1 - (S k : ℝ) * p k) atTop (𝓝 1) := by simpa using h.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) fun k => ?_
  all_goals
    have hb := rare_ones_bounds (n k) (S k) (p k) (w k) (hp k) (hp2 k) (hw k) (hS k) (hn k)
    have hp0 := hp k
    have hw0 := hw k
    have hS0 : (0 : ℝ) < S k := by exact_mod_cast hS k
    have hs : 0 < p k * (1 - p k) := mul_pos hp0 (by linarith [hp2 k])
    have hg : 0 < w k ^ 2 * (p k * (1 - p k)) := by positivity
  · dsimp only
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hb.1
    have h2 := one_sub_pow_ge hp0 (by linarith [hp2 k]) (S k)
    have h3 : (S k : ℝ) * (1 - S k * p k) ≤ (1 - (1 - p k) ^ S k) / p k := by
      rw [le_div_iff₀ hp0]; linarith
    linarith [mul_le_mul_of_nonneg_left h3 hg.le]
  · dsimp only
    rw [div_le_one (by positivity)]
    exact hb.2

end SharpLawExactWorthNodeDecision
