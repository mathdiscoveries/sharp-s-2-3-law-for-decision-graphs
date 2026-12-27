/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Examples
public import SharpLawExactWorthNodeDecision.Main
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Witnesses and tests

For each definition of `Defs.lean` there is a statement that holds and a negation or inequality. They use the three graphs
of `Examples.lean`. The last section gives witnesses for the hypotheses of the statements in `Challenge.lean`. The witness
for Theorem 2, `near_optimal_sequence_nonvacuous`, is a sequence of near-optimal graphs from the lower bound in
`Lower.lean`.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open Filter Topology
open scoped BigOperators

/-! ## Decision graphs -/

theorem Edge_test : Edge oneTestNext (Sum.inl 0) (Sum.inr 1) := ⟨0, true, rfl, rfl⟩

/-- A sink has no out-edge. -/
theorem Edge_test_not : ¬ Edge oneTestNext (Sum.inr 0) (Sum.inr 1) := by
  rintro ⟨u, c, h, _⟩
  cases h

/-- Branches may merge: a tree with three internal nodes would have four sinks. -/
theorem DecisionGraph_test : ∃ G : DecisionGraph 2, G.size = 3 ∧ G.sinks = 3 := ⟨diamond, rfl, rfl⟩

/-- With one feature there is no graph with two internal nodes, because no path may test the feature twice and both nodes
are reached from the root. -/
theorem DecisionGraph_test_not : ¬ ∃ G : DecisionGraph 1, G.size = 2 := fun ⟨G, h⟩ => size_ne_two G h

theorem step_test : DecisionGraph.step diamond ![true, false] (Sum.inl (0 : Fin 3)) = Sum.inl (2 : Fin 3) := rfl

theorem step_test_ne : DecisionGraph.step diamond ![true, false] (Sum.inl (0 : Fin 3)) ≠ Sum.inl (1 : Fin 3) := by
  change (Sum.inl 2 : Fin 3 ⊕ Fin 3) ≠ Sum.inl 1
  decide

/-- The inputs `(1, 0)` and `(0, 1)` take different branches and end at the same sink. -/
theorem final_test : DecisionGraph.final diamond ![true, false] = Sum.inr (1 : Fin 3) ∧
    DecisionGraph.final diamond ![false, true] = Sum.inr (1 : Fin 3) := ⟨rfl, rfl⟩

theorem final_test_ne : DecisionGraph.final diamond ![true, true] ≠ Sum.inr (1 : Fin 3) := by
  change (Sum.inr 2 : Fin 3 ⊕ Fin 3) ≠ Sum.inr 1
  decide

/-! ## Independent bits and explained variance -/

theorem bitProb_test : bitProb (1 / 3) ![true, false] = 2 / 9 := by
  norm_num [bitProb, Fin.prod_univ_two]

theorem bitProb_test_ne : bitProb (1 / 3) ![true, true] ≠ 2 / 9 := by
  norm_num [bitProb, Fin.prod_univ_two]

theorem bitMean_test : bitMean (1 / 3) (fun x : Fin 1 → Bool => if x 0 then 1 else 0) = 1 / 3 := by
  norm_num [bitMean, bitProb, sum_one]

theorem bitMean_test_ne : bitMean (1 / 3) (fun x : Fin 1 → Bool => if x 0 then 1 else 0) ≠ 1 / 2 := by
  rw [bitMean_test]; norm_num

/-- One bit has the variance `p (1 - p)`. -/
theorem bitVar_test : bitVar (1 / 3) (fun x : Fin 1 → Bool => if x 0 then 1 else 0) = 2 / 9 := by
  rw [bitVar, bitMean_test]
  norm_num [bitMean, bitProb, sum_one]

theorem bitVar_test_ne : bitVar (1 / 3) (fun x : Fin 1 → Bool => if x 0 then 1 else 0) ≠ 1 / 3 := by
  rw [bitVar_test]; norm_num

/-- At the merged sink the first bit is 1 for one of the two inputs. -/
theorem prediction_test :
    prediction (1 / 2) diamond (fun x => if x 0 then 1 else 0) ![true, false] = 1 / 2 := by
  obtain ⟨h1, h2, _⟩ := diamond_apart
  rw [prediction, Finset.sum_filter, Finset.sum_filter, sum_two, sum_two, diamond_merge]
  norm_num [bitProb, Fin.prod_univ_two, h1, h2]

theorem prediction_test_ne :
    prediction (1 / 2) diamond (fun x => if x 0 then 1 else 0) ![true, false] ≠ 1 := by
  rw [prediction_test]; norm_num

/-- Counting the ones of two fair signs with three internal nodes and three sinks explains the whole variance 2. -/
theorem explainedVar_test : explainedVar (1 / 2) diamond (signSum fun _ => 1) = 2 := by
  obtain ⟨h1, h2, h3⟩ := diamond_apart
  have p (x) : prediction (1 / 2) diamond (signSum fun _ => 1) x = signSum (fun _ => 1) x := by
    have hx : x ∈ (Finset.univ : Finset (Fin 2 → Bool)) := Finset.mem_univ x
    rw [univ_two] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [prediction, Finset.sum_filter, Finset.sum_filter, sum_two, sum_two, diamond_merge]
    rcases hx with rfl | rfl | rfl | rfl <;>
      norm_num [bitProb, signSum, Fin.prod_univ_two, Fin.sum_univ_two, diamond_merge, h1, h2, h3, h1.symm, h2.symm,
        h3.symm]
  rw [explainedVar, funext p, bitVar, bitMean, bitMean, sum_two, sum_two]
  norm_num [bitProb, signSum, Fin.prod_univ_two, Fin.sum_univ_two]

/-- A graph without a test explains nothing. -/
theorem explainedVar_noTest {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) (G : DecisionGraph n) (hG : G.size = 0)
    (hp : ∑ x : Fin n → Bool, bitProb p x = 1) : explainedVar p G f = 0 := by
  have hf (x y) : G.final x = G.final y := by simp [DecisionGraph.final, hG]
  have hpred (x) : prediction p G f x = bitMean p f := by
    rw [prediction, Finset.filter_true_of_mem fun y _ => hf y x, hp, div_one, bitMean]
  have hc (c : ℝ) : bitMean p (fun _ : Fin n → Bool => c) = c := by rw [bitMean, ← Finset.sum_mul, hp, one_mul]
  rw [explainedVar, funext hpred, bitVar]
  simp only [hc, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

theorem explainedVar_test_ne : explainedVar (1 / 2) (noTest 1) (signSum fun _ => 1) ≠ 1 := by
  rw [explainedVar_noTest _ _ _ rfl (by norm_num [sum_one, bitProb])]
  norm_num

/-- One test of a fair sign explains its whole variance, and no graph does better. -/
theorem optEV_test : optEV (1 / 2) (signSum fun _ : Fin 1 => 1) 1 = 1 := by
  have hbound (G : DecisionGraph 1) : explainedVar (1 / 2) G (signSum fun _ => 1) ≤ 1 := by
    rw [explainedVar, bitVar, bitMean, bitMean, sum_one, sum_one, prediction, prediction, Finset.sum_filter,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, sum_one, sum_one, sum_one, sum_one]
    by_cases h : G.final ![false] = G.final ![true]
    · norm_num [bitProb, signSum, h]
    · norm_num [bitProb, signSum, h, Ne.symm h]
  have hone : explainedVar (1 / 2) oneTest (signSum fun _ => 1) = 1 := by
    have h : oneTest.final ![false] ≠ oneTest.final ![true] := by
      change (Sum.inr 0 : Fin 1 ⊕ Fin 2) ≠ Sum.inr 1; decide
    rw [explainedVar, bitVar, bitMean, bitMean, sum_one, sum_one, prediction, prediction, Finset.sum_filter,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, sum_one, sum_one, sum_one, sum_one]
    norm_num [bitProb, signSum, h, h.symm]
  refine IsGreatest.csSup_eq ⟨⟨oneTest, le_refl 1, hone⟩, ?_⟩
  rintro v ⟨G, _, rfl⟩
  exact hbound G

/-- Without a test nothing is explained. -/
theorem optEV_test_ne : optEV (1 / 2) (signSum fun _ : Fin 1 => 1) 0 ≠ 1 := by
  have hsum : ∑ x : Fin 1 → Bool, bitProb (1 / 2) x = 1 := by norm_num [sum_one, bitProb]
  have h : optEV (1 / 2) (signSum fun _ : Fin 1 => 1) 0 = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨noTest 1, le_refl 0, explainedVar_noTest _ _ _ rfl hsum⟩, ?_⟩
    rintro v ⟨G, hG, rfl⟩
    exact (explainedVar_noTest _ _ G (Nat.le_zero.1 hG) hsum).le
  rw [h]; norm_num

/-! ## The target functions -/

theorem bitSum_test : bitSum (1 / 3) 3 ![true, false] = 1 := by
  rw [bitSum, Fin.sum_univ_two]
  norm_num

/-- The function is centred: it is not the plain sum of the bits. -/
theorem bitSum_test_ne : bitSum (1 / 3) 3 ![true, false] ≠ 3 := by
  rw [bitSum_test]; norm_num

theorem signSum_test : signSum ![3, 2] ![true, false] = 1 := by
  norm_num [signSum, Fin.sum_univ_two]

theorem signSum_test_ne : signSum ![3, 2] ![true, false] ≠ 3 := by
  rw [signSum_test]; norm_num

theorem linearWorth_test : linearWorth ![3, 2, 1] 2 = 13 := by
  norm_num [linearWorth, Finset.sum_filter, Fin.sum_univ_three]

/-- The term with index 2 is not counted for `k = 2`. -/
theorem linearWorth_test_ne : linearWorth ![3, 2, 1] 2 ≠ 14 := by
  rw [linearWorth_test]; norm_num

/-! ## Constants and scales -/

theorem kappa_test : kappa ^ 3 = 64 / 243 := by
  rw [kappa, div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((5 : ℝ) / 3)), ← Real.rpow_mul (by norm_num),
    show (5 : ℝ) / 3 * (3 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

theorem kappa_test_ne : kappa ≠ 1 := fun h => by
  have := kappa_test
  rw [h] at this
  norm_num at this

theorem cStar_test : cStar ^ 3 = 256 / 243 := by
  rw [cStar, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem cStar_test_ne : cStar ≠ 1 := fun h => by
  have := cStar_test
  rw [h] at this
  norm_num at this

/-- Here `s = 1/2`, `g = 1` and `S/s = 8`. -/
theorem exchangeScale_test : exchangeScale (1 / 2) 2 4 = 4 := by
  have h : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [exchangeScale, h, show ((4 : ℕ) : ℝ) / (1 / 2) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

theorem exchangeScale_test_ne : exchangeScale (1 / 2) 2 4 ≠ 8 := by
  rw [exchangeScale_test]; norm_num

/-- The uniform distribution on `[-√3, √3]` has variance 1. -/
theorem uniformMean_test : uniformMean (fun t => t ^ 2) = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have h : √3 ^ (2 + 1) - (-√3) ^ (2 + 1) = 6 * √3 := by linear_combination 2 * √3 * h3
  rw [uniformMean, integral_pow, h]
  field_simp
  norm_num

theorem uniformMean_test_ne : uniformMean (fun t => t) ≠ 1 := by
  rw [uniformMean, integral_id]
  norm_num

/-! ## Witnesses for the hypotheses -/

theorem upper_bound_nonvacuous : ∃ (δ : ℝ) (_ : 0 < δ), True := ⟨1, one_pos, trivial⟩

theorem lower_bound_nonvacuous : ∃ (p : ℝ) (δ : ℝ) (_ : 0 < p) (_ : p < 1) (_ : 0 < δ), True :=
  ⟨1 / 3, 1, by norm_num, by norm_num, one_pos, trivial⟩

theorem exchange_rate_limit_nonvacuous :
    ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1) (n : ℕ → ℕ) (w : ℕ → ℝ) (_ : ∀ (S : ℕ), S ≤ n S) (_ : ∀ (S : ℕ), 0 < w S), True :=
  ⟨1 / 3, by norm_num, by norm_num, fun S => 2 * S, fun _ => 1, fun S => Nat.le_mul_of_pos_left S two_pos, fun _ => one_pos, trivial⟩

theorem fair_sign_limit_nonvacuous : ∃ (n : ℕ → ℕ) (_ : ∀ (S : ℕ), S ≤ n S), True :=
  ⟨fun S => S, fun _ => le_rfl, trivial⟩

/-- One witness for all hypotheses of Theorem 2 together, which are those of the first part of `near_optimal_uniform` and of
the last part of `sharp_exchange_law`. The bias is `p_k = 1/2` and the weight is `w_k = 1`. The graph `G_k` has at most `S_k`
internal nodes, `S_k p_k (1 - p_k)` tends to infinity, and `EV(G_k) / (g_k (S_k/s_k)^(2/3))` tends to `κ`. The witness
assumes nothing: `exists_ratio_tendsto` proves that the graphs exist. -/
theorem near_optimal_sequence_nonvacuous :
    ∃ (n : ℕ → ℕ) (S : ℕ → ℕ) (p : ℕ → ℝ) (w : ℕ → ℝ) (G : ∀ (k : ℕ), DecisionGraph (n k))
      (_ : ∀ (k : ℕ), 0 < p k) (_ : ∀ (k : ℕ), p k < 1) (_ : ∀ (k : ℕ), 0 < w k) (_ : ∀ (k : ℕ), (G k).size ≤ S k)
      (_ : Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop)
      (_ : Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa)), True := by
  obtain ⟨n, S, G, hG, hS, h⟩ :=
    exists_ratio_tendsto (p := 1 / 2) (w := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨n, S, fun _ => 1 / 2, fun _ => 1, G, fun _ => by norm_num, fun _ => by norm_num, fun _ => one_pos, hG,
    (tendsto_natCast_atTop_atTop.comp hS).atTop_mul_const (by norm_num), h, trivial⟩

theorem rare_ones_bounds_nonvacuous :
    ∃ (n : ℕ) (S : ℕ) (p : ℝ) (w : ℝ) (_ : 0 < p) (_ : p ≤ 1 / 2) (_ : 0 < w) (_ : 1 ≤ S) (_ : S ≤ n), True :=
  ⟨3, 2, 1 / 3, 1, by norm_num, by norm_num, one_pos, by norm_num, by norm_num, trivial⟩

/-- `S_k = k + 1` tests with `p_k = 1/(2 (k + 1)²)`. -/
theorem rare_ones_limit_nonvacuous :
    ∃ (n : ℕ → ℕ) (S : ℕ → ℕ) (p : ℕ → ℝ) (w : ℕ → ℝ) (_ : ∀ (k : ℕ), 0 < p k) (_ : ∀ (k : ℕ), p k ≤ 1 / 2)
      (_ : ∀ (k : ℕ), 0 < w k) (_ : ∀ (k : ℕ), 1 ≤ S k) (_ : ∀ (k : ℕ), S k ≤ n k)
      (_ : Filter.Tendsto (fun (k : ℕ) => ↑(S k) * p k) Filter.atTop (nhds 0)), True := by
  refine ⟨fun k => k + 1, fun k => k + 1, fun k => 1 / 2 * (1 / ((k : ℝ) + 1)) ^ 2, fun _ => 1, fun k => by positivity,
    fun k => ?_, fun _ => one_pos, fun k => Nat.le_add_left 1 k, fun _ => le_rfl, ?_, trivial⟩
  · have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    nlinarith
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

theorem arbitrary_weights_bound_nonvacuous : ∃ (δ : ℝ) (_ : 0 < δ), True := ⟨1, one_pos, trivial⟩

theorem arbitrary_weights_constant_nonvacuous :
    ∃ (C : ℝ) (_ : C < SharpLawExactWorthNodeDecision.cStar), True :=
  ⟨0, by unfold cStar; positivity, trivial⟩

theorem path_ends_at_sink_nonvacuous :
    ∃ (n : ℕ) (G : SharpLawExactWorthNodeDecision.DecisionGraph n) (x : Fin n → Bool), True :=
  ⟨2, diamond, ![true, false], trivial⟩

theorem optimum_attained_nonvacuous :
    ∃ (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (S : ℕ), True :=
  ⟨1, 1 / 2, signSum fun _ => 1, 1, trivial⟩

end SharpLawExactWorthNodeDecision
