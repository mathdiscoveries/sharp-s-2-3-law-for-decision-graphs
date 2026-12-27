/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Lower
public import SharpLawExactWorthNodeDecision.Upper

/-!
# The exchange rate

The limits that follow from `lower_bound` and `upper_bound`, and the decimal bounds for the two constants.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

/-- **The exchange rate for a fixed bias.** As `S → ∞`, `OPT(S) / (g (S/s)^(2/3))` tends to `κ` for every choice of the
number `n S ≥ S` of features and of the weight `w S > 0`. -/
theorem exchange_rate_limit (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (n : ℕ → ℕ) (w : ℕ → ℝ) (hn : ∀ S, S ≤ n S)
    (hw : ∀ S, 0 < w S) :
    Tendsto (fun S : ℕ => optEV p (bitSum (n := n S) p (w S)) S / exchangeScale p (w S) S) atTop (𝓝 kappa) := by
  have hk := kappa_pos
  have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * kappa) := by positivity
  have e : ε / (2 * kappa) * kappa = ε / 2 := by field_simp
  obtain ⟨M, hM⟩ := upper_bound _ hδ
  obtain ⟨S₀, hS₀⟩ := lower_bound p _ hp hp1 hδ
  refine ⟨max (max S₀ 1) ⌈M / (p * (1 - p))⌉₊, fun S hS => ?_⟩
  have h1 : S₀ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans hS)
  have h2 : 1 ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans hS)
  have h3 : M ≤ S * (p * (1 - p)) := (div_le_iff₀ hs).1 (Nat.ceil_le.1 ((le_max_right _ _).trans hS))
  have hsc := exchangeScale_pos hp hp1 (hw S) h2
  have u := (div_le_iff₀ hsc).2 (hM (n S) S p (w S) hp hp1 (hw S) h2 h3)
  have l := (le_div_iff₀ hsc).2 (hS₀ S (n S) (w S) h1 (hn S) (hw S))
  rw [add_mul, one_mul, e] at u
  rw [sub_mul, one_mul, e] at l
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem cStar_pos : 0 < cStar := Real.rpow_pos_of_pos (by norm_num) _

theorem cStar_pow : cStar ^ 3 = 256 / 243 := rpow_third_pow (by norm_num)

theorem cStar_eq : cStar = (2 : ℝ) ^ ((2 : ℝ) / 3) * kappa := by
  have := kappa_pos
  refine (pow_left_inj₀ cStar_pos.le (by positivity) three_ne_zero).1 ?_
  rw [mul_pow, rpow_two_thirds_pow (by norm_num), kappa_pow, cStar_pow]; norm_num

theorem cStar_bounds : 1.017523 < cStar ∧ cStar < 1.017524 := by
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 cStar_pos.le ?_
    rw [cStar_pow]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [cStar_pow]; norm_num

theorem kappa_bounds : 0.640999 < kappa ∧ kappa < 0.641 := by
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 kappa_pos.le ?_
    rw [kappa_pow]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [kappa_pow]; norm_num

theorem signSum_one (n : ℕ) : signSum (fun _ : Fin n => 1) = bitSum (1 / 2) 2 := by
  funext x
  rw [signSum, bitSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> norm_num

theorem exchangeScale_half (S : ℕ) : exchangeScale (1 / 2) 2 S = (2 : ℝ) ^ ((2 : ℝ) / 3) * (S : ℝ) ^ ((2 : ℝ) / 3) := by
  have h : √((1 : ℝ) / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 : ℝ) / 2 * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [exchangeScale, h, ← Real.mul_rpow two_pos.le (Nat.cast_nonneg S)]
  rw [show (S : ℝ) / (1 / 2) = 2 * S by ring]
  norm_num

/-- **Fair signs with unit weights.** As `S → ∞`, `OPT(S) / S^(2/3)` tends to `c* = (256/243)^(1/3)` for every choice of
the number `n S ≥ S` of features. This limit is `2^(2/3) κ = 1.017523…`. -/
theorem fair_sign_limit (n : ℕ → ℕ) (hn : ∀ S, S ≤ n S) :
    Tendsto (fun S : ℕ => optEV (1 / 2) (signSum fun _ : Fin (n S) => 1) S / (S : ℝ) ^ ((2 : ℝ) / 3))
        atTop (𝓝 cStar) ∧
      cStar = (2 : ℝ) ^ ((2 : ℝ) / 3) * kappa ∧ 1.017523 < cStar ∧ cStar < 1.017524 := by
  refine ⟨?_, cStar_eq, cStar_bounds⟩
  have h := (exchange_rate_limit (1 / 2) (by norm_num) (by norm_num) n (fun _ => 2) hn fun _ => two_pos).const_mul
    ((2 : ℝ) ^ ((2 : ℝ) / 3))
  rw [← cStar_eq] at h
  refine h.congr fun S => ?_
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  rw [signSum_one, exchangeScale_half, ← mul_div_assoc, mul_div_mul_left _ _ h2.ne']

end SharpLawExactWorthNodeDecision
