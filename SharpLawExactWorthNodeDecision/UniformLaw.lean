/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Defs
public import SharpLawExactWorthNodeDecision.Star
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Potentials determine the limit law

`exists_hat_approx` approximates a bounded continuous function by a finite linear combination of functions
`y ↦ |b - y|`, with an error of at most `ε (1 + y²)` at every `y`. `uniformMean_abs` says that `uStar` is the potential of the uniform law on `[-√3, √3]`.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set

/-- The second difference of `|·|`. -/
noncomputable def hat (h b y : ℝ) : ℝ := |b - h - y| + |b + h - y| - 2 * |b - y|

theorem hat_nonneg {h : ℝ} (b y : ℝ) : 0 ≤ hat h b y := by
  have := abs_add_le (b - h - y) (b + h - y)
  rw [show b - h - y + (b + h - y) = 2 * (b - y) by ring, abs_mul, abs_two] at this
  rw [hat]; linarith

theorem hat_eq_zero {h b y : ℝ} (hh : 0 ≤ h) (hy : h ≤ |b - y|) : hat h b y = 0 := by
  rw [hat]
  rcases le_total 0 (b - y) with h0 | h0
  · rw [abs_of_nonneg h0] at hy ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos h0] at hy ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

theorem sum_hat (h T y : ℝ) (N : ℕ) : ∑ i ∈ Finset.range (N + 1), hat h (-T + i * h) y =
    (|T + h + y| - |T + y|) - (|(-T + N * h) - y| - |(-T + N * h) + h - y|) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, hat]
    rw [show -T + ((0 : ℕ) : ℝ) * h - h - y = -(T + h + y) by push_cast; ring, abs_neg,
      show -T + ((0 : ℕ) : ℝ) * h - y = -(T + y) by push_cast; ring, abs_neg]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hat]
    rw [show -T + ((N + 1 : ℕ) : ℝ) * h - h - y = -T + N * h - y by push_cast; ring,
      show -T + (N : ℝ) * h + h - y = -T + ((N + 1 : ℕ) : ℝ) * h - y by push_cast; ring]
    ring

theorem exists_hat_approx {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c b : ℕ → ℝ) (h : ℝ), ∀ y, |φ y - ∑ i ∈ Finset.range N, c i * hat h (b i) y| ≤ ε * (1 + y ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set T := 1 + 2 * M / ε with hT
  have hq : 0 ≤ 2 * M / ε := by positivity
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 * M ≤ ε * T := by rw [hT, mul_add, mul_div_cancel₀ _ hε.ne']; linarith
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hφ.continuousOn (s := Icc (-T) T))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨d, hd, hdφ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * T / d)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set h := 2 * T / N with hh
  have hh0 : 0 < h := by positivity
  have hhd : h < d := by rw [hh, div_lt_iff₀ hN0]; rw [div_lt_iff₀ hd] at hN; linarith
  have hNh : -T + N * h = T := by rw [hh]; field_simp; ring
  refine ⟨N + 1, fun i => φ (-T + i * h) / (2 * h), fun i => -T + i * h, h, fun y => ?_⟩
  have hs := sum_hat h T y N
  rw [hNh] at hs
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), hat h (-T + i * h) y := Finset.sum_nonneg fun i _ => hat_nonneg _ _
  rcases le_or_gt |y| T with hy | hy
  · have hy' := abs_le.1 hy
    have hs1 : ∑ i ∈ Finset.range (N + 1), hat h (-T + i * h) y = 2 * h := by
      rw [hs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      ring
    have e : φ y - ∑ i ∈ Finset.range (N + 1), φ (-T + i * h) / (2 * h) * hat h (-T + i * h) y =
        ∑ i ∈ Finset.range (N + 1), (φ y - φ (-T + i * h)) * (hat h (-T + i * h) y / (2 * h)) := by
      have : φ y = φ y * ((∑ i ∈ Finset.range (N + 1), hat h (-T + i * h) y) / (2 * h)) := by
        rw [hs1, div_self (by positivity), mul_one]
      conv_lhs => rw [this]
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.range (N + 1), |(φ y - φ (-T + i * h)) * (hat h (-T + i * h) y / (2 * h))| ≤
        ε * (hat h (-T + i * h) y / (2 * h)) := fun i hi => by
      have h0 : 0 ≤ hat h (-T + i * h) y / (2 * h) := div_nonneg (hat_nonneg _ _) (by positivity)
      rw [abs_mul, abs_of_nonneg h0]
      rcases le_or_gt h |(-T + i * h) - y| with h1 | h1
      · rw [hat_eq_zero hh0.le h1]; simp
      · refine mul_le_mul_of_nonneg_right ?_ h0
        have hiN : (i : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hih : (i : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hiN hh0.le
        have hi0 : 0 ≤ (i : ℝ) * h := by positivity
        have := hdφ y ⟨hy'.1, hy'.2⟩ (-T + i * h) ⟨by linarith, by linarith⟩ (by
          rw [Real.dist_eq, abs_sub_comm]; linarith)
        rw [Real.dist_eq] at this
        exact this.le
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, hs1, div_self (by positivity)]
    nlinarith [sq_nonneg y]
  · have hs1 : ∑ i ∈ Finset.range (N + 1), hat h (-T + i * h) y ≤ 2 * h := by
      have k1 := abs_add_le (T + y) h
      have k2 := abs_add_le (T - y) h
      rw [abs_of_pos hh0] at k1 k2
      rw [show T + y + h = T + h + y by ring] at k1
      rw [show T - y + h = T + h - y by ring] at k2
      rw [hs]; linarith
    have h1 : |∑ i ∈ Finset.range (N + 1), φ (-T + i * h) / (2 * h) * hat h (-T + i * h) y| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.range (N + 1), |φ (-T + i * h) / (2 * h) * hat h (-T + i * h) y| ≤
          M / (2 * h) * hat h (-T + i * h) y := fun i _ => by
        rw [abs_mul, abs_of_nonneg (hat_nonneg _ _), abs_div, abs_of_pos (show 0 < 2 * h by positivity)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM _) (by positivity)) (hat_nonneg _ _)
      refine (Finset.sum_le_sum this).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ M / (2 * h) * (2 * h) := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = M := by field_simp
    have h2 := abs_sub (φ y) (∑ i ∈ Finset.range (N + 1), φ (-T + i * h) / (2 * h) * hat h (-T + i * h) y)
    have h3 : T ≤ y ^ 2 := by
      rw [← sq_abs]; nlinarith
    have h4 : ε * T ≤ ε * y ^ 2 := mul_le_mul_of_nonneg_left h3 hε.le
    linarith [hM y]

theorem uniformMean_mono {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ x, φ x ≤ ψ x) :
    uniformMean φ ≤ uniformMean ψ := by
  have h0 := sqrt3_pos
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
    (hφ.intervalIntegrable _ _) (hψ.intervalIntegrable _ _) fun x _ => h x) (by positivity)

theorem uniformMean_const (a : ℝ) : uniformMean (fun _ => a) = a := by
  have h0 := sqrt3_pos
  rw [uniformMean, intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring

theorem uniformMean_add {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    uniformMean (fun x => φ x + ψ x) = uniformMean φ + uniformMean ψ := by
  rw [uniformMean, intervalIntegral.integral_add (hφ.intervalIntegrable _ _) (hψ.intervalIntegrable _ _), mul_add]; rfl

theorem uniformMean_mul (a : ℝ) (φ : ℝ → ℝ) : uniformMean (fun x => a * φ x) = a * uniformMean φ := by
  rw [uniformMean, intervalIntegral.integral_const_mul, uniformMean]; ring

theorem uniformMean_sum {N : ℕ} {ψ : ℕ → ℝ → ℝ} (h : ∀ i, Continuous (ψ i)) :
    uniformMean (fun x => ∑ i ∈ Finset.range N, ψ i x) = ∑ i ∈ Finset.range N, uniformMean (ψ i) := by
  induction N with
  | zero => simpa using uniformMean_const 0
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [uniformMean_add (continuous_finsetSum _ fun i _ => h i) (h N), ih]

theorem uniformMean_sq : uniformMean (fun x => x ^ 2) = 1 := by
  have h0 := sqrt3_pos
  have h3 := sqrt3_sq
  rw [uniformMean, integral_pow]
  have : √3 ^ (2 + 1) - (-√3) ^ (2 + 1) = 6 * √3 := by linear_combination 2 * √3 * h3
  rw [this]; field_simp; norm_num

theorem uniformMean_abs (b : ℝ) : uniformMean (fun y => |b - y|) = uStar b := by
  have h0 := sqrt3_pos
  have h3 := sqrt3_sq
  rcases le_or_gt |b| √3 with h | h
  · rw [uniformMean, uStar, ite_eq_left h]
    simp only [abs_sub_comm b]
    rw [integral_abs_sub h, h3]; field_simp; ring
  · rw [uStar_of_lt h, uniformMean]
    have h1 : ∫ y in (-√3)..√3, |b - y| = ∫ y in (-√3)..√3, (|b| - sg b * y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb] at h
        rw [abs_of_nonneg hb, sg, ite_eq_left hb, one_mul, abs_of_nonneg (by linarith [hy.2])]
      · rw [abs_of_neg hb] at h
        rw [abs_of_neg hb, sg, ite_eq_right (not_le.2 hb), abs_of_nonpos (by linarith [hy.1])]; ring
    rw [h1, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    field_simp
    ring

theorem uStar_sub_le (x y : ℝ) : uStar x - uStar y ≤ |x - y| := by
  have h : uStar x ≤ uStar y + |x - y| := by
    rw [← uniformMean_abs, ← uniformMean_abs, ← uniformMean_const |x - y|,
      ← uniformMean_add (by fun_prop) (by fun_prop)]
    refine uniformMean_mono (by fun_prop) (by fun_prop) fun t => ?_
    have := abs_add_le (y - t) (x - y)
    rwa [show y - t + (x - y) = x - t by ring] at this
  linarith

end SharpLawExactWorthNodeDecision
