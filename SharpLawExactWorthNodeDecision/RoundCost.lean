/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Estimates for the rounds of sweeps

`le_sum_step` and `sum_step_le` compare the sum of `b / B⁴` over `B = 1, 1 + b, 1 + 2 b, …`, for `b > 0`, with the integral
of `B⁻⁴`. `round_cost` bounds the number of nodes that `raise_parabola` needs for one round of `rounds`.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators

/-! ## The sum of `b / B⁴` -/

theorem step_lower {X b : ℝ} (hX : 0 < X) (hb : 0 < b) : 1 / 3 * (1 / X ^ 3 - 1 / (X + b) ^ 3) ≤ b / X ^ 4 := by
  have hY : 0 < X + b := by linarith
  have e : b / X ^ 4 - 1 / 3 * (1 / X ^ 3 - 1 / (X + b) ^ 3) =
      b ^ 2 * (6 * X ^ 2 + 8 * X * b + 3 * b ^ 2) / (3 * X ^ 4 * (X + b) ^ 3) := by
    field_simp; ring
  have : 0 ≤ b ^ 2 * (6 * X ^ 2 + 8 * X * b + 3 * b ^ 2) / (3 * X ^ 4 * (X + b) ^ 3) := by positivity
  linarith

theorem step_upper {X b : ℝ} (hX : 0 < X) (hb : 0 < b) : b / (X + b) ^ 4 ≤ 1 / 3 * (1 / X ^ 3 - 1 / (X + b) ^ 3) := by
  have hY : 0 < X + b := by linarith
  have e : 1 / 3 * (1 / X ^ 3 - 1 / (X + b) ^ 3) - b / (X + b) ^ 4 =
      b ^ 2 * (6 * X ^ 2 + 4 * X * b + b ^ 2) / (3 * X ^ 3 * (X + b) ^ 4) := by
    field_simp; ring
  have : 0 ≤ b ^ 2 * (6 * X ^ 2 + 4 * X * b + b ^ 2) / (3 * X ^ 3 * (X + b) ^ 4) := by positivity
  linarith

theorem le_sum_step {b : ℝ} (hb : 0 < b) (r : ℕ) :
    1 / 3 * (1 - 1 / (1 + r * b) ^ 3) ≤ ∑ i ∈ Finset.range r, b / (1 + i * b) ^ 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := step_lower (X := 1 + r * b) (by positivity) hb
    rw [Finset.sum_range_succ, show 1 + ((r + 1 : ℕ) : ℝ) * b = 1 + r * b + b by push_cast; ring]
    linarith

theorem sum_step_le {b : ℝ} (hb : 0 < b) (r : ℕ) : ∑ i ∈ Finset.range r, b / (1 + i * b) ^ 4 ≤ 1 / 3 + b := by
  have key : ∑ i ∈ Finset.range r, b / (1 + i * b) ^ 4 ≤
      1 / 3 * (1 - 1 / (1 + r * b) ^ 3) + (b - b / (1 + r * b) ^ 4) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := step_upper (X := 1 + r * b) (by positivity) hb
      rw [Finset.sum_range_succ, show 1 + ((r + 1 : ℕ) : ℝ) * b = 1 + r * b + b by push_cast; ring]
      linarith
  have h1 : 0 ≤ 1 / (1 + r * b) ^ 3 := by positivity
  have h2 : 0 ≤ b / (1 + r * b) ^ 4 := by positivity
  linarith

/-! ## The number of nodes -/

/-- The number of nodes of one round, with `E = b / B⁴`. -/
theorem round_cost {p σ β j B L : ℝ} (hp : 0 < p) (hp1 : p < 1) (hσ : 0 < σ) (hσ1 : 3 * σ < 1) (hβ : 0 < β)
    (hj : 0 < j) (hB : 1 ≤ B) (hBL : B ≤ L) :
    β / j * (j / B ^ 2) ^ 2 / ((1 - p) * (4 / (3 * B)) * (2 * 1 - B * (4 / (3 * B)) - 2 * σ)) *
        (4 / 3 * (j / B ^ 2) / (p * (4 / (3 * B))) +
          2 * (β / j * (j / B ^ 2) ^ 2 / σ + p * (4 / (3 * B))) / (p * (4 / (3 * B))) + 2) ≤
      j ^ 2 / (p * (1 - p) * (1 - 3 * σ)) * (j * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L) * (β / j / B ^ 4) := by
  have hB0 : 0 < B := by linarith
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have ht : 0 < 1 - 3 * σ := sub_pos.2 hσ1
  have e1 : 2 * 1 - B * (4 / (3 * B)) - 2 * σ = 2 / 3 * (1 - 3 * σ) := by field_simp; ring
  have e2 : β / j * (j / B ^ 2) ^ 2 / ((1 - p) * (4 / (3 * B)) * (2 / 3 * (1 - 3 * σ))) *
        (4 / 3 * (j / B ^ 2) / (p * (4 / (3 * B))) +
          2 * (β / j * (j / B ^ 2) ^ 2 / σ + p * (4 / (3 * B))) / (p * (4 / (3 * B))) + 2) =
      j ^ 2 / (p * (1 - p) * (1 - 3 * σ)) * (j * (9 / 8 + 27 * β / (16 * σ) * (1 / B ^ 2)) + 9 / 2 * (p * B)) *
        (β / j / B ^ 4) := by
    generalize 1 - 3 * σ = τ at ht ⊢
    generalize 1 - p = q at hq ⊢
    field_simp
    ring
  rw [e1, e2]
  have h1 : 1 / B ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h2 : 27 * β / (16 * σ) * (1 / B ^ 2) ≤ 27 * β / (16 * σ) := mul_le_of_le_one_right (by positivity) h1
  have h3 : p * B ≤ L := by nlinarith
  have h4 : j * (9 / 8 + 27 * β / (16 * σ) * (1 / B ^ 2)) ≤ j * (9 / 8 + 27 * β / (16 * σ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hj.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

end SharpLawExactWorthNodeDecision
