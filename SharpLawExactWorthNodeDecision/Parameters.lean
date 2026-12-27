/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The choice of the parameters

`exists_parameters` fixes, for a given `δ > 0`, the four parameters of `rounds` in terms of a small number `ε`: the ratio
`θ = 1 - ε` of the scales `j` and `J`, the slope `σ = ε / 10`, the step parameter `β = ε² / 150` and the last coefficient
`L = 1 / ε`. The two inequalities in it bound the number of nodes and the value that `exists_relaxed` obtains, for all large
`J`.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

theorem exists_parameters {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ σ β L J₀ : ℝ, 0 < θ ∧ 0 < σ ∧ 3 * σ < 1 ∧ 0 < β ∧ 1 ≤ L ∧ 0 < J₀ ∧ ∀ J, J₀ ≤ J →
      θ ^ 2 / (1 - 3 * σ) * (θ * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L * J⁻¹) * (1 / 3 + β / θ * J⁻¹) < 3 / 8 ∧
      (1 - δ) / 3 < θ ^ 2 * (1 / 3 * (1 - 1 / L ^ 3)) - 2 * ((L - 1) * θ / β * J⁻¹ + J⁻¹ ^ 2) := by
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 4 * ε ≤ δ :=
    ⟨min δ 1 / 4, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  -- the parameters: `θ = 1 - ε`, `σ = ε / 10`, `β = ε² / 150`, `L = 1 / ε`
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - ε := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ε / 10 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ε ^ 2 / 150 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 1 / ε := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 3 * σ < 1 := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hε]; linarith
  let g₁ : ℝ → ℝ := fun u => θ ^ 2 / (1 - 3 * σ) * (θ * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L * u) *
    (1 / 3 + β / θ * u)
  let g₂ : ℝ → ℝ := fun u => θ ^ 2 * (1 / 3 * (1 - 1 / L ^ 3)) - 2 * ((L - 1) * θ / β * u + u ^ 2)
  have hg₁ : Continuous g₁ := by fun_prop
  have hg₂ : Continuous g₂ := by fun_prop
  have h1 : g₁ 0 < 3 / 8 := by
    have e : 27 * β / (16 * σ) = 9 / 80 * ε := by rw [hβ, hσ]; field_simp; ring
    simp only [g₁, mul_zero, add_zero]
    rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith), hθ, hσ]
    nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε, mul_pos (mul_pos hε hε) (mul_pos hε hε)]
  have h2 : (1 - δ) / 3 < g₂ 0 := by
    have e : 1 / L ^ 3 = ε ^ 3 := by rw [hL]; field_simp
    simp only [g₂, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [e, hθ]
    have h3 : ε ^ 3 ≤ ε := by nlinarith [mul_pos hε hε]
    have h4 : (1 - ε) ^ 2 * ε ^ 3 ≤ ε := by nlinarith [mul_pos hε hε, pow_pos hε 3]
    nlinarith
  have ev : ∀ᶠ J : ℝ in atTop, g₁ J⁻¹ < 3 / 8 ∧ (1 - δ) / 3 < g₂ J⁻¹ :=
    ((hg₁.tendsto 0).comp tendsto_inv_atTop_zero |>.eventually_lt_const h1).and
      ((hg₂.tendsto 0).comp tendsto_inv_atTop_zero |>.eventually_const_lt h2)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 ev
  exact ⟨θ, σ, β, L, max J₁ 1, hθ0, hσ0, hσ1, hβ0, hL1, by positivity, fun J hJ => hJ₁ J ((le_max_left _ _).trans hJ)⟩

end SharpLawExactWorthNodeDecision
