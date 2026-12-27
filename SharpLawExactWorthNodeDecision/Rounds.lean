/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Parameters
public import SharpLawExactWorthNodeDecision.RoundCost
public import SharpLawExactWorthNodeDecision.Sweeps

/-!
# All rounds of sweeps together

The lower bound uses `c = 1`, so the sinks give the parabola `-x²`. For a large number `j` the rounds raise the coefficient
`B` of `x²` from 1 in equal steps `b = β / j`. The round that starts at `B` uses the half-width `ρ = j / B²` and the jump
size `D = 4 / (3 B)`, and raises the top of the parabola by `b ρ² = j² b / B⁴`, up to a loss of at most 2. `rounds` adds up
the rounds. `exists_relaxed` inserts the parameters of `exists_parameters`: for `0 < p < 1`, each `δ > 0` and all large
`J`, the value `(1 - δ) J² / 3` at the mean label 0 needs at most `3 J³ / (8 p (1 - p))` nodes.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators

/-! ## The rounds -/

/-- The first `r` rounds. -/
theorem rounds {p σ β j L : ℝ} (hp : 0 < p) (hp1 : p < 1) (hσ : 0 < σ) (hσ1 : 3 * σ < 1) (hβ : 0 < β) (hj : 0 < j)
    (r : ℕ) (hr : ∀ i < r, 1 + (i : ℝ) * (β / j) ≤ L) :
    ∃ (N : ℕ) (Q : Set (ℝ × ℝ)), Relaxed p 1 N Q ∧
      (N : ℝ) ≤ j ^ 2 / (p * (1 - p) * (1 - 3 * σ)) * (j * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L) *
        ∑ i ∈ Finset.range r, β / j / (1 + i * (β / j)) ^ 4 ∧
      ∀ x, Known Q x (j ^ 2 * ∑ i ∈ Finset.range r, β / j / (1 + i * (β / j)) ^ 4 - 2 * r -
        (1 + r * (β / j)) * x ^ 2) := by
  induction r with
  | zero =>
    refine ⟨0, sinkPairs 1, .sinks, by simp, fun x => ⟨-(1 ^ 2 * x ^ 2), by simp, ?_⟩⟩
    exact subset_convexHull ℝ _ ⟨x, rfl⟩
  | succ r ih =>
    obtain ⟨N, Q, hQ, hN, hk⟩ := ih fun i hi => hr i (hi.trans (Nat.lt_succ_self r))
    have hBL := hr r (Nat.lt_succ_self r)
    have hb : 0 < β / j := by positivity
    have hB : 1 ≤ 1 + (r : ℝ) * (β / j) := le_add_of_nonneg_right (by positivity)
    have hcost := round_cost (L := L) hp hp1 hσ hσ1 hβ hj hB hBL
    set B := 1 + (r : ℝ) * (β / j) with hBdef
    have hB0 : 0 < B := by linarith
    have hD : 0 < 4 / (3 * B) := by positivity
    have hBD : B * (4 / (3 * B)) = 4 / 3 := by field_simp
    have hD1 : 4 / (3 * B) ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hq : 0 < 1 - p := sub_pos.2 hp1
    have hh : 0 < (1 - p) * (4 / (3 * B)) * (2 * 1 - B * (4 / (3 * B)) - 2 * σ) := by
      rw [hBD]; exact mul_pos (mul_pos hq hD) (by linarith)
    obtain ⟨N', Q', hQ', hN', hk'⟩ := raise_parabola (a := β / j * (j / B ^ 2) ^ 2) (b := β / j) (σ := σ)
      (D := 4 / (3 * B)) (ρ := j / B ^ 2) hp hp1 hB0.le (by positivity) hb hh hσ hD rfl (by positivity) le_rfl hQ hk
    have ea : β / j * (j / B ^ 2) ^ 2 = j ^ 2 * (β / j / B ^ 4) := by field_simp
    refine ⟨N + N', Q', hQ', ?_, fun x => (hk' x).le ?_⟩
    · rw [Finset.sum_range_succ, mul_add]
      push_cast
      exact add_le_add hN (hN'.trans hcost)
    · have h1 : (1 - p) * (4 / (3 * B)) * (2 * 1 - B * (4 / (3 * B)) - 2 * σ) ≤ 1 := by
        rw [hBD]
        have g1 : (1 - p) * (4 / (3 * B)) ≤ 4 / 3 := by nlinarith
        have g2 : 0 < (1 - p) * (4 / (3 * B)) := mul_pos hq hD
        nlinarith
      have h2 : B * (p * (4 / (3 * B))) ^ 2 / 4 ≤ 1 := by
        have e : B * (p * (4 / (3 * B))) ^ 2 / 4 = p ^ 2 * (4 / (3 * B)) / 3 := by field_simp
        have g1 : p ^ 2 ≤ 1 := by nlinarith
        rw [e]; nlinarith
      rw [Finset.sum_range_succ, ea]
      push_cast
      linarith

/-! ## The value for all large scales -/

/-- The lower bound for the relaxed construction. The scale `J` belongs to `S = 3 J³ / (8 p (1 - p))` nodes. -/
theorem exists_relaxed {p δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J, J₀ ≤ J → ∃ (N : ℕ) (Q : Set (ℝ × ℝ)), Relaxed p 1 N Q ∧
      (N : ℝ) ≤ 3 * J ^ 3 / (8 * (p * (1 - p))) ∧ Known Q 0 ((1 - δ) * (J ^ 2 / 3)) := by
  have hs : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  obtain ⟨θ, σ, β, L, J₀, hθ0, hσ0, hσ1, hβ0, hL1, hJ₀, h⟩ := exists_parameters hδ
  refine ⟨J₀, hJ₀, fun J hJ => ?_⟩
  have hJ0 : 0 < J := hJ₀.trans_le hJ
  obtain ⟨hg1, hg2⟩ := h J hJ
  have hj : 0 < θ * J := mul_pos hθ0 hJ0
  have hb : 0 < β / (θ * J) := div_pos hβ0 hj
  set r := ⌈(L - 1) / (β / (θ * J))⌉₊ with hr
  obtain ⟨N, Q, hQ, hN, hk⟩ := rounds (L := L) hp hp1 hσ0 hσ1 hβ0 hj r fun i hi => by
    have := (lt_div_iff₀ hb).1 (Nat.lt_ceil.1 hi)
    linarith
  have hrL : L ≤ 1 + r * (β / (θ * J)) := by
    have : L - 1 ≤ r * (β / (θ * J)) := (div_le_iff₀ hb).1 (Nat.le_ceil _)
    linarith
  have hr1 : (r : ℝ) < (L - 1) / (β / (θ * J)) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hb.le)
  have hlo := le_sum_step hb r
  have hup := sum_step_le hb r
  refine ⟨N, Q, hQ, ?_, ?_⟩
  · have hC : 0 ≤ (θ * J) ^ 2 / (p * (1 - p) * (1 - 3 * σ)) *
        (θ * J * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L) := by
      have : 0 < 1 - 3 * σ := by linarith
      positivity
    refine (hN.trans (mul_le_mul_of_nonneg_left hup hC)).trans ?_
    have e : (θ * J) ^ 2 / (p * (1 - p) * (1 - 3 * σ)) * (θ * J * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L) *
        (1 / 3 + β / (θ * J)) = J ^ 3 / (p * (1 - p)) *
        (θ ^ 2 / (1 - 3 * σ) * (θ * (9 / 8 + 27 * β / (16 * σ)) + 9 / 2 * L * J⁻¹) * (1 / 3 + β / θ * J⁻¹)) := by
      have : 1 - 3 * σ ≠ 0 := by linarith
      field_simp
    rw [e, show 3 * J ^ 3 / (8 * (p * (1 - p))) = J ^ 3 / (p * (1 - p)) * (3 / 8) by field_simp]
    exact mul_le_mul_of_nonneg_left hg1.le (by positivity)
  · refine (hk 0).le ?_
    have h3 : 1 / 3 * (1 - 1 / L ^ 3) ≤ 1 / 3 * (1 - 1 / (1 + r * (β / (θ * J))) ^ 3) := by
      have : 1 / (1 + r * (β / (θ * J))) ^ 3 ≤ 1 / L ^ 3 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hrL 3)
      linarith
    have h4 := mul_le_mul_of_nonneg_left (h3.trans hlo) (sq_nonneg (θ * J))
    have e : J ^ 2 * (θ ^ 2 * (1 / 3 * (1 - 1 / L ^ 3)) - 2 * ((L - 1) * θ / β * J⁻¹ + J⁻¹ ^ 2)) =
        (θ * J) ^ 2 * (1 / 3 * (1 - 1 / L ^ 3)) - 2 * ((L - 1) / (β / (θ * J)) + 1) := by
      field_simp
    have h5 := mul_lt_mul_of_pos_left hg2 (pow_pos hJ0 2)
    rw [e] at h5
    linarith

end SharpLawExactWorthNodeDecision
