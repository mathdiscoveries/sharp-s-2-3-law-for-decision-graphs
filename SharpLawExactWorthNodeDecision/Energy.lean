/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Density
public import SharpLawExactWorthNodeDecision.Potential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The derivative of the functional

`energy e R m z` is the integral over `[-R, R]` of `dens` for the potential of the law `(m, z)`, raised by a small constant
`e > 0`. Let the masses of a law with mean zero on finitely many fixed points change linearly for `0 ≤ τ ≤ 1` into those of
another such law, and let the potential fall at no point. Then `hasDerivAt_energy` gives the derivative of `energy` in `τ`.
If moreover all points lie in `[-R, R]`, so that the potential does not change at `-R` and `R`, `integral_dstep_ge` bounds
this derivative from below by a sum over the points of the law and an integral. This replaces the smoothing argument of
Lemmas 2 and 3 of the written proof.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]

/-- The integral of the density over `[-R, R]` for the potential raised by `e`. -/
def energy (e R : ℝ) (m z : ι → ℝ) : ℝ := ∫ x in (-R)..R, dens x (pot m z x + e) (slope m z x)

theorem exists_bound {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) : ∃ C, 0 < C ∧ ∀ x, -R ≤ x → x ≤ R → |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 1, by positivity, fun x h1 h2 => (hC x ⟨h1, h2⟩).trans (le_max_left _ _)⟩

theorem continuous_coef {V : ℝ → ℝ} (hV : Continuous V) : Continuous fun x => coef x (V x) := by
  unfold coef al be; fun_prop

/-- The lower bound of `le_dstep`, integrated by parts. -/
theorem integral_dstep_ge {m z : ι → ℝ} (h : IsLaw m z) {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) (hz : ∀ i, |z i| ≤ R)
    {t r : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable) (ht : Continuous t) (hr : Measurable r) {L : ℝ} (hrL : ∀ x, |r x| ≤ L)
    (hd : ∀ x, x ∉ s → HasDerivAt t (r x) x) (h0 : ∀ x, 0 ≤ t x) (hR1 : t R = 0) (hR2 : t (-R) = 0) :
    2 * ∑ i, m i * (t (z i) * coef (z i) (pot m z (z i) + e)) + ∫ x in (-R)..R, t x / (8 * coef x (pot m z x + e)) ≤
      ∫ x in (-R)..R, dstep x (pot m z x + e) (slope m z x) (t x) (r x) := by
  have hRR : -R ≤ R := by linarith
  have hVc : Continuous fun x => pot m z x + e := (continuous_pot m z).add continuous_const
  have hlt : ∀ x, |x| < pot m z x + e := fun x => by linarith [h.abs_le_pot x]
  obtain ⟨K, hK, htK⟩ := exists_bound ht R
  obtain ⟨H, hH, hcH⟩ := exists_bound (continuous_coef hVc) R
  have hL : 0 ≤ L := (abs_nonneg _).trans (hrL 0)
  set c := √e with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 he
  have hc2 : c ^ 2 = e := Real.sq_sqrt he.le
  have hal : ∀ x, c ≤ al x (pot m z x + e) := fun x =>
    Real.sqrt_le_sqrt (by linarith [h.abs_le_pot x, neg_abs_le x])
  have hbe : ∀ x, c ≤ be x (pot m z x + e) := fun x =>
    Real.sqrt_le_sqrt (by linarith [h.abs_le_pot x, le_abs_self x])
  have hmV : Measurable fun x => pot m z x + e := hVc.measurable
  have hmq := measurable_slope m z
  -- the derivative of `t` times the coefficient
  let w : ℝ → ℝ := fun x => ((slope m z x + 1) / al x (pot m z x + e) + (slope m z x - 1) / be x (pot m z x + e)) / 8
  let T : ℝ → ℝ := fun x => t x * coef x (pot m z x + e)
  let T' : ℝ → ℝ := fun x => r x * coef x (pot m z x + e) + t x * w x
  have hmw : Measurable w := ((((hmq.add_const 1).div (measurable_al measurable_id' hmV))).add
    ((hmq.sub_const 1).div (measurable_be measurable_id' hmV))).div_const 8
  have hmT' : Measurable T' := (hr.mul (measurable_coef measurable_id' hmV)).add (ht.measurable.mul hmw)
  have hw : ∀ x, |w x| ≤ 1 / c := by
    intro x
    have hq := abs_le.1 (h.abs_slope_le x)
    have a1 : |(slope m z x + 1) / al x (pot m z x + e)| ≤ 2 / c := by
      rw [abs_div, abs_of_pos (hc0.trans_le (hal x))]
      exact div_le_div₀ zero_le_two (abs_le.2 ⟨by linarith, by linarith⟩) hc0 (hal x)
    have a2 : |(slope m z x - 1) / be x (pot m z x + e)| ≤ 2 / c := by
      rw [abs_div, abs_of_pos (hc0.trans_le (hbe x))]
      exact div_le_div₀ zero_le_two (abs_le.2 ⟨by linarith, by linarith⟩) hc0 (hbe x)
    have a3 := abs_add_le ((slope m z x + 1) / al x (pot m z x + e)) ((slope m z x - 1) / be x (pot m z x + e))
    have a4 : 2 / c = 2 * (1 / c) := by ring
    have a5 : 0 < 1 / c := by positivity
    simp only [w]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num), div_le_iff₀ (by norm_num)]
    linarith
  have hT'b : ∀ x, -R ≤ x → x ≤ R → |T' x| ≤ L * H + K * (1 / c) := fun x h1 h2 => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hrL x) (hcH x h1 h2) (abs_nonneg _) hL
    · rw [abs_mul]; exact mul_le_mul (htK x h1 h2) (hw x) (abs_nonneg _) hK.le
  have hTd : ∀ x, x ∉ s ∪ range z → HasDerivAt T (T' x) x := fun x hx => by
    have h1 := hd x fun hh => hx (Or.inl hh)
    have h2 := HasDerivAt.add_const e (hasDerivAt_pot m z fun hh => hx (Or.inr hh))
    exact HasDerivAt.fun_mul h1 (hasDerivAt_coef h2 (hlt x))
  have hparts : ∀ i, IntervalIntegrable (fun x => T' x * sg (x - z i)) volume (-R) R := fun i =>
    intervalIntegrable_of_bound (C := L * H + K * (1 / c)) (hmT'.mul (measurable_sg (z i))) hRR fun x h1 h2 => by
      change |T' x * sg (x - z i)| ≤ _
      rw [abs_mul, abs_sg, mul_one]; exact hT'b x h1 h2
  have hsum : ∫ x in (-R)..R, -(slope m z x * T' x) = 2 * ∑ i, m i * T (z i) := by
    have e1 : ∀ x, -(slope m z x * T' x) = ∑ i, -m i * (T' x * sg (x - z i)) := fun x => by
      rw [slope, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    rw [intervalIntegral.integral_finsetSum fun i _ => (hparts i).const_mul (-m i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_deriv_mul_sg (T := T) (hz i) (hs.union (countable_range z))
      (ht.mul (continuous_coef hVc)) hTd (hparts i) (by change t R * _ = 0; rw [hR1, zero_mul])
      (by change t (-R) * _ = 0; rw [hR2, zero_mul])]
    ring
  have hi1 : IntervalIntegrable (fun x => -(slope m z x * T' x)) volume (-R) R :=
    intervalIntegrable_of_bound (C := 1 * (L * H + K * (1 / c))) (hmq.mul hmT').neg hRR fun x h1 h2 => by
      change |-(slope m z x * T' x)| ≤ _
      rw [abs_neg, abs_mul]
      exact mul_le_mul (h.abs_slope_le x) (hT'b x h1 h2) (abs_nonneg _) zero_le_one
  have hi2 : IntervalIntegrable (fun x => t x / (8 * coef x (pot m z x + e))) volume (-R) R :=
    (ht.div (continuous_const.mul (continuous_coef hVc)) fun x =>
      (mul_pos (by norm_num) (coef_pos (hlt x))).ne').intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x => dstep x (pot m z x + e) (slope m z x) (t x) (r x)) volume (-R) R :=
    intervalIntegrable_of_bound (measurable_dstep measurable_id' hmV hmq ht.measurable hr) hRR fun x h1 h2 =>
      abs_dstep_le (H := 4 * H) (Q := 1) hc0 (by rw [hc2]; linarith [h.abs_le_pot x])
        (by have := (le_abs_self _).trans (hcH x h1 h2); rw [coef] at this; linarith)
        (h.abs_slope_le x) (htK x h1 h2) (hrL x)
  change 2 * ∑ i, m i * T (z i) + _ ≤ _
  rw [← hsum, ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_mono_on hRR (hi1.add hi2) hi3 fun x _ => le_dstep (hlt x) _ _ (h0 x)

/-- The derivative in time, when the potential rises by `τ t` and the slope changes by `τ r`. -/
theorem hasDerivAt_energy {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) {v q t r : ℝ → ℝ} (hv : Continuous v) (hq : Measurable q)
    (ht : Continuous t) (hr : Measurable r) {Q L : ℝ} (hQ : ∀ x, |q x| ≤ Q) (hL : ∀ x, |r x| ≤ L)
    (hvx : ∀ x, |x| ≤ v x) (h0 : ∀ x, 0 ≤ t x) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    HasDerivAt (fun τ => ∫ x in (-R)..R, dens x (v x + τ * t x + e) (q x + τ * r x))
      (∫ x in (-R)..R, dstep x (v x + τ * t x + e) (q x + τ * r x) (t x) (r x)) τ := by
  have hRR : -R ≤ R := by linarith
  obtain ⟨K, hK, htK⟩ := exists_bound ht R
  obtain ⟨V, hV, hvV⟩ := exists_bound hv R
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  set ρ := min 1 (e / (2 * K)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρK : ρ * K ≤ e / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (e / (2 * K))) hK.le
    refine this.trans (le_of_eq ?_)
    field_simp
  set c := √(e / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = e / 2 := Real.sq_sqrt (by linarith)
  have hlow : ∀ σ ∈ Ioo (τ - ρ) (τ + ρ), ∀ x, -R ≤ x → x ≤ R → |x| + c ^ 2 ≤ v x + σ * t x + e := by
    intro σ hσ x h1 h2
    have h3 := htK x h1 h2
    rw [abs_of_nonneg (h0 x)] at h3
    have h4 : -(ρ * K) ≤ σ * t x := by
      have h5 : -ρ ≤ σ := by linarith [hσ.1]
      have := mul_le_mul_of_nonneg_right h5 (h0 x)
      have := mul_le_mul_of_nonneg_left h3 hρ0.le
      linarith
    rw [hc2]; linarith [hvx x]
  have hwid : ∀ σ ∈ Ioo (τ - ρ) (τ + ρ), ∀ x, -R ≤ x → x ≤ R →
      al x (v x + σ * t x + e) + be x (v x + σ * t x + e) ≤ 2 * √(V + 2 * K + e) := by
    intro σ hσ x h1 h2
    refine (width_le (by nlinarith [hlow σ hσ x h1 h2])).trans ?_
    have h3 := htK x h1 h2
    rw [abs_of_nonneg (h0 x)] at h3
    have h4 : σ * t x ≤ 2 * K := by
      have := mul_le_mul_of_nonneg_right (show σ ≤ 2 by linarith [hσ.2]) (h0 x)
      linarith
    have h5 := (le_abs_self _).trans (hvV x h1 h2)
    have := Real.sqrt_le_sqrt (show v x + σ * t x + e ≤ V + 2 * K + e by linarith)
    linarith
  have hslope : ∀ σ ∈ Ioo (τ - ρ) (τ + ρ), ∀ x, |q x + σ * r x| ≤ Q + 2 * L := by
    intro σ hσ x
    refine (abs_add_le _ _).trans (add_le_add (hQ x) ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) (hL x) (abs_nonneg _) zero_le_two
  have hmV : ∀ σ : ℝ, Measurable fun x => v x + σ * t x + e := fun σ =>
    ((hv.add (continuous_const.mul ht)).add continuous_const).measurable
  have hmq : ∀ σ : ℝ, Measurable fun x => q x + σ * r x := fun σ => hq.add (hr.const_mul σ)
  have hmem : Ioo (τ - ρ) (τ + ρ) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
  have hτm : τ ∈ Ioo (τ - ρ) (τ + ρ) := ⟨by linarith, by linarith⟩
  have huI : ∀ x, x ∈ uIoc (-R) R → -R ≤ x ∧ x ≤ R := fun x hx => by
    rw [uIoc_of_le hRR] at hx; exact ⟨hx.1.le, hx.2⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ x => dens x (v x + τ * t x + e) (q x + τ * r x))
    (F' := fun τ x => dstep x (v x + τ * t x + e) (q x + τ * r x) (t x) (r x))
    (bound := fun _ => K * (2 / c) * (1 + (Q + 2 * L) ^ 2) + 2 * √(V + 2 * K + e) * (Q + 2 * L) * L + K / c)
    hmem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun σ => (measurable_dens measurable_id' (hmV σ) (hmq σ)).aestronglyMeasurable
  · exact intervalIntegrable_of_bound (measurable_dens measurable_id' (hmV τ) (hmq τ)) hRR fun x h1 h2 =>
      abs_dens_le (by nlinarith [hlow τ hτm x h1 h2]) (by nlinarith [hlow τ hτm x h1 h2, abs_nonneg x])
        (hwid τ hτm x h1 h2) (hslope τ hτm x)
  · exact (measurable_dstep measurable_id' (hmV τ) (hmq τ) ht.measurable hr).aestronglyMeasurable
  · exact Eventually.of_forall fun x hx σ hσ => abs_dstep_le hc0 (hlow σ hσ x (huI x hx).1 (huI x hx).2)
      (hwid σ hσ x (huI x hx).1 (huI x hx).2) (hslope σ hσ x) (htK x (huI x hx).1 (huI x hx).2) (hL x)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun x hx σ hσ => ?_
    have h1 : HasDerivAt (fun σ => v x + σ * t x + e) (t x) σ := by
      have := HasDerivAt.add_const e (HasDerivAt.const_add (v x) (HasDerivAt.mul_const (hasDerivAt_id' σ) (t x)))
      simpa using this
    have h2 : HasDerivAt (fun σ => q x + σ * r x) (r x) σ := by
      have := HasDerivAt.const_add (q x) (HasDerivAt.mul_const (hasDerivAt_id' σ) (r x))
      simpa using this
    exact hasDerivAt_dens h1 h2 (by nlinarith [hlow σ hσ x (huI x hx).1 (huI x hx).2])

end SharpLawExactWorthNodeDecision
