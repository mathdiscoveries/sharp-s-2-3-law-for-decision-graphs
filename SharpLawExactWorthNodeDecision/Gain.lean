/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Energy

/-!
# The gain of one step

Take a law with mean zero and finitely many masses `m i ≥ 0` at points `z i`, and `0 < p < 1`. A step moves the mass
`P = m v` at the point `z v` to the points `z a` and `z b`, in the proportions `p` and `1 - p`, where
`z v = p z a + (1 - p) z b`. Write `D = z a - z b`. Let `e > 0`, and let `[-R, R]` contain all points `z i`, among them
`z a` and `z b`. `energy_step_mono` shows that no step lowers `energy e R`, and `energy_step_gain` that for
`0 ≤ η ≤ 1/3` a step with `|D| ≤ η e` raises it by at least
`(1 - 3 η) p (1 - p) (P |D|)^(3/2)`. This replaces Lemma 5 of the written proof. No bound on `P` is needed.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The change of the masses in a step. -/
def stepMass (P p : ℝ) (v a b : ι) (w : ι) : ℝ :=
  P * (p * (if a = w then 1 else 0) + (1 - p) * (if b = w then 1 else 0) - if v = w then 1 else 0)

theorem sum_stepMass (P p : ℝ) (v a b : ι) (h : ι → ℝ) :
    ∑ w, stepMass P p v a b w * h w = P * (p * h a + (1 - p) * h b - h v) := by
  have e : ∀ w, stepMass P p v a b w * h w = P * p * (if a = w then h w else 0) +
      P * (1 - p) * (if b = w then h w else 0) - P * (if v = w then h w else 0) := by
    intro w; rw [stepMass]; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

/-- The data of a step from the law `(m, z)`, at the vertex `v` where the mass `P` waits. -/
structure IsStep (m z : ι → ℝ) (P p : ℝ) (v a b : ι) : Prop where
  law : IsLaw m z
  p_pos : 0 < p
  p_lt : p < 1
  mass : m v = P
  mean : z v = p * z a + (1 - p) * z b

namespace IsStep

variable {m z : ι → ℝ} {P p : ℝ} {v a b : ι}

omit [DecidableEq ι] in
theorem P_nonneg (h : IsStep m z P p v a b) : 0 ≤ P := h.mass ▸ h.law.nonneg v

omit [DecidableEq ι] in
theorem P_le_one (h : IsStep m z P p v a b) : P ≤ 1 := by
  rw [← h.mass, ← h.law.sum_one]
  exact Finset.single_le_sum (fun i _ => h.law.nonneg i) (Finset.mem_univ v)

theorem law_at (h : IsStep m z P p v a b) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : IsLaw (fun i => m i + τ * stepMass P p v a b i) z where
  nonneg i := by
    have hP := h.P_nonneg
    have hp := h.p_pos
    have hq : 0 < 1 - p := sub_pos.2 h.p_lt
    have h2 : 0 ≤ p * (if a = i then (1 : ℝ) else 0) + (1 - p) * (if b = i then 1 else 0) := by
      split_ifs <;> simp <;> linarith
    rw [stepMass]
    by_cases hv : v = i
    · subst hv
      rw [ite_eq_left (c := v = v) rfl, h.mass]
      have : 0 ≤ τ * P * (p * (if a = v then (1 : ℝ) else 0) + (1 - p) * (if b = v then 1 else 0)) := by positivity
      nlinarith
    · rw [ite_eq_right hv, sub_zero]
      have := h.law.nonneg i
      positivity
  sum_one := by
    have := sum_stepMass P p v a b fun _ => 1
    simp only [mul_one] at this
    rw [Finset.sum_add_distrib, h.law.sum_one, ← Finset.mul_sum, this]; ring
  mean := by
    have := sum_stepMass P p v a b z
    simp only [add_mul, Finset.sum_add_distrib, h.law.mean, mul_assoc, ← Finset.mul_sum, this]
    rw [h.mean]; ring

theorem pot_eq (_h : IsStep m z P p v a b) (x : ℝ) :
    pot (stepMass P p v a b) z x = P * (p * |x - z a| + (1 - p) * |x - z b| - |x - z v|) :=
  sum_stepMass P p v a b fun w => |x - z w|

omit [DecidableEq ι] in
theorem za (h : IsStep m z P p v a b) : z a = z v + (1 - p) * (z a - z b) := by rw [h.mean]; ring

omit [DecidableEq ι] in
theorem zb (h : IsStep m z P p v a b) : z b = z v - p * (z a - z b) := by rw [h.mean]; ring

theorem abs_za (h : IsStep m z P p v a b) : |z v - z a| = (1 - p) * |z a - z b| := by
  rw [show z v - z a = -((1 - p) * (z a - z b)) by linarith [h.za], abs_neg, abs_mul, abs_of_pos (sub_pos.2 h.p_lt)]

theorem abs_zb (h : IsStep m z P p v a b) : |z v - z b| = p * |z a - z b| := by
  rw [show z v - z b = p * (z a - z b) by linarith [h.zb], abs_mul, abs_of_pos h.p_pos]

theorem pot_nonneg (h : IsStep m z P p v a b) (x : ℝ) : 0 ≤ pot (stepMass P p v a b) z x := by
  rw [h.pot_eq]
  refine mul_nonneg h.P_nonneg ?_
  have hp := h.p_pos
  have hq : 0 < 1 - p := sub_pos.2 h.p_lt
  have : |x - z v| ≤ |p * (x - z a)| + |(1 - p) * (x - z b)| := by
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    rw [h.mean]; congr 1; ring
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hq] at this
  linarith

theorem pot_self (h : IsStep m z P p v a b) : pot (stepMass P p v a b) z (z v) = 2 * P * (p * (1 - p)) * |z a - z b| := by
  rw [h.pot_eq, h.abs_za, h.abs_zb, sub_self, abs_zero]; ring

theorem pot_le_self (h : IsStep m z P p v a b) (x : ℝ) : pot (stepMass P p v a b) z x ≤ 2 * P * (p * (1 - p)) * |z a - z b| := by
  rw [← h.pot_self, h.pot_eq, h.pot_eq, sub_self, abs_zero]
  refine mul_le_mul_of_nonneg_left ?_ h.P_nonneg
  have h1 := abs_sub_le x (z v) (z a)
  have h2 := abs_sub_le x (z v) (z b)
  have := mul_le_mul_of_nonneg_left h1 h.p_pos.le
  have := mul_le_mul_of_nonneg_left h2 (sub_pos.2 h.p_lt).le
  linarith

theorem pot_eq_zero (h : IsStep m z P p v a b) {x : ℝ} (hx : |z a - z b| ≤ |x - z v|) : pot (stepMass P p v a b) z x = 0 := by
  have hp := h.p_pos
  have hq : 0 < 1 - p := sub_pos.2 h.p_lt
  have h1 := h.abs_za
  have h2 := h.abs_zb
  have h3 : |z v - z a| ≤ |z a - z b| := by rw [h1]; nlinarith [abs_nonneg (z a - z b)]
  have h4 : |z v - z b| ≤ |z a - z b| := by rw [h2]; nlinarith [abs_nonneg (z a - z b)]
  have h5 := abs_le.1 (h3.trans hx)
  have h6 := abs_le.1 (h4.trans hx)
  rw [h.pot_eq]
  rcases le_total 0 (x - z v) with hs | hs
  · rw [abs_of_nonneg hs] at h5 h6
    rw [abs_of_nonneg hs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h.mean]; ring
  · rw [abs_of_nonpos hs] at h5 h6
    rw [abs_of_nonpos hs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), h.mean]; ring

theorem pot_end (h : IsStep m z P p v a b) {R x : ℝ} (hz : ∀ i, |z i| ≤ R) (hx : x = R ∨ x = -R) : pot (stepMass P p v a b) z x = 0 := by
  have ha := abs_le.1 (hz a)
  have hb := abs_le.1 (hz b)
  have hv := abs_le.1 (hz v)
  rw [h.pot_eq]
  rcases hx with rfl | rfl
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h.mean]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), h.mean]; ring

theorem integral_pot (h : IsStep m z P p v a b) {R : ℝ} (hz : ∀ i, |z i| ≤ R) :
    ∫ x in (-R)..R, pot (stepMass P p v a b) z x = P * (p * (1 - p)) * (z a - z b) ^ 2 := by
  rw [SharpLawExactWorthNodeDecision.integral_pot _ hz, sum_stepMass P p v a b fun w => R ^ 2 + z w ^ 2, h.mean]
  ring

/-- `energy` along the step, as a function of the time `τ`. -/
theorem hasDerivAt_energy (h : IsStep m z P p v a b) {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    HasDerivAt (fun τ => energy e R (fun i => m i + τ * stepMass P p v a b i) z)
      (∫ x in (-R)..R, dstep x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e)
        (slope (fun i => m i + τ * stepMass P p v a b i) z x) (pot (stepMass P p v a b) z x)
        (slope (stepMass P p v a b) z x)) τ := by
  simp only [energy, pot_add, slope_add]
  exact SharpLawExactWorthNodeDecision.hasDerivAt_energy he hR (continuous_pot m z) (measurable_slope m z)
    (continuous_pot _ z) (measurable_slope _ z) (abs_slope_le m z) (abs_slope_le _ z) h.law.abs_le_pot h.pot_nonneg hτ hτ1

/-- The lower bound for the derivative at the time `τ`. Only the mass that still waits at `z v` is used. -/
theorem deriv_ge (h : IsStep m z P p v a b) {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) (hz : ∀ i, |z i| ≤ R) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    2 * ((1 - τ) * P) * (2 * P * (p * (1 - p)) * |z a - z b| *
        coef (z v) (pot (fun i => m i + τ * stepMass P p v a b i) z (z v) + e)) +
      ∫ x in (-R)..R, pot (stepMass P p v a b) z x /
        (8 * coef x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e)) ≤
      ∫ x in (-R)..R, dstep x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e)
        (slope (fun i => m i + τ * stepMass P p v a b i) z x) (pot (stepMass P p v a b) z x)
        (slope (stepMass P p v a b) z x) := by
  have hl := h.law_at hτ hτ1
  refine le_trans (add_le_add ?_ le_rfl) (integral_dstep_ge hl he hR hz (countable_range z) (continuous_pot _ z)
    (measurable_slope _ z) (abs_slope_le _ z) (fun x hx => hasDerivAt_pot _ z hx) h.pot_nonneg
    (h.pot_end hz (Or.inl rfl)) (h.pot_end hz (Or.inr rfl)))
  have hco : ∀ x, 0 < coef x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e) := fun x =>
    coef_pos (by linarith [hl.abs_le_pot x])
  have h1 := Finset.single_le_sum (f := fun i => (m i + τ * stepMass P p v a b i) * (pot (stepMass P p v a b) z (z i) *
    coef (z i) (pot (fun i => m i + τ * stepMass P p v a b i) z (z i) + e)))
    (fun i _ => mul_nonneg (hl.nonneg i) (mul_nonneg (h.pot_nonneg _) (hco _).le)) (Finset.mem_univ v)
  have h2 : (1 - τ) * P ≤ m v + τ * stepMass P p v a b v := by
    have hp := h.p_pos
    have hq : 0 < 1 - p := sub_pos.2 h.p_lt
    have hP := h.P_nonneg
    have : 0 ≤ τ * P * (p * (if a = v then (1 : ℝ) else 0) + (1 - p) * (if b = v then 1 else 0)) :=
      mul_nonneg (mul_nonneg hτ hP) (by split_ifs <;> simp <;> linarith)
    rw [stepMass, ite_eq_left (c := v = v) rfl, h.mass]
    nlinarith
  have h3 : 0 ≤ pot (stepMass P p v a b) z (z v) *
      coef (z v) (pot (fun i => m i + τ * stepMass P p v a b i) z (z v) + e) :=
    mul_nonneg (h.pot_nonneg _) (hco _).le
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  simp only [h.pot_self] at h1 h4
  linarith

theorem energy_start (_h : IsStep m z P p v a b) (e R : ℝ) : energy e R (fun i => m i + 0 * stepMass P p v a b i) z = energy e R m z := by
  simp only [zero_mul, add_zero]

theorem energy_end (_h : IsStep m z P p v a b) (e R : ℝ) :
    energy e R (fun i => m i + 1 * stepMass P p v a b i) z = energy e R (fun i => m i + stepMass P p v a b i) z := by
  simp only [one_mul]

/-- Compares the energy at the two ends of the step with a function of the time. -/
theorem energy_ge (h : IsStep m z P p v a b) {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) {φ φ' : ℝ → ℝ} (hφ : ∀ τ, HasDerivAt φ (φ' τ) τ)
    (hle : ∀ τ, 0 ≤ τ → τ ≤ 1 → φ' τ ≤ ∫ x in (-R)..R, dstep x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e)
        (slope (fun i => m i + τ * stepMass P p v a b i) z x) (pot (stepMass P p v a b) z x)
        (slope (stepMass P p v a b) z x)) :
    φ 1 - φ 0 ≤ energy e R (fun i => m i + stepMass P p v a b i) z - energy e R m z := by
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun τ => energy e R (fun i => m i + τ * stepMass P p v a b i) z - φ τ) _ τ := fun τ hτ =>
    HasDerivAt.fun_sub (h.hasDerivAt_energy he hR hτ.1 hτ.2) (hφ τ)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ => by
      have hτ' := interior_subset hτ
      rw [(hd τ hτ').deriv]
      exact sub_nonneg.2 (hle τ hτ'.1 hτ'.2)
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [h.energy_start, h.energy_end] at this
  linarith

theorem energy_step_mono (h : IsStep m z P p v a b) {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) (hz : ∀ i, |z i| ≤ R) :
    energy e R m z ≤ energy e R (fun i => m i + stepMass P p v a b i) z := by
  have := h.energy_ge he hR (φ := fun _ => 0) (φ' := fun _ => 0) (fun τ => hasDerivAt_const τ 0) fun τ h0 h1 => by
    refine le_trans (add_nonneg ?_ ?_) (h.deriv_ge he hR hz h0 h1)
    · have hl := h.law_at h0 h1
      have hp := h.p_pos
      have hq : 0 < 1 - p := sub_pos.2 h.p_lt
      have hP := h.P_nonneg
      have h2 : 0 ≤ 1 - τ := by linarith
      have := coef_pos (show |z v| < pot (fun i => m i + τ * stepMass P p v a b i) z (z v) + e by
        linarith [hl.abs_le_pot (z v)])
      positivity
    · refine intervalIntegral.integral_nonneg (by linarith) fun x _ => ?_
      have hl := h.law_at h0 h1
      have := coef_pos (show |x| < pot (fun i => m i + τ * stepMass P p v a b i) z x + e by linarith [hl.abs_le_pot x])
      have := h.pot_nonneg x
      positivity
  linarith

end IsStep

/-! ## Nearby points have nearly the same coefficient -/

theorem sqrt_cmp {A A' e κ : ℝ} (hA : e ≤ A) (h : |A' - A| ≤ κ * e) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (he : 0 ≤ e) :
    (1 - κ) * √A ≤ √A' ∧ √A' ≤ (1 + κ) * √A := by
  have hA0 : 0 ≤ A := he.trans hA
  have h2 := abs_le.1 h
  have h3 : κ * e ≤ κ * A := mul_le_mul_of_nonneg_left hA h0
  have h4 := mul_nonneg h0 hA0
  have h5 := mul_nonneg h0 h4
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hA0]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h4]
  · refine Real.sqrt_le_left (by positivity) |>.2 ?_
    rw [mul_pow, Real.sq_sqrt hA0]
    nlinarith

theorem coef_cmp {x v x' v' e κ : ℝ} (h : |x| + e ≤ v) (he : 0 ≤ e) (h1 : |(v' + x') - (v + x)| ≤ κ * e)
    (h2 : |(v' - x') - (v - x)| ≤ κ * e) (h0 : 0 ≤ κ) (hκ : κ ≤ 1) :
    (1 - κ) * coef x v ≤ coef x' v' ∧ coef x' v' ≤ (1 + κ) * coef x v := by
  have ha := sqrt_cmp (A := v + x) (A' := v' + x') (by linarith [neg_abs_le x]) h1 h0 hκ he
  have hb := sqrt_cmp (A := v - x) (A' := v' - x') (by linarith [le_abs_self x]) h2 h0 hκ he
  rw [coef, coef, al, al, be, be]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The arithmetic-geometric mean step at the end of the proof. -/
theorem gain_amgm {P d a : ℝ} (hP : 0 ≤ P) (hd : 0 ≤ d) (ha : 0 < a) :
    P * d * √(P * d) ≤ 2 * P ^ 2 * d * a + P * d ^ 2 / (8 * a) := by
  have h1 : √(P * d) ≤ 2 * P * a + d / (8 * a) := by
    refine Real.sqrt_le_left (by positivity) |>.2 ?_
    have e : (2 * P * a + d / (8 * a)) ^ 2 = P * d + (2 * P * a - d / (8 * a)) ^ 2 := by field_simp; ring
    rw [e]
    linarith [sq_nonneg (2 * P * a - d / (8 * a))]
  calc _ ≤ P * d * (2 * P * a + d / (8 * a)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hP hd)
    _ = _ := by ring

theorem IsStep.energy_step_gain {m z : ι → ℝ} {P p : ℝ} {v a b : ι} (h : IsStep m z P p v a b) {e R η : ℝ} (he : 0 < e)
    (hR : 0 ≤ R) (hz : ∀ i, |z i| ≤ R) (hη : 0 ≤ η) (hη1 : 3 * η ≤ 1) (hD : |z a - z b| ≤ η * e) :
    (1 - 3 * η) * (p * (1 - p) * (P * |z a - z b| * √(P * |z a - z b|))) ≤
      energy e R (fun i => m i + stepMass P p v a b i) z - energy e R m z := by
  have hp := h.p_pos
  have hq : 0 < 1 - p := sub_pos.2 h.p_lt
  have hP := h.P_nonneg
  have hP1 := h.P_le_one
  have hs : 0 < p * (1 - p) := mul_pos hp hq
  have hs1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  set d := |z a - z b| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  set A := coef (z v) (pot m z (z v) + e) with hA
  have hA0 : 0 < A := coef_pos (by linarith [h.law.abs_le_pot (z v)])
  set C := 2 * P * (p * (1 - p)) * d with hC
  have hC0 : 0 ≤ C := by positivity
  have hCd : C ≤ d := by
    have : P * (p * (1 - p)) ≤ 1 * (1 / 4) := mul_le_mul hP1 hs1 hs.le zero_le_one
    rw [hC]; nlinarith
  have hκ : 0 ≤ 1 - 3 * η := by linarith
  -- the coefficient near `z v`
  have hnear : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ x, |x - z v| ≤ d →
      (1 - 3 * η) * A ≤ coef x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e) ∧
        coef x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e) ≤ (1 + 3 * η) * A := by
    intro τ h0 h1 x hx
    have k1 := abs_le.1 hx
    have k2 := (h.law.pot_sub_le x (z v)).trans hx
    have k3 := (h.law.pot_sub_le (z v) x).trans ((abs_sub_comm _ _).trans_le hx)
    have k4 := h.pot_nonneg x
    have k5 := h.pot_le_self x
    have k6 : 0 ≤ τ * pot (stepMass P p v a b) z x := mul_nonneg h0 k4
    have k7 : τ * pot (stepMass P p v a b) z x ≤ d :=
      (mul_le_of_le_one_left k4 h1).trans (k5.trans hCd)
    rw [pot_add]
    refine coef_cmp (e := e) (by linarith [h.law.abs_le_pot (z v)]) he.le ?_ ?_ (by linarith) hη1
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have hmain := h.energy_ge he hR
    (φ := fun τ => (1 - 3 * η) * (2 * P * C * A * (τ - τ ^ 2 / 2) + (P * (p * (1 - p)) * d ^ 2 / (8 * A)) * τ))
    (φ' := fun τ => (1 - 3 * η) * (2 * P * C * A * (1 - τ) + P * (p * (1 - p)) * d ^ 2 / (8 * A)))
    (fun τ => by
      have h1 : HasDerivAt (fun τ : ℝ => τ - τ ^ 2 / 2) (1 - τ) τ := by
        have := HasDerivAt.fun_sub (hasDerivAt_id' τ) (HasDerivAt.div_const (HasDerivAt.fun_pow (hasDerivAt_id' τ) 2) 2)
        refine this.congr_deriv ?_
        simp
      have h2 := HasDerivAt.const_mul (1 - 3 * η) (HasDerivAt.fun_add (HasDerivAt.const_mul (2 * P * C * A) h1)
        (HasDerivAt.const_mul (P * (p * (1 - p)) * d ^ 2 / (8 * A)) (hasDerivAt_id' τ)))
      exact h2.congr_deriv (by ring))
    fun τ h0 h1 => by
      refine le_trans ?_ (h.deriv_ge he hR hz h0 h1)
      rw [mul_add]
      refine add_le_add ?_ ?_
      · have k1 := (hnear τ h0 h1 (z v) (by rw [sub_self, abs_zero]; exact hd0)).1
        have k2 : 0 ≤ 2 * ((1 - τ) * P) * C := by
          have : 0 ≤ 1 - τ := by linarith
          positivity
        have := mul_le_mul_of_nonneg_left k1 k2
        rw [← hC]
        linarith
      · have hl := h.law_at h0 h1
        have k1 : ∫ x in (-R)..R, (1 - 3 * η) / (8 * A) * pot (stepMass P p v a b) z x =
            (1 - 3 * η) * (P * (p * (1 - p)) * d ^ 2 / (8 * A)) := by
          rw [intervalIntegral.integral_const_mul, h.integral_pot hz, hd, sq_abs]; ring
        rw [← k1]
        have hcp : ∀ x, 0 < coef x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e) := fun x =>
          coef_pos (by linarith [hl.abs_le_pot x])
        have hVc : Continuous fun x => pot (fun i => m i + τ * stepMass P p v a b i) z x + e :=
          (continuous_pot _ z).add continuous_const
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_const.mul (continuous_pot _ z)).intervalIntegrable _ _)
          (((continuous_pot _ z).div (continuous_const.mul (continuous_coef hVc)) fun x =>
            (mul_pos (by norm_num) (hcp x)).ne').intervalIntegrable _ _) fun x _ => ?_
        rcases le_total d |x - z v| with hx | hx
        · rw [h.pot_eq_zero hx]; simp
        · have k2 := (hnear τ h0 h1 x hx).2
          have k3 := hcp x
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have k4 : (1 - 3 * η) * coef x (pot (fun i => m i + τ * stepMass P p v a b i) z x + e) ≤ A := by
            have := mul_le_mul_of_nonneg_left k2 hκ
            nlinarith [mul_nonneg (mul_nonneg hη hη) hA0.le]
          have := mul_le_mul_of_nonneg_left k4 (h.pot_nonneg x)
          linarith
  refine le_trans ?_ hmain
  have := mul_le_mul_of_nonneg_left (gain_amgm hP hd0 hA0) hs.le
  have := mul_le_mul_of_nonneg_left this hκ
  refine this.trans (le_of_eq ?_)
  rw [hC]
  ring

end SharpLawExactWorthNodeDecision
