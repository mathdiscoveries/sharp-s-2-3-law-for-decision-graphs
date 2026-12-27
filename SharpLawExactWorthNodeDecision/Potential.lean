/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Potentials of finite laws

A finite family of points `z i` with masses `m i` has the potential `pot m z x = ∑ m i |x - z i|` and the slope
`slope m z x = ∑ m i sg (x - z i)`, where `sg a` is 1 for `a ≥ 0` and -1 for `a < 0`. Away from the points `z i` the slope
is the derivative of the potential. `integral_deriv_mul_sg` is the integration by parts that turns an integral against the
slope into a sum over the points.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set
open scoped BigOperators

/-- The sign with the value 1 at 0. -/
def sg (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem sg_sq (a : ℝ) : sg a ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num

theorem abs_sg (a : ℝ) : |sg a| = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_mul_self (a : ℝ) : sg a * a = |a| := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul]

theorem measurable_sg (c : ℝ) : Measurable fun x => sg (x - c) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_id.sub_const c)) measurable_const measurable_const

theorem hasDerivAt_abs_sub {x c : ℝ} (h : x ≠ c) : HasDerivAt (fun x => |x - c|) (sg (x - c)) x := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sg, ite_eq_right (by linarith)]
    have := ((hasDerivAt_id x).sub_const c).neg
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    have : y < c := hy
    simp [abs_of_neg (sub_neg.2 this)]
  · rw [sg, ite_eq_left (by linarith)]
    have := (hasDerivAt_id x).sub_const c
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    have : c < y := hy
    simp [abs_of_pos (sub_pos.2 this)]

/-! ## Integrals on `[-R, R]` -/

theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => h x hx.1.le hx.2)

theorem intervalIntegrable_sum {κ : Type*} {s : Finset κ} {f : κ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x from funext fun x => Finset.sum_apply x s f] at this

/-- Integration by parts against one sign. -/
theorem integral_deriv_mul_sg {T T' : ℝ → ℝ} {R c : ℝ} (hc : |c| ≤ R) {s : Set ℝ} (hs : s.Countable) (hT : Continuous T)
    (hd : ∀ x, x ∉ s → HasDerivAt T (T' x) x) (hi : IntervalIntegrable (fun x => T' x * sg (x - c)) volume (-R) R)
    (h0 : T R = 0) (h1 : T (-R) = 0) : ∫ x in (-R)..R, T' x * sg (x - c) = -2 * T c := by
  have hcR := abs_le.1 hc
  have hcont : Continuous fun x => if c ≤ x then T x - T c else -(T x - T c) := by
    refine Continuous.if_le (hT.sub continuous_const) (hT.sub continuous_const).neg continuous_const continuous_id ?_
    rintro x rfl; simp
  have := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => if c ≤ x then T x - T c else -(T x - T c))
    (fun x => T' x * sg (x - c)) (by linarith : -R ≤ R) (hs.insert c) hcont.continuousOn (fun x hx => ?_) hi
  · rw [this, ite_eq_left hcR.2, h0, h1]
    split_ifs with h
    · have : c = -R := le_antisymm h hcR.1
      rw [this, h1]; ring
    · ring
  · have hxc : x ≠ c := fun h => hx.2 (Or.inl h)
    have hd := (hd x fun h => hx.2 (Or.inr h)).sub_const (T c)
    rcases lt_or_gt_of_ne hxc with h | h
    · rw [sg, ite_eq_right (by linarith)]
      refine (hd.neg.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [ite_eq_right (not_le.2 hy)]; rfl
    · rw [sg, ite_eq_left (by linarith)]
      refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [ite_eq_left (le_of_lt hy)]

theorem integral_abs_sub {R c : ℝ} (hc : |c| ≤ R) : ∫ x in (-R)..R, |x - c| = R ^ 2 + c ^ 2 := by
  have hcR := abs_le.1 hc
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => sg (x - c) * (x - c) ^ 2 / 2) (fun x => |x - c|)
    (by linarith : -R ≤ R) (countable_singleton c) ?_ (fun x hx => ?_)
    ((continuous_id.sub continuous_const).abs.intervalIntegrable _ _)
  · rw [h, sg, sg, ite_eq_left (by linarith)]
    split_ifs with h2
    · have : c = -R := by linarith
      rw [this]; ring
    · ring
  · have e : (fun x => sg (x - c) * (x - c) ^ 2 / 2) = fun x => |x - c| * (x - c) / 2 := by
      funext x; rw [← sg_mul_self]; ring
    rw [e]
    fun_prop
  · have hxc : x ≠ c := hx.2
    have h1 := ((hasDerivAt_abs_sub hxc).mul ((hasDerivAt_id x).sub_const c)).div_const 2
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · have := sg_mul_self (x - c)
      simp only [id]
      linarith
    · simp only [Pi.mul_apply, id]
      rw [← sg_mul_self]; ring

/-! ## Potentials -/

variable {ι : Type*} [Fintype ι]

/-- The potential `∑ m i |x - z i|`. -/
def pot (m z : ι → ℝ) (x : ℝ) : ℝ := ∑ i, m i * |x - z i|

/-- The slope `∑ m i sg (x - z i)` of the potential. -/
def slope (m z : ι → ℝ) (x : ℝ) : ℝ := ∑ i, m i * sg (x - z i)

theorem continuous_pot (m z : ι → ℝ) : Continuous (pot m z) := by unfold pot; fun_prop

theorem measurable_slope (m z : ι → ℝ) : Measurable (slope m z) :=
  Finset.measurable_sum _ fun i _ => (measurable_sg (z i)).const_mul (m i)

theorem hasDerivAt_pot (m z : ι → ℝ) {x : ℝ} (h : x ∉ range z) : HasDerivAt (pot m z) (slope m z x) x := by
  have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i x => m i * |x - z i|) (A' := fun i => m i * sg (x - z i))
    fun i _ => (hasDerivAt_abs_sub fun e => h ⟨i, e.symm⟩).const_mul (m i)
  exact this

theorem abs_slope_le (m z : ι → ℝ) (x : ℝ) : |slope m z x| ≤ ∑ i, |m i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_sg, mul_one]

theorem pot_add (m m' z : ι → ℝ) (τ x : ℝ) : pot (fun i => m i + τ * m' i) z x = pot m z x + τ * pot m' z x := by
  simp only [pot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem slope_add (m m' z : ι → ℝ) (τ x : ℝ) : slope (fun i => m i + τ * m' i) z x = slope m z x + τ * slope m' z x := by
  simp only [slope, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- A finite law with mean 0. -/
structure IsLaw (m z : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ m i
  sum_one : ∑ i, m i = 1
  mean : ∑ i, m i * z i = 0

theorem IsLaw.abs_le_pot {m z : ι → ℝ} (h : IsLaw m z) (x : ℝ) : |x| ≤ pot m z x := by
  have e : x = ∑ i, m i * (x - z i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, h.mean, ← Finset.sum_mul, h.sum_one]; ring
  conv_lhs => rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (h.nonneg i)]

theorem IsLaw.abs_slope_le {m z : ι → ℝ} (h : IsLaw m z) (x : ℝ) : |slope m z x| ≤ 1 := by
  refine (SharpLawExactWorthNodeDecision.abs_slope_le m z x).trans (le_of_eq ?_)
  rw [← h.sum_one]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h.nonneg i)

theorem IsLaw.pot_sub_le {m z : ι → ℝ} (h : IsLaw m z) (x y : ℝ) : pot m z x - pot m z y ≤ |x - y| := by
  rw [pot, pot, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, m i * |x - y| := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
        have := abs_sub_abs_le_abs_sub (x - z i) (y - z i)
        rwa [sub_sub_sub_cancel_right] at this
    _ = _ := by rw [← Finset.sum_mul, h.sum_one, one_mul]

theorem IsLaw.pot_le {m z : ι → ℝ} (h : IsLaw m z) (hV : ∑ i, m i * z i ^ 2 = 1) (x : ℝ) : pot m z x ≤ |x| + 1 := by
  calc _ ≤ ∑ i, m i * (|x| + (1 + z i ^ 2) / 2) := Finset.sum_le_sum fun i _ => by
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
        have := abs_sub x (z i)
        have h2 : 2 * |z i| ≤ 1 + z i ^ 2 := by nlinarith [sq_abs (z i), sq_nonneg (|z i| - 1)]
        linarith
    _ = ∑ i, (m i * (|x| + 1 / 2) + m i * z i ^ 2 * (1 / 2)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h.sum_one, hV]; ring

theorem integral_pot (m : ι → ℝ) {z : ι → ℝ} {R : ℝ} (hz : ∀ i, |z i| ≤ R) :
    ∫ x in (-R)..R, pot m z x = ∑ i, m i * (R ^ 2 + z i ^ 2) := by
  simp only [pot]
  rw [intervalIntegral.integral_finsetSum fun i _ => by
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_abs_sub (hz i)]

theorem IsLaw.integral_pot_sub {m z : ι → ℝ} (h : IsLaw m z) {R : ℝ} (hR : 0 ≤ R) (hz : ∀ i, |z i| ≤ R) :
    ∫ x in (-R)..R, (pot m z x - |x|) = ∑ i, m i * z i ^ 2 := by
  have e : ∫ x in (-R)..R, |x| = R ^ 2 := by
    have := integral_abs_sub (R := R) (c := 0) (by simpa using hR)
    simpa using this
  rw [intervalIntegral.integral_sub ((continuous_pot m z).intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _),
    integral_pot m hz, e]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h.sum_one]
  ring

/-- A weighted form of the variance, which controls the tails. -/
theorem IsLaw.integral_tail {m z : ι → ℝ} (h : IsLaw m z) {R : ℝ} (hR : 0 ≤ R) (hz : ∀ i, |z i| ≤ R) :
    ∫ x in (-R)..R, |x| * (1 - sg x * slope m z x) = ∑ i, m i * z i ^ 2 := by
  -- the function `(x² - R²) / 2` is a primitive of `x` that vanishes at `R` and at `-R`
  have hsg : Measurable sg := by simpa using measurable_sg 0
  have key : ∀ c, |c| ≤ R → ∫ x in (-R)..R, x * sg (x - c) = R ^ 2 - c ^ 2 := by
    intro c hc
    have hT : Continuous fun x : ℝ => (x ^ 2 - R ^ 2) / 2 := by fun_prop
    have := integral_deriv_mul_sg (T := fun x => (x ^ 2 - R ^ 2) / 2) (T' := fun x => x) hc (s := ∅) countable_empty hT
      (fun x _ => by
        have := (((hasDerivAt_id x).pow 2).sub_const (R ^ 2)).div_const 2
        refine this.congr_deriv ?_
        simp)
      (intervalIntegrable_of_bound (C := R) (measurable_id'.mul (measurable_sg c)) (by linarith) fun x h1 h2 => by
        change |x * sg (x - c)| ≤ R
        rw [abs_mul, abs_sg, mul_one]; exact abs_le.2 ⟨h1, h2⟩)
      (by simp) (by simp)
    rw [this]; ring
  have e1 : ∀ x, |x| * (1 - sg x * slope m z x) = |x| - ∑ i, m i * (x * sg (x - z i)) := by
    intro x
    have h1 : |x| * sg x = x := by
      rw [← sg_mul_self]
      linear_combination x * sg_sq x
    rw [mul_sub, mul_one, ← mul_assoc, h1, slope, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ i ∈ Finset.univ, IntervalIntegrable (fun x => m i * (x * sg (x - z i))) volume (-R) R := fun i _ =>
    (intervalIntegrable_of_bound (C := R) (measurable_id'.mul (measurable_sg (z i))) (by linarith) fun x h1 h2 => by
      change |x * sg (x - z i)| ≤ R
      rw [abs_mul, abs_sg, mul_one]; exact abs_le.2 ⟨h1, h2⟩).const_mul (m i)
  have e : ∫ x in (-R)..R, |x| = R ^ 2 := by
    have := integral_abs_sub (R := R) (c := 0) (by simpa using hR)
    simpa using this
  simp only [e1]
  rw [intervalIntegral.integral_sub (continuous_abs.intervalIntegrable _ _)
    (intervalIntegrable_sum hi), intervalIntegral.integral_finsetSum hi, e]
  simp only [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => by rw [key (z i) (hz i)]]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_one]
  ring

end SharpLawExactWorthNodeDecision
