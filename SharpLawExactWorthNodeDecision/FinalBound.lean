/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Energy
public import SharpLawExactWorthNodeDecision.Star

/-!
# The final value of the functional

Let a law with mean zero and variance one have its points in `[-R, R]`, and let `0 < e ≤ 1`, `2 ≤ T ≤ R` and
`0 ≤ T₀ ≤ T`. `energy_diff_le` bounds the functional of the law, minus its value at the point mass at zero, by `gainMax`
plus `5 T √e + 2 / √T`, minus a multiple of the integral over `[-T₀, T₀]` of the squared distance of the potential from
`uStar`. This replaces Lemma 4 of the written proof.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set

theorem continuous_width {V : ℝ → ℝ} (hV : Continuous V) : Continuous fun x => al x (V x) + be x (V x) := by
  unfold al be; fun_prop

theorem intervalIntegrable_dens {V q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hV : Continuous V) (hq : Measurable q)
    (hq1 : ∀ x, |q x| ≤ 1) (hx : ∀ x, |x| < V x) : IntervalIntegrable (fun x => dens x (V x) (q x)) volume a b := by
  obtain ⟨H, -, hH⟩ := exists_bound (continuous_width hV) (max |a| |b|)
  refine intervalIntegrable_of_bound (measurable_dens measurable_id' hV.measurable hq) hab
    (C := H * (1 + 1 ^ 2) + H) fun x h1 h2 => ?_
  have h3 : |x| ≤ max |a| |b| := abs_le_max_abs_abs h1 h2
  exact abs_dens_le (hx x).le ((abs_nonneg x).trans_lt (hx x))
    ((le_abs_self _).trans (hH x (abs_le.1 h3).1 (abs_le.1 h3).2)) (hq1 x)

/-- The integral of the null term is a boundary term. -/
theorem integral_null {V q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hV : Continuous V) (hq : Measurable q)
    (hq1 : ∀ x, |q x| ≤ 1) (hx : ∀ x, |x| < V x) {s : Set ℝ} (hs : s.Countable)
    (hd : ∀ x, x ∉ s → HasDerivAt V (q x) x) :
    IntervalIntegrable (fun x => (al x (V x) * (1 + q x) - be x (V x) * (q x - 1)) / 4) volume (-T) T ∧
      ∫ x in (-T)..T, (al x (V x) * (1 + q x) - be x (V x) * (q x - 1)) / 4 =
        nullPart T (V T) + nullPart T (V (-T)) := by
  obtain ⟨H, -, hH⟩ := exists_bound (continuous_width hV) T
  have hi : IntervalIntegrable (fun x => (al x (V x) * (1 + q x) - be x (V x) * (q x - 1)) / 4) volume (-T) T := by
    refine intervalIntegrable_of_bound ?_ (by linarith) (C := H) fun x h1 h2 => ?_
    · exact (((measurable_al measurable_id' hV.measurable).mul (measurable_const.add hq)).sub
        ((measurable_be measurable_id' hV.measurable).mul (hq.sub measurable_const))).div_const _
    · have h3 := (le_abs_self _).trans (hH x h1 h2)
      have h4 := abs_le.1 (hq1 x)
      have h5 := al_nonneg x (V x)
      have h6 := be_nonneg x (V x)
      rw [abs_le]
      constructor <;> nlinarith
  refine ⟨hi, ?_⟩
  have hc : Continuous fun x => nullPart x (V x) := by unfold nullPart al be; fun_prop
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun x => nullPart x (V x)) _ (by linarith : -T ≤ T) hs
    hc.continuousOn (fun x h => hasDerivAt_nullPart (hd x h.2) (hx x)) hi, nullPart_neg]
  ring

theorem continuous_part {V : ℝ → ℝ} (hV : Continuous V) (h : ∀ x, |x| < V x) : Continuous fun x => part x (V x) :=
  continuous_part_of_pos hV (fun x => (h x).le) fun x => (abs_nonneg x).trans_lt (h x)

/-- A lower bound for the density of the functional at the potential `|x|` of the point mass at zero, raised by `e`. -/
theorem dens_abs_ge {e : ℝ} (he : 0 < e) (x : ℝ) :
    4 * part x (|x| + e) - √e / 4 -
      (al x (|x| + e) * (1 + sg x) - be x (|x| + e) * (sg x - 1)) / 4 ≤ dens x (|x| + e) (sg x) := by
  have hx : |x| < |x| + e := by linarith
  have h1 := dens_add_null hx (sg x)
  have hs : 0 < √e := Real.sqrt_pos.2 he
  have ha : √e ≤ al x (|x| + e) := Real.sqrt_le_sqrt (by linarith [neg_abs_le x])
  have hb : √e ≤ be x (|x| + e) := Real.sqrt_le_sqrt (by linarith [le_abs_self x])
  have h2 : (sg x * (al x (|x| + e) + be x (|x| + e)) - (al x (|x| + e) - be x (|x| + e))) ^ 2 = 4 * √e ^ 2 := by
    rcases le_or_gt 0 x with h | h
    · have : be x (|x| + e) = √e := by rw [be, abs_of_nonneg h]; congr 1; ring
      rw [this, sg, ite_eq_left h]; ring
    · have : al x (|x| + e) = √e := by rw [al, abs_of_neg h]; congr 1; ring
      rw [this, sg, ite_eq_right (not_le.2 h)]; ring
  have h3 : 4 * √e ^ 2 / (8 * (al x (|x| + e) + be x (|x| + e))) ≤ √e / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [h2] at h1
  linarith

variable {ι : Type*} [Fintype ι] {m z : ι → ℝ}

theorem IsLaw.continuous_diff (e : ℝ) : Continuous fun x => pot m z x + e - uStar x :=
  ((continuous_pot m z).add continuous_const).sub continuous_uStar

/-- The weight of the squared distance. -/
def weight (x : ℝ) : ℝ := 1 / (24 * √(|x| + 2) ^ 3)

theorem weight_pos (x : ℝ) : 0 < weight x := by unfold weight; positivity

theorem weight_le_one (x : ℝ) : weight x ≤ 1 := by
  have h1 : 1 ≤ √(|x| + 2) := Real.one_le_sqrt.2 (by linarith [abs_nonneg x])
  have h2 : 1 ≤ √(|x| + 2) ^ 3 := one_le_pow₀ h1
  rw [weight, div_le_one (by positivity)]
  linarith

theorem weight_anti {x T : ℝ} (h : |x| ≤ |T|) : weight T ≤ weight x := by
  have h1 : 0 < √(|x| + 2) := by positivity
  have h2 : √(|x| + 2) ≤ √(|T| + 2) := Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h2 3) (by norm_num))

theorem continuous_weight : Continuous weight := by
  unfold weight
  refine continuous_const.div (by fun_prop) fun x => ?_
  have : 0 < √(|x| + 2) := by positivity
  positivity

theorem IsLaw.part_diff_le (h : IsLaw m z) (hV : ∑ i, m i * z i ^ 2 = 1) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (x : ℝ) :
    4 * part x (pot m z x + e) - 4 * part x (|x| + e) ≤
      starGain x + (pot m z x + e - uStar x) / bZero - weight x * (pot m z x + e - uStar x) ^ 2 := by
  have h1 := h.abs_le_pot x
  have h2 := h.pot_le hV x
  have ha := abs_nonneg x
  have hw : ∀ v, |x| ≤ v → v ≤ |x| + 2 → al x v + be x v ≤ 2 * √(|x| + 2) := fun v h3 h4 =>
    (width_le h3).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) two_pos.le)
  have key := part_le_star (H := 2 * √(|x| + 2)) (by linarith : |x| ≤ pot m z x + e) (by linarith)
    (hw _ (by linarith) (by linarith)) (hw _ (abs_le_uStar x) (by linarith [uStar_le x]))
  have h5 : part x |x| ≤ part x (|x| + e) := by
    rcases eq_or_ne x 0 with rfl | hx
    · have := (part_eq (x := 0) (v := |0| + e) (by simpa using he.le) (by simpa using he))
      rw [this.1]
      have h7 := this.2.2.2
      simp only [part, al, be, abs_zero, sub_zero, add_zero, Real.sqrt_zero] at *
      norm_num
      positivity
    · exact part_mono le_rfl (abs_pos.2 hx) (by linarith)
  have hs : 0 < √(|x| + 2) := by positivity
  have hb := bZero_pos
  have e1 : (pot m z x + e - uStar x) ^ 2 / (12 * (2 * √(|x| + 2)) ^ 3) * 4 =
      weight x * (pot m z x + e - uStar x) ^ 2 := by rw [weight]; field_simp; ring
  have e2 : (pot m z x + e - uStar x) / (4 * bZero) * 4 = (pot m z x + e - uStar x) / bZero := by field_simp
  rw [starGain, ← e1, ← e2]
  linarith

/-- The part of the functional in `[-T, T]`. -/
theorem IsLaw.middle_le (h : IsLaw m z) (hV : ∑ i, m i * z i ^ 2 = 1) {e T T₀ R : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hT₀ : 0 ≤ T₀) (hT₀T : T₀ ≤ T) (hT : 2 ≤ T) (hTR : T ≤ R) (hz : ∀ i, |z i| ≤ R) :
    (∫ x in (-T)..T, dens x (pot m z x + e) (slope m z x)) - ∫ x in (-T)..T, dens x (|x| + e) (sg x) ≤
      gainMax + 5 * T * √e - weight T₀ / 2 * ∫ x in (-T₀)..T₀, (pot m z x - uStar x) ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  have hu := continuous_pot m z
  have hxu : ∀ x, |x| < pot m z x + e := fun x => by linarith [h.abs_le_pot x]
  have hxa : ∀ x : ℝ, |x| < |x| + e := fun x => by linarith
  have hsg : Measurable sg := by simpa using measurable_sg 0
  have hue : Continuous fun x => pot m z x + e := by fun_prop
  have hae : Continuous fun x : ℝ => |x| + e := by fun_prop
  obtain ⟨i1, n1⟩ := integral_null hT0 hue (measurable_slope m z) h.abs_slope_le hxu (finite_range z).countable
    fun x hx => HasDerivAt.add_const e (hasDerivAt_pot m z hx)
  obtain ⟨i2, n2⟩ := integral_null hT0 hae hsg (fun x => (abs_sg x).le) hxa (countable_singleton 0)
    fun x hx => HasDerivAt.add_const e (by simpa using hasDerivAt_abs_sub (c := 0) hx)
  have j1 := intervalIntegrable_dens (by linarith : -T ≤ T) hue (measurable_slope m z) h.abs_slope_le hxu
  have j2 := intervalIntegrable_dens (by linarith : -T ≤ T) hae hsg (fun x => (abs_sg x).le) hxa
  have c1 : Continuous fun x => 4 * part x (pot m z x + e) := continuous_const.mul (continuous_part hue hxu)
  have c2 : Continuous fun x => 4 * part x (|x| + e) := continuous_const.mul (continuous_part hae hxa)
  have c3 := IsLaw.continuous_diff (m := m) (z := z) e
  have c4 := continuous_starGain
  have c5 := continuous_weight
  have hii : ∀ {f : ℝ → ℝ} (_ : Continuous f) (a b : ℝ), IntervalIntegrable f volume a b :=
    fun hf a b => hf.intervalIntegrable a b
  have c6 : Continuous fun x => 4 * part x (|x| + e) - √e / 4 := c2.sub continuous_const
  have c12 : Continuous fun x => pot m z x - |x| := hu.sub continuous_abs
  have c13 : Continuous fun x => uStar x - |x| := continuous_uStar.sub continuous_abs
  have c14 : Continuous fun x => pot m z x - |x| - (uStar x - |x|) := c12.sub c13
  -- the functional of the law
  have a1 : ∫ x in (-T)..T, dens x (pot m z x + e) (slope m z x) ≤ (∫ x in (-T)..T, 4 * part x (pot m z x + e)) -
      (nullPart T (pot m z T + e) + nullPart T (pot m z (-T) + e)) := by
    rw [← n1, ← intervalIntegral.integral_sub (hii c1 _ _) i1]
    refine intervalIntegral.integral_mono_on (by linarith) j1 ((hii c1 _ _).sub i1) fun x _ => ?_
    have h1 := dens_add_null (hxu x) (slope m z x)
    have h2 : 0 ≤ (slope m z x * (al x (pot m z x + e) + be x (pot m z x + e)) -
        (al x (pot m z x + e) - be x (pot m z x + e))) ^ 2 / (8 * (al x (pot m z x + e) + be x (pot m z x + e))) :=
      div_nonneg (sq_nonneg _) (by linarith [al_nonneg x (pot m z x + e), be_nonneg x (pot m z x + e)])
    linarith
  -- the functional of the point mass
  have a2 : (∫ x in (-T)..T, (4 * part x (|x| + e) - √e / 4)) -
      (nullPart T (|T| + e) + nullPart T (|-T| + e)) ≤ ∫ x in (-T)..T, dens x (|x| + e) (sg x) := by
    rw [← n2, ← intervalIntegral.integral_sub (hii c6 _ _) i2]
    exact intervalIntegral.integral_mono_on (by linarith) ((hii c6 _ _).sub i2) j2 fun x _ => dens_abs_ge he x
  have b1 : nullPart T (|T| + e) ≤ nullPart T (pot m z T + e) :=
    nullPart_mono hT0 (by linarith [le_abs_self T]) (by linarith [h.abs_le_pot T])
  have b2 : nullPart T (|-T| + e) ≤ nullPart T (pot m z (-T) + e) :=
    nullPart_mono hT0 (by linarith [neg_le_abs (-T)]) (by linarith [h.abs_le_pot (-T)])
  -- the difference of the main terms
  have c7 : Continuous fun x => weight x * (pot m z x + e - uStar x) ^ 2 := c5.mul (c3.pow 2)
  have c8 : Continuous fun x => (pot m z x + e - uStar x) / bZero := c3.div_const _
  have c10 : Continuous fun x => starGain x + (pot m z x + e - uStar x) / bZero := c4.add c8
  have c11 : Continuous fun x => starGain x + (pot m z x + e - uStar x) / bZero -
      weight x * (pot m z x + e - uStar x) ^ 2 := c10.sub c7
  have a3 : (∫ x in (-T)..T, 4 * part x (pot m z x + e)) - ∫ x in (-T)..T, (4 * part x (|x| + e) - √e / 4) ≤
      (∫ x in (-T)..T, starGain x) + (∫ x in (-T)..T, (pot m z x + e - uStar x) / bZero) -
        (∫ x in (-T)..T, weight x * (pot m z x + e - uStar x) ^ 2) + 2 * T * (√e / 4) := by
    have e1 : 2 * T * (√e / 4) = ∫ _x in (-T)..T, √e / 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e1, ← intervalIntegral.integral_sub (hii c1 _ _) (hii c6 _ _),
      ← intervalIntegral.integral_add (hii c4 _ _) (hii c8 _ _),
      ← intervalIntegral.integral_sub (hii c10 _ _) (hii c7 _ _),
      ← intervalIntegral.integral_add (hii c11 _ _) (hii continuous_const _ _)]
    refine intervalIntegral.integral_mono_on (by linarith) (hii (c1.sub c6) _ _)
      (hii (c11.add continuous_const) _ _) fun x _ => ?_
    have := h.part_diff_le hV he he1 x
    linarith
  have hT3 : √3 ≤ T := sqrt3_le.trans hT
  have a4 : ∫ x in (-T)..T, (pot m z x + e - uStar x) / bZero ≤ 2 * T * e := by
    have g1 : ∫ x in (-T)..T, (pot m z x - |x|) ≤ 1 := by
      rw [← hV, ← h.integral_pot_sub (by linarith : 0 ≤ R) hz]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hTR
        (Filter.Eventually.of_forall fun x => sub_nonneg.2 (h.abs_le_pot x)) (hii c12 _ _)
    have g2 := integral_uStar_sub hT3
    have g3 : ∫ x in (-T)..T, (pot m z x + e - uStar x) =
        (∫ x in (-T)..T, (pot m z x - |x|)) - (∫ x in (-T)..T, (uStar x - |x|)) + 2 * T * e := by
      have e1 : 2 * T * e = ∫ _x in (-T)..T, e := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [e1, ← intervalIntegral.integral_sub (hii c12 _ _)
        (hii c13 _ _),
        ← intervalIntegral.integral_add (hii c14 _ _)
          (hii continuous_const _ _)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [intervalIntegral.integral_div, div_le_iff₀ bZero_pos, g3, g2]
    have : 0 ≤ T * e := by positivity
    nlinarith [one_le_bZero]
  have a5 : weight T₀ / 2 * (∫ x in (-T₀)..T₀, (pot m z x - uStar x) ^ 2) - 2 * T * e ≤
      ∫ x in (-T)..T, weight x * (pot m z x + e - uStar x) ^ 2 := by
    have c9 : Continuous fun x => (pot m z x - uStar x) ^ 2 := (hu.sub continuous_uStar).pow 2
    have c15 : Continuous fun x => weight T₀ / 2 * (pot m z x - uStar x) ^ 2 := continuous_const.mul c9
    have g1 : ∫ x in (-T₀)..T₀, weight x * (pot m z x + e - uStar x) ^ 2 ≤
        ∫ x in (-T)..T, weight x * (pot m z x + e - uStar x) ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) hT₀T
        (Filter.Eventually.of_forall fun x => mul_nonneg (weight_pos x).le (sq_nonneg _)) (hii c7 _ _)
    have g2 : (∫ x in (-T₀)..T₀, (weight T₀ / 2 * (pot m z x - uStar x) ^ 2 - e)) ≤
        ∫ x in (-T₀)..T₀, weight x * (pot m z x + e - uStar x) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hii (c15.sub continuous_const) _ _) (hii c7 _ _) fun x hx => ?_
      have k1 : weight T₀ ≤ weight x := weight_anti ((abs_le.2 hx).trans (le_abs_self _))
      have k2 : weight T₀ * (pot m z x + e - uStar x) ^ 2 ≤ weight x * (pot m z x + e - uStar x) ^ 2 :=
        mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
      have k3 : (pot m z x - uStar x) ^ 2 / 2 - e ^ 2 ≤ (pot m z x + e - uStar x) ^ 2 := by
        nlinarith [sq_nonneg (pot m z x - uStar x + 2 * e)]
      have k4 := mul_le_mul_of_nonneg_left k3 (weight_pos T₀).le
      have k5 : weight T₀ * e ^ 2 ≤ e := by nlinarith [weight_le_one T₀, weight_pos T₀, sq_nonneg e]
      linarith
    rw [intervalIntegral.integral_sub (hii c15 _ _) (hii continuous_const _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at g2
    nlinarith
  rw [integral_starGain hT3] at a3
  have a6 : e ≤ √e := Real.le_sqrt_of_sq_le (by nlinarith)
  have a7 : T * e ≤ T * √e := mul_le_mul_of_nonneg_left a6 hT0
  nlinarith

/-- The bound for the parts outside `[-T, T]`. -/
theorem IsLaw.tail_point (h : IsLaw m z) (hV : ∑ i, m i * z i ^ 2 = 1) {e T : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hT : 2 ≤ T) {x : ℝ} (hx : T ≤ |x|) :
    dens x (pot m z x + e) (slope m z x) - dens x (|x| + e) (sg x) ≤
      (|x| * (1 - sg x * slope m z x) + (pot m z x - |x|)) / √T := by
  have h1 := h.abs_le_pot x
  have h2 := h.pot_le hV x
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < |x| := by linarith
  have hs : 0 < √T := Real.sqrt_pos.2 hT0
  have hsx : √T ≤ √|x| := Real.sqrt_le_sqrt hx
  have hsq : √|x| ^ 2 = |x| := Real.sq_sqrt hx0.le
  have hq : 0 ≤ 1 - sg x * slope m z x := by
    have : |sg x * slope m z x| ≤ 1 := by rw [abs_mul, abs_sg, one_mul]; exact h.abs_slope_le x
    linarith [(abs_le.1 this).2]
  have h3 : (1 - slope m z x ^ 2) / 2 ≤ 1 - sg x * slope m z x := by
    nlinarith [sq_nonneg (1 - sg x * slope m z x), sg_sq x]
  have h4 : coef x (pot m z x + e) ≤ √|x| := by
    have k1 := width_le (x := x) (v := pot m z x + e) (by linarith)
    have k2 : √(pot m z x + e) ≤ 2 * √|x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [coef]; linarith
  have h5 : 0 < coef x (pot m z x + e) := coef_pos (by linarith)
  have h6 : coef x (pot m z x + e) * ((1 - slope m z x ^ 2) / 2) ≤ |x| * (1 - sg x * slope m z x) / √T := by
    rw [le_div_iff₀ hs]
    have k1 := mul_le_mul_of_nonneg_left h3 h5.le
    have k2 : coef x (pot m z x + e) * √T ≤ |x| := by
      calc _ ≤ √|x| * √|x| := mul_le_mul h4 hsx hs.le (Real.sqrt_nonneg _)
        _ = |x| := by rw [← sq, hsq]
    calc _ ≤ coef x (pot m z x + e) * (1 - sg x * slope m z x) * √T := mul_le_mul_of_nonneg_right k1 hs.le
      _ = coef x (pot m z x + e) * √T * (1 - sg x * slope m z x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 hq
  have h7 := part_le_tangent (x := x) (v := pot m z x + e) (v' := |x| + e) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have h8 : √T ≤ 4 * (al x (|x| + e) + be x (|x| + e)) := by
    have k1 := le_width (x := x) (v := |x| + e) (by linarith)
    have k2 : √|x| ≤ √(2 * |x|) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have h9 : (pot m z x + e - (|x| + e)) / (4 * (al x (|x| + e) + be x (|x| + e))) ≤ (pot m z x - |x|) / √T := by
    rw [add_sub_add_right_eq_sub]
    exact div_le_div_of_nonneg_left (by linarith) hs h8
  rw [dens, dens, sg_sq, sub_self, zero_div, mul_zero, zero_add, add_div]
  linarith

/-- The bound on the final value: at most `gainMax`, a small error, and a loss for the distance from `uStar`. -/
theorem IsLaw.energy_diff_le (h : IsLaw m z) (hV : ∑ i, m i * z i ^ 2 = 1) {e T T₀ R : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hT₀ : 0 ≤ T₀) (hT₀T : T₀ ≤ T) (hT : 2 ≤ T) (hTR : T ≤ R) (hz : ∀ i, |z i| ≤ R) :
    energy e R m z - ∫ x in (-R)..R, dens x (|x| + e) (sg x) ≤
      gainMax + 5 * T * √e + 2 / √T - weight T₀ / 2 * ∫ x in (-T₀)..T₀, (pot m z x - uStar x) ^ 2 := by
  have hu := continuous_pot m z
  have hsg : Measurable sg := by simpa using measurable_sg 0
  have hxu : ∀ x, |x| < pot m z x + e := fun x => by linarith [h.abs_le_pot x]
  have hxa : ∀ x : ℝ, |x| < |x| + e := fun x => by linarith
  have j1 : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun x => dens x (pot m z x + e) (slope m z x)) volume a b :=
    fun hab => intervalIntegrable_dens hab (by fun_prop) (measurable_slope m z) h.abs_slope_le hxu
  have j2 : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun x => dens x (|x| + e) (sg x)) volume a b :=
    fun hab => intervalIntegrable_dens hab (by fun_prop) hsg (fun x => (abs_sg x).le) hxa
  set F := fun x => dens x (pot m z x + e) (slope m z x) - dens x (|x| + e) (sg x) with hF
  set B := fun x => (|x| * (1 - sg x * slope m z x) + (pot m z x - |x|)) / √T with hB
  have jF : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable F volume a b := fun hab => (j1 hab).sub (j2 hab)
  have hR : 0 ≤ R := by linarith
  have hq : ∀ x, |sg x * slope m z x| ≤ 1 := fun x => by rw [abs_mul, abs_sg, one_mul]; exact h.abs_slope_le x
  have jt : IntervalIntegrable (fun x => |x| * (1 - sg x * slope m z x)) volume (-R) R := by
    refine intervalIntegrable_of_bound (C := R * 2) ?_ (by linarith) fun x h1 h2 => ?_
    · exact continuous_abs.measurable.mul (measurable_const.sub (hsg.mul (measurable_slope m z)))
    · rw [abs_mul, abs_abs]
      have := abs_le.1 (hq x)
      exact mul_le_mul (abs_le.2 ⟨h1, h2⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hR
  have ju : IntervalIntegrable (fun x => pot m z x - |x|) volume (-R) R :=
    (hu.sub continuous_abs).intervalIntegrable _ _
  have jB : IntervalIntegrable B volume (-R) R := (jt.add ju).div_const _
  have hT0 : 0 < √T := Real.sqrt_pos.2 (by linarith)
  have hB0 : ∀ x, 0 ≤ B x := fun x => by
    have k1 := (abs_le.1 (hq x)).2
    have k2 := h.abs_le_pot x
    exact div_nonneg (add_nonneg (mul_nonneg (abs_nonneg x) (by linarith)) (by linarith)) hT0.le
  have hBi : ∫ x in (-R)..R, B x = 2 / √T := by
    rw [hB, intervalIntegral.integral_div, intervalIntegral.integral_add jt ju, h.integral_tail hR hz,
      h.integral_pot_sub hR hz, hV]
    norm_num
  have sub : ∀ {a b : ℝ}, -R ≤ a → a ≤ b → b ≤ R → IntervalIntegrable B volume a b := fun h1 h2 h3 =>
    jB.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc h1 h3)
  have t1 : ∫ x in (-R)..(-T), F x ≤ ∫ x in (-R)..(-T), B x :=
    intervalIntegral.integral_mono_on (by linarith) (jF (by linarith)) (sub le_rfl (by linarith) (by linarith))
      fun x hx => h.tail_point hV he he1 hT (by linarith [hx.2, neg_le_abs x])
  have t2 : ∫ x in T..R, F x ≤ ∫ x in T..R, B x :=
    intervalIntegral.integral_mono_on (by linarith) (jF (by linarith)) (sub (by linarith) (by linarith) le_rfl)
      fun x hx => h.tail_point hV he he1 hT (hx.1.trans (le_abs_self x))
  have t3 : 0 ≤ ∫ x in (-T)..T, B x := intervalIntegral.integral_nonneg (by linarith) fun x _ => hB0 x
  have t4 : ∫ x in (-T)..T, F x ≤
      gainMax + 5 * T * √e - weight T₀ / 2 * ∫ x in (-T₀)..T₀, (pot m z x - uStar x) ^ 2 := by
    rw [hF, intervalIntegral.integral_sub (j1 (by linarith)) (j2 (by linarith))]
    exact h.middle_le hV he he1 hT₀ hT₀T hT hTR hz
  have s1 : ∫ x in (-R)..R, F x = (∫ x in (-R)..(-T), F x) + (∫ x in (-T)..T, F x) + ∫ x in T..R, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (jF (by linarith)) (jF (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals (jF (by linarith)) (jF (by linarith))]
  have s2 : ∫ x in (-R)..R, B x = (∫ x in (-R)..(-T), B x) + (∫ x in (-T)..T, B x) + ∫ x in T..R, B x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by linarith) (by linarith))
        (sub (by linarith) (by linarith) hTR),
      intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by linarith) hTR)
        (sub (by linarith) hTR le_rfl)]
  have s3 : energy e R m z - ∫ x in (-R)..R, dens x (|x| + e) (sg x) = ∫ x in (-R)..R, F x := by
    rw [hF, intervalIntegral.integral_sub (j1 (by linarith)) (j2 (by linarith))]; rfl
  rw [s3, s1]
  linarith

end SharpLawExactWorthNodeDecision
