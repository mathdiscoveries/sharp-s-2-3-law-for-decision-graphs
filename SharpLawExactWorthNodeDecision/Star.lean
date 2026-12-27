/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Density
public import SharpLawExactWorthNodeDecision.Potential

/-!
# The potential of the uniform law on `[-√3, √3]`

`uStar` is this potential, `(x² + 3)/(2√3)` for `|x| ≤ √3` and `|x|` otherwise. With `b₀ = √(2√3)` the integral of
`4 part x (uStar x) - 4 part x |x|` over `[-T, T]` is `gainMax = b₀³/9` for every `T ≥ √3`. `part_le_star` bounds
`part x v` by its value at `uStar x`, a linear term with the coefficient `1 / (4 b₀)` and a negative quadratic term.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set

/-- The number `√(2√3)`. -/
def bZero : ℝ := √(2 * √3)

/-- The potential of the uniform law on `[-√3, √3]`. -/
def uStar (x : ℝ) : ℝ := if |x| ≤ √3 then (x ^ 2 + 3) / (2 * √3) else |x|

/-- The number `b₀³/9`. -/
def gainMax : ℝ := bZero ^ 3 / 9

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt3_pos : 0 < √3 := by positivity

theorem sqrt3_le : √3 ≤ 2 := Real.sqrt_le_left (by norm_num) |>.2 (by norm_num)

theorem bZero_sq : bZero ^ 2 = 2 * √3 := Real.sq_sqrt (by positivity)

theorem bZero_pos : 0 < bZero := Real.sqrt_pos.2 (by positivity)

theorem one_le_bZero : 1 ≤ bZero := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sqrt3_sq, sqrt3_pos]

theorem bZero_pow_four : bZero ^ 4 = 12 := by
  rw [show bZero ^ 4 = (bZero ^ 2) ^ 2 by ring, bZero_sq, mul_pow, sqrt3_sq]; norm_num

theorem gainMax_pos : 0 < gainMax := by have := bZero_pos; unfold gainMax; positivity

theorem uStar_sub {x : ℝ} (h : |x| ≤ √3) : uStar x - |x| = (√3 - |x|) ^ 2 / (2 * √3) := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos
  rw [uStar, ite_eq_left h]
  field_simp
  rw [← sq_abs x]
  linear_combination -h3

theorem uStar_of_lt {x : ℝ} (h : √3 < |x|) : uStar x = |x| := by rw [uStar, ite_eq_right (not_le.2 h)]

theorem abs_le_uStar (x : ℝ) : |x| ≤ uStar x := by
  rcases le_or_gt |x| √3 with h | h
  · have := uStar_sub h
    have h1 : 0 ≤ (√3 - |x|) ^ 2 / (2 * √3) := by positivity
    linarith
  · exact (uStar_of_lt h).ge

theorem uStar_pos (x : ℝ) : 0 < uStar x := by
  rcases le_or_gt |x| √3 with h | h
  · rw [uStar, ite_eq_left h]; positivity
  · rw [uStar_of_lt h]; exact sqrt3_pos.trans h

theorem uStar_le (x : ℝ) : uStar x ≤ |x| + 1 := by
  rcases le_or_gt |x| √3 with h | h
  · have h1 := uStar_sub h
    have h2 : (√3 - |x|) ^ 2 / (2 * √3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [abs_nonneg x, sqrt3_le, sqrt3_pos]
    linarith
  · rw [uStar_of_lt h]; linarith

theorem continuous_uStar : Continuous uStar := by
  unfold uStar
  refine Continuous.if_le (by fun_prop) continuous_abs continuous_abs continuous_const fun x hx => ?_
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos
  rw [← sq_abs, hx, h3]
  field_simp
  linarith

theorem al_uStar {x : ℝ} (h : |x| ≤ √3) : al x (uStar x) = (√3 + x) / bZero ∧ be x (uStar x) = (√3 - x) / bZero := by
  have h1 := abs_le.1 h
  have hb := bZero_pos
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos
  rw [al, be, uStar, ite_eq_left h]
  constructor
  · refine (Real.sqrt_eq_iff_eq_sq ?_ (div_nonneg (by linarith) hb.le)).2 ?_
    · have : (x ^ 2 + 3) / (2 * √3) + x = (√3 + x) ^ 2 / (2 * √3) := by field_simp; linear_combination -h3
      rw [this]; positivity
    · rw [div_pow, bZero_sq]; field_simp; linear_combination -h3
  · refine (Real.sqrt_eq_iff_eq_sq ?_ (div_nonneg (by linarith) hb.le)).2 ?_
    · have : (x ^ 2 + 3) / (2 * √3) - x = (√3 - x) ^ 2 / (2 * √3) := by field_simp; linear_combination -h3
      rw [this]; positivity
    · rw [div_pow, bZero_sq]; field_simp; linear_combination -h3

theorem width_uStar {x : ℝ} (h : |x| ≤ √3) : al x (uStar x) + be x (uStar x) = bZero := by
  obtain ⟨h1, h2⟩ := al_uStar h
  have hb := bZero_pos
  rw [h1, h2, ← add_div, div_eq_iff hb.ne']
  linarith [bZero_sq]

theorem part_uStar {x : ℝ} (h : |x| ≤ √3) : 4 * part x (uStar x) = bZero / 2 + 2 * x ^ 2 / (3 * bZero ^ 3) := by
  have hb := bZero_pos
  rw [(part_eq (abs_le_uStar x) (uStar_pos x)).1, width_uStar h, mul_pow, sq_abs]
  field_simp
  ring

theorem part_abs (x : ℝ) : 4 * part x |x| = 2 / 3 * √(2 * |x|) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [part, al, be]
  have h0 : 0 < |x| := abs_pos.2 hx
  have hw : al x |x| + be x |x| = √(2 * |x|) := by
    rcases le_total 0 x with h | h
    · rw [al, be, abs_of_nonneg h, sub_self, Real.sqrt_zero, add_zero]; congr 1; ring
    · rw [al, be, abs_of_nonpos h, neg_add_cancel, Real.sqrt_zero, zero_add]; congr 1; ring
  have hs : √(2 * |x|) ^ 2 = 2 * |x| := Real.sq_sqrt (by positivity)
  have hs0 : 0 < √(2 * |x|) := Real.sqrt_pos.2 (by positivity)
  rw [(part_eq le_rfl h0).1, hw]
  generalize √(2 * |x|) = w at hs hs0
  have hx' : |x| = w ^ 2 / 2 := by linarith
  rw [hx']
  field_simp
  ring

/-- Concavity at `uStar`, with the same coefficient `1 / (4 b₀)` for all `x`. -/
theorem part_le_star {x v H : ℝ} (h : |x| ≤ v) (hv : 0 < v) (hH : al x v + be x v ≤ H)
    (hH' : al x (uStar x) + be x (uStar x) ≤ H) :
    part x v ≤ part x (uStar x) + (v - uStar x) / (4 * bZero) - (v - uStar x) ^ 2 / (12 * H ^ 3) := by
  have hb := bZero_pos
  have key := part_le_quad h hv (abs_le_uStar x) (uStar_pos x) hH hH'
  rcases le_or_gt |x| √3 with hx | hx
  · rwa [width_uStar hx] at key
  · have h1 : bZero ≤ al x (uStar x) + be x (uStar x) :=
      le_trans (Real.sqrt_le_sqrt (by linarith)) (le_width (abs_le_uStar x))
    have h2 : 0 ≤ v - uStar x := by rw [uStar_of_lt hx]; linarith
    have h3 : (v - uStar x) / (4 * (al x (uStar x) + be x (uStar x))) ≤ (v - uStar x) / (4 * bZero) :=
      div_le_div_of_nonneg_left h2 (by positivity) (by linarith)
    linarith

/-! ## Two integrals -/

theorem integral_of_zero_outside {f : ℝ → ℝ} (hf : Continuous f) {l T : ℝ} (hlT : l ≤ T)
    (h : ∀ x, l < |x| → f x = 0) : ∫ x in (-T)..T, f x = ∫ x in (-l)..l, f x := by
  have hi := fun a b => hf.intervalIntegrable (μ := volume) a b
  have h1 : ∫ x in (-T)..(-l), f x = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -l := by simp [ae_iff]
    filter_upwards [hne] with x hxl hx
    rw [uIoc_of_le (by linarith)] at hx
    exact h x (lt_of_lt_of_le (by linarith [lt_of_le_of_ne hx.2 hxl]) (neg_le_abs x))
  have h2 : ∫ x in l..T, f x = 0 := by
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hlT] at hx
    exact h x (hx.1.trans_le (le_abs_self x))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T) (-l)) (hi (-l) T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-l) l) (hi l T), h1, h2]
  ring

theorem integral_uStar_sub {T : ℝ} (hT : √3 ≤ T) : ∫ x in (-T)..T, (uStar x - |x|) = 1 := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos
  rw [integral_of_zero_outside (f := fun x => uStar x - |x|) (continuous_uStar.sub continuous_abs) hT
    (fun x hx => by rw [uStar_of_lt hx, sub_self])]
  have e : ∫ x in (-√3)..√3, (uStar x - |x|) = ∫ x in (-√3)..√3, ((x ^ 2 + 3) / (2 * √3) - |x|) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [uStar, ite_eq_left (abs_le.2 hx)]
  have e2 : ∫ x in (-√3)..√3, |x| = √3 ^ 2 := by
    have := integral_abs_sub (R := √3) (c := 0) (by simp)
    simpa using this
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_abs.intervalIntegrable _ _), e2, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, intervalIntegral.integral_const, h3]
  simp only [smul_eq_mul]
  have e4 : (√3 ^ (2 + 1) - (-√3) ^ (2 + 1)) = 6 * √3 := by linear_combination 2 * √3 * h3
  rw [e4]
  field_simp
  norm_num

/-- The difference of the two terms for `uStar` and for `|x|`. -/
def starGain (x : ℝ) : ℝ := 4 * part x (uStar x) - 4 * part x |x|

theorem continuous_part_of_pos {V : ℝ → ℝ} (hV : Continuous V) (h : ∀ x, |x| ≤ V x) (h0 : ∀ x, 0 < V x) :
    Continuous fun x => part x (V x) := by
  have ha : Continuous fun x => al x (V x) := by unfold al; fun_prop
  have hb : Continuous fun x => be x (V x) := by unfold be; fun_prop
  unfold part
  exact (((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)).div (continuous_const.mul (ha.add hb)) fun x => by
    have := (part_eq (h x) (h0 x)).2.2.2
    positivity

theorem continuous_starGain : Continuous starGain := by
  unfold starGain
  simp only [part_abs]
  exact (continuous_const.mul (continuous_part_of_pos continuous_uStar abs_le_uStar uStar_pos)).sub (by fun_prop)

theorem integral_starGain {T : ℝ} (hT : √3 ≤ T) : ∫ x in (-T)..T, starGain x = gainMax := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos
  have hb := bZero_pos
  have hb2 := bZero_sq
  rw [integral_of_zero_outside continuous_starGain hT (fun x hx => by rw [starGain, uStar_of_lt hx, sub_self])]
  have key := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun x => bZero / 2 * x + 2 / (9 * bZero ^ 3) * x ^ 3 - 4 / 9 * (x * √(2 * |x|))) starGain
    (by linarith : -√3 ≤ √3) (countable_singleton 0) (by fun_prop) (fun x hx => ?_)
    (continuous_starGain.intervalIntegrable _ _)
  · rw [key, abs_neg, abs_of_pos h0]
    have e : √(2 * √3) = bZero := rfl
    rw [e, gainMax]
    have e3 : √3 = bZero ^ 2 / 2 := by linarith
    rw [e3]
    field_simp
    ring
  · have hx0 : x ≠ 0 := hx.2
    have hxl : |x| ≤ √3 := abs_le.2 ⟨hx.1.1.le, hx.1.2.le⟩
    have ha : 0 < |x| := abs_pos.2 hx0
    have hs : √(2 * |x|) ^ 2 = 2 * |x| := Real.sq_sqrt (by positivity)
    have hs0 : 0 < √(2 * |x|) := Real.sqrt_pos.2 (by positivity)
    have d1 : HasDerivAt (fun x : ℝ => |x|) (sg x) x := by
      have := hasDerivAt_abs_sub (c := 0) hx0
      simpa using this
    have d2 := HasDerivAt.sqrt (HasDerivAt.const_mul 2 d1) (by positivity)
    have d3 := HasDerivAt.fun_mul (hasDerivAt_id' x) d2
    have d4 := HasDerivAt.fun_sub (HasDerivAt.fun_add (HasDerivAt.const_mul (bZero / 2) (hasDerivAt_id' x))
      (HasDerivAt.const_mul (2 / (9 * bZero ^ 3)) (HasDerivAt.fun_pow (hasDerivAt_id' x) 3))) (HasDerivAt.const_mul (4 / 9) d3)
    refine d4.congr_deriv ?_
    rw [starGain, part_uStar hxl, part_abs]
    have e1 : x * (2 * sg x / (2 * √(2 * |x|))) = √(2 * |x|) / 2 := by
      rw [show x * (2 * sg x / (2 * √(2 * |x|))) = sg x * x / √(2 * |x|) by field_simp, sg_mul_self,
        div_eq_div_iff hs0.ne' two_ne_zero]
      linarith
    rw [e1]
    push_cast
    field_simp
    ring

end SharpLawExactWorthNodeDecision
