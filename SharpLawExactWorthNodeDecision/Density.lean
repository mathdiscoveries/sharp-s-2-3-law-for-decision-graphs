/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The density of the functional for the upper bound

The upper bound measures a law with finite support and mean 0 by its potential `v(x) = E|Y - x|` and the slope `q` of `v`.
With `α = √(v + x)` and `β = √(v - x)` the density is

`dens x v q = (α + β)/4 · (1 - q²)/2 + (α² + αβ + β²)/(6 (α + β))`.

For `|x| < v` it has the two properties that the proof needs. When `v` and `q` change in time at the rates `t` and `r`, its
derivative in time is `dstep`. If `t ≥ 0`, and `q` and `r` are the slopes of `v` and `t` in `x`, then `le_dstep` bounds
`dstep` from below by minus `q` times the derivative of `t (α + β)/4` in `x`, plus `t / (2 (α + β))`. And `dens_add_null`
shows that, up to the derivative of `(α³ - β³)/6`, the density is `4 part x v` minus a square, where
`part` is concave in `v` (`part_le_quad`).
This functional replaces the functional Ψ of the written proof, which is defined with the quantile function.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

/-- `α = √(v + x)`. -/
def al (x v : ℝ) : ℝ := √(v + x)

/-- `β = √(v - x)`. -/
def be (x v : ℝ) : ℝ := √(v - x)

/-- The coefficient `(α + β)/4`. -/
def coef (x v : ℝ) : ℝ := (al x v + be x v) / 4

/-- The part `(α² + αβ + β²)/(6 (α + β))` of the density, which does not depend on the slope. -/
def part (x v : ℝ) : ℝ := (al x v ^ 2 + al x v * be x v + be x v ^ 2) / (6 * (al x v + be x v))

/-- The density at the point `x` for a potential with the value `v` and the slope `q`. -/
def dens (x v q : ℝ) : ℝ := coef x v * ((1 - q ^ 2) / 2) + part x v

/-- `(α³ - β³)/6`, whose derivative along a potential is added to the density in `dens_add_null`. -/
def nullPart (x v : ℝ) : ℝ := (al x v ^ 3 - be x v ^ 3) / 6

/-- The derivative of `dens x v q` when `v` changes at the rate `t` and `q` at the rate `r`. -/
def dstep (x v q t r : ℝ) : ℝ :=
  t * (1 / al x v + 1 / be x v) / 8 * ((1 - q ^ 2) / 2) - coef x v * q * r + t / (4 * (al x v + be x v))

theorem al_sq {x v : ℝ} (h : |x| ≤ v) : al x v ^ 2 = v + x :=
  Real.sq_sqrt (by linarith [neg_abs_le x])

theorem be_sq {x v : ℝ} (h : |x| ≤ v) : be x v ^ 2 = v - x :=
  Real.sq_sqrt (by linarith [le_abs_self x])

theorem al_pos {x v : ℝ} (h : |x| < v) : 0 < al x v := Real.sqrt_pos.2 (by linarith [neg_abs_le x])

theorem be_pos {x v : ℝ} (h : |x| < v) : 0 < be x v := Real.sqrt_pos.2 (by linarith [le_abs_self x])

theorem al_nonneg (x v : ℝ) : 0 ≤ al x v := Real.sqrt_nonneg _

theorem be_nonneg (x v : ℝ) : 0 ≤ be x v := Real.sqrt_nonneg _

theorem coef_pos {x v : ℝ} (h : |x| < v) : 0 < coef x v := by
  have := al_pos h; have := be_pos h; unfold coef; positivity

theorem al_neg (x v : ℝ) : al (-x) v = be x v := by rw [al, be, sub_eq_add_neg]

theorem be_neg (x v : ℝ) : be (-x) v = al x v := by rw [al, be, sub_neg_eq_add]

/-! ## Derivatives -/

theorem hasDerivAt_al {X V : ℝ → ℝ} {s x' v' : ℝ} (hX : HasDerivAt X x' s) (hV : HasDerivAt V v' s)
    (h : |X s| < V s) : HasDerivAt (fun s => al (X s) (V s)) ((v' + x') / (2 * al (X s) (V s))) s :=
  (HasDerivAt.fun_add hV hX).sqrt (by linarith [neg_abs_le (X s)])

theorem hasDerivAt_be {X V : ℝ → ℝ} {s x' v' : ℝ} (hX : HasDerivAt X x' s) (hV : HasDerivAt V v' s)
    (h : |X s| < V s) : HasDerivAt (fun s => be (X s) (V s)) ((v' - x') / (2 * be (X s) (V s))) s :=
  (HasDerivAt.fun_sub hV hX).sqrt (by linarith [le_abs_self (X s)])

theorem hasDerivAt_dens {x : ℝ} {V Q : ℝ → ℝ} {s t r : ℝ} (hV : HasDerivAt V t s) (hQ : HasDerivAt Q r s)
    (h : |x| < V s) : HasDerivAt (fun s => dens x (V s) (Q s)) (dstep x (V s) (Q s) t r) s := by
  have ha := hasDerivAt_al (hasDerivAt_const s x) hV h
  have hb := hasDerivAt_be (hasDerivAt_const s x) hV h
  have ha0 := al_pos h
  have hb0 := be_pos h
  have h1 : HasDerivAt (fun s => coef x (V s)) ((t / (2 * al x (V s)) + t / (2 * be x (V s))) / 4) s := by
    have := HasDerivAt.div_const (HasDerivAt.fun_add ha hb) 4
    exact this.congr_deriv (by ring)
  have h2 := HasDerivAt.fun_mul h1 (HasDerivAt.div_const (HasDerivAt.const_sub 1 (HasDerivAt.fun_pow hQ 2)) 2)
  have h3 : HasDerivAt (fun s => part x (V s)) (t / (4 * (al x (V s) + be x (V s)))) s := by
    have := HasDerivAt.fun_div (HasDerivAt.fun_add (HasDerivAt.fun_add (HasDerivAt.fun_pow ha 2)
      (HasDerivAt.fun_mul ha hb)) (HasDerivAt.fun_pow hb 2)) (HasDerivAt.const_mul 6 (HasDerivAt.fun_add ha hb))
      (by positivity)
    refine this.congr_deriv ?_
    generalize al x (V s) = a at *
    generalize be x (V s) = b at *
    field_simp
    ring
  refine (HasDerivAt.fun_add h2 h3).congr_deriv ?_
  simp only [dstep]
  field_simp
  ring

theorem hasDerivAt_coef {V : ℝ → ℝ} {x q : ℝ} (hV : HasDerivAt V q x) (h : |x| < V x) :
    HasDerivAt (fun x => coef x (V x)) (((q + 1) / al x (V x) + (q - 1) / be x (V x)) / 8) x := by
  have := HasDerivAt.div_const (HasDerivAt.fun_add (hasDerivAt_al (hasDerivAt_id' x) hV h)
    (hasDerivAt_be (hasDerivAt_id' x) hV h)) 4
  refine this.congr_deriv ?_
  have ha0 := al_pos h
  have hb0 := be_pos h
  field_simp
  ring

theorem hasDerivAt_nullPart {V : ℝ → ℝ} {x q : ℝ} (hV : HasDerivAt V q x) (h : |x| < V x) :
    HasDerivAt (fun x => nullPart x (V x)) ((al x (V x) * (1 + q) - be x (V x) * (q - 1)) / 4) x := by
  have := HasDerivAt.div_const (HasDerivAt.fun_sub (HasDerivAt.fun_pow (hasDerivAt_al (hasDerivAt_id' x) hV h) 3)
    (HasDerivAt.fun_pow (hasDerivAt_be (hasDerivAt_id' x) hV h) 3)) 6
  refine this.congr_deriv ?_
  have ha0 := al_pos h
  have hb0 := be_pos h
  field_simp
  ring

/-! ## Inequalities -/

/-- The gain of a step at one point, before the integration by parts. -/
theorem le_dstep {x v : ℝ} (h : |x| < v) (q r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -(q * (r * coef x v + t * (((q + 1) / al x v + (q - 1) / be x v) / 8))) + t / (8 * coef x v) ≤ dstep x v q t r := by
  have ha0 := al_pos h
  have hb0 := be_pos h
  rw [dstep, coef]
  generalize al x v = a at *
  generalize be x v = b at *
  have e : t * (1 / a + 1 / b) / 8 * ((1 - q ^ 2) / 2) - (a + b) / 4 * q * r + t / (4 * (a + b)) -
      (-(q * (r * ((a + b) / 4) + t * (((q + 1) / a + (q - 1) / b) / 8))) + t / (8 * ((a + b) / 4))) =
      t * (q * (a + b) - (a - b)) ^ 2 / (16 * a * b * (a + b)) := by
    field_simp
    ring
  have : 0 ≤ t * (q * (a + b) - (a - b)) ^ 2 / (16 * a * b * (a + b)) := by positivity
  linarith

/-- The density is `4 part x v` minus a square, up to the derivative of `nullPart`. -/
theorem dens_add_null {x v : ℝ} (h : |x| < v) (q : ℝ) :
    dens x v q + (al x v * (1 + q) - be x v * (q - 1)) / 4 =
      4 * part x v - (q * (al x v + be x v) - (al x v - be x v)) ^ 2 / (8 * (al x v + be x v)) := by
  have ha0 := al_pos h
  have hb0 := be_pos h
  rw [dens, coef, part]
  field_simp
  ring

/-- The algebra behind `part_le_quad`, in terms of `a = α + β`, `b = α* + β*` and `y = 2 |x|`. -/
theorem quad_aux {a b y H : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) (hya : y ≤ a ^ 2) (hyb : y ≤ b ^ 2)
    (haH : a ≤ H) (hbH : b ≤ H) :
    a / 8 + y ^ 2 / (24 * a ^ 3) ≤ b / 8 + y ^ 2 / (24 * b ^ 3) +
      ((a ^ 2 / 4 + y ^ 2 / (4 * a ^ 2)) - (b ^ 2 / 4 + y ^ 2 / (4 * b ^ 2))) / (4 * b) -
      ((a ^ 2 / 4 + y ^ 2 / (4 * a ^ 2)) - (b ^ 2 / 4 + y ^ 2 / (4 * b ^ 2))) ^ 2 / (12 * H ^ 3) := by
  have hH : 0 < H := ha.trans_le haH
  have h1 : y ^ 2 ≤ a ^ 2 * b ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ a ^ 3 * b := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have e1 : y ^ 3 ≤ (a ^ 2) ^ 3 := pow_le_pow_left₀ hy hya 3
    calc (y ^ 2) ^ 2 = y ^ 3 * y := by ring
      _ ≤ (a ^ 2) ^ 3 * b ^ 2 := mul_le_mul e1 hyb hy (by positivity)
      _ = _ := by ring
  set d := (a ^ 2 / 4 + y ^ 2 / (4 * a ^ 2)) - (b ^ 2 / 4 + y ^ 2 / (4 * b ^ 2)) with hd
  have ed : d = (a - b) * ((a + b) * (a ^ 2 * b ^ 2 - y ^ 2)) / (4 * a ^ 2 * b ^ 2) := by
    rw [hd]; field_simp; ring
  have e : b / 8 + y ^ 2 / (24 * b ^ 3) + d / (4 * b) - (a / 8 + y ^ 2 / (24 * a ^ 3)) =
      (a - b) ^ 2 * (3 * a ^ 3 * b ^ 2 - y ^ 2 * (a + 2 * b)) / (48 * a ^ 3 * b ^ 3) := by
    rw [hd]; field_simp; ring
  have h3 : a * (a ^ 2 * b ^ 2 - y ^ 2) ≤ 3 * a ^ 3 * b ^ 2 - y ^ 2 * (a + 2 * b) := by nlinarith
  have h4 : (a - b) ^ 2 * (a * (a ^ 2 * b ^ 2 - y ^ 2)) / (48 * a ^ 3 * b ^ 3) ≤
      (a - b) ^ 2 * (3 * a ^ 3 * b ^ 2 - y ^ 2 * (a + 2 * b)) / (48 * a ^ 3 * b ^ 3) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (by positivity)
  have h5 : d ^ 2 / (12 * H ^ 3) ≤ (a - b) ^ 2 * (a * (a ^ 2 * b ^ 2 - y ^ 2)) / (48 * a ^ 3 * b ^ 3) := by
    have k0 : 0 ≤ a ^ 2 * b ^ 2 - y ^ 2 := sub_nonneg.2 h1
    have k1 : a ^ 2 * b ^ 2 - y ^ 2 ≤ a ^ 2 * b ^ 2 := by nlinarith [sq_nonneg y]
    have k2 : (a + b) ^ 2 * b ≤ 4 * H ^ 3 := by
      have : (a + b) ^ 2 ≤ (2 * H) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc (a + b) ^ 2 * b ≤ (2 * H) ^ 2 * H := mul_le_mul this hbH hb.le (by positivity)
        _ = _ := by ring
    have k3 : (a + b) ^ 2 * (a ^ 2 * b ^ 2 - y ^ 2) * b ≤ 4 * H ^ 3 * (a ^ 2 * b ^ 2) := by
      calc _ = ((a + b) ^ 2 * b) * (a ^ 2 * b ^ 2 - y ^ 2) := by ring
        _ ≤ _ := mul_le_mul k2 k1 k0 (by positivity)
    rw [ed, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have k4 := mul_le_mul_of_nonneg_left k3
      (show 0 ≤ (a - b) ^ 2 * (a ^ 2 * b ^ 2 - y ^ 2) * (48 * a ^ 3 * b ^ 2) by positivity)
    nlinarith
  linarith

theorem part_eq {x v : ℝ} (h : |x| ≤ v) (hv : 0 < v) :
    part x v = (al x v + be x v) / 8 + (2 * |x|) ^ 2 / (24 * (al x v + be x v) ^ 3) ∧
      v = (al x v + be x v) ^ 2 / 4 + (2 * |x|) ^ 2 / (4 * (al x v + be x v) ^ 2) ∧
      2 * |x| ≤ (al x v + be x v) ^ 2 ∧ 0 < al x v + be x v := by
  have ha := al_sq h
  have hb := be_sq h
  have ha0 := al_nonneg x v
  have hb0 := be_nonneg x v
  have hs : 0 < al x v + be x v := by
    rcases ha0.lt_or_eq with h1 | h1
    · linarith
    · rcases hb0.lt_or_eq with h2 | h2
      · linarith
      · rw [← h1] at ha; rw [← h2] at hb; nlinarith
  have hx : (2 * |x|) ^ 2 = (al x v ^ 2 - be x v ^ 2) ^ 2 := by rw [mul_pow, sq_abs, ha, hb]; ring
  have hv' : v = (al x v ^ 2 + be x v ^ 2) / 2 := by rw [ha, hb]; ring
  refine ⟨?_, ?_, ?_, hs⟩
  · rw [hx, part]
    field_simp
    ring
  · rw [hx]
    refine hv'.trans ?_
    field_simp
    ring
  · nlinarith [mul_nonneg ha0 hb0]

/-- Strong concavity of `part` in `v`. The coefficient `1 / (4 (α* + β*))` is the derivative at `v'`. -/
theorem part_le_quad {x v v' H : ℝ} (h : |x| ≤ v) (hv : 0 < v) (h' : |x| ≤ v') (hv' : 0 < v')
    (hH : al x v + be x v ≤ H) (hH' : al x v' + be x v' ≤ H) :
    part x v ≤ part x v' + (v - v') / (4 * (al x v' + be x v')) - (v - v') ^ 2 / (12 * H ^ 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := part_eq h hv
  obtain ⟨h1', h2', h3', h4'⟩ := part_eq h' hv'
  have := quad_aux h4 h4' (by positivity) h3 h3' hH hH'
  rw [← h1, ← h1', ← h2, ← h2'] at this
  exact this

theorem part_le_tangent {x v v' : ℝ} (h : |x| ≤ v) (hv : 0 < v) (h' : |x| ≤ v') (hv' : 0 < v') :
    part x v ≤ part x v' + (v - v') / (4 * (al x v' + be x v')) := by
  have h1 := part_le_quad h hv h' hv' (le_max_left _ _) (le_max_right _ _)
  have h2 : 0 < max (al x v + be x v) (al x v' + be x v') := lt_max_of_lt_left (part_eq h hv).2.2.2
  have h3 : 0 ≤ (v - v') ^ 2 / (12 * max (al x v + be x v) (al x v' + be x v') ^ 3) := by positivity
  linarith

theorem part_mono {x v v' : ℝ} (h : |x| ≤ v) (hv : 0 < v) (hvv : v ≤ v') : part x v ≤ part x v' := by
  have h1 := part_le_tangent h hv (h.trans hvv) (hv.trans_le hvv)
  have h2 := (part_eq (h.trans hvv) (hv.trans_le hvv)).2.2.2
  have h3 : (v - v') / (4 * (al x v' + be x v')) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

theorem width_le {x v : ℝ} (h : |x| ≤ v) : al x v + be x v ≤ 2 * √v := by
  have hv : 0 ≤ v := (abs_nonneg x).trans h
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hv]
  nlinarith [al_sq h, be_sq h, sq_nonneg (al x v - be x v)]

theorem le_width {x v : ℝ} (h : |x| ≤ v) : √(2 * |x|) ≤ al x v + be x v := by
  refine Real.sqrt_le_left (add_nonneg (al_nonneg x v) (be_nonneg x v)) |>.2 ?_
  have := mul_nonneg (al_nonneg x v) (be_nonneg x v)
  nlinarith [al_sq h, be_sq h]

theorem nullPart_neg (x v : ℝ) : nullPart (-x) v = -nullPart x v := by
  rw [nullPart, nullPart, al_neg, be_neg]; ring

theorem nullPart_mono {x v v' : ℝ} (hx : 0 ≤ x) (h : x ≤ v) (hv : v ≤ v') : nullPart x v ≤ nullPart x v' := by
  have ax : |x| = x := abs_of_nonneg hx
  have h1 := al_sq (ax.le.trans h)
  have h2 := be_sq (ax.le.trans h)
  have h3 := al_sq (ax.le.trans (h.trans hv))
  have h4 := be_sq (ax.le.trans (h.trans hv))
  have a0 := al_nonneg x v
  have b0 := be_nonneg x v
  have ha : al x v ≤ al x v' := Real.sqrt_le_sqrt (by linarith)
  have hb : be x v ≤ be x v' := Real.sqrt_le_sqrt (by linarith)
  have hab : be x v ≤ al x v := Real.sqrt_le_sqrt (by linarith)
  have hab' : be x v' ≤ al x v' := Real.sqrt_le_sqrt (by linarith)
  -- `α' - α` and `β' - β` have the same product with the sums
  rw [nullPart, nullPart]
  have e : al x v' ^ 2 - al x v ^ 2 = be x v' ^ 2 - be x v ^ 2 := by rw [h1, h2, h3, h4]; ring
  generalize al x v = a at *
  generalize be x v = b at *
  generalize al x v' = a' at *
  generalize be x v' = b' at *
  have key : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → (s' ^ 3 - s ^ 3) * 2 = (s' ^ 2 - s ^ 2) * (s' + s) + (s' - s) * (s' ^ 2 + s ^ 2) := by
    intro s s' _ _; ring
  suffices b' ^ 3 - b ^ 3 ≤ a' ^ 3 - a ^ 3 by linarith
  by_cases hz : a' + a = 0
  · have : a = 0 := by linarith
    have : a' = 0 := by linarith
    have : b' = 0 := by linarith
    have : b = 0 := by linarith
    simp_all
  have hz' : 0 < a' + a := lt_of_le_of_ne (by linarith) (Ne.symm hz)
  -- `(a'³ - a³)(a' + a) = d (a'² + a' a + a²)`
  by_cases hw : b' + b = 0
  · have h5 : b' = 0 := by linarith
    have h6 : b = 0 := by linarith
    rw [h5, h6]
    have := pow_le_pow_left₀ a0 ha 3
    linarith
  have hw' : 0 < b' + b := lt_of_le_of_ne (by linarith) (Ne.symm hw)
  have hd : 0 ≤ a' ^ 2 - a ^ 2 := by nlinarith
  have e1 : a' ^ 3 - a ^ 3 = (a' ^ 2 - a ^ 2) * ((a' ^ 2 + a' * a + a ^ 2) / (a' + a)) := by field_simp; ring
  have e2 : b' ^ 3 - b ^ 3 = (a' ^ 2 - a ^ 2) * ((b' ^ 2 + b' * b + b ^ 2) / (b' + b)) := by rw [e]; field_simp; ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hd
  rw [div_le_div_iff₀ hw' hz']
  have b0' : 0 ≤ b' := b0.trans hb
  have a0' : 0 ≤ a' := a0.trans ha
  nlinarith [mul_nonneg (sub_nonneg.2 hab') (mul_nonneg a0' b0'), mul_nonneg (sub_nonneg.2 hab) (mul_nonneg a0 b0),
    mul_nonneg (sub_nonneg.2 hab') (mul_nonneg a0' b0), mul_nonneg (sub_nonneg.2 hab') (mul_nonneg a0 b0'),
    mul_nonneg (sub_nonneg.2 hab) (mul_nonneg a0' b0), mul_nonneg (sub_nonneg.2 hab) (mul_nonneg a0 b0'),
    mul_nonneg (sub_nonneg.2 hab') (mul_nonneg a0 b0), mul_nonneg (sub_nonneg.2 hab) (mul_nonneg a0' b0'),
    mul_nonneg (sub_nonneg.2 hab') (mul_nonneg a0 a0'), mul_nonneg (sub_nonneg.2 hab) (mul_nonneg b0 b0'),
    mul_nonneg (sub_nonneg.2 hab) (mul_nonneg a0 a0'), mul_nonneg (sub_nonneg.2 hab') (mul_nonneg b0 b0')]

/-! ## Measurability and bounds -/

theorem measurable_al {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => al (f x) (g x) :=
  (hg.add hf).sqrt

theorem measurable_be {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => be (f x) (g x) :=
  (hg.sub hf).sqrt

theorem measurable_coef {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => coef (f x) (g x) :=
  ((measurable_al hf hg).add (measurable_be hf hg)).div_const 4

theorem measurable_part {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => part (f x) (g x) :=
  ((((measurable_al hf hg).pow_const 2).add ((measurable_al hf hg).mul (measurable_be hf hg))).add
    ((measurable_be hf hg).pow_const 2)).div (((measurable_al hf hg).add (measurable_be hf hg)).const_mul 6)

theorem measurable_dens {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => dens (f x) (g x) (h x) :=
  ((measurable_coef hf hg).mul (((hh.pow_const 2).const_sub 1).div_const 2)).add (measurable_part hf hg)

theorem measurable_dstep {f g h t r : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (ht : Measurable t) (hr : Measurable r) : Measurable fun x => dstep (f x) (g x) (h x) (t x) (r x) :=
  (((((ht.mul (((measurable_al hf hg).const_div 1).add ((measurable_be hf hg).const_div 1))).div_const 8).mul
    (((hh.pow_const 2).const_sub 1).div_const 2))).sub (((measurable_coef hf hg).mul hh).mul hr)).add
    (ht.div (((measurable_al hf hg).add (measurable_be hf hg)).const_mul 4))

theorem abs_dstep_le {x v q t r c H Q K L : ℝ} (hc : 0 < c) (h : |x| + c ^ 2 ≤ v) (hH : al x v + be x v ≤ H)
    (hq : |q| ≤ Q) (ht : |t| ≤ K) (hr : |r| ≤ L) :
    |dstep x v q t r| ≤ K * (2 / c) * (1 + Q ^ 2) + H * Q * L + K / c := by
  have h0 : |x| < v := by nlinarith
  have ha : c ≤ al x v := Real.le_sqrt_of_sq_le (by linarith [neg_abs_le x])
  have hb : c ≤ be x v := Real.le_sqrt_of_sq_le (by linarith [le_abs_self x])
  have hK : 0 ≤ K := (abs_nonneg t).trans ht
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hL : 0 ≤ L := (abs_nonneg r).trans hr
  have hq2 : q ^ 2 ≤ Q ^ 2 := sq_le_sq' (by linarith [neg_abs_le q]) ((le_abs_self q).trans hq)
  have ha' : 1 / al x v ≤ 1 / c := one_div_le_one_div_of_le hc ha
  have hb' : 1 / be x v ≤ 1 / c := one_div_le_one_div_of_le hc hb
  have ha0 := al_pos h0
  have hb0 := be_pos h0
  have t1 : |t * (1 / al x v + 1 / be x v) / 8 * ((1 - q ^ 2) / 2)| ≤ K * (2 / c) * (1 + Q ^ 2) := by
    have e1 : |t * (1 / al x v + 1 / be x v) / 8| ≤ K * (2 / c) := by
      rw [abs_div, abs_mul, abs_of_pos (show 0 < 1 / al x v + 1 / be x v by positivity), abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
      have : |t| * (1 / al x v + 1 / be x v) ≤ K * (2 / c) :=
        mul_le_mul ht (by rw [show 2 / c = 1 / c + 1 / c by ring]; linarith) (by positivity) hK
      have h2 : 0 ≤ K * (2 / c) := by positivity
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have e2 : |(1 - q ^ 2) / 2| ≤ 1 + Q ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg q, sq_nonneg Q]
    rw [abs_mul]
    exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
  have t2 : |coef x v * q * r| ≤ H * Q * L := by
    have e : |coef x v| ≤ H := by
      rw [abs_of_pos (coef_pos h0), coef]; linarith
    rw [abs_mul, abs_mul]
    have hH0 : 0 ≤ H := (abs_nonneg _).trans e
    exact mul_le_mul (mul_le_mul e hq (abs_nonneg _) hH0) hr (abs_nonneg _) (by positivity)
  have t3 : |t / (4 * (al x v + be x v))| ≤ K / c := by
    rw [abs_div, abs_of_pos (show 0 < 4 * (al x v + be x v) by positivity)]
    exact div_le_div₀ hK ht hc (by linarith)
  rw [dstep]
  calc _ ≤ |t * (1 / al x v + 1 / be x v) / 8 * ((1 - q ^ 2) / 2) - coef x v * q * r| + |t / (4 * (al x v + be x v))| :=
        abs_add_le _ _
    _ ≤ |t * (1 / al x v + 1 / be x v) / 8 * ((1 - q ^ 2) / 2)| + |coef x v * q * r| + |t / (4 * (al x v + be x v))| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

theorem abs_dens_le {x v q H Q : ℝ} (h : |x| ≤ v) (hv : 0 < v) (hH : al x v + be x v ≤ H) (hq : |q| ≤ Q) :
    |dens x v q| ≤ H * (1 + Q ^ 2) + H := by
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hq2 : q ^ 2 ≤ Q ^ 2 := sq_le_sq' (by linarith [neg_abs_le q]) ((le_abs_self q).trans hq)
  have ha0 := al_nonneg x v
  have hb0 := be_nonneg x v
  have hs := (part_eq h hv).2.2.2
  have hH0 : 0 ≤ H := hs.le.trans hH
  have e1 : |coef x v * ((1 - q ^ 2) / 2)| ≤ H * (1 + Q ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hH0
    · rw [coef, abs_of_nonneg (by positivity)]; linarith
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg q, sq_nonneg Q]
  have e2 : |part x v| ≤ H := by
    rw [part, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha0 hb0, mul_le_mul_of_nonneg_right hH hs.le]
  rw [dens]
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

end SharpLawExactWorthNodeDecision
