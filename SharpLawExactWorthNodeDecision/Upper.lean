/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.FinalBound
public import SharpLawExactWorthNodeDecision.Gain
public import SharpLawExactWorthNodeDecision.Labels
public import SharpLawExactWorthNodeDecision.Optimum

/-!
# The upper bound

Let `0 < p < 1`, `δ > 0` and `T₀ ≥ 0`. Let the labels `U` of all vertices of a decision graph be harmonic: the label of an
internal node is `p` times the label at the end of its edge for the outcome 1 plus `1 - p` times the label at the end of its
edge for the outcome 0. Let the root have the label zero, and let the sum of `P(u) s² D(u)²` over the internal nodes be one.
So the label of the sink that is reached has mean zero and variance one. Let `σ > 0` satisfy `size · s² ≤ σ³`. Then `flow_le`
bounds the sum of `P(u) s² |D(u)|` over the internal nodes by `σ (√κ + δ - lossRate T₀ · distSq) + K`, where `distSq` is the
squared distance of the potential from `uStar` on `[-T₀, T₀]` and `K` depends only on `δ` and `T₀`. For a graph with at most
`S` internal nodes, `S ≥ 1`, and positive explained variance, `sqrt_explainedVar_le` applies it to the standardized
prediction with `σ = (S s²)^(1/3)`, and `upper_bound` follows.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open MeasureTheory Set

variable {n : ℕ} {p : ℝ}

/-- The potential `x ↦ E |x - U|` of the label of the final vertex. -/
noncomputable def finalPot (p : ℝ) (G : DecisionGraph n) (U : Fin G.size ⊕ Fin G.sinks → ℝ) (x : ℝ) : ℝ :=
  bitMean p fun y => |x - U (G.final y)|

/-- The squared distance of a function from `uStar` on `[-T, T]`. -/
noncomputable def distSq (u : ℝ → ℝ) (T : ℝ) : ℝ := ∫ x in (-T)..T, (u x - uStar x) ^ 2

/-- The gains of the steps with `|D| ≤ η e` add up to at most the bound for the final value of the functional. -/
theorem sum_gain_le (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ}
    (hU : Harmonic p G U) (h0 : U G.root = 0)
    (hV : ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2 = 1)
    {e T T₀ η : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hT₀ : 0 ≤ T₀) (hT₀T : T₀ ≤ T) (hT : 2 ≤ T) (hη : 0 ≤ η) (hη1 : 3 * η ≤ 1) :
    ∑ u, (if |U (G.next u true) - U (G.next u false)| ≤ η * e then
        (1 - 3 * η) * (p * (1 - p) * (visitProb p G u * |U (G.next u true) - U (G.next u false)| *
          √(visitProb p G u * |U (G.next u true) - U (G.next u false)|))) else 0) ≤
      gainMax + 5 * T * √e + 2 / √T - weight T₀ / 2 * distSq (finalPot p G U) T₀ := by
  set R := T + ∑ w, |U w| with hR
  have hzR : ∀ w, |U w| ≤ R := fun w => by
    have := Finset.single_le_sum (f := fun w => |U w|) (fun i _ => abs_nonneg _) (Finset.mem_univ w)
    linarith
  have hTR : T ≤ R := by
    have : 0 ≤ ∑ w, |U w| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hR0 : 0 ≤ R := by linarith
  have hlaw : ∀ Z : Finset (Fin G.size), (∀ w, 0 ≤ massAfter p G Z w) → IsLaw (massAfter p G Z) U := fun Z hZ => by
    refine ⟨hZ, ?_, ?_⟩
    · have := sum_massAfter (p := p) G Z fun _ => 1
      simp only [mul_one] at this
      rw [this, Finset.sum_eq_zero fun u _ => by ring, add_zero]
    · rw [sum_massAfter G Z U, h0, Finset.sum_eq_zero fun u _ => by rw [hU u]; ring, add_zero]
  have key := chain_le hp hp1 G (fun m => energy e R m U)
    (fun u => if |U (G.next u true) - U (G.next u false)| ≤ η * e then
        (1 - 3 * η) * (p * (1 - p) * (visitProb p G u * |U (G.next u true) - U (G.next u false)| *
          √(visitProb p G u * |U (G.next u true) - U (G.next u false)|))) else 0) fun u Z hZ hm => by
    have hs : IsStep (massAfter p G Z) U (visitProb p G u) p (Sum.inl u) (G.next u true) (G.next u false) :=
      ⟨hlaw Z hZ, hp, hp1, hm, hU u⟩
    split_ifs with hd
    · exact hs.energy_step_gain he hR0 hzR hη hη1 hd
    · exact sub_nonneg.2 (hs.energy_step_mono he hR0 hzR)
  have hfin : IsLaw (massAfter p G Finset.univ) U := hlaw _ (massAfter_nonneg hp hp1 G (by intro u; simp))
  have hvar : ∑ w, massAfter p G Finset.univ w * U w ^ 2 = 1 := by
    rw [massAfter_univ G fun w => U w ^ 2, hU.bitMean_final_sq, h0, hV]; norm_num
  have hstart : energy e R (massAfter p G ∅) U = ∫ x in (-R)..R, dens x (|x| + e) (sg x) := by
    have k1 : ∀ x, pot (massAfter p G ∅) U x = |x| := fun x => by
      rw [pot, sum_massAfter G ∅ fun w => |x - U w|, h0]; simp
    have k2 : ∀ x, slope (massAfter p G ∅) U x = sg x := fun x => by
      rw [slope, sum_massAfter G ∅ fun w => sg (x - U w), h0]; simp
    simp only [energy, k1, k2]
  have hpot : ∀ x, pot (massAfter p G Finset.univ) U x = finalPot p G U x := fun x =>
    massAfter_univ G fun w => |x - U w|
  have hend := hfin.energy_diff_le hvar he he1 hT₀ hT₀T hT hTR hzR
  simp only [hpot] at hend
  rw [hstart] at key
  exact key.trans hend

/-- The square root of `√κ`. Its third power is `gainMax`. -/
noncomputable def aStar : ℝ := √(√kappa)

theorem aStar_pos : 0 < aStar := Real.sqrt_pos.2 (Real.sqrt_pos.2 kappa_pos)

theorem aStar_sq : aStar ^ 2 = √kappa := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem aStar_cube : aStar ^ 3 = gainMax := by
  have h1 : (aStar ^ 3) ^ 4 = gainMax ^ 4 := by
    have e1 : (aStar ^ 3) ^ 4 = ((aStar ^ 2) ^ 2) ^ 3 := by ring
    have e2 : gainMax ^ 4 = (bZero ^ 4) ^ 3 / 9 ^ 4 := by rw [gainMax]; ring
    rw [e1, aStar_sq, Real.sq_sqrt kappa_pos.le, kappa_pow, e2, bZero_pow_four]; norm_num
  exact (pow_left_inj₀ (pow_pos aStar_pos 3).le gainMax_pos.le (by norm_num)).1 h1

/-- An inequality between means, used for the steps with a small difference. -/
theorem sq_le_cube {x k : ℝ} (hx : 0 ≤ x) (hk : 0 < k) : x ^ 2 ≤ 2 / (3 * k) * x ^ 3 + k ^ 2 / 3 := by
  have h : 0 ≤ (x - k) ^ 2 * (2 * x + k) := by positivity
  have e : 2 / (3 * k) * x ^ 3 + k ^ 2 / 3 - x ^ 2 = (x - k) ^ 2 * (2 * x + k) / (3 * k) := by field_simp; ring
  have : 0 ≤ (x - k) ^ 2 * (2 * x + k) / (3 * k) := by positivity
  linarith

/-- The factor of the loss for the distance from `uStar` on `[-T, T]`. -/
noncomputable def lossRate (T : ℝ) : ℝ := 2 / (3 * aStar) * (weight T / 2)

theorem lossRate_pos (T : ℝ) : 0 < lossRate T := by
  have := aStar_pos
  have := weight_pos T
  unfold lossRate; positivity

/-- The main estimate, with the loss for the distance from the potential of the uniform law. -/
theorem flow_le {δ T₀ : ℝ} (hδ : 0 < δ) (hT₀ : 0 ≤ T₀) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {p : ℝ} (_ : 0 < p) (_ : p < 1) (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ}
      (_ : Harmonic p G U) (_ : U G.root = 0)
      (_ : ∑ u, visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2 = 1)
      {σ : ℝ} (_ : 0 < σ) (_ : (G.size : ℝ) * (p * (1 - p)) ≤ σ ^ 3),
      ∑ u, visitProb p G u * (p * (1 - p)) * |U (G.next u true) - U (G.next u false)| ≤
        σ * (√kappa + δ - lossRate T₀ * distSq (finalPot p G U) T₀) + K := by
  have ha := aStar_pos
  have hg := gainMax_pos
  -- the parameters
  set δ' := 3 * aStar * δ / 2 with hδ'
  have hδ0 : 0 < δ' := by positivity
  set T := max (max T₀ 2) ((8 / δ') ^ 2) with hT
  have hT1 : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT2 : 2 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT3 : 8 / δ' ≤ √T := Real.le_sqrt_of_sq_le (le_max_right _ _)
  have hTs : 0 < √T := Real.sqrt_pos.2 (by linarith)
  have hT0 : 0 < T := by linarith
  set r := min 1 (δ' / (20 * T)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : 20 * T * r ≤ δ' := by
    have : r ≤ δ' / (20 * T) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set η := δ' / (6 * (gainMax + δ')) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 3 * η ≤ 1 / 2 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hη2 : 3 * η * (gainMax + δ') = δ' / 2 := by rw [hη]; field_simp; norm_num
  have err : 5 * T * √(r ^ 2) + 2 / √T ≤ δ' / 2 := by
    rw [Real.sqrt_sq hr0.le]
    have : 2 / √T ≤ δ' / 4 := by
      rw [div_le_iff₀ hTs]
      rw [div_le_iff₀ hδ0] at hT3
      linarith
    linarith
  have hw := weight_pos T₀
  refine ⟨1 / (η * r ^ 2), by positivity, ?_⟩
  intro n p hp hp1 G U hU h0 hV σ hσ hσS
  have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have key := sum_gain_le hp hp1 G hU h0 hV (pow_pos hr0 2) (pow_le_one₀ hr0.le hr1) hT₀ hT1 hT2 hη0.le
    (hη1.trans (by norm_num))
  set I := distSq (finalPot p G U) T₀ with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  set good : Fin G.size → ℝ := fun u => if |U (G.next u true) - U (G.next u false)| ≤ η * r ^ 2 then
        p * (1 - p) * (visitProb p G u * |U (G.next u true) - U (G.next u false)| *
          √(visitProb p G u * |U (G.next u true) - U (G.next u false)|)) else 0 with hgood
  have hsum : ∑ u, good u ≤ gainMax + δ' - weight T₀ / 2 * I := by
    have e1 : ∀ u, (if |U (G.next u true) - U (G.next u false)| ≤ η * r ^ 2 then
        (1 - 3 * η) * (p * (1 - p) * (visitProb p G u * |U (G.next u true) - U (G.next u false)| *
          √(visitProb p G u * |U (G.next u true) - U (G.next u false)|))) else 0) = (1 - 3 * η) * good u := fun u => by
      rw [hgood]; dsimp only; split_ifs <;> ring
    simp only [e1] at key
    rw [← Finset.mul_sum] at key
    have h1 : (1 - 3 * η) * ∑ u, good u ≤ (1 - 3 * η) * (gainMax + δ' - weight T₀ / 2 * I) := by
      have : 0 ≤ 3 * η * (weight T₀ / 2 * I) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  -- one node
  have hk : 0 < aStar / σ := by positivity
  have node : ∀ u, visitProb p G u * (p * (1 - p)) * |U (G.next u true) - U (G.next u false)| ≤
      2 / (3 * (aStar / σ)) * good u + p * (1 - p) * ((aStar / σ) ^ 2 / 3) +
        1 / (η * r ^ 2) * (visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2) := fun u => by
    have hP := visitProb_nonneg hp hp1 G u
    set d := |U (G.next u true) - U (G.next u false)| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    have hd2 : (U (G.next u true) - U (G.next u false)) ^ 2 = d ^ 2 := (sq_abs _).symm
    rw [hd2]
    have hbad : 0 ≤ 1 / (η * r ^ 2) * (visitProb p G u * (p * (1 - p)) * d ^ 2) := by positivity
    rw [hgood]
    dsimp only
    split_ifs with h
    · have hx := Real.sqrt_nonneg (visitProb p G u * d)
      have hx2 : √(visitProb p G u * d) ^ 2 = visitProb p G u * d := Real.sq_sqrt (by positivity)
      have k1 := mul_le_mul_of_nonneg_left (sq_le_cube hx hk) hs.le
      have k2 : √(visitProb p G u * d) ^ 3 = visitProb p G u * d * √(visitProb p G u * d) := by
        rw [pow_succ, hx2]
      rw [hx2, k2] at k1
      linarith
    · have k1 : η * r ^ 2 ≤ d := (not_le.1 h).le
      have k2 : visitProb p G u * (p * (1 - p)) * d ≤ 1 / (η * r ^ 2) * (visitProb p G u * (p * (1 - p)) * d ^ 2) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        have : 0 ≤ visitProb p G u * (p * (1 - p)) * d := by positivity
        nlinarith
      have : 0 ≤ p * (1 - p) * ((aStar / σ) ^ 2 / 3) := by positivity
      linarith
  have total := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => node u
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum (f := fun u => visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) ^ 2), hV,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have t1 : (G.size : ℝ) * (p * (1 - p) * ((aStar / σ) ^ 2 / 3)) ≤ σ * (aStar ^ 2 / 3) := by
    have k1 := mul_le_mul_of_nonneg_right hσS (show 0 ≤ (aStar / σ) ^ 2 / 3 by positivity)
    have k2 : σ ^ 3 * ((aStar / σ) ^ 2 / 3) = σ * (aStar ^ 2 / 3) := by field_simp
    linarith
  have t2 : 2 / (3 * (aStar / σ)) * ∑ u, good u ≤ σ * (2 / (3 * aStar) * (gainMax + δ' - weight T₀ / 2 * I)) := by
    have k1 : 2 / (3 * (aStar / σ)) = σ * (2 / (3 * aStar)) := by field_simp
    rw [k1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hσ.le
  have t3 : 2 / (3 * aStar) * (gainMax + δ' - weight T₀ / 2 * I) + aStar ^ 2 / 3 =
      √kappa + δ - lossRate T₀ * I := by
    rw [lossRate, ← aStar_cube, ← aStar_sq, hδ']; field_simp; ring
  rw [← t3]
  linarith

/-- The scale of the exchange law in terms of `(S s²)^(1/3)`. -/
theorem exchangeScale_eq {p w : ℝ} (hp : 0 < p) (hp1 : p < 1) (S : ℕ) :
    exchangeScale p w S = w ^ 2 * (((S : ℝ) * (p * (1 - p))) ^ ((1 : ℝ) / 3)) ^ 2 := by
  have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hr : 0 < √(p * (1 - p)) := Real.sqrt_pos.2 hs
  have hr2 : √(p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hs.le
  rw [exchangeScale, mul_assoc]
  congr 1
  refine (pow_left_inj₀ (by positivity) (by positivity) three_ne_zero).1 ?_
  rw [mul_pow, rpow_two_thirds_pow (by positivity), ← pow_mul, mul_comm 2 3, pow_mul, rpow_third_pow (by positivity),
    div_pow, hr2]
  field_simp

/-- The main estimate for a prediction. -/
theorem sqrt_explainedVar_le {δ T₀ : ℝ} (hδ : 0 < δ) (hT₀ : 0 ≤ T₀) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n S : ℕ} {p w : ℝ} (_ : 0 < p) (_ : p < 1) (_ : 0 < w) (_ : 1 ≤ S) (G : DecisionGraph n) (_ : G.size ≤ S)
      (_ : 0 < explainedVar p G (bitSum p w)),
      √(explainedVar p G (bitSum p w)) ≤ w * (((S : ℝ) * (p * (1 - p))) ^ ((1 : ℝ) / 3) * (√kappa + δ -
        lossRate T₀ * distSq (fun x => bitMean p fun y =>
          |x - prediction p G (bitSum p w) y / √(explainedVar p G (bitSum p w))|) T₀) + K) := by
  obtain ⟨K, hK, h⟩ := flow_le hδ hT₀
  refine ⟨K, hK, ?_⟩
  intro n S p w hp hp1 hw hS G hG hV
  obtain ⟨U, hU, h0, h1, h2, h3⟩ := exists_labels hp hp1 G (bitSum p w) (bitMean_bitSum w) hV
  have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have h4 := h hp hp1 G hU h0 h2 (σ := ((S : ℝ) * (p * (1 - p))) ^ ((1 : ℝ) / 3)) (by positivity) (by
    rw [rpow_third_pow (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hs.le)
  have h5 : finalPot p G U = fun x => bitMean p fun y =>
      |x - prediction p G (bitSum p w) y / √(explainedVar p G (bitSum p w))| := by
    funext x; simp only [finalPot, h1]
  rw [h5] at h4
  rw [bitMean_bitSum_mul_final G hU] at h3
  refine h3.symm.le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ h4) hw.le)
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (visitProb_nonneg hp hp1 G u) hs.le)

theorem distSq_nonneg (u : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ distSq u T :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _

/-- **Theorem 1(a).** The upper bound, uniform in the number `n` of features, the bias `p` and the weight `w`. The number
`M` depends only on `δ`. -/
theorem upper_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ (n S : ℕ) (p w : ℝ), 0 < p → p < 1 → 0 < w → 1 ≤ S → M ≤ S * (p * (1 - p)) →
      optEV p (bitSum (n := n) p w) S ≤ (1 + δ) * kappa * exchangeScale p w S := by
  have hk := kappa_pos
  have hq : 0 < √kappa := Real.sqrt_pos.2 hk
  have h1 : 1 < √(1 + δ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  set ε := √kappa * (√(1 + δ) - 1) / 2 with hε
  have hε0 : 0 < ε := div_pos (mul_pos hq (by linarith)) two_pos
  obtain ⟨K, hK, h⟩ := sqrt_explainedVar_le hε0 le_rfl
  refine ⟨(K / ε) ^ 3, ?_⟩
  intro n S p w hp hp1 hw hS hM
  obtain ⟨⟨G, hG, hGV⟩, -⟩ := optimum_attained n p (bitSum p w) S
  rw [← hGV]
  have hs : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hsc := exchangeScale_pos hp hp1 hw hS
  rcases (explainedVar_nonneg hp hp1 G (bitSum p w)).eq_or_lt with h0 | hV
  · rw [← h0]; positivity
  have h2 := h hp hp1 hw hS G hG hV
  set σ := ((S : ℝ) * (p * (1 - p))) ^ ((1 : ℝ) / 3) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ3 : σ ^ 3 = S * (p * (1 - p)) := rpow_third_pow (by positivity)
  have h3 : K / ε ≤ σ := le_of_pow_le_pow_left₀ three_ne_zero hσ0.le (by rw [hσ3]; exact hM)
  rw [div_le_iff₀ hε0] at h3
  have h4 : √(explainedVar p G (bitSum p w)) ≤ w * σ * (√kappa * √(1 + δ)) := by
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    have k1 : 0 ≤ σ * (lossRate 0 * distSq (fun x => bitMean p fun y =>
          |x - prediction p G (bitSum p w) y / √(explainedVar p G (bitSum p w))|) 0) :=
      mul_nonneg hσ0.le (mul_nonneg (lossRate_pos 0).le (distSq_nonneg _ le_rfl))
    have k2 : √kappa * √(1 + δ) = √kappa + 2 * ε := by rw [hε]; ring
    rw [k2]
    nlinarith
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rw [Real.sq_sqrt hV.le] at h5
  refine h5.trans (le_of_eq ?_)
  rw [exchangeScale_eq hp hp1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by linarith)]
  ring

end SharpLawExactWorthNodeDecision
