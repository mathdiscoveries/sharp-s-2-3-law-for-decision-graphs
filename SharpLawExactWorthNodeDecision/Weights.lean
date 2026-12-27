/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Limits
public import Mathlib.Data.Fintype.Fin

/-!
# Fair signs with arbitrary weights

For positive nonincreasing weights and all `S ≥ S₁(δ)`, `arbitrary_weights_bound` compares the best graph for
`∑ w_i ξ_i` with the `⌈S^(2/3)⌉` heaviest terms. `arbitrary_weights_constant` shows that a constant below `c*` cannot
replace `1 + c*` there.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Filter Topology

variable {n : ℕ} {p : ℝ}

/-- The Cauchy–Schwarz inequality for the expectation. -/
theorem bitMean_mul_sq_le (hp : 0 < p) (hp1 : p < 1) (h k : (Fin n → Bool) → ℝ) :
    bitMean p (fun x => h x * k x) ^ 2 ≤ bitMean p (fun x => h x ^ 2) * bitMean p fun x => k x ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(bitProb p x) * h x) fun x => √(bitProb p x) * k x
  have h0 : ∀ x : Fin n → Bool, √(bitProb p x) ^ 2 = bitProb p x := fun x => Real.sq_sqrt (bitProb_pos hp hp1 x).le
  have e : ∀ x, √(bitProb p x) * h x * (√(bitProb p x) * k x) = bitProb p x * (h x * k x) := fun x => by
    rw [← h0 x, Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  simp only [e, mul_pow, h0] at cs
  exact cs

/-- The sign of the bit `i`. -/
def signBit (i : Fin n) (x : Fin n → Bool) : ℝ := if x i then 1 else -1

theorem signBit_eq (i : Fin n) (x : Fin n → Bool) : signBit i x = 2 * ((if x i then 1 else 0) - 1 / 2) := by
  rw [signBit]; split_ifs <;> norm_num

theorem bitMean_signBit_mul (i j : Fin n) :
    bitMean (1 / 2) (fun x => signBit i x * signBit j x) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    have : (fun x : Fin n → Bool => signBit i x * signBit i x) = fun _ => 1 := by
      funext x; rw [signBit]; split_ifs <;> norm_num
    rw [this, bitMean_const]
  · have := bitMean_bit (p := 1 / 2) i 1 (-1) (signBit j) fun x b => by
      rw [signBit, signBit, Function.update_of_ne (Ne.symm h)]
    simp only [signBit] at this ⊢
    rw [this]; norm_num

theorem bitMean_signSum (w : Fin n → ℝ) : bitMean (1 / 2) (signSum w) = 0 := by
  have : signSum w = fun x => ∑ i, w i * signBit i x := rfl
  rw [this, bitMean_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (fun x : Fin n → Bool => w i * signBit i x) =
      fun x => (w i * 2) * ((if x i then 1 else 0) - 1 / 2) := by
    funext x; rw [signBit_eq]; ring
  rw [h, bitMean_mul_left, bitMean_centred, mul_zero]

theorem bitMean_signSum_sq (c : Fin n → ℝ) : bitMean (1 / 2) (fun x => signSum c x ^ 2) = ∑ i, c i ^ 2 := by
  have h : ∀ x : Fin n → Bool, signSum c x ^ 2 = ∑ i, ∑ j, c i * c j * (signBit i x * signBit j x) := fun x => by
    rw [sq, signSum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [signBit, signBit]; ring
  simp only [h, bitMean_sum, bitMean_mul_left, bitMean_signBit_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-- The covariance of the target function with a label, by the correlations with the single signs. -/
theorem sum_mul_corr (c : Fin n → ℝ) (L : (Fin n → Bool) → ℝ) :
    bitMean (1 / 2) (fun x => signSum c x * L x) = ∑ i, c i * bitMean (1 / 2) fun x => signBit i x * L x := by
  have h : ∀ x : Fin n → Bool, signSum c x * L x = ∑ i, c i * (signBit i x * L x) := fun x => by
    rw [signSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [signBit]; ring
  simp only [h, bitMean_sum, bitMean_mul_left]

/-- The absolute values of the correlations of the labels with the signs add up to at most twice the sum that `flow_le`
bounds. -/
theorem sum_abs_corr_le (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ} (hU : Harmonic (1 / 2) G U) :
    ∑ i, |bitMean (1 / 2) fun x => signBit i x * U (G.final x)| ≤
      2 * ∑ u, visitProb (1 / 2) G u * (1 / 2 * (1 - 1 / 2)) * |U (G.next u true) - U (G.next u false)| := by
  have h1 : ∀ i, |bitMean (1 / 2) fun x => signBit i x * U (G.final x)| ≤ ∑ u, if G.feature u = i then
      2 * (visitProb (1 / 2) G u * (1 / 2 * (1 - 1 / 2)) * |U (G.next u true) - U (G.next u false)|) else 0 := fun i => by
    have e : (fun x : Fin n → Bool => signBit i x * U (G.final x)) =
        fun x => 2 * (((if x i then 1 else 0) - 1 / 2) * U (G.final x)) := by
      funext x; rw [signBit_eq]; ring
    rw [e, bitMean_mul_left, bitMean_centred_final G hU, abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) two_pos.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (visitProb_nonneg (by norm_num) (by norm_num) G u) (by norm_num))]
    · simp
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]; simp)

theorem linearWorth_nonneg (w : Fin n → ℝ) (d : ℕ) : 0 ≤ linearWorth w d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The weight after the first `d` weights, or zero if there is none, is a threshold between them and the others. -/
theorem exists_threshold {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hw' : Antitone w) (d : ℕ) :
    ∃ θ, 0 ≤ θ ∧ (∀ i : Fin n, i.val < d → θ ≤ w i) ∧ (∀ i : Fin n, ¬ i.val < d → w i ≤ θ) ∧
      ∑ i : Fin n with i.val < d, (w i - θ) ^ 2 + d * θ ^ 2 ≤ linearWorth w d := by
  have main : ∀ θ, 0 ≤ θ → (∀ i : Fin n, i.val < d → θ ≤ w i) → d * θ ^ 2 = ∑ i : Fin n with i.val < d, θ ^ 2 →
      ∑ i : Fin n with i.val < d, (w i - θ) ^ 2 + d * θ ^ 2 ≤ linearWorth w d := fun θ h0 h1 h2 => by
    rw [h2, ← Finset.sum_add_distrib, linearWorth]
    refine Finset.sum_le_sum fun i hi => ?_
    have := h1 i (Finset.mem_filter.1 hi).2
    nlinarith
  by_cases hd : d < n
  · have h1 : ∀ i : Fin n, i.val < d → w ⟨d, hd⟩ ≤ w i := fun i hi => hw' (Fin.le_def.2 hi.le)
    refine ⟨w ⟨d, hd⟩, (hw _).le, h1, fun i hi => hw' (Fin.le_def.2 (not_lt.1 hi)), main _ (hw _).le h1 ?_⟩
    rw [Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hd.le, nsmul_eq_mul]
  · exact ⟨0, le_rfl, fun i _ => (hw i).le, fun i hi => absurd (i.2.trans_le (not_lt.1 hd)) hi,
      main 0 le_rfl (fun i _ => (hw i).le) (by simp)⟩

/-- The weights are split at the threshold `θ`: the parts of the weights up to `θ` contribute at most `θ β` together, where
`β` bounds the sum of the absolute values of the correlations with the signs. -/
theorem sum_le_of_threshold {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (L : (Fin n → Bool) → ℝ) (hL : bitMean (1 / 2) (fun x => L x ^ 2) = 1)
    {θ β : ℝ} {d : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : ∀ i : Fin n, i.val < d → θ ≤ w i) (hθ2 : ∀ i : Fin n, ¬ i.val < d → w i ≤ θ)
    (hB : ∑ i, |bitMean (1 / 2) fun x => signBit i x * L x| ≤ β) :
    bitMean (1 / 2) (fun x => signSum w x * L x) ≤ √(∑ i : Fin n with i.val < d, (w i - θ) ^ 2) + θ * β := by
  rw [sum_mul_corr]
  have cs := fun c => bitMean_mul_sq_le (n := n) (p := 1 / 2) (by norm_num) (by norm_num) (signSum c) L
  simp only [bitMean_signSum_sq, hL, mul_one, sum_mul_corr] at cs
  obtain ⟨b, hb⟩ : ∃ b : Fin n → ℝ, ∀ i, bitMean (1 / 2) (fun x => signBit i x * L x) = b i := ⟨_, fun _ => rfl⟩
  simp only [hb] at cs hB ⊢
  have hcN : ∑ i : Fin n, (if i.val < d then (w i - θ) * sg (b i) else 0) ^ 2 =
      ∑ i : Fin n with i.val < d, (w i - θ) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_pow, sg_sq, mul_one]
    · norm_num
  have hX := cs fun i => if i.val < d then (w i - θ) * sg (b i) else 0
  rw [hcN] at hX
  have hsum : ∑ i, w i * b i ≤
      ∑ i : Fin n, (if i.val < d then (w i - θ) * sg (b i) else 0) * b i + θ * ∑ i, |b i| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 := le_abs_self (b i)
    have a2 := abs_nonneg (b i)
    split_ifs with hi
    · rw [mul_assoc, sg_mul_self]
      have a4 := mul_le_mul_of_nonneg_left a1 (hθ0.trans (hθ1 i hi))
      linarith
    · have a3 := mul_le_mul_of_nonneg_right (hθ2 i hi) a2
      have a4 : w i * b i ≤ θ * |b i| := (mul_le_mul_of_nonneg_left a1 (hw i).le).trans a3
      linarith
  exact hsum.trans (add_le_add (Real.le_sqrt_of_sq_le hX) (mul_le_mul_of_nonneg_left hB hθ0))

/-- The two parts of the split bound, combined. -/
theorem split_sq_le {c η N θ β s d W : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hN : 0 ≤ N) (hβ : β ^ 2 = c * s * (1 + η))
    (hs : s ≤ d) (hW : N + d * θ ^ 2 ≤ W) : (√N + θ * β) ^ 2 ≤ (1 + c) * (1 + η) * W := by
  have h7 : c * (√N + θ * β) ^ 2 ≤ (1 + c) * (c * N + (θ * β) ^ 2) := by
    have a1 := sq_nonneg (c * √N - θ * β)
    have a2 := Real.sq_sqrt hN
    linear_combination a1 + (1 + c) * c * a2
  have h8 : (θ * β) ^ 2 ≤ c * ((1 + η) * (d * θ ^ 2)) := by
    rw [mul_pow, hβ]
    have a2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ θ ^ 2 * c * (1 + η) by positivity)
    linarith
  have a1 : c * N + (θ * β) ^ 2 ≤ c * ((1 + η) * W) := by
    have b1 := mul_le_mul_of_nonneg_left hW (show 0 ≤ c * (1 + η) by positivity)
    have b2 : 0 ≤ c * η * N := by positivity
    linarith
  have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 + c by positivity)
  refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc
  linarith

/-- **Corollary 4.** For every `δ > 0` there is a number `S₁`, which depends only on `δ`, such that for all `S ≥ S₁`, all
`n` and all positive nonincreasing weights of `n` fair signs an optimal graph with at most `S` internal nodes explains at
most `1 + c* + δ` times the variance of the `min(n, ⌈S^(2/3)⌉)` heaviest terms. -/
theorem arbitrary_weights_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ S₁ : ℕ, ∀ (S n : ℕ) (w : Fin n → ℝ), S₁ ≤ S → (∀ i, 0 < w i) → Antitone w →
      optEV (1 / 2) (signSum w) S ≤ (1 + cStar + δ) * linearWorth w ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
  have hc := cStar_pos
  have hk := kappa_pos
  have hq : 0 < √kappa := Real.sqrt_pos.2 hk
  set η := δ / (1 + cStar) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : (1 + cStar) * (1 + η) = 1 + cStar + δ := by rw [hη]; field_simp
  have h1 : 1 < √(1 + η) := by rw [Real.lt_sqrt zero_le_one]; linarith
  set ε := √kappa * (√(1 + η) - 1) / 2 with hε
  have hε0 : 0 < ε := div_pos (mul_pos hq (by linarith)) two_pos
  obtain ⟨K, hK, h⟩ := flow_le hε0 le_rfl
  refine ⟨⌈4 * (K / ε) ^ 3⌉₊ + 1, ?_⟩
  intro S n w hS hw hw'
  have hS1 : 1 ≤ S := by omega
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS1
  have hS2 : 4 * (K / ε) ^ 3 ≤ S := Nat.ceil_le.1 (by omega)
  obtain ⟨⟨G, hG, hGV⟩, -⟩ := optimum_attained n (1 / 2) (signSum w) S
  rw [← hGV]
  set d := ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ with hd
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 : ℝ) / 2 < 1 := by norm_num
  rcases (explainedVar_nonneg hhalf hhalf1 G (signSum w)).eq_or_lt with h0 | hV
  · rw [← h0]; exact mul_nonneg (by positivity) (linearWorth_nonneg _ _)
  obtain ⟨U, hU, hr, -, h2, h3⟩ := exists_labels hhalf hhalf1 G (signSum w) (bitMean_signSum w) hV
  set σ := ((S : ℝ) * (1 / 2 * (1 - 1 / 2))) ^ ((1 : ℝ) / 3) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have hσ3 : σ ^ 3 = S * (1 / 2 * (1 - 1 / 2)) := rpow_third_pow (by positivity)
  have h4 := h hhalf hhalf1 G hU hr h2 hσ0 (by
    rw [hσ3]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by norm_num))
  have h5 : K / ε ≤ σ := le_of_pow_le_pow_left₀ three_ne_zero hσ0.le (by rw [hσ3]; linarith)
  rw [div_le_iff₀ hε0] at h5
  have k1 : 0 ≤ σ * (lossRate 0 * distSq (finalPot (1 / 2) G U) 0) :=
    mul_nonneg hσ0.le (mul_nonneg (lossRate_pos 0).le (distSq_nonneg _ le_rfl))
  -- the correlations of the labels with the signs
  have k2 : √kappa * √(1 + η) = √kappa + 2 * ε := by rw [hε]; ring
  have hB : ∑ i, |bitMean (1 / 2) fun x => signBit i x * U (G.final x)| ≤ 2 * σ * (√kappa * √(1 + η)) := by
    have := sum_abs_corr_le G hU
    rw [k2]
    linarith
  have hβ2 : (2 * σ * (√kappa * √(1 + η))) ^ 2 = cStar * (S : ℝ) ^ ((2 : ℝ) / 3) * (1 + η) := by
    have e1 := exchangeScale_eq (w := 2) hhalf hhalf1 S
    rw [exchangeScale_half, ← hσ] at e1
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by linarith), ← e1, cStar_eq]; ring
  have hL : bitMean (1 / 2) (fun x => U (G.final x) ^ 2) = 1 := by
    rw [hU.bitMean_final_sq, hr, h2]; norm_num
  -- the threshold
  obtain ⟨θ, hθ0, hθ1, hθ2, hθ3⟩ := exists_threshold hw hw' d
  have hsum := sum_le_of_threshold hw (fun x => U (G.final x)) hL hθ0 hθ1 hθ2 hB
  rw [h3] at hsum
  have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
  rw [Real.sq_sqrt hV.le] at h6
  rw [← hη1]
  exact h6.trans (split_sq_le hc hη0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _) hβ2 (Nat.le_ceil _) hθ3)

/-- **The constant in Corollary 4.** The statement of `arbitrary_weights_bound` becomes false when `1 + c*` is replaced by
a constant `C < c*`. -/
theorem arbitrary_weights_constant (C : ℝ) (hC : C < cStar) :
    ¬ ∀ δ : ℝ, 0 < δ → ∃ S₁ : ℕ, ∀ (S n : ℕ) (w : Fin n → ℝ), S₁ ≤ S → (∀ i, 0 < w i) → Antitone w →
      optEV (1 / 2) (signSum w) S ≤ (C + δ) * linearWorth w ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
  intro h
  obtain ⟨S₁, hS₁⟩ := h ((cStar - C) / 2) (by linarith)
  set C' := max (C + (cStar - C) / 2) 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hC1 : C' < cStar := max_lt (by linarith) cStar_pos
  have hpow : Tendsto (fun S : ℕ => (S : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 := (fair_sign_limit (fun S => S) fun _ => le_rfl).1
  have h2 : Tendsto (fun S : ℕ => C' * (1 + ((S : ℝ) ^ ((2 : ℝ) / 3))⁻¹)) atTop (𝓝 (C' * (1 + 0))) :=
    (hpow.inv_tendsto_atTop.const_add 1).const_mul C'
  rw [add_zero, mul_one] at h2
  refine absurd (le_of_tendsto_of_tendsto h1 h2 ?_) (not_le.2 hC1)
  filter_upwards [eventually_ge_atTop S₁, hpow.eventually_gt_atTop 0] with S hS hS0
  have h3 := hS₁ S S (fun _ => 1) hS (fun _ => one_pos) fun _ _ _ => le_rfl
  have h4 : linearWorth (fun _ : Fin S => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ ≤ (S : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
    have a1 : linearWorth (fun _ : Fin S => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ ≤ (⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) := by
      rw [linearWorth]
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Fin.card_filter_val_lt]
      exact_mod_cast min_le_right _ _
    exact a1.trans (Nat.ceil_lt_add_one hS0.le).le
  have h5 := linearWorth_nonneg (fun _ : Fin S => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊
  rw [div_le_iff₀ hS0]
  calc _ ≤ C' * linearWorth (fun _ : Fin S => 1) ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ :=
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h5)
    _ ≤ C' * ((S : ℝ) ^ ((2 : ℝ) / 3) + 1) := mul_le_mul_of_nonneg_left h4 hC0
    _ = _ := by field_simp

end SharpLawExactWorthNodeDecision
