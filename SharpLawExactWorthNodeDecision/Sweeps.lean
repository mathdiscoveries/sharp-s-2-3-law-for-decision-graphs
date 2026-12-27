/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Plays

/-!
# Raising a parabola by sweeps

For a set `Q` of pairs, `Known Q x a` says that the convex hull of `Q` has a point `(x, a')` with `a' ≥ a`. The lemma
`raise_parabola` is the quantitative heart of the lower bound. Let `0 < p < 1`, `B ≥ 0` and `a, b, σ, D > 0`, and let
`h = (1 - p) D (2 c - B D - 2 σ)` be positive. If `Relaxed p c m Q` holds and the parabola `A - B x²` is known at every `x`,
then a round of sweeps with the one jump size `D` gives `N` and `Q'` with `Relaxed p c (m + N) Q'` such that the parabola
`A + a - λ - (B + b) x²` is known for `Q'` at every `x`, where the loss is `λ = h + B (p D)²/4`. The number `N` of added
nodes is bounded explicitly, in terms of any `ρ ≥ 0` with `a ≤ b ρ²`.

The sweep number `t` puts its nodes at the points `i p D - t q D` with an integer `i`, from low to high, where `q = 1 - p`.
The edges of the node at `y` lead to the points `y + q D` of the sweep `t - 1` and `y - p D` of the same sweep. These sweeps
are those of Lemma 9 of the written proof in reverse order.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators

/-- Some point `(x, a')` with `a' ≥ a` lies in the convex hull of `Q`. -/
def Known (Q : Set (ℝ × ℝ)) (x a : ℝ) : Prop := ∃ a', a ≤ a' ∧ (x, a') ∈ convexHull ℝ Q

theorem Known.mono {Q Q' : Set (ℝ × ℝ)} (h : Q ⊆ Q') {x a a₁ : ℝ} (ha : a₁ ≤ a) (hk : Known Q x a) : Known Q' x a₁ := by
  obtain ⟨a', h1, h2⟩ := hk
  exact ⟨a', ha.trans h1, convexHull_mono h h2⟩

theorem Known.le {Q : Set (ℝ × ℝ)} {x a a₁ : ℝ} (hk : Known Q x a) (ha : a₁ ≤ a) : Known Q x a₁ :=
  hk.mono subset_rfl ha

/-- Interpolation costs no node. -/
theorem Known.interpolate {Q : Set (ℝ × ℝ)} {x₁ x₂ a₁ a₂ θ : ℝ} (h1 : Known Q x₁ a₁) (h2 : Known Q x₂ a₂) (h0 : 0 ≤ θ)
    (h0' : θ ≤ 1) : Known Q (θ * x₁ + (1 - θ) * x₂) (θ * a₁ + (1 - θ) * a₂) := by
  obtain ⟨b₁, hb1, hm1⟩ := h1
  obtain ⟨b₂, hb2, hm2⟩ := h2
  refine ⟨θ * b₁ + (1 - θ) * b₂, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hb1 h0
    have := mul_le_mul_of_nonneg_left hb2 (sub_nonneg.2 h0')
    linarith
  · have := convex_convexHull ℝ Q hm1 hm2 h0 (sub_nonneg.2 h0') (by ring)
    simpa using this

/-- One node at `y` with the jump size `D`. -/
theorem known_node {p c : ℝ} (hp : 0 < p) (hp1 : p < 1) {m : ℕ} {Q : Set (ℝ × ℝ)} (hQ : Relaxed p c m Q) {y D a₁ a₀ : ℝ}
    (h1 : Known Q (y + (1 - p) * D) a₁) (h0 : Known Q (y - p * D) a₀) :
    ∃ Q', Relaxed p c (m + 1) Q' ∧ Q ⊆ Q' ∧ Known Q' y (p * a₁ + (1 - p) * a₀ + 2 * c * (p * (1 - p)) * D) := by
  obtain ⟨b₁, hb1, hm1⟩ := h1
  obtain ⟨b₀, hb0, hm0⟩ := h0
  refine ⟨_, hQ.node hm1 hm0, Set.subset_insert _ _, p * b₁ + (1 - p) * b₀ + 2 * c * (p * (1 - p)) * D, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hb1 hp.le
    have := mul_le_mul_of_nonneg_left hb0 (sub_nonneg.2 hp1.le)
    linarith
  · refine subset_convexHull ℝ _ (Or.inl ?_)
    simp only [mix, Prod.mk.injEq]
    constructor <;> ring

/-! ## The excess over the parabola -/

/-- The half-width of the sweep `t`. -/
def halfWidth (a b h : ℝ) (t : ℕ) : ℝ := √((a - t * h) / b)

/-- The excess after `t` sweeps, for `σ, h > 0`: the ramp `σ (R + W - |x|)`, where `R = halfWidth a b h t`, cut off below at
`0` and above at `t h`. It is `0` for `|x| ≥ R + W`, and if `σ W ≥ t h`, it is `t h` for `|x| ≤ R`. -/
def excess (a b h σ W : ℝ) (t : ℕ) (x : ℝ) : ℝ := max 0 (min (t * h) (σ * (halfWidth a b h t + W - |x|)))

theorem halfWidth_succ_le {a b h : ℝ} (hb : 0 < b) (hh : 0 < h) (t : ℕ) :
    halfWidth a b h (t + 1) ≤ halfWidth a b h t := by
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hb.le)
  push_cast; linarith

theorem excess_nonneg (a b h σ W : ℝ) (t : ℕ) (x : ℝ) : 0 ≤ excess a b h σ W t x := le_max_left _ _

theorem excess_zero {a b h σ W : ℝ} (x : ℝ) : excess a b h σ W 0 x = 0 := by
  rw [excess, Nat.cast_zero, zero_mul]
  exact max_eq_left (min_le_left _ _)

theorem excess_eq_zero {a b h σ W : ℝ} (hσ : 0 < σ) {t : ℕ} {x : ℝ} (hx : halfWidth a b h t + W ≤ |x|) :
    excess a b h σ W t x = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hσ.le (by linarith)))

theorem excess_lipschitz {a b h σ W : ℝ} (hσ : 0 < σ) (t : ℕ) (x y : ℝ) :
    excess a b h σ W t x - σ * |x - y| ≤ excess a b h σ W t y := by
  have h1 : |y| ≤ |x| + |x - y| := by
    have := abs_sub_abs_le_abs_sub y x; rw [abs_sub_comm y x] at this; linarith
  have h2 : 0 ≤ σ * |x - y| := by positivity
  have h3 : σ * |y| ≤ σ * |x| + σ * |x - y| := by nlinarith
  rw [excess, excess, sub_le_iff_le_add]
  refine max_le (by linarith [le_max_left 0 (min (t * h) (σ * (halfWidth a b h t + W - |y|)))]) ?_
  rw [← sub_le_iff_le_add]
  refine le_max_of_le_right (le_min ?_ ?_)
  · linarith [min_le_left (t * h) (σ * (halfWidth a b h t + W - |x|))]
  · have := min_le_right (t * h) (σ * (halfWidth a b h t + W - |x|))
    nlinarith

theorem excess_succ_le {a b h σ W : ℝ} (hb : 0 < b) (hh : 0 < h) (hσ : 0 < σ) (t : ℕ) (x : ℝ) :
    excess a b h σ W (t + 1) x - h ≤ excess a b h σ W t x := by
  rw [excess, excess, sub_le_iff_le_add]
  refine max_le (by linarith [le_max_left 0 (min (t * h) (σ * (halfWidth a b h t + W - |x|)))]) ?_
  rw [← sub_le_iff_le_add]
  refine le_max_of_le_right (le_min ?_ ?_)
  · have := min_le_left (((t + 1 : ℕ) : ℝ) * h) (σ * (halfWidth a b h (t + 1) + W - |x|))
    push_cast at this ⊢; linarith
  · have h1 := min_le_right (((t + 1 : ℕ) : ℝ) * h) (σ * (halfWidth a b h (t + 1) + W - |x|))
    have h2 := mul_le_mul_of_nonneg_left (halfWidth_succ_le (a := a) hb hh t) hσ.le
    nlinarith

/-! ## Sweeps -/

/-- One sweep. The nodes are added from low to high; below the first and above the last one the excess is 0. -/
theorem sweep {p c : ℝ} (hp : 0 < p) (hp1 : p < 1) {A B a b h σ W D : ℝ} (hb : 0 < b) (hh : 0 < h) (hσ : 0 < σ)
    (hW : 0 ≤ W) (hD : 0 < D) (hph : h = (1 - p) * D * (2 * c - B * D - 2 * σ)) (t : ℕ) {m : ℕ} {Q : Set (ℝ × ℝ)}
    (hQ : Relaxed p c m Q) (hbase : ∀ x, Known Q x (A - B * x ^ 2))
    (hprev : ∀ i : ℤ, Known Q (i * (p * D) - t * ((1 - p) * D))
      (A - B * (i * (p * D) - t * ((1 - p) * D)) ^ 2 + excess a b h σ W t (i * (p * D) - t * ((1 - p) * D)))) :
    ∃ (N : ℕ) (Q' : Set (ℝ × ℝ)), Relaxed p c (m + N) Q' ∧ Q ⊆ Q' ∧
      (N : ℝ) ≤ 2 * (halfWidth a b h (t + 1) + W) / (p * D) + 2 ∧
      ∀ i : ℤ, Known Q' (i * (p * D) - (t + 1 : ℕ) * ((1 - p) * D))
        (A - B * (i * (p * D) - (t + 1 : ℕ) * ((1 - p) * D)) ^ 2 +
          excess a b h σ W (t + 1) (i * (p * D) - (t + 1 : ℕ) * ((1 - p) * D))) := by
  have hd : 0 < p * D := mul_pos hp hD
  set R := halfWidth a b h (t + 1) + W with hR
  have hR0 : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) hW
  set y : ℤ → ℝ := fun i => i * (p * D) - (t + 1 : ℕ) * ((1 - p) * D) with hy
  set i₀ : ℤ := ⌊(-R + (t + 1 : ℕ) * ((1 - p) * D)) / (p * D)⌋ with hi₀
  have hlow : ∀ i : ℤ, i ≤ i₀ → y i ≤ -R := by
    intro i hi
    have h1 : (i : ℝ) ≤ (-R + (t + 1 : ℕ) * ((1 - p) * D)) / (p * D) := (Int.cast_le.2 hi).trans (Int.floor_le _)
    rw [le_div_iff₀ hd] at h1
    simp only [hy]; linarith
  have hhigh : ∀ i : ℤ, i₀ + 1 + ⌈2 * R / (p * D)⌉₊ ≤ i → R ≤ y i := by
    intro i hi
    have h1 : (-R + (t + 1 : ℕ) * ((1 - p) * D)) / (p * D) < i₀ + 1 := Int.lt_floor_add_one _
    have h2 := Nat.le_ceil (2 * R / (p * D))
    have h3 : (i₀ : ℝ) + 1 + (⌈2 * R / (p * D)⌉₊ : ℝ) ≤ i := by exact_mod_cast hi
    rw [div_lt_iff₀ hd] at h1
    rw [div_le_iff₀ hd] at h2
    have h4 := mul_le_mul_of_nonneg_right h3 hd.le
    simp only [hy]; nlinarith
  have key : ∀ j : ℕ, ∃ Q', Relaxed p c (m + j) Q' ∧ Q ⊆ Q' ∧
      ∀ i : ℤ, i ≤ i₀ + j → Known Q' (y i) (A - B * y i ^ 2 + excess a b h σ W (t + 1) (y i)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨Q, hQ, subset_rfl, fun i hi => ?_⟩
      have h1 := hlow i (by simpa using hi)
      rw [excess_eq_zero hσ (by rw [abs_of_nonpos (by linarith)]; linarith), add_zero]
      exact hbase _
    | succ j ih =>
      obtain ⟨Q₁, hQ1, hsub, hk⟩ := ih
      set i := i₀ + (j + 1 : ℕ) with hi
      have hup := (hprev i).mono hsub le_rfl
      have hdown := hk (i - 1) (by rw [hi]; push_cast; omega)
      have e1 : (i : ℝ) * (p * D) - t * ((1 - p) * D) = y i + (1 - p) * D := by simp only [hy]; push_cast; ring
      have e2 : y (i - 1) = y i - p * D := by simp only [hy]; push_cast; ring
      rw [e1] at hup
      rw [e2] at hdown
      obtain ⟨Q₂, hQ2, hsub2, hk2⟩ := known_node hp hp1 hQ1 hup hdown
      refine ⟨Q₂, hQ2, hsub.trans hsub2, fun i' hi' => ?_⟩
      rcases lt_or_eq_of_le hi' with hlt | rfl
      · exact (hk i' (by omega)).mono hsub2 le_rfl
      · refine hk2.le ?_
        have f1 := excess_succ_le (a := a) (W := W) hb hh hσ t (y i + (1 - p) * D)
        have f2 := excess_lipschitz (a := a) (b := b) (h := h) (W := W) hσ (t + 1) (y i) (y i + (1 - p) * D)
        have f3 := excess_lipschitz (a := a) (b := b) (h := h) (W := W) hσ (t + 1) (y i) (y i - p * D)
        have hq : 0 < 1 - p := sub_pos.2 hp1
        rw [show y i - (y i + (1 - p) * D) = -((1 - p) * D) by ring, abs_neg, abs_of_pos (mul_pos hq hD)] at f2
        rw [show y i - (y i - p * D) = p * D by ring, abs_of_pos hd] at f3
        have g1 := mul_le_mul_of_nonneg_left (show excess a b h σ W (t + 1) (y i) - σ * ((1 - p) * D) - h ≤
          excess a b h σ W t (y i + (1 - p) * D) by linarith) hp.le
        have g2 := mul_le_mul_of_nonneg_left f3 hq.le
        have hph' : p * h = p * (1 - p) * D * (2 * c - B * D - 2 * σ) := by rw [hph]; ring
        linarith
  obtain ⟨Q', hQ', hsub, hk⟩ := key (⌈2 * R / (p * D)⌉₊ + 1)
  refine ⟨_, Q', hQ', hsub, ?_, fun i => ?_⟩
  · have := Nat.ceil_lt_add_one (show 0 ≤ 2 * R / (p * D) by positivity)
    push_cast; linarith
  · by_cases hi : i ≤ i₀ + (⌈2 * R / (p * D)⌉₊ + 1 : ℕ)
    · exact hk i hi
    · have h1 := hhigh i (by push_cast at hi; omega)
      have e : excess a b h σ W (t + 1) (y i) = 0 := excess_eq_zero hσ (h1.trans (le_abs_self _))
      change Known Q' (y i) (A - B * y i ^ 2 + excess a b h σ W (t + 1) (y i))
      rw [e, add_zero]
      exact (hbase _).mono hsub le_rfl

/-- Successive sweeps. -/
theorem sweeps {p c : ℝ} (hp : 0 < p) (hp1 : p < 1) {A B a b h σ W D : ℝ} (hb : 0 < b) (hh : 0 < h) (hσ : 0 < σ)
    (hW : 0 ≤ W) (hD : 0 < D) (hph : h = (1 - p) * D * (2 * c - B * D - 2 * σ)) {m : ℕ} {Q : Set (ℝ × ℝ)}
    (hQ : Relaxed p c m Q) (hbase : ∀ x, Known Q x (A - B * x ^ 2)) (n : ℕ) :
    ∃ (N : ℕ) (Q' : Set (ℝ × ℝ)), Relaxed p c (m + N) Q' ∧ Q ⊆ Q' ∧
      (N : ℝ) ≤ ∑ t ∈ Finset.range n, (2 * (halfWidth a b h (t + 1) + W) / (p * D) + 2) ∧
      ∀ t ≤ n, ∀ i : ℤ, Known Q' (i * (p * D) - t * ((1 - p) * D))
        (A - B * (i * (p * D) - t * ((1 - p) * D)) ^ 2 + excess a b h σ W t (i * (p * D) - t * ((1 - p) * D))) := by
  induction n with
  | zero =>
    refine ⟨0, Q, hQ, subset_rfl, by simp, fun t ht i => ?_⟩
    obtain rfl := Nat.le_zero.1 ht
    rw [excess_zero, add_zero]
    exact hbase _
  | succ n ih =>
    obtain ⟨N, Q₁, hQ1, hsub, hN, hk⟩ := ih
    obtain ⟨N', Q₂, hQ2, hsub2, hN', hk'⟩ := sweep hp hp1 hb hh hσ hW hD hph n hQ1
      (fun x => (hbase x).mono hsub le_rfl) (hk n le_rfl)
    refine ⟨N + N', Q₂, by rwa [← Nat.add_assoc], hsub.trans hsub2, ?_, fun t ht i => ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rcases Nat.le_succ_iff.1 ht with ht | rfl
      · exact (hk t ht i).mono hsub2 le_rfl
      · exact hk' i

/-- The sum of `h` times the half-widths is at most the integral of `√(u / b)` over `0 ≤ u ≤ a`, whose value is on the right.
`raise_parabola` uses it to bound the number of nodes. -/
theorem sum_halfWidth_le {a b h : ℝ} (hb : 0 < b) (hh : 0 < h) (n : ℕ) (hn : n * h ≤ a) :
    ∑ t ∈ Finset.range n, h * halfWidth a b h (t + 1) ≤ 2 / 3 * a * √(a / b) := by
  have hstep : ∀ X Y : ℝ, 0 ≤ Y → 0 ≤ X → (X ^ 2 - Y ^ 2) * Y ≤ 2 / 3 * (X ^ 3 - Y ^ 3) := fun X Y hY hX => by
    nlinarith [mul_nonneg (sq_nonneg (X - Y)) (by linarith : 0 ≤ 2 * X + Y)]
  have key : ∀ m : ℕ, m * h ≤ a →
      ∑ t ∈ Finset.range m, h * halfWidth a b h (t + 1) ≤ 2 / 3 * b * (√(a / b) ^ 3 - halfWidth a b h m ^ 3) := by
    intro m
    induction m with
    | zero => intro _; simp [halfWidth]
    | succ m ih =>
      intro hm
      push_cast at hm
      have h0 : 0 ≤ (a - (m : ℝ) * h) / b := div_nonneg (by linarith) hb.le
      have h1 : 0 ≤ (a - ((m + 1 : ℕ) : ℝ) * h) / b := div_nonneg (by push_cast; linarith) hb.le
      have hs := hstep (halfWidth a b h m) (halfWidth a b h (m + 1)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have e : b * (halfWidth a b h m ^ 2 - halfWidth a b h (m + 1) ^ 2) = h := by
        rw [halfWidth, halfWidth, Real.sq_sqrt h0, Real.sq_sqrt h1]
        push_cast; field_simp; ring
      rw [Finset.sum_range_succ]
      have := ih (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hs hb.le
      rw [← mul_assoc, e] at h2
      linarith
  have ha : 0 ≤ a := le_trans (by positivity) hn
  have h3 := key n hn
  have h4 : 0 ≤ b * halfWidth a b h n ^ 3 := mul_nonneg hb.le (pow_nonneg (Real.sqrt_nonneg _) 3)
  have h5 : b * √(a / b) ^ 3 = a * √(a / b) := by
    rw [show √(a / b) ^ 3 = √(a / b) ^ 2 * √(a / b) by ring, Real.sq_sqrt (div_nonneg ha hb.le)]
    field_simp
  nlinarith

/-- One round: from the parabola `A - B x²` to the parabola `A + a - (B + b) x²`, up to a loss. The jump size `D` is the
same for the whole round. -/
theorem raise_parabola {p c : ℝ} (hp : 0 < p) (hp1 : p < 1) {A B a b h σ D ρ : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hσ : 0 < σ) (hD : 0 < D) (hph : h = (1 - p) * D * (2 * c - B * D - 2 * σ)) (hρ : 0 ≤ ρ)
    (hab : a ≤ b * ρ ^ 2) {m : ℕ} {Q : Set (ℝ × ℝ)} (hQ : Relaxed p c m Q) (hbase : ∀ x, Known Q x (A - B * x ^ 2)) :
    ∃ (N : ℕ) (Q' : Set (ℝ × ℝ)), Relaxed p c (m + N) Q' ∧
      (N : ℝ) ≤ a / h * (4 / 3 * ρ / (p * D) + 2 * (a / σ + p * D) / (p * D) + 2) ∧
      ∀ x, Known Q' x (A + a - (h + B * (p * D) ^ 2 / 4) - (B + b) * x ^ 2) := by
  have hd : 0 < p * D := mul_pos hp hD
  set W := a / σ + p * D with hW
  have hW0 : 0 < W := by positivity
  set n := ⌊a / h⌋₊ with hn
  have hnh : (n : ℝ) ≤ a / h := Nat.floor_le (by positivity)
  have hnh' : n * h ≤ a := (le_div_iff₀ hh).1 hnh
  obtain ⟨N, Q', hQ', hsub, hN, hk⟩ := sweeps (a := a) (b := b) hp hp1 hb hh hσ hW0.le hD hph hQ hbase n
  refine ⟨N, Q', hQ', hN.trans ?_, fun x => ?_⟩
  · have h1 := sum_halfWidth_le (a := a) hb hh n hnh'
    have h2 : √(a / b) ≤ ρ := by
      rw [Real.sqrt_le_left hρ, div_le_iff₀ hb]; linarith
    have h3 : ∑ t ∈ Finset.range n, halfWidth a b h (t + 1) ≤ 2 / 3 * (a / h) * ρ := by
      rw [← Finset.mul_sum] at h1
      have h4 : h * ∑ t ∈ Finset.range n, halfWidth a b h (t + 1) ≤ 2 / 3 * a * ρ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [show 2 / 3 * (a / h) * ρ = 2 / 3 * a * ρ / h by ring, le_div_iff₀ hh]
      linarith
    have h5 : ∑ t ∈ Finset.range n, (2 * (halfWidth a b h (t + 1) + W) / (p * D) + 2) =
        2 / (p * D) * ∑ t ∈ Finset.range n, halfWidth a b h (t + 1) + n * (2 * W / (p * D) + 2) := by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / (p * D) by positivity)
    have h7 := mul_le_mul_of_nonneg_right hnh (show 0 ≤ 2 * W / (p * D) + 2 by positivity)
    calc _ ≤ 2 / (p * D) * (2 / 3 * (a / h) * ρ) + a / h * (2 * W / (p * D) + 2) := add_le_add h6 h7
      _ = _ := by ring
  · have hloss : 0 ≤ B * (p * D) ^ 2 / 4 := by positivity
    have hquarter : ∀ r : ℝ, r * (1 - r) ≤ 1 / 4 := fun r => by nlinarith [sq_nonneg (r - 1 / 2)]
    by_cases hx : a - b * x ^ 2 ≤ 0
    · exact ((hbase x).mono hsub le_rfl).le (by nlinarith)
    push Not at hx
    -- the sweep that reaches the height wanted at `x`
    set t := ⌊(a - b * x ^ 2) / h⌋₊ with ht
    have ht1 : t * h ≤ a - b * x ^ 2 := (le_div_iff₀ hh).1 (Nat.floor_le (by positivity))
    have ht2 : a - b * x ^ 2 < (t + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
    have htn : t ≤ n := Nat.floor_le_floor (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) hh.le)
    have hxR : |x| ≤ halfWidth a b h t := by
      refine Real.abs_le_sqrt ?_
      rw [le_div_iff₀ hb]; linarith
    set s := (t : ℝ) * ((1 - p) * D) with hs
    set i := ⌊(x + s) / (p * D)⌋ with hi
    set θ := 1 - Int.fract ((x + s) / (p * D)) with hθ
    have hθ0 : 0 ≤ θ := by have := Int.fract_lt_one ((x + s) / (p * D)); linarith
    have hθ1 : θ ≤ 1 := by have := Int.fract_nonneg ((x + s) / (p * D)); linarith
    have hx1 : x = i * (p * D) - s + (1 - θ) * (p * D) := by
      have h1 := Int.floor_add_fract ((x + s) / (p * D))
      have h2 : (x + s) / (p * D) * (p * D) = x + s := div_mul_cancel₀ _ hd.ne'
      rw [← h1] at h2
      rw [hθ, hi]; linarith
    set x₁ := (i : ℝ) * (p * D) - s with hx1'
    have hx2 : ((i + 1 : ℤ) : ℝ) * (p * D) - s = x₁ + p * D := by push_cast; ring
    have he : ∀ z, |z - x| ≤ p * D → t * h ≤ excess a b h σ W t z := by
      intro z hz
      refine le_max_of_le_right (le_min le_rfl ?_)
      have h1 : |z| ≤ |x| + p * D := by have := abs_sub_abs_le_abs_sub z x; linarith
      have h2 : a / σ ≤ halfWidth a b h t + W - |z| := by rw [hW]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hσ.le
      rw [mul_div_cancel₀ _ hσ.ne'] at h3
      nlinarith [sq_nonneg x]
    have hk1 := hk t htn i
    have hk2 := hk t htn (i + 1)
    rw [← hs] at hk1 hk2
    rw [hx2] at hk2
    have h1 := he x₁ (by
      rw [hx1, show x₁ - (x₁ + (1 - θ) * (p * D)) = -((1 - θ) * (p * D)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) hd.le)]
      exact mul_le_of_le_one_left hd.le (by linarith))
    have h2 := he (x₁ + p * D) (by
      rw [hx1, show x₁ + p * D - (x₁ + (1 - θ) * (p * D)) = θ * (p * D) by ring, abs_of_nonneg (mul_nonneg hθ0 hd.le)]
      exact mul_le_of_le_one_left hd.le hθ1)
    have hk3 := (hk1.le (a₁ := A - B * x₁ ^ 2 + t * h) (by linarith)).interpolate
      (hk2.le (a₁ := A - B * (x₁ + p * D) ^ 2 + t * h) (by linarith)) hθ0 hθ1
    rw [show θ * x₁ + (1 - θ) * (x₁ + p * D) = x by rw [hx1]; ring] at hk3
    refine hk3.le ?_
    have h4 : θ * (A - B * x₁ ^ 2 + t * h) + (1 - θ) * (A - B * (x₁ + p * D) ^ 2 + t * h) =
        A - B * x ^ 2 + t * h - B * (p * D) ^ 2 * (θ * (1 - θ)) := by rw [hx1]; ring
    have h5 : B * (p * D) ^ 2 * (θ * (1 - θ)) ≤ B * (p * D) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left (hquarter θ) (by positivity)
    rw [h4]
    linarith

end SharpLawExactWorthNodeDecision
