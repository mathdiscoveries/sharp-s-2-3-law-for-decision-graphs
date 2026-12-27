/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Bits
public import SharpLawExactWorthNodeDecision.Paths
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Decision graphs built from the sinks to the root

Fix `0 < p < 1` and a number `c`. Every vertex `v` of a decision graph whose sinks carry real labels `ℓ` has a pair
`(U, A)`: the mean of the final label from `v` on, and the mean of `2 c Z ℓ - c² ℓ²`, where `Z` is the sum of the centred
bits. A sink has the pair `(ℓ, -c² ℓ²)`, and a node whose edges for the outcomes 1 and 0 lead to pairs `a` and `b` has the
pair `mix p c a b`, which is linear in `(a, b)`.

`Relaxed p c m Q` says that `Q` arises from the set of all sink pairs in `m` steps, each of which adds the pair
`mix p c a b` for two points `a`, `b` of the convex hull of the set so far. `exists_graph_of_relaxed` shows that the convex
hull gains nothing: for `0 < p < 1`, `m ≤ n` and any point `z` of the convex hull of `Q` there is a decision graph on `n`
features with at most `m` internal nodes whose explained variance of `w ∑ (X_i - p)` is at least `w² z.2`.

This replaces the splitting game of the written proof, in which the graph is built from the root and masses are divided
approximately.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators
open Relation

/-- The pair of a node whose edge for the outcome 1 leads to the pair `a` and whose edge for 0 leads to `b`. -/
def mix (p c : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  (p * a.1 + (1 - p) * b.1, p * a.2 + (1 - p) * b.2 + 2 * c * (p * (1 - p)) * (a.1 - b.1))

/-- The pairs `(ℓ, -c² ℓ²)` of the sinks. -/
def sinkPairs (c : ℝ) : Set (ℝ × ℝ) := Set.range fun l : ℝ => (l, -(c ^ 2 * l ^ 2))

/-- `Relaxed p c m Q`: the set `Q` arises from the sink pairs by adding `m` times the pair of a node whose edges lead to
points of the convex hull of the set so far. -/
inductive Relaxed (p c : ℝ) : ℕ → Set (ℝ × ℝ) → Prop
  | sinks : Relaxed p c 0 (sinkPairs c)
  | node {m : ℕ} {Q : Set (ℝ × ℝ)} {a b : ℝ × ℝ} : Relaxed p c m Q → a ∈ convexHull ℝ Q → b ∈ convexHull ℝ Q →
      Relaxed p c (m + 1) (insert (mix p c a b) Q)

/-- `Wins p c t j Q`: with `j` further nodes, whose edges lead to points already present, one can reach from the set `Q` a
pair with second coordinate at least `t`. -/
def Wins (p c t : ℝ) : ℕ → Set (ℝ × ℝ) → Prop
  | 0, Q => ∃ z ∈ Q, t ≤ z.2
  | j + 1, Q => ∃ a ∈ Q, ∃ b ∈ Q, Wins p c t j (insert (mix p c a b) Q)

/-! ## The convex hull gains nothing -/

theorem exists_ge_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ) {M : Set E} {e : E}
    (he : e ∈ convexHull ℝ M) {t : ℝ} (ht : t ≤ g e) : ∃ m ∈ M, t ≤ g m := by
  by_contra hcon
  push Not at hcon
  have hconv : Convex ℝ (g ⁻¹' Set.Iio t) := (convex_Iio t).affine_preimage g
  exact absurd (convexHull_min (fun m hm => hcon m hm) hconv he) (not_lt.2 ht)

/-- `mix` as a linear map, so that it can be composed with affine maps. -/
def mixL (p c : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun z := mix p c z.1 z.2
  map_add' x y := by simp only [mix, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
  map_smul' r x := by
    simp only [mix, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, RingHom.id_apply, Prod.mk.injEq]
    constructor <;> ring

/-- The value of a fixed way of adding nodes is affine in each pair it starts from, so a pair in a convex hull can be
exchanged for one of the points that span it. -/
theorem wins_affine {p c t : ℝ} (j : ℕ) {ι : Type} (g : ι → (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) {M : Set (ℝ × ℝ)} {e : ℝ × ℝ}
    (he : e ∈ convexHull ℝ M) (h : Wins p c t j (Set.range fun i => g i e)) :
    ∃ m ∈ M, Wins p c t j (Set.range fun i => g i m) := by
  induction j generalizing ι with
  | zero =>
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h
    obtain ⟨m, hm, hle⟩ := exists_ge_of_mem_hull ((LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp (g i)) he hi
    exact ⟨m, hm, _, ⟨i, rfl⟩, hle⟩
  | succ j ih =>
    obtain ⟨_, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, h⟩ := h
    let g' : Option ι → (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := fun o =>
      o.elim ((mixL p c).toAffineMap.comp ((g i₁).prod (g i₂))) g
    have hg (z : ℝ × ℝ) : (Set.range fun o => g' o z) = insert (mix p c (g i₁ z) (g i₂ z)) (Set.range fun i => g i z) := by
      ext y
      constructor
      · rintro ⟨_ | i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some i, rfl⟩
    rw [← hg] at h
    obtain ⟨m, hm, h'⟩ := ih g' h
    rw [hg] at h'
    exact ⟨m, hm, _, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, h'⟩

theorem wins_mix {p c t : ℝ} {j : ℕ} {Q : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ convexHull ℝ Q)
    (hb : b ∈ convexHull ℝ Q) (h : Wins p c t j (insert (mix p c a b) Q)) : Wins p c t (j + 1) Q := by
  have key (g₀ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (e : ℝ × ℝ) (he : e ∈ convexHull ℝ Q) (hw : Wins p c t j (insert (g₀ e) Q)) :
      ∃ m ∈ Q, Wins p c t j (insert (g₀ m) Q) := by
    let g : Option Q → (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := fun o => o.elim g₀ fun q => AffineMap.const ℝ (ℝ × ℝ) q.1
    have hg (z : ℝ × ℝ) : (Set.range fun o => g o z) = insert (g₀ z) Q := by
      ext y
      constructor
      · rintro ⟨_ | q, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr q.2
      · rintro (rfl | hy)
        · exact ⟨none, rfl⟩
        · exact ⟨some ⟨y, hy⟩, rfl⟩
    rw [← hg] at hw
    obtain ⟨m, hm, h'⟩ := wins_affine j g he hw
    rw [hg] at h'
    exact ⟨m, hm, h'⟩
  obtain ⟨a', ha', h1⟩ := key ((mixL p c).toAffineMap.comp ((AffineMap.id ℝ _).prod (AffineMap.const ℝ _ b))) a ha h
  obtain ⟨b', hb', h2⟩ := key ((mixL p c).toAffineMap.comp ((AffineMap.const ℝ _ a').prod (AffineMap.id ℝ _))) b hb h1
  exact ⟨a', ha', b', hb', h2⟩

theorem wins_of_relaxed {p c t : ℝ} {m : ℕ} {Q : Set (ℝ × ℝ)} (hQ : Relaxed p c m Q) (j : ℕ) (h : Wins p c t j Q) :
    Wins p c t (m + j) (sinkPairs c) := by
  induction hQ generalizing j with
  | sinks => simpa using h
  | node hQ ha hb ih =>
    have := ih (j + 1) (wins_mix ha hb h)
    rwa [Nat.add_assoc, Nat.add_comm 1 j]

/-! ## Realising the pairs by a decision graph -/

/-- For `k ≤ n`, the only case that is used, this says: the nodes `0, …, k - 1` test the features with the same numbers,
their edges lead to nodes with smaller numbers or to sinks named by their labels, `F v x` is the label that the input `x`
reaches from the vertex `v`, and every pair in `Q` belongs to a vertex. -/
def Realised (n : ℕ) (p c : ℝ) (k : ℕ) (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ (next : ℕ → Bool → ℕ ⊕ ℝ) (F : ℕ ⊕ ℝ → (Fin n → Bool) → ℝ),
    (∀ u < k, ∀ b v, next u b = Sum.inl v → v < u) ∧ (∀ l x, F (Sum.inr l) x = l) ∧
    (∀ u < k, ∀ (hn : u < n) (x), F (Sum.inl u) x = F (next u (x ⟨u, hn⟩)) x) ∧
    ∀ z ∈ Q, ∃ v, (∀ u, v = Sum.inl u → u < k) ∧ bitMean p (F v) = z.1 ∧
      2 * c * bitMean p (fun x => (∑ i, ((if x i then 1 else 0) - p)) * F v x) -
        c ^ 2 * bitMean p (fun x => F v x ^ 2) = z.2

theorem realised_sinks (n : ℕ) (p c : ℝ) : Realised n p c 0 (sinkPairs c) := by
  refine ⟨fun _ _ => Sum.inr 0, fun v _ => v.elim (fun _ => 0) id, by simp, by simp, by simp, ?_⟩
  rintro _ ⟨l, rfl⟩
  refine ⟨Sum.inr l, by simp, bitMean_const p l, ?_⟩
  have h : bitMean p (fun x : Fin n → Bool => ∑ i, ((if x i then 1 else 0) - p)) = 0 := by
    rw [bitMean_sum]; simp only [bitMean_centred, Finset.sum_const_zero]
  have h' : bitMean p (fun x : Fin n → Bool => (∑ i, ((if x i then 1 else 0) - p)) * l) = 0 := by
    simp_rw [mul_comm _ l]; rw [bitMean_mul_left, h, mul_zero]
  simp only [Sum.elim_inr, id_eq]
  rw [h', bitMean_const]; ring

/-- The label reached from a node depends only on the features of nodes with numbers up to its own. -/
theorem label_update {n k : ℕ} {next : ℕ → Bool → ℕ ⊕ ℝ} {F : ℕ ⊕ ℝ → (Fin n → Bool) → ℝ} (hkn : k ≤ n)
    (h1 : ∀ u < k, ∀ b v, next u b = Sum.inl v → v < u) (h2 : ∀ l x, F (Sum.inr l) x = l)
    (h3 : ∀ u < k, ∀ (hn : u < n) (x), F (Sum.inl u) x = F (next u (x ⟨u, hn⟩)) x)
    (i : Fin n) (hi : k ≤ i) (v : ℕ ⊕ ℝ) (hv : ∀ u, v = Sum.inl u → u < k) (x : Fin n → Bool) (b : Bool) :
    F v (Function.update x i b) = F v x := by
  rcases v with u | l
  · have hu := hv u rfl
    clear hv
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      have hne : (⟨u, hu.trans_le hkn⟩ : Fin n) ≠ i := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      rw [h3 u hu (hu.trans_le hkn), h3 u hu (hu.trans_le hkn), Function.update_of_ne hne]
      rcases hw : next u (x ⟨u, hu.trans_le hkn⟩) with v | l
      · have := h1 u hu _ v hw
        exact ih v this (this.trans hu)
      · rw [h2, h2]
  · rw [h2, h2]

/-- One more node: the recursions for the mean label and for the value. -/
theorem realised_insert {n : ℕ} {p c : ℝ} {k : ℕ} {Q : Set (ℝ × ℝ)} (hk : k < n) (h : Realised n p c k Q)
    {a b : ℝ × ℝ} (ha : a ∈ Q) (hb : b ∈ Q) : Realised n p c (k + 1) (insert (mix p c a b) Q) := by
  classical
  obtain ⟨next, F, h1, h2, h3, h4⟩ := h
  obtain ⟨va, hva, ha1, ha2⟩ := h4 a ha
  obtain ⟨vb, hvb, hb1, hb2⟩ := h4 b hb
  let i₀ : Fin n := ⟨k, hk⟩
  let N : (Fin n → Bool) → ℝ := fun x => if x i₀ then F va x else F vb x
  let F' : ℕ ⊕ ℝ → (Fin n → Bool) → ℝ := Function.update F (Sum.inl k) N
  let next' : ℕ → Bool → ℕ ⊕ ℝ := Function.update next k fun b => if b then va else vb
  have hF (v : ℕ ⊕ ℝ) (hv : ∀ u, v = Sum.inl u → u < k) : F' v = F v := by
    refine Function.update_of_ne (fun he => ?_) _ _
    exact lt_irrefl k (hv k he)
  refine ⟨next', F', ?_, ?_, ?_, ?_⟩
  · intro u hu b v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · rw [show next' u = next u from Function.update_of_ne hu.ne _ _] at hv
      exact h1 u hu b v hv
    · rw [show next' u = fun b => if b then va else vb from Function.update_self ..] at hv
      cases b
      · exact hvb v (by simpa using hv)
      · exact hva v (by simpa using hv)
  · intro l x
    rw [hF _ (by simp), h2]
  · intro u hu hn x
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · rw [show next' u = next u from Function.update_of_ne hu.ne _ _, hF _ (by rintro v ⟨⟩; exact hu), h3 u hu hn, hF]
      intro v hv
      exact (h1 u hu _ v hv).trans hu
    · rw [show next' u = fun b => if b then va else vb from Function.update_self ..,
        show F' (Sum.inl u) = N from Function.update_self ..]
      by_cases hx : x ⟨u, hn⟩ = true
      · simp only [N, i₀, hx, ite_true]; rw [hF va hva]
      · simp only [N, i₀, hx, ite_false, Bool.false_eq_true]; rw [hF vb hvb]
  · rintro z (rfl | hz)
    · refine ⟨Sum.inl k, by rintro u ⟨⟩; exact Nat.lt_succ_self k, ?_⟩
      rw [show F' (Sum.inl k) = N from Function.update_self ..]
      have hia (x : Fin n → Bool) (b : Bool) : F va (Function.update x i₀ b) = F va x :=
        label_update hk.le h1 h2 h3 i₀ le_rfl va hva x b
      have hib (x : Fin n → Bool) (b : Bool) : F vb (Function.update x i₀ b) = F vb x :=
        label_update hk.le h1 h2 h3 i₀ le_rfl vb hvb x b
      -- the mean of a function of the label, weighted by a function of the other bits
      have hsplit (ga gb : (Fin n → Bool) → ℝ) (hga : ∀ x b, ga (Function.update x i₀ b) = ga x)
          (hgb : ∀ x b, gb (Function.update x i₀ b) = gb x) (α β : ℝ) :
          bitMean p (fun x => if x i₀ then α * ga x else β * gb x) =
            p * α * bitMean p ga + (1 - p) * β * bitMean p gb := by
        have e : (fun x : Fin n → Bool => if x i₀ then α * ga x else β * gb x) =
            fun x => (if x i₀ then α else 0) * ga x + (if x i₀ then 0 else β) * gb x := by
          funext x; split_ifs <;> ring
        rw [e, bitMean_add, bitMean_bit i₀ _ _ ga hga, bitMean_bit i₀ _ _ gb hgb]; ring
      have hN1 : bitMean p N = p * a.1 + (1 - p) * b.1 := by
        have := hsplit _ _ hia hib 1 1
        simp only [one_mul, mul_one] at this
        rw [← ha1, ← hb1]; exact this
      have hN2 : bitMean p (fun x => N x ^ 2) =
          p * bitMean p (fun x => F va x ^ 2) + (1 - p) * bitMean p (fun x => F vb x ^ 2) := by
        have := hsplit (fun x => F va x ^ 2) (fun x => F vb x ^ 2) (fun x b => by simp only [hia])
          (fun x b => by simp only [hib]) 1 1
        simp only [one_mul, mul_one] at this
        rw [← this]
        refine congrArg (bitMean p) (funext fun x => ?_)
        simp only [N]; split_ifs <;> rfl
      -- the sum of the centred bits without the new one
      let Z : (Fin n → Bool) → ℝ := fun x => ∑ i ∈ Finset.univ.erase i₀, ((if x i then 1 else 0) - p)
      have hZ (x : Fin n → Bool) : ∑ i, ((if x i then 1 else 0) - p) = ((if x i₀ then 1 else 0) - p) + Z x :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      have hZi (x : Fin n → Bool) (b : Bool) : Z (Function.update x i₀ b) = Z x :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hfull (v : ℕ ⊕ ℝ) (hv : ∀ x b, F v (Function.update x i₀ b) = F v x) :
          bitMean p (fun x => (∑ i, ((if x i then 1 else 0) - p)) * F v x) = bitMean p (fun x => Z x * F v x) := by
        have e : (fun x : Fin n → Bool => (∑ i, ((if x i then 1 else 0) - p)) * F v x) =
            fun x => (if x i₀ then 1 - p else -p) * F v x + Z x * F v x := by
          funext x; rw [hZ]; split_ifs <;> ring
        rw [e, bitMean_add, bitMean_bit i₀ _ _ _ hv]; ring
      have hN3 : bitMean p (fun x => (∑ i, ((if x i then 1 else 0) - p)) * N x) =
          p * (1 - p) * (a.1 - b.1) + p * bitMean p (fun x => Z x * F va x) +
            (1 - p) * bitMean p (fun x => Z x * F vb x) := by
        have e : (fun x : Fin n → Bool => (∑ i, ((if x i then 1 else 0) - p)) * N x) =
            fun x => (if x i₀ then (1 - p) * F va x else -p * F vb x) +
              if x i₀ then 1 * (Z x * F va x) else 1 * (Z x * F vb x) := by
          funext x; rw [hZ]; simp only [N]; split_ifs <;> ring
        rw [e, bitMean_add, hsplit _ _ hia hib, hsplit (fun x => Z x * F va x) (fun x => Z x * F vb x)
          (fun x b => by simp only [hZi, hia]) (fun x b => by simp only [hZi, hib]), ha1, hb1]
        ring
      refine ⟨hN1, ?_⟩
      rw [hN2, hN3]
      rw [hfull va hia] at ha2
      rw [hfull vb hib] at hb2
      simp only [mix]
      rw [← ha2, ← hb2]; ring
    · obtain ⟨v, hv, hz1, hz2⟩ := h4 z hz
      refine ⟨v, fun u hu => (hv u hu).trans (Nat.lt_succ_self k), ?_⟩
      rw [hF v hv]
      exact ⟨hz1, hz2⟩

theorem realised_of_wins {n : ℕ} {p c t : ℝ} (j : ℕ) {k : ℕ} {Q : Set (ℝ × ℝ)} (hn : k + j ≤ n)
    (h : Realised n p c k Q) (hw : Wins p c t j Q) : ∃ Q', Realised n p c (k + j) Q' ∧ ∃ z ∈ Q', t ≤ z.2 := by
  induction j generalizing k Q with
  | zero => exact ⟨Q, h, hw⟩
  | succ j ih =>
    obtain ⟨a, ha, b, hb, hw⟩ := hw
    obtain ⟨Q', h', hz⟩ := ih (k := k + 1) (by omega) (realised_insert (by omega) h ha hb) hw
    exact ⟨Q', by rwa [Nat.add_assoc, Nat.add_comm 1 j] at h', hz⟩

theorem exists_graph_of_realised {n : ℕ} {p c : ℝ} (hp : 0 < p) (hp1 : p < 1) {k : ℕ} {Q : Set (ℝ × ℝ)} (hk : k ≤ n)
    (h : Realised n p c k Q) {z : ℝ × ℝ} (hz : z ∈ Q) (w : ℝ) :
    ∃ G : DecisionGraph n, G.size ≤ k ∧ w ^ 2 * z.2 ≤ explainedVar p G (bitSum p w) := by
  obtain ⟨next, F, h1, h2, h3, h4⟩ := h
  obtain ⟨r, hr, -, hz2⟩ := h4 z hz
  let conv : ℕ ⊕ ℝ → Fin k ⊕ ℝ := Sum.elim (fun u => if h : u < k then Sum.inl ⟨u, h⟩ else Sum.inr 0) Sum.inr
  let feature : Fin k → Fin n := Fin.castLE hk
  let nextK : Fin k → Bool → Fin k ⊕ ℝ := fun u b => conv (next u b)
  have hlt : ∀ (u : Fin k) (a : Fin k ⊕ ℝ), TransGen (SysEdge nextK) (Sum.inl u) a → ∀ v, a = Sum.inl v → v < u := by
    have hedge : ∀ (u : Fin k) (b : Bool) (v : Fin k), nextK u b = Sum.inl v → v < u := by
      intro u b v hv
      rcases hw : next u b with v' | l
      · have hlt := h1 u u.2 b v' hw
        simp only [nextK, hw, conv, Sum.elim_inl, dite_eq_left (hlt.trans u.2)] at hv
        rw [← Sum.inl_injective hv]; exact hlt
      · simp only [nextK, hw, conv, Sum.elim_inr] at hv
        cases hv
    intro u a ha
    induction ha with
    | single he =>
      obtain ⟨u', b, hu', hb⟩ := he
      cases hu'
      intro v hv; exact hedge u b v (hb.trans hv)
    | tail _ he ih =>
      obtain ⟨u', b, hu', hb⟩ := he
      intro v hv
      exact (hedge u' b v (hb.trans hv)).trans (ih u' hu')
  have hF : ∀ (x : Fin n → Bool) (v : ℕ ⊕ ℝ), (∀ u, v = Sum.inl u → u < k) →
      ∃ j, (sysStep feature nextK x)^[j] (conv v) = Sum.inr (F v x) := by
    intro x v hv
    rcases v with u | l
    · have hu := hv u rfl
      clear hv
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        have hs : sysStep feature nextK x (conv (Sum.inl u)) = conv (next u (x ⟨u, hu.trans_le hk⟩)) := by
          simp only [conv, Sum.elim_inl, dite_eq_left hu]; rfl
        rw [h3 u hu (hu.trans_le hk)]
        rcases hw : next u (x ⟨u, hu.trans_le hk⟩) with v | l
        · have hvu := h1 u hu _ v hw
          obtain ⟨j, hj⟩ := ih v hvu (hvu.trans hu)
          exact ⟨j + 1, by rw [Function.iterate_succ_apply, hs, hw, hj]⟩
        · exact ⟨1, by rw [Function.iterate_one, hs, hw, h2]; rfl⟩
    · exact ⟨0, by rw [h2]; rfl⟩
  obtain ⟨G, hG, hsep⟩ := exists_graph (conv r) feature nextK
    (fun u v h => fun he => (hlt u _ h v rfl).ne' (Fin.castLE_injective hk he)) (F r) (fun x => hF x r hr)
  refine ⟨G, by simpa using hG, ?_⟩
  have hv := le_explainedVar hp hp1 G (bitSum p w) (fun x => w * c * F r x) (bitMean_bitSum w)
    fun x y hxy => by rw [hsep x y hxy]
  have e1 : bitMean p (fun x : Fin n → Bool => bitSum p w x * (w * c * F r x)) =
      w ^ 2 * c * bitMean p (fun x => (∑ i, ((if x i then 1 else 0) - p)) * F r x) := by
    rw [← bitMean_mul_left]
    refine congrArg (bitMean p) (funext fun x => ?_)
    rw [bitSum]; ring
  have e2 : bitMean p (fun x : Fin n → Bool => (w * c * F r x) ^ 2) = w ^ 2 * c ^ 2 * bitMean p (fun x => F r x ^ 2) := by
    rw [← bitMean_mul_left]
    exact congrArg (bitMean p) (funext fun x => by ring)
  rw [e1, e2] at hv
  rw [← hz2]
  linarith

/-- The passage from the relaxed construction to decision graphs. -/
theorem exists_graph_of_relaxed {n : ℕ} {p c : ℝ} (hp : 0 < p) (hp1 : p < 1) {m : ℕ} {Q : Set (ℝ × ℝ)} (hm : m ≤ n)
    (hQ : Relaxed p c m Q) {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ Q) (w : ℝ) :
    ∃ G : DecisionGraph n, G.size ≤ m ∧ w ^ 2 * z.2 ≤ explainedVar p G (bitSum p w) := by
  obtain ⟨z', hz', hle⟩ := exists_ge_of_mem_hull (LinearMap.snd ℝ ℝ ℝ).toAffineMap hz (le_refl z.2)
  have hw : Wins p c z.2 (m + 0) (sinkPairs c) := wins_of_relaxed hQ 0 ⟨z', hz', hle⟩
  obtain ⟨Q', h', q, hq, hzq⟩ := realised_of_wins (n := n) (m + 0) (k := 0) (by omega) (realised_sinks n p c) hw
  obtain ⟨G, hG, hv⟩ := exists_graph_of_realised hp hp1 (by omega) h' hq w
  exact ⟨G, by omega, le_trans (mul_le_mul_of_nonneg_left hzq (sq_nonneg w)) hv⟩

end SharpLawExactWorthNodeDecision
