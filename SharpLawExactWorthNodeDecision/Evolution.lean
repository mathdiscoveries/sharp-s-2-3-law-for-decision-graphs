/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Bits
public import SharpLawExactWorthNodeDecision.Paths
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.WellFounded

/-!
# The splitting game of a decision graph

This is Section 1 of the written proof. `visitProb p G u` is the probability that the internal node `u` is visited. A
function `U` on the vertices is *harmonic* if `U v = p U(v₁) + (1 - p) U(v₀)` at each internal node `v` with the edges to
`v₁` and `v₀` for the outcomes 1 and 0. `exists_harmonic` extends every labelling of the sinks to a harmonic function.
`bitMean_final` is the expected value of a function of the final vertex, and `bitMean_centred_final` its covariance with one
bit. `massAfter p G Z` is the mass that waits at the vertices when the nodes of the set `Z` have been processed, and
`chain_le` adds up the gains of a functional of the waiting mass over all nodes.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators
open Relation

variable {n : ℕ} {p : ℝ}

/-! ## Visits -/

/-- The number of times that the path of the input `x` is at the internal node `u`, which is 0 or 1. -/
def visits (G : DecisionGraph n) (u : Fin G.size) (x : Fin n → Bool) : ℝ :=
  ∑ j ∈ Finset.range G.size, if (G.step x)^[j] G.root = Sum.inl u then 1 else 0

/-- The probability that the internal node `u` is visited. -/
def visitProb (p : ℝ) (G : DecisionGraph n) (u : Fin G.size) : ℝ := bitMean p (visits G u)

theorem visits_nonneg (G : DecisionGraph n) (u : Fin G.size) (x : Fin n → Bool) : 0 ≤ visits G u x :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem visits_le_one (G : DecisionGraph n) (u : Fin G.size) (x : Fin n → Bool) : visits G u x ≤ 1 := by
  classical
  rw [visits, Finset.sum_boole]
  have aux : ∀ i j, i < j → (G.step x)^[i] G.root = Sum.inl u → (G.step x)^[j] G.root ≠ Sum.inl u := by
    intro i j hlt hi hj
    obtain ⟨m, rfl⟩ : ∃ m, j = (m + 1) + i := ⟨j - i - 1, by omega⟩
    rw [Function.iterate_add_apply, hi] at hj
    exact G.acyclic _ (transGen_of_iterate G x _ m _ hj)
  have h : ((Finset.range G.size).filter fun j => (G.step x)^[j] G.root = Sum.inl u).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    have hi := (Finset.mem_filter.1 hi).2
    have hj := (Finset.mem_filter.1 hj).2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hj (aux i j h hi)
    · exact h
    · exact absurd hi (aux j i h hj)
  exact_mod_cast h

theorem visitProb_nonneg (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (u : Fin G.size) : 0 ≤ visitProb p G u := by
  have := bitMean_mono (n := n) hp hp1 (h := fun _ => 0) (k := visits G u) fun x => visits_nonneg G u x
  rwa [bitMean_const] at this

theorem visitProb_le_one (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (u : Fin G.size) : visitProb p G u ≤ 1 := by
  have := bitMean_mono (n := n) hp hp1 (h := visits G u) (k := fun _ => 1) fun x => visits_le_one G u x
  rwa [bitMean_const] at this

/-- The path to `u` does not test the feature of `u`. -/
theorem iterate_update (G : DecisionGraph n) (u : Fin G.size) (x : Fin n → Bool) (b : Bool) (j : ℕ)
    (h : (G.step x)^[j] G.root = Sum.inl u) (i : ℕ) (hi : i ≤ j) :
    (G.step (Function.update x (G.feature u) b))^[i] G.root = (G.step x)^[i] G.root := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    rcases hv : (G.step x)^[i] G.root with w | t
    · have hne : G.feature w ≠ G.feature u := by
        obtain ⟨m, rfl⟩ : ∃ m, j = (m + 1) + i := ⟨j - i - 1, by omega⟩
        rw [Function.iterate_add_apply, hv] at h
        exact G.readOnce _ _ (transGen_of_iterate G x _ m _ h)
      simp only [DecisionGraph.step, Function.update_of_ne hne]
    · rfl

theorem visits_update (G : DecisionGraph n) (u : Fin G.size) (x : Fin n → Bool) (b : Bool) :
    visits G u (Function.update x (G.feature u) b) = visits G u x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (G.step (Function.update x (G.feature u) b))^[j] G.root = Sum.inl u ↔ (G.step x)^[j] G.root = Sum.inl u := by
    constructor
    · intro h
      have := iterate_update G u _ (x (G.feature u)) j h j le_rfl
      rw [Function.update_idem, Function.update_eq_self] at this
      rw [this, h]
    · intro h
      rw [iterate_update G u x b j h j le_rfl, h]
  simp only [h]

/-- The change of a function of the vertex along the path. -/
theorem final_eq_sum (G : DecisionGraph n) (h : Fin G.size ⊕ Fin G.sinks → ℝ) (x : Fin n → Bool) :
    h (G.final x) = h G.root +
      ∑ u, visits G u x * (h (G.next u (x (G.feature u))) - h (Sum.inl u)) := by
  classical
  have key : ∀ k : ℕ, h ((G.step x)^[k] G.root) = h G.root +
      ∑ u, (∑ j ∈ Finset.range k, if (G.step x)^[j] G.root = Sum.inl u then (1 : ℝ) else 0) *
        (h (G.next u (x (G.feature u))) - h (Sum.inl u)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
      rw [← add_assoc, ← ih, Function.iterate_succ_apply']
      rcases hv : (G.step x)^[k] G.root with w | t
      · simp [DecisionGraph.step]
      · simp [DecisionGraph.step]
  exact key G.size

/-! ## Expectations of the final vertex -/

theorem bitMean_final (G : DecisionGraph n) (h : Fin G.size ⊕ Fin G.sinks → ℝ) :
    bitMean p (fun x => h (G.final x)) = h G.root +
      ∑ u, visitProb p G u * (p * h (G.next u true) + (1 - p) * h (G.next u false) - h (Sum.inl u)) := by
  rw [show (fun x => h (G.final x)) = fun x => h G.root + ∑ u, visits G u x *
    (h (G.next u (x (G.feature u))) - h (Sum.inl u)) from funext (final_eq_sum G h), bitMean_add, bitMean_const, bitMean_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have := bitMean_bit (p := p) (G.feature u) (h (G.next u true) - h (Sum.inl u)) (h (G.next u false) - h (Sum.inl u))
    (visits G u) (visits_update G u)
  rw [visitProb]
  refine Eq.trans (congrArg (bitMean p) (funext fun x => ?_)) (this.trans (by ring))
  cases x (G.feature u) <;> simp [mul_comm]

/-- `U v = p U(v₁) + (1 - p) U(v₀)` at each internal node `v`. -/
def Harmonic (p : ℝ) (G : DecisionGraph n) (U : Fin G.size ⊕ Fin G.sinks → ℝ) : Prop :=
  ∀ u, U (Sum.inl u) = p * U (G.next u true) + (1 - p) * U (G.next u false)

/-- The second identity of (1.2), for one bit. -/
theorem bitMean_centred_final (G : DecisionGraph n) {U : Fin G.size ⊕ Fin G.sinks → ℝ} (hU : Harmonic p G U) (i : Fin n) :
    bitMean p (fun x => ((if x i then 1 else 0) - p) * U (G.final x)) =
      ∑ u, if G.feature u = i then visitProb p G u * (p * (1 - p)) * (U (G.next u true) - U (G.next u false)) else 0 := by
  have e : (fun x : Fin n → Bool => ((if x i then 1 else 0) - p) * U (G.final x)) = fun x =>
      U G.root * ((if x i then 1 else 0) - p) +
        ∑ u, (if x (G.feature u) then U (G.next u true) - U (Sum.inl u) else U (G.next u false) - U (Sum.inl u)) *
          (((if x i then 1 else 0) - p) * visits G u x) := by
    funext x
    rw [final_eq_sum G U, mul_add, Finset.mul_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    cases x (G.feature u) <;> simp <;> ring
  rw [e, bitMean_add, bitMean_mul_left, bitMean_centred, mul_zero, zero_add, bitMean_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu := hU u
  split_ifs with hi
  · subst hi
    have := bitMean_bit (p := p) (G.feature u) ((1 - p) * (U (G.next u true) - U (Sum.inl u)))
      (-p * (U (G.next u false) - U (Sum.inl u))) (visits G u) (visits_update G u)
    rw [visitProb]
    refine Eq.trans (congrArg (bitMean p) (funext fun x => ?_)) (this.trans (by ring))
    cases x (G.feature u) <;> simp <;> ring
  · have := bitMean_bit (p := p) (G.feature u) (U (G.next u true) - U (Sum.inl u)) (U (G.next u false) - U (Sum.inl u))
      (fun x => ((if x i then 1 else 0) - p) * visits G u x) fun x b => by
        rw [visits_update, Function.update_of_ne (Ne.symm hi)]
    rw [this, hu]; ring

/-! ## Harmonic functions -/

/-- The successors of a vertex come after it in a well-founded order. -/
theorem wellFounded_succ (G : DecisionGraph n) : WellFounded fun b a => Edge G.next a b := by
  have h1 : WellFounded fun b a => TransGen (Edge G.next) a b := by
    have : IsTrans (Fin G.size ⊕ Fin G.sinks) fun b a => TransGen (Edge G.next) a b := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl fun b a : Fin G.size ⊕ Fin G.sinks => TransGen (Edge G.next) a b := ⟨G.acyclic⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun h => TransGen.single h) h1

theorem exists_harmonic (p : ℝ) (G : DecisionGraph n) (l : Fin G.sinks → ℝ) :
    ∃ U, Harmonic p G U ∧ ∀ t, U (Sum.inr t) = l t := by
  let F : (a : Fin G.size ⊕ Fin G.sinks) → ((b : Fin G.size ⊕ Fin G.sinks) → Edge G.next a b → ℝ) → ℝ := fun a =>
    match a with
    | Sum.inl u => fun rec =>
      p * rec (G.next u true) ⟨u, true, rfl, rfl⟩ + (1 - p) * rec (G.next u false) ⟨u, false, rfl, rfl⟩
    | Sum.inr t => fun _ => l t
  refine ⟨(wellFounded_succ G).fix F, fun u => ?_, fun t => ?_⟩
  · rw [(wellFounded_succ G).fix_eq F (Sum.inl u)]
  · rw [(wellFounded_succ G).fix_eq F (Sum.inr t)]

/-! ## The waiting mass -/

/-- The mass that waits at the vertex `w` when the nodes of `Z` have been processed. -/
def massAfter (p : ℝ) (G : DecisionGraph n) (Z : Finset (Fin G.size)) (w : Fin G.size ⊕ Fin G.sinks) : ℝ :=
  (if G.root = w then 1 else 0) + ∑ u ∈ Z, visitProb p G u *
    (p * (if G.next u true = w then 1 else 0) + (1 - p) * (if G.next u false = w then 1 else 0) -
      if Sum.inl u = w then 1 else 0)

theorem sum_massAfter (G : DecisionGraph n) (Z : Finset (Fin G.size)) (h : Fin G.size ⊕ Fin G.sinks → ℝ) :
    ∑ w, massAfter p G Z w * h w = h G.root +
      ∑ u ∈ Z, visitProb p G u * (p * h (G.next u true) + (1 - p) * h (G.next u false) - h (Sum.inl u)) := by
  simp only [massAfter, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∀ w, visitProb p G u * (p * (if G.next u true = w then 1 else 0) +
        (1 - p) * (if G.next u false = w then 1 else 0) - if Sum.inl u = w then 1 else 0) * h w =
        visitProb p G u * p * (if G.next u true = w then h w else 0) +
          visitProb p G u * (1 - p) * (if G.next u false = w then h w else 0) -
          visitProb p G u * (if Sum.inl u = w then h w else 0) := by
      intro w; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring

theorem massAfter_univ (G : DecisionGraph n) (h : Fin G.size ⊕ Fin G.sinks → ℝ) :
    ∑ w, massAfter p G Finset.univ w * h w = bitMean p fun x => h (G.final x) := by
  rw [sum_massAfter, bitMean_final]

theorem massAfter_univ_inl (G : DecisionGraph n) (v : Fin G.size) : massAfter p G Finset.univ (Sum.inl v) = 0 := by
  classical
  have h := massAfter_univ (p := p) G fun w => if w = Sum.inl v then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, ← bitMean_const (n := n) p 0]
  refine congrArg (bitMean p) (funext fun x => ?_)
  obtain ⟨t, ht⟩ := path_ends_at_sink n G x
  simp [ht, bitMean_const]

/-- The set `Z` contains all nodes with an edge to one of its nodes. -/
def ClosedUp (G : DecisionGraph n) (Z : Finset (Fin G.size)) : Prop :=
  ∀ u ∈ Z, ∀ v b, G.next v b = Sum.inl u → v ∈ Z

theorem massAfter_mem (G : DecisionGraph n) {Z : Finset (Fin G.size)} (hZ : ClosedUp G Z) {v : Fin G.size} (hv : v ∈ Z) :
    massAfter p G Z (Sum.inl v) = 0 := by
  classical
  have h := massAfter_univ_inl (p := p) G v
  rw [massAfter] at h ⊢
  refine Eq.trans ?_ h
  refine congrArg (fun r : ℝ => (if G.root = Sum.inl v then 1 else 0) + r) ?_
  refine Finset.sum_subset (M := ℝ) (Finset.subset_univ Z) fun u _ hu => ?_
  rw [ite_eq_right fun h => hu (hZ v hv u _ h), ite_eq_right fun h => hu (hZ v hv u _ h),
    ite_eq_right fun h : Sum.inl u = Sum.inl v => hu ((Sum.inl_injective h).symm ▸ hv)]
  ring

theorem massAfter_nonneg (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) {Z : Finset (Fin G.size)} (hZ : ClosedUp G Z)
    (w : Fin G.size ⊕ Fin G.sinks) : 0 ≤ massAfter p G Z w := by
  by_cases hw : ∃ v ∈ Z, w = Sum.inl v
  · obtain ⟨v, hv, rfl⟩ := hw
    exact (massAfter_mem G hZ hv).ge
  · refine add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun u hu => ?_)
    rw [ite_eq_right (c := Sum.inl u = w) fun h => hw ⟨u, hu, h.symm⟩, sub_zero]
    have h1 := visitProb_nonneg hp hp1 G u
    have h2 : 0 ≤ 1 - p := by linarith
    refine mul_nonneg h1 (add_nonneg (mul_nonneg hp.le ?_) (mul_nonneg h2 ?_)) <;> split_ifs <;> norm_num

/-- The nodes are processed one after the other, each after its predecessors. -/
theorem chain_le (hp : 0 < p) (hp1 : p < 1) (G : DecisionGraph n) (Φ : (Fin G.size ⊕ Fin G.sinks → ℝ) → ℝ)
    (gain : Fin G.size → ℝ)
    (hstep : ∀ (u : Fin G.size) (Z : Finset (Fin G.size)), (∀ w, 0 ≤ massAfter p G Z w) →
      massAfter p G Z (Sum.inl u) = visitProb p G u →
      gain u ≤ Φ (fun w => massAfter p G Z w + visitProb p G u *
        (p * (if G.next u true = w then 1 else 0) + (1 - p) * (if G.next u false = w then 1 else 0) -
          if Sum.inl u = w then 1 else 0)) - Φ (massAfter p G Z)) :
    ∑ u, gain u ≤ Φ (massAfter p G Finset.univ) - Φ (massAfter p G ∅) := by
  classical
  have key : ∀ (k : ℕ) (Z : Finset (Fin G.size)), Z.card = k → ClosedUp G Z →
      ∑ u ∈ Z, gain u ≤ Φ (massAfter p G Z) - Φ (massAfter p G ∅) := by
    intro k
    induction k with
    | zero =>
      intro Z hk _
      rw [Finset.card_eq_zero.1 hk]; simp
    | succ k ih =>
      intro Z hk hZ
      have hne : (Sum.inl '' (Z : Set (Fin G.size)) : Set (Fin G.size ⊕ Fin G.sinks)).Nonempty :=
        (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega))).image _
      obtain ⟨_, ⟨v, hv, rfl⟩, hmin⟩ := (wellFounded_succ G).has_min _ hne
      have hv : v ∈ Z := hv
      have hlast : ∀ u ∈ Z, ∀ b, G.next v b ≠ Sum.inl u := fun u hu b h =>
        hmin (Sum.inl u) ⟨u, hu, rfl⟩ ⟨v, b, rfl, h⟩
      have hZ' : ClosedUp G (Z.erase v) := fun u hu w b h => by
        have huZ := Finset.mem_of_mem_erase hu
        refine Finset.mem_erase.2 ⟨?_, hZ u huZ w b h⟩
        rintro rfl
        exact hlast u huZ b h
      have hinsert : ∀ w, massAfter p G Z w = massAfter p G (Z.erase v) w + visitProb p G v *
          (p * (if G.next v true = w then 1 else 0) + (1 - p) * (if G.next v false = w then 1 else 0) -
            if Sum.inl v = w then 1 else 0) := fun w => by
        rw [massAfter, massAfter, ← Finset.sum_erase_add _ _ hv, add_assoc]
      have hmass : massAfter p G (Z.erase v) (Sum.inl v) = visitProb p G v := by
        have h1 := hinsert (Sum.inl v)
        rw [massAfter_mem G hZ hv, ite_eq_right (hlast v hv true), ite_eq_right (hlast v hv false), ite_eq_left rfl] at h1
        linarith
      have h2 := ih (Z.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) hZ'
      have h3 := hstep v (Z.erase v) (massAfter_nonneg hp hp1 G hZ') hmass
      rw [← funext hinsert] at h3
      rw [← Finset.sum_erase_add _ _ hv]
      linarith
  exact key _ Finset.univ rfl fun _ _ _ _ _ => Finset.mem_univ _

end SharpLawExactWorthNodeDecision
