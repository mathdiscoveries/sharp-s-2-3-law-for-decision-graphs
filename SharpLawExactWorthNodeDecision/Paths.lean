/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Defs
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Paths in decision graphs, and graphs with superfluous vertices

`path_ends_at_sink` shows that every input ends at a sink. `exists_graph` turns a finite read-once transition system, which
may have vertices that cannot be reached and may name its sinks by the elements of any type, into a decision graph with at
most as many internal nodes that tells apart all inputs with different final sinks.
-/

@[expose] public section

namespace SharpLawExactWorthNodeDecision

open Relation

/-! ## Paths -/

theorem step_iterate_sink {n : ℕ} (G : DecisionGraph n) (x : Fin n → Bool) (t : Fin G.sinks) (j : ℕ) :
    (G.step x)^[j] (Sum.inr t) = Sum.inr t :=
  Function.iterate_fixed rfl j

/-- Moves that end at an internal node follow edges. -/
theorem transGen_of_iterate {n : ℕ} (G : DecisionGraph n) (x : Fin n → Bool) (a : Fin G.size ⊕ Fin G.sinks) (m : ℕ)
    (v : Fin G.size) (h : (G.step x)^[m + 1] a = Sum.inl v) : TransGen (Edge G.next) a (Sum.inl v) := by
  have key (b : Fin G.size ⊕ Fin G.sinks) (w : Fin G.size) (hb : G.step x b = Sum.inl w) :
      ∃ u, b = Sum.inl u ∧ Edge G.next b (Sum.inl w) := by
    rcases b with u | t
    · exact ⟨u, rfl, u, x (G.feature u), rfl, hb⟩
    · cases hb
  induction m generalizing v with
  | zero => exact .single (key a v h).choose_spec.2
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨u, hu, he⟩ := key _ v h
    rw [hu] at he
    exact (ih u hu).tail he

theorem path_ends_at_sink (n : ℕ) (G : DecisionGraph n) (x : Fin n → Bool) :
    ∃ t : Fin G.sinks, G.final x = Sum.inr t := by
  by_contra hcon
  push Not at hcon
  have hin : ∀ i : Fin (G.size + 1), ∃ u, (G.step x)^[(i : ℕ)] G.root = Sum.inl u := by
    intro i
    rcases h : (G.step x)^[(i : ℕ)] G.root with u | t
    · exact ⟨u, rfl⟩
    · refine absurd ?_ (hcon t)
      have aux : ∀ m : ℕ, m = (m - (i : ℕ)) + (i : ℕ) → (G.step x)^[m] G.root = Sum.inr t := fun m hm => by
        rw [hm, Function.iterate_add_apply, h, step_iterate_sink]
      exact aux G.size (by have := i.2; omega)
  choose f hf using hin
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = (m + 1) + i := ⟨j - i - 1, by have := Fin.lt_def.1 hlt; omega⟩
  have h := hf j
  rw [hm, Function.iterate_add_apply, hf i, ← he] at h
  exact G.acyclic _ (transGen_of_iterate G x _ m _ h)

/-- Any number of moves that reaches a sink finds the final vertex. -/
theorem final_eq_of_iterate {n : ℕ} (G : DecisionGraph n) (x : Fin n → Bool) (j : ℕ) (t : Fin G.sinks)
    (h : (G.step x)^[j] G.root = Sum.inr t) : G.final x = Sum.inr t := by
  obtain ⟨t', ht'⟩ := path_ends_at_sink n G x
  have h1 : (G.step x)^[G.size + j] G.root = Sum.inr t := by
    rw [Function.iterate_add_apply, h, step_iterate_sink]
  have h2 : (G.step x)^[j + G.size] G.root = Sum.inr t' := by
    rw [Function.iterate_add_apply]
    rw [DecisionGraph.final] at ht'
    rw [ht', step_iterate_sink]
  rw [ht', ← h2, Nat.add_comm, h1]

/-! ## Removing the vertices that cannot be reached -/

/-- The edges of a transition system with internal nodes `N` and sinks `K`. -/
def SysEdge {N K : Type} (next : N → Bool → N ⊕ K) (a b : N ⊕ K) : Prop :=
  ∃ (u : N) (c : Bool), a = Sum.inl u ∧ next u c = b

/-- One move of the input `x` in a transition system. -/
def sysStep {n : ℕ} {N K : Type} (feature : N → Fin n) (next : N → Bool → N ⊕ K) (x : Fin n → Bool) : N ⊕ K → N ⊕ K
  | Sum.inl u => next u (x (feature u))
  | Sum.inr t => Sum.inr t

/-- Lets the constructions use unreachable vertices and sinks of any type. The proof keeps the vertices that can be reached
from the root and numbers them. -/
theorem exists_graph {n : ℕ} {N K : Type} [Finite N] (root : N ⊕ K) (feature : N → Fin n) (next : N → Bool → N ⊕ K)
    (hro : ∀ u v, TransGen (SysEdge next) (Sum.inl u) (Sum.inl v) → feature u ≠ feature v)
    (F : (Fin n → Bool) → K) (hF : ∀ x, ∃ j, (sysStep feature next x)^[j] root = Sum.inr (F x)) :
    ∃ G : DecisionGraph n, G.size ≤ Nat.card N ∧ ∀ x y, G.final x = G.final y → F x = F y := by
  classical
  let R : N ⊕ K → Prop := ReflTransGen (SysEdge next) root
  have hfin : Finite {t : K // R (Sum.inr t)} := by
    have h1 : (insert root (Set.range fun z : N × Bool => next z.1 z.2)).Finite := (Set.finite_range _).insert _
    have h2 := h1.preimage (f := (Sum.inr : K → N ⊕ K)) Sum.inr_injective.injOn
    refine (h2.subset ?_).to_subtype
    intro t ht
    rcases ReflTransGen.cases_tail ht with h | ⟨b, _, u, c, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(u, c), h⟩
  let eN := Finite.equivFin {u : N // R (Sum.inl u)}
  let eK := Finite.equivFin {t : K // R (Sum.inr t)}
  let ψ : Fin (Nat.card {u : N // R (Sum.inl u)}) ⊕ Fin (Nat.card {t : K // R (Sum.inr t)}) → N ⊕ K :=
    Sum.elim (fun i => Sum.inl (eN.symm i).1) fun i => Sum.inr (eK.symm i).1
  have hψR : ∀ a, R (ψ a) := by
    rintro (i | i)
    · exact (eN.symm i).2
    · exact (eK.symm i).2
  have hψi : Function.Injective ψ := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (eN.symm.injective (Subtype.ext (Sum.inl_injective h)))
    · cases h
    · cases h
    · exact congrArg _ (eK.symm.injective (Subtype.ext (Sum.inr_injective h)))
  have hψs : ∀ v, R v → ∃ a, ψ a = v := by
    rintro (u | t) hv
    · exact ⟨Sum.inl (eN ⟨u, hv⟩), by simp [ψ]⟩
    · exact ⟨Sum.inr (eK ⟨t, hv⟩), by simp [ψ]⟩
  have : Nonempty (Fin (Nat.card {u : N // R (Sum.inl u)}) ⊕ Fin (Nat.card {t : K // R (Sum.inr t)})) :=
    ⟨(hψs root .refl).choose⟩
  choose! φ hφ using hψs
  let nextG : Fin (Nat.card {u : N // R (Sum.inl u)}) → Bool → _ := fun i c => φ (next (eN.symm i).1 c)
  have hnext : ∀ i c, ψ (nextG i c) = next (eN.symm i).1 c := fun i c =>
    hφ _ ((eN.symm i).2.tail ⟨_, c, rfl, rfl⟩)
  have hlift : ∀ a b, Edge nextG a b → SysEdge next (ψ a) (ψ b) := by
    rintro _ _ ⟨i, c, rfl, rfl⟩
    exact ⟨_, c, rfl, (hnext i c).symm⟩
  have hreach : ∀ v, R v → ∀ a, ψ a = v → ReflTransGen (Edge nextG) (φ root) a := by
    intro v hv
    induction hv with
    | refl => intro a ha; rw [hψi (ha.trans (hφ root .refl).symm)]
    | tail hb he ih =>
      rename_i b v
      intro a ha
      obtain ⟨u, c, rfl, hc⟩ := he
      have h1 := ih (Sum.inl (eN ⟨u, hb⟩)) (by simp [ψ])
      refine h1.tail ⟨_, c, rfl, hψi ?_⟩
      rw [hnext, ha, ← hc]
      simp
  let G : DecisionGraph n :=
    { size := _
      sinks := _
      root := φ root
      feature := fun i => feature (eN.symm i).1
      next := nextG
      reach := fun a => hreach _ (hψR a) a rfl
      acyclic := by
        intro a ha
        have h : TransGen (SysEdge next) (ψ a) (ψ a) := TransGen.lift ψ hlift _ _ ha
        rcases hv : ψ a with u | t
        · rw [hv] at h; exact hro u u h rfl
        · rw [hv] at h
          obtain ⟨_, ⟨u, _, hu, _⟩, _⟩ := TransGen.head'_iff.1 h
          cases hu
      readOnce := fun i j h => hro _ _ (TransGen.lift ψ hlift _ _ h) }
  have hstep : ∀ x a, ψ (G.step x a) = sysStep feature next x (ψ a) := by
    rintro x (i | i)
    · exact hnext i _
    · rfl
  have hiter : ∀ x j, ψ ((G.step x)^[j] G.root) = (sysStep feature next x)^[j] root := by
    intro x j
    induction j with
    | zero => exact hφ root .refl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hfinal : ∀ x, ψ (G.final x) = Sum.inr (F x) := by
    intro x
    obtain ⟨j, hj⟩ := hF x
    have h := (hiter x j).trans hj
    rcases hv : (G.step x)^[j] G.root with i | i
    · rw [hv] at h; cases h
    · rw [final_eq_of_iterate G x j i hv, ← hv, h]
  refine ⟨G, Finite.card_subtype_le _, fun x y h => ?_⟩
  exact Sum.inr_injective ((hfinal x).symm.trans ((congrArg ψ h).trans (hfinal y)))

end SharpLawExactWorthNodeDecision
