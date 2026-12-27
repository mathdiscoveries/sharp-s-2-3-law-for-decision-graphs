/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLawExactWorthNodeDecision.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Three small decision graphs

The graph without a test, the graph with one test of one feature, and a graph on two features with three internal nodes
and three sinks in which two branches merge. `Sanity.lean` uses them to test the definitions.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open scoped BigOperators

/-- Used to check that a concrete graph has no cycle: `rank` is a height that grows along edges. -/
theorem rank_lt_of_transGen {size sinks : ℕ} {next : Fin size → Bool → Fin size ⊕ Fin sinks}
    (rank : Fin size ⊕ Fin sinks → ℕ) (h : ∀ u c, rank (Sum.inl u) < rank (next u c))
    {a b : Fin size ⊕ Fin sinks} (hab : Relation.TransGen (Edge next) a b) : rank a < rank b := by
  induction hab with
  | single e => obtain ⟨u, c, rfl, rfl⟩ := e; exact h u c
  | tail _ e ih => obtain ⟨u, c, rfl, rfl⟩ := e; exact ih.trans (h u c)

/-- The decision graph that makes no test. Its root is its only sink. -/
def noTest (n : ℕ) : DecisionGraph n where
  size := 0
  sinks := 1
  root := Sum.inr 0
  feature := fun u => u.elim0
  next := fun u => u.elim0
  reach := by
    rintro (u | t)
    · exact u.elim0
    · rw [Subsingleton.elim t 0]
  acyclic := fun _ h => lt_irrefl _ (rank_lt_of_transGen (fun _ => 0) (fun u => u.elim0) h)
  readOnce := fun u => u.elim0

/-- The edges of `oneTest`: the outcome 0 leads to the sink 0, the outcome 1 to the sink 1. -/
def oneTestNext : Fin 1 → Bool → Fin 1 ⊕ Fin 2 := fun _ c => Sum.inr (if c then 1 else 0)

/-- The decision graph that tests the only feature and has one sink for each outcome. -/
def oneTest : DecisionGraph 1 where
  size := 1
  sinks := 2
  root := Sum.inl 0
  feature := fun _ => 0
  next := oneTestNext
  reach := by
    rintro (u | t)
    · rw [Subsingleton.elim u 0]
    · fin_cases t
      · exact Relation.ReflTransGen.single ⟨0, false, rfl, rfl⟩
      · exact Relation.ReflTransGen.single ⟨0, true, rfl, rfl⟩
  acyclic := fun _ h => lt_irrefl _
    (rank_lt_of_transGen (Sum.elim (fun _ => 0) fun _ => 1) (fun _ _ => by simp [oneTestNext]) h)
  readOnce := fun u v h => by
    have := rank_lt_of_transGen (Sum.elim (fun _ => 0) fun _ => 1) (fun _ _ => by simp [oneTestNext]) h
    simp at this

/-- The edges of `diamond`. The node 0 leads to the node 1 or 2, and these lead to the sink that counts the ones. -/
def diamondNext : Fin 3 → Bool → Fin 3 ⊕ Fin 3 :=
  ![fun c => Sum.inl (if c then 2 else 1), fun c => Sum.inr (if c then 1 else 0), fun c => Sum.inr (if c then 2 else 1)]

/-- The feature that a node of `diamond` tests. -/
def diamondFeature : Fin 3 → Fin 2 := ![0, 1, 1]

/-- A height on `diamond` that is the tested feature on the internal nodes. -/
def diamondRank : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (fun u => (diamondFeature u : ℕ)) fun _ => 2

theorem diamondRank_lt : ∀ u c, diamondRank (Sum.inl u) < diamondRank (diamondNext u c) := by decide

/-- The decision graph that tests two features in turn and ends at the sink with the number of ones. The inputs `(0, 1)`
and `(1, 0)` merge at the sink 1. -/
def diamond : DecisionGraph 2 where
  size := 3
  sinks := 3
  root := Sum.inl 0
  feature := diamondFeature
  next := diamondNext
  reach := by
    have h1 : Relation.ReflTransGen (Edge diamondNext) (Sum.inl 0) (Sum.inl 1) := .single ⟨0, false, rfl, rfl⟩
    have h2 : Relation.ReflTransGen (Edge diamondNext) (Sum.inl 0) (Sum.inl 2) := .single ⟨0, true, rfl, rfl⟩
    rintro (u | t)
    · fin_cases u
      · exact .refl
      · exact h1
      · exact h2
    · fin_cases t
      · exact h1.tail ⟨1, false, rfl, rfl⟩
      · exact h1.tail ⟨1, true, rfl, rfl⟩
      · exact h2.tail ⟨2, true, rfl, rfl⟩
  acyclic := fun _ h => lt_irrefl _ (rank_lt_of_transGen diamondRank diamondRank_lt h)
  readOnce := fun u v h he => by
    have h' := rank_lt_of_transGen diamondRank diamondRank_lt h
    have : (diamondFeature u : ℕ) < diamondFeature v := h'
    exact absurd (congrArg Fin.val he) this.ne

/-- Used for the failing test of `DecisionGraph`: the read-once condition rules out a second node when there is one feature. -/
theorem size_ne_two (G : DecisionGraph 1) : G.size ≠ 2 := by
  intro h
  have hall : ∀ v, G.root = v ∨ Relation.TransGen (Edge G.next) G.root v := fun v =>
    (Relation.reflTransGen_iff_eq_or_transGen.1 (G.reach v)).imp Eq.symm id
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin G.size, u ≠ v :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have key : ∀ a b : Fin G.size, G.root = Sum.inl a → a ≠ b → False := fun a b ha hab => by
    rcases hall (Sum.inl b) with hb | hb
    · exact hab (Sum.inl_injective (ha.symm.trans hb))
    · rw [ha] at hb
      exact G.readOnce a b hb (Subsingleton.elim _ _)
  rcases hr : G.root with a | t
  · by_cases hau : a = u
    · exact key a v hr (hau ▸ huv)
    · exact key a u hr hau
  · rcases hall (Sum.inl u) with hb | hb
    · rw [hr] at hb; cases hb
    · rw [hr] at hb
      obtain ⟨c, ⟨w, _, hw, _⟩, _⟩ := Relation.TransGen.head'_iff.1 hb
      cases hw

/-- The two mixed inputs merge. -/
theorem diamond_merge : diamond.final ![false, true] = diamond.final ![true, false] := rfl

/-- Used to evaluate predictions of `diamond`: inputs with different numbers of ones are kept apart. -/
theorem diamond_apart :
    diamond.final ![false, false] ≠ diamond.final ![true, false] ∧
      diamond.final ![true, true] ≠ diamond.final ![true, false] ∧
      diamond.final ![false, false] ≠ diamond.final ![true, true] := by
  change (Sum.inr 0 : Fin 3 ⊕ Fin 3) ≠ Sum.inr 1 ∧ (Sum.inr 2 : Fin 3 ⊕ Fin 3) ≠ Sum.inr 1 ∧
    (Sum.inr 0 : Fin 3 ⊕ Fin 3) ≠ Sum.inr 2
  decide

theorem univ_one : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by decide

theorem univ_two :
    (Finset.univ : Finset (Fin 2 → Bool)) = {![false, false], ![false, true], ![true, false], ![true, true]} := by
  decide

/-- Turns a sum over the inputs with one bit into two terms. -/
theorem sum_one (h : (Fin 1 → Bool) → ℝ) : ∑ x, h x = h ![false] + h ![true] := by
  rw [univ_one, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Turns a sum over the inputs with two bits into four terms. -/
theorem sum_two (h : (Fin 2 → Bool) → ℝ) :
    ∑ x, h x = h ![false, false] + (h ![false, true] + (h ![true, false] + h ![true, true])) := by
  rw [univ_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

end SharpLawExactWorthNodeDecision
