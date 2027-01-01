/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Decision graphs and the variance they explain: definitions

Decision graphs on `n` bits, the probability of an input when the bits are independent and each is 1 with probability
`p`, the prediction and the explained variance of a graph, and the largest explained variance `optEV p f S` over the
graphs with at most `S` internal nodes. The same text stands in `Challenge.lean`.
-/

@[expose] public noncomputable section

namespace SharpLawExactWorthNodeDecision

open Filter Topology
open scoped BigOperators BoundedContinuousFunction

/-! ## Decision graphs -/

/-- There is an edge from the vertex `a` to the vertex `b`. The vertices are the internal nodes `Sum.inl u` and the sinks
`Sum.inr t`. Only internal nodes have out-edges. The node `u` has two, one for each outcome `c` of its test, and
`next u c` is the vertex to which the edge for `c` leads. -/
def Edge {size sinks : ℕ} (next : Fin size → Bool → Fin size ⊕ Fin sinks) (a b : Fin size ⊕ Fin sinks) : Prop :=
  ∃ (u : Fin size) (c : Bool), a = Sum.inl u ∧ next u c = b

/-- A decision graph on `n` features: a finite directed acyclic graph with one root, internal nodes and sinks. Each
internal node tests one feature and has two out-edges, one per outcome. Any number of edges may enter a vertex, so branches
may merge, and both out-edges of a node may lead to the same vertex.

The size is the number of internal nodes. The number of sinks is not restricted.

The field `reach` says that there is only one root: every vertex can be reached from it. Every vertex also leads on to
some sink, because the graph is finite and acyclic. So `u` comes before `v` on some path from the root to a sink exactly
when there is a path with at least one edge from `u` to `v`, and the field `readOnce` says that no path from the root to a
sink tests a feature twice. -/
structure DecisionGraph (n : ℕ) where
  /-- The number of internal nodes. -/
  size : ℕ
  /-- The number of sinks. -/
  sinks : ℕ
  /-- The root. It is a sink if the graph makes no test. -/
  root : Fin size ⊕ Fin sinks
  /-- The feature that an internal node tests. -/
  feature : Fin size → Fin n
  /-- The end of the out-edge of an internal node for each outcome. -/
  next : Fin size → Bool → Fin size ⊕ Fin sinks
  /-- Every vertex can be reached from the root. -/
  reach : ∀ v, Relation.ReflTransGen (Edge next) root v
  /-- There is no directed cycle. -/
  acyclic : ∀ v, ¬ Relation.TransGen (Edge next) v v
  /-- No path tests a feature twice. -/
  readOnce : ∀ u v, Relation.TransGen (Edge next) (Sum.inl u) (Sum.inl v) → feature u ≠ feature v

/-- One move of the input `x`: from an internal node along the edge for the value of the tested feature. A sink is not left
again. -/
def DecisionGraph.step {n : ℕ} (G : DecisionGraph n) (x : Fin n → Bool) :
    Fin G.size ⊕ Fin G.sinks → Fin G.size ⊕ Fin G.sinks
  | Sum.inl u => G.next u (x (G.feature u))
  | Sum.inr t => Sum.inr t

/-- The vertex at which the input `x` ends: the position after `G.size` moves from the root. It is a sink by
`path_ends_at_sink`, because no internal node is visited twice. -/
def DecisionGraph.final {n : ℕ} (G : DecisionGraph n) (x : Fin n → Bool) : Fin G.size ⊕ Fin G.sinks :=
  (G.step x)^[G.size] G.root

/-! ## Independent bits and explained variance -/

/-- The probability of the input `x` when its `n` bits are independent and each is `true`, that is 1, with probability
`p`. -/
def bitProb {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i then p else 1 - p

/-- The expectation `E h` over the independent bits. -/
def bitMean {n : ℕ} (p : ℝ) (h : (Fin n → Bool) → ℝ) : ℝ := ∑ x, bitProb p x * h x

/-- The variance `E (h - E h)²` over the independent bits. -/
def bitVar {n : ℕ} (p : ℝ) (h : (Fin n → Bool) → ℝ) : ℝ := bitMean p fun x => (h x - bitMean p h) ^ 2

/-- The prediction `E[f | sink]` as a function of the input: the mean of `f` over the inputs that end at the same sink as
`x`. For `0 < p < 1` the denominator is positive. -/
def prediction {n : ℕ} (p : ℝ) (G : DecisionGraph n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (∑ y with G.final y = G.final x, bitProb p y * f y) / ∑ y with G.final y = G.final x, bitProb p y

/-- For `0 < p < 1`, the explained variance `EV(G) = Var(E[f | sink])`. Other real `p` give the same formal sums. -/
def explainedVar {n : ℕ} (p : ℝ) (G : DecisionGraph n) (f : (Fin n → Bool) → ℝ) : ℝ := bitVar p (prediction p G f)

/-- For `0 < p < 1`, `OPT(S)`: the largest explained variance of `f` over the decision graphs with at most `S` internal
nodes. For every real `p` it is the maximum of `explainedVar p G f` (`optimum_attained`), a variance if `0 ≤ p ≤ 1`. -/
def optEV {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) (S : ℕ) : ℝ :=
  sSup {v | ∃ G : DecisionGraph n, G.size ≤ S ∧ explainedVar p G f = v}

/-! ## The target functions -/

/-- The function `w ∑_i (X_i - p)` with one weight `w` for all features. -/
def bitSum {n : ℕ} (p w : ℝ) (x : Fin n → Bool) : ℝ := w * ∑ i, ((if x i then 1 else 0) - p)

/-- The function `∑_i w_i ξ_i` of the signs `ξ_i = 2 X_i - 1`. The signs are fair when `p = 1/2`. -/
def signSum {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∑ i, w i * if x i then 1 else -1

/-- `LIN(w, k) = w_1² + ⋯ + w_{min(k, n)}²`. For nonincreasing positive weights this is the variance of the `k` heaviest
terms of `∑_i w_i ξ_i` with fair signs, or of all `n` terms if `n < k`. -/
def linearWorth {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i : Fin n with i.val < k, w i ^ 2

/-! ## Constants and scales -/

/-- The constant `κ = 4 / 3^(5/3)`. -/
def kappa : ℝ := 4 / (3 : ℝ) ^ ((5 : ℝ) / 3)

/-- The constant `c* = (256/243)^(1/3)` for fair signs. -/
def cStar : ℝ := (256 / 243 : ℝ) ^ ((1 : ℝ) / 3)

/-- The scale `g (S/s)^(2/3)`, where `s = √(p (1 - p))` and `g = w² s²` is the variance of one term `w (X_i - p)`. It is
positive for `0 < p < 1`, `w > 0` and `S ≥ 1`. -/
def exchangeScale (p w : ℝ) (S : ℕ) : ℝ :=
  w ^ 2 * (p * (1 - p)) * ((S : ℝ) / √(p * (1 - p))) ^ ((2 : ℝ) / 3)

/-- The mean of `φ` under the uniform distribution on `[-√3, √3]`, which has mean 0 and variance 1. -/
def uniformMean (φ : ℝ → ℝ) : ℝ := (1 / (2 * √3)) * ∫ t in (-√3)..√3, φ t

end SharpLawExactWorthNodeDecision
