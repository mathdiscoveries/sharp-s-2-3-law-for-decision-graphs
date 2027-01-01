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
# The exact worth of an `S`-node decision graph on sums of independent bits: statements

The input is `X_1, …, X_n`, independent bits with `Pr(X_i = 1) = p` and `0 < p < 1`. The target function is
`f = w ∑ (X_i - p)` with `w > 0`, or `f = ∑ w_i ξ_i` with fair signs `ξ_i = 2 X_i - 1` and `p = 1/2`. A decision graph
predicts `E[f | sink]`, and `optEV p f S` is the largest variance of this prediction over the decision graphs with at most
`S` internal nodes. Write `s = √(p (1 - p))`, `g = w² s²` and `κ = 4 / 3^(5/3)`.

* `sharp_exchange_law` is the main result in one statement: the limits as `S → ∞` for `n ≥ S`, the two bounds behind
  them, and the uniform limit law for the predictions of near-optimal graphs.
* `upper_bound`, `lower_bound`, `exchange_rate_limit`, `fair_sign_limit` and `near_optimal_uniform` state its parts.
* `rare_ones_bounds` and `rare_ones_limit` treat `p ≤ 1/2` and the case `S p → 0`, for `n ≥ S ≥ 1`.
* `arbitrary_weights_bound` and `arbitrary_weights_constant` treat fair signs with positive nonincreasing weights.
* `path_ends_at_sink` and `optimum_attained` justify the definitions: every input ends at a sink, and the supremum
  `optEV p f S` is a maximum.

The proofs in this file are placeholders. The library proves the same statements.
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

/-! ## The main result -/

/-- **The sharp exchange law.** All features have the same weight and the same bias.

1. The constants are `κ = 4 / 3^(5/3) = 0.640999…` and `c* = (256/243)^(1/3) = 2^(2/3) κ = 1.017523…`, which is 1.0175 to
   four decimals.
2. For fair signs with unit weights and `n ≥ S`, `OPT(S) / S^(2/3)` tends to `c*` as `S → ∞`.
3. For each fixed `p` with `0 < p < 1`, weights `w > 0` and `n ≥ S`, `OPT(S) / (g (S/s)^(2/3))` tends to `κ`
   as `S → ∞`. In 2 and 3 the number `n` of features may depend on `S`, and in 3 so may the weight `w`.
4. For every `δ > 0` there is `M(δ)` such that the upper bound `(1 + δ) κ g (S/s)^(2/3)` holds for all `n`, all
   `0 < p < 1`, all `w > 0` and all `S ≥ 1` with `S p (1 - p) ≥ M(δ)`.
5. For every fixed `0 < p < 1` and every `δ > 0` there is `S₀(p, δ)` such that the lower bound
   `(1 - δ) κ g (S/s)^(2/3)` holds for all `S ≥ S₀(p, δ)`, all `n ≥ S` and all `w > 0`.
6. Take any sequence of parameters `n_k`, `p_k`, `w_k`, `S_k` with `S_k p_k (1 - p_k) → ∞` and any decision graphs `G_k`
   with at most `S_k` internal nodes for which `EV(G_k) / (g_k (S_k/s_k)^(2/3))` tends to `κ`. Then the standardized
   prediction `E[f | sink] / √EV(G_k)` converges in law to the uniform distribution on `[-√3, √3]`: the mean of every
   bounded continuous function `φ` of it tends to the uniform mean of `φ`. -/
theorem sharp_exchange_law :
    ((0.640999 < kappa ∧ kappa < 0.641) ∧ cStar = (2 : ℝ) ^ ((2 : ℝ) / 3) * kappa ∧
      1.017523 < cStar ∧ cStar < 1.017524) ∧
    (∀ n : ℕ → ℕ, (∀ S, S ≤ n S) →
      Tendsto (fun S : ℕ => optEV (1 / 2) (signSum fun _ : Fin (n S) => 1) S / (S : ℝ) ^ ((2 : ℝ) / 3))
        atTop (𝓝 cStar)) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∀ (n : ℕ → ℕ) (w : ℕ → ℝ), (∀ S, S ≤ n S) → (∀ S, 0 < w S) →
      Tendsto (fun S : ℕ => optEV p (bitSum (n := n S) p (w S)) S / exchangeScale p (w S) S) atTop (𝓝 kappa)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (n S : ℕ) (p w : ℝ), 0 < p → p < 1 → 0 < w → 1 ≤ S → M ≤ S * (p * (1 - p)) →
      optEV p (bitSum (n := n) p w) S ≤ (1 + δ) * kappa * exchangeScale p w S) ∧
    (∀ p δ : ℝ, 0 < p → p < 1 → 0 < δ → ∃ S₀ : ℕ, ∀ (S n : ℕ) (w : ℝ), S₀ ≤ S → S ≤ n → 0 < w →
      (1 - δ) * kappa * exchangeScale p w S ≤ optEV p (bitSum (n := n) p w) S) ∧
    (∀ (n S : ℕ → ℕ) (p w : ℕ → ℝ) (G : ∀ k, DecisionGraph (n k)),
      (∀ k, 0 < p k) → (∀ k, p k < 1) → (∀ k, 0 < w k) → (∀ k, (G k).size ≤ S k) →
      Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop →
      Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa) →
      ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun k => bitMean (p k) fun x => φ (prediction (p k) (G k) (bitSum (p k) (w k)) x /
          √(explainedVar (p k) (G k) (bitSum (p k) (w k)))))
        atTop (𝓝 (uniformMean φ))) := by
  sorry

/-! ## The parts of the main result -/

/-- **Theorem 1(a).** The upper bound, uniform in the number `n` of features, the bias `p` and the weight `w`. The number
`M` depends only on `δ`. -/
theorem upper_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ (n S : ℕ) (p w : ℝ), 0 < p → p < 1 → 0 < w → 1 ≤ S → M ≤ S * (p * (1 - p)) →
      optEV p (bitSum (n := n) p w) S ≤ (1 + δ) * kappa * exchangeScale p w S := by
  sorry

/-- **Theorem 1(b).** The lower bound for a fixed bias `p`. The number `S₀` depends only on `p` and `δ`. -/
theorem lower_bound (p δ : ℝ) (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) :
    ∃ S₀ : ℕ, ∀ (S n : ℕ) (w : ℝ), S₀ ≤ S → S ≤ n → 0 < w →
      (1 - δ) * kappa * exchangeScale p w S ≤ optEV p (bitSum (n := n) p w) S := by
  sorry

/-- **The exchange rate for a fixed bias.** As `S → ∞`, `OPT(S) / (g (S/s)^(2/3))` tends to `κ` for every choice of the
number `n S ≥ S` of features and of the weight `w S > 0`. -/
theorem exchange_rate_limit (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (n : ℕ → ℕ) (w : ℕ → ℝ) (hn : ∀ S, S ≤ n S)
    (hw : ∀ S, 0 < w S) :
    Tendsto (fun S : ℕ => optEV p (bitSum (n := n S) p (w S)) S / exchangeScale p (w S) S) atTop (𝓝 kappa) := by
  sorry

/-- **Fair signs with unit weights.** As `S → ∞`, `OPT(S) / S^(2/3)` tends to `c* = (256/243)^(1/3)` for every choice of
the number `n S ≥ S` of features. This limit is `2^(2/3) κ = 1.017523…`. -/
theorem fair_sign_limit (n : ℕ → ℕ) (hn : ∀ S, S ≤ n S) :
    Tendsto (fun S : ℕ => optEV (1 / 2) (signSum fun _ : Fin (n S) => 1) S / (S : ℝ) ^ ((2 : ℝ) / 3))
        atTop (𝓝 cStar) ∧
      cStar = (2 : ℝ) ^ ((2 : ℝ) / 3) * kappa ∧ 1.017523 < cStar ∧ cStar < 1.017524 := by
  sorry

/-- **Theorem 2.** The first part is the theorem: along every sequence of near-optimal graphs with
`S_k p_k (1 - p_k) → ∞`, the standardized prediction converges in law to the uniform distribution on `[-√3, √3]`. Here
near-optimal means that `EV(G_k) / (g_k (S_k/s_k)^(2/3))` tends to `κ`, and convergence in law is stated with bounded
continuous functions `φ`. Since `κ > 0`, the divisor `√EV(G_k)` is positive for all large `k`.

The second part says that such sequences exist for every fixed `p` with `0 < p < 1`, with `w = 1` and `n = S`. So the first
part is not about an empty class. -/
theorem near_optimal_uniform :
    (∀ (n S : ℕ → ℕ) (p w : ℕ → ℝ) (G : ∀ k, DecisionGraph (n k)),
      (∀ k, 0 < p k) → (∀ k, p k < 1) → (∀ k, 0 < w k) → (∀ k, (G k).size ≤ S k) →
      Tendsto (fun k => (S k : ℝ) * (p k * (1 - p k))) atTop atTop →
      Tendsto (fun k => explainedVar (p k) (G k) (bitSum (p k) (w k)) / exchangeScale (p k) (w k) (S k))
        atTop (𝓝 kappa) →
      ∀ φ : ℝ →ᵇ ℝ, Tendsto
        (fun k => bitMean (p k) fun x => φ (prediction (p k) (G k) (bitSum (p k) (w k)) x /
          √(explainedVar (p k) (G k) (bitSum (p k) (w k)))))
        atTop (𝓝 (uniformMean φ))) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∃ G : ∀ S : ℕ, DecisionGraph S, (∀ S, (G S).size ≤ S) ∧
      Tendsto (fun S : ℕ => explainedVar p (G S) (bitSum p 1) / exchangeScale p 1 S) atTop (𝓝 kappa)) := by
  sorry

/-! ## The other end of the range -/

/-- **Theorem 3, the bounds.** For `0 < p ≤ 1/2`, `w > 0` and `n ≥ S ≥ 1`, with `g = w² p (1 - p)`. -/
theorem rare_ones_bounds (n S : ℕ) (p w : ℝ) (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hw : 0 < w) (hS : 1 ≤ S) (hn : S ≤ n) :
    w ^ 2 * (p * (1 - p)) * ((1 - (1 - p) ^ S) / p) ≤ optEV p (bitSum (n := n) p w) S ∧
      optEV p (bitSum (n := n) p w) S ≤ w ^ 2 * (p * (1 - p)) * S := by
  sorry

/-- **Theorem 3, the limit.** `OPT(S) / (g S)` tends to 1 along every sequence of parameters with `0 < p ≤ 1/2`, `w > 0`
and `n ≥ S ≥ 1` for which `S p` tends to 0. -/
theorem rare_ones_limit (n S : ℕ → ℕ) (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k) (hp2 : ∀ k, p k ≤ 1 / 2) (hw : ∀ k, 0 < w k)
    (hS : ∀ k, 1 ≤ S k) (hn : ∀ k, S k ≤ n k) (h : Tendsto (fun k => (S k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k => optEV (p k) (bitSum (n := n k) (p k) (w k)) (S k) / (w k ^ 2 * (p k * (1 - p k)) * S k))
      atTop (𝓝 1) := by
  sorry

/-! ## Fair signs with arbitrary weights -/

/-- **Corollary 4.** For every `δ > 0` there is a number `S₁`, which depends only on `δ`, such that for all `S ≥ S₁`, all
`n` and all positive nonincreasing weights of `n` fair signs an optimal graph with at most `S` internal nodes explains at
most `1 + c* + δ` times the variance of the `min(n, ⌈S^(2/3)⌉)` heaviest terms. -/
theorem arbitrary_weights_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ S₁ : ℕ, ∀ (S n : ℕ) (w : Fin n → ℝ), S₁ ≤ S → (∀ i, 0 < w i) → Antitone w →
      optEV (1 / 2) (signSum w) S ≤ (1 + cStar + δ) * linearWorth w ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
  sorry

/-- **The constant in Corollary 4.** The statement of `arbitrary_weights_bound` becomes false when `1 + c*` is replaced by
a constant `C < c*`. -/
theorem arbitrary_weights_constant (C : ℝ) (hC : C < cStar) :
    ¬ ∀ δ : ℝ, 0 < δ → ∃ S₁ : ℕ, ∀ (S n : ℕ) (w : Fin n → ℝ), S₁ ≤ S → (∀ i, 0 < w i) → Antitone w →
      optEV (1 / 2) (signSum w) S ≤ (C + δ) * linearWorth w ⌈(S : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
  sorry

/-! ## The definitions -/

/-- Every input ends at a sink. -/
theorem path_ends_at_sink (n : ℕ) (G : DecisionGraph n) (x : Fin n → Bool) :
    ∃ t : Fin G.sinks, G.final x = Sum.inr t := by
  sorry

/-- For every real `p` and every function `f`, the supremum in the definition of `optEV p f S` is a maximum. -/
theorem optimum_attained (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (S : ℕ) :
    IsGreatest {v | ∃ G : DecisionGraph n, G.size ≤ S ∧ explainedVar p G f = v} (optEV p f S) := by
  sorry

end SharpLawExactWorthNodeDecision
