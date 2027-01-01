# Where the Lean proof differs from the written proof

The Lean library proves every claim of `target.md`. Notation is that of `target.md` and `proof.md`. The Lean files are in `SharpLawExactWorthNodeDecision/`. The game of Section 1, Theorem 3 and Corollary 4 follow the written proof, up to the changes named in the table. The main steps of the upper bound, of Theorem 2 and of the lower bound take other routes, which are described first. The table at the end goes through the steps of `proof.md` in order.

## Routes that differ

### The functional of the upper bound (`Density.lean`, `Potential.lean`, `Energy.lean`, `Gain.lean`)

The written proof measures a law by a functional Ψ of its quantile function. The Lean proof uses an integral over the line. Let v(x) = E|Y − x| + e with a small constant e > 0, let q be the slope of E|Y − x|, and let α = √(v + x) and β = √(v − x). The density of the functional is

    (α + β)/4 · (1 − q²)/2 + (α² + αβ + β²)/(6(α + β)),

and `energy e R m z` is its integral over [−R, R]. The law has finitely many atoms z_i with masses m_i, so v is piecewise linear and no smoothing is needed.

- Let e > 0, and let R be so large that all points of the law, and both ends of the step, lie in [−R, R]. At the time τ, 0 ≤ τ ≤ 1, the fraction τ of the mass P at a point y has moved to y + (1 − p)D and y − pD, in the proportions p and 1 − p. Then the derivative of the functional in τ is at least 2 · (1 − τ)P · t(y) · (α + β)/4, taken at y, plus the integral of t/(2(α + β)) over [−R, R], where t is the tent of the whole step (`IsStep.deriv_ge`).
- So, for e and R as before, no step lowers the functional (`IsStep.energy_step_mono`), and for 0 ≤ η ≤ 1/3 a step with |D| ≤ ηe raises it by at least (1 − 3η) s² (P|D|)^{3/2} (`IsStep.energy_step_gain`). P may be any mass that waits at y, and y any point in [−R, R]. The classes "edge" and "low" of the written proof do not occur, and there is no condition P ≤ η.

### The final value (`Star.lean`, `FinalBound.lean`)

Up to the derivative of (α³ − β³)/6, the density equals 4(α² + αβ + β²)/(6(α + β)) minus a square (`dens_add_null`). The first term is concave in v, with a quadratic loss (`part_le_quad`). Compared with the potential u* of the uniform law on [−√3, √3], this gives for a law with variance 1

    final value − value at the point mass 0 ≤ b₀³/9 + small − c ∫_{−T₀}^{T₀} (u − u*)² dx,    b₀ = √(2√3),

where c > 0 depends only on T₀ (`IsLaw.energy_diff_le`). Here 0 < e ≤ 1, T ≥ 2, 0 ≤ T₀ ≤ T ≤ R, the law has mean 0, and all its points lie in [−R, R]. The small term is 5T√e + 2/√T. The number b₀³/9 is the C of the written proof: its power 2/3 is √κ (`aStar_sq`, `aStar_cube`).

### The sum over the nodes (`Upper.lean`)

Take a graph with at most S internal nodes, S ≥ 1 and 0 < p < 1, and a label U of its vertices with U(v) = p U(v_1) + (1 − p) U(v_0) at each internal node v, with the value 0 at the root and with ∑ P s² D² = 1. So the label of the sink that is reached has mean 0 and variance 1. The written proof uses Hölder's inequality. The Lean proof uses x² ≤ 2x³/(3k) + k²/3 with k > 0 for x = √(P|D|) at the nodes with |D| ≤ ηe, and P s²|D| ≤ P s² D²/(ηe) at the others, where ηe > 0. For δ > 0 and T₀ ≥ 0 the result `flow_le` is

    Λ ≤ σ(√κ + δ − c' ∫_{−T₀}^{T₀} (u − u*)² dx) + K,    σ = (S s²)^{1/3},

where c' > 0 depends only on T₀ and K only on δ and T₀. Theorem 1(a) and Proposition 6 follow by dropping the integral.

### Theorem 2 (`UniformLaw.lean`, `Uniform.lean`)

Take decision graphs G_k with at most S_k internal nodes, 0 < p_k < 1, w_k > 0, S_k s_k² → ∞ and EV(G_k)/(g_k (S_k/s_k)^{2/3}) → κ. Then `flow_le` forces the integral of (u_k − u*)² over [−T, T] to tend to 0 for every fixed T ≥ 0 (`tendsto_distSq`). The functions u_k and u* have Lipschitz constant 1, so u_k(x) = E|L_k − x| tends to u*(x) for every x (`tendsto_stdPot`). For every ε > 0 a bounded continuous function is within ε(1 + y²) of a finite linear combination of functions y ↦ |b − y| (`exists_hat_approx`). The uniform law has the second moment 1, and so has L_k for all large k, when the explained variance is positive. This gives the convergence in law. Quantile functions and subsequences are not used.

### The lower bound (`Plays.lean`, `Sweeps.lean`, `RoundCost.lean`, `Parameters.lean`, `Rounds.lean`, `Lower.lean`)

The written proof builds the graph from the root and moves masses along layers of uniform laws. The Lean proof builds it from the sinks to the root.

- Each vertex has a pair: the mean of the label from there on, and the mean of 2cZℓ − c²ℓ², where Z is the sum of the centred bits. A node takes the pairs a and b of its two ends to the pair `mix p c a b`, which is linear in (a, b).
- In a relaxed construction the ends of a node may be any points of the convex hull of the pairs so far. Such a point need not be the pair of a vertex. But since the map is linear, for every point z of the hull after m ≤ n nodes there is a graph with at most m internal nodes and an explained variance of at least w² z₂, where z₂ is the second coordinate of z (`exists_graph_of_relaxed`). This replaces the approximate splitting of masses in Lemmas 7 and 8.
- With c = 1 the sinks give the parabola −x². Let B ≥ 0 and a, b, σ, D > 0 with h = (1 − p)D(2 − BD − 2σ) > 0. Then a round of sweeps with the jump size D raises the known parabola from A − Bx² to A + a − λ − (B + b)x², with the loss λ = h + B(pD)²/4 and a bound for the number of nodes (`raise_parabola`). The sweeps are those of Lemma 9 in reverse order. The rounds take the place of the layers of Lemma 10.
- After all rounds the value (1 − δ)J²/3 is reached at the mean label 0 with at most 3J³/(8p(1 − p)) nodes, for all large J (`exists_relaxed`). In place of the Cauchy–Schwarz inequality of (6.1) the Lean proof uses that 2E[fL] − E[L²] is at most the explained variance (`le_explainedVar`).

## Table of the steps

"same" means that the theorem states the step, possibly under weaker hypotheses. "replaced" means that Lean proves the statement in the last column in its place, and does not prove the written step as it stands.

### Section 1

| Step of `proof.md` | Lean theorem | Relation | Remark |
|---|---|---|---|
| The tested bit is independent of the event that the node is visited | `visits_update` | replaced | whether a node is visited does not change when the bit that it tests is changed |
| Existence of U with U(v) = p U(v_1) + q U(v_0) and the given values at the sinks | `exists_harmonic` | replaced | U is defined by this recursion and not as a conditional mean |
| (1.1), the two formulas for U(v_1) and U(v_0) | `IsStep.za`, `IsStep.zb` | replaced | stated for a step of a law with mean 0, which is where the proof uses them; for other labels Lean has only the recursion U(v) = p U(v_1) + q U(v_0) (`Harmonic`), of which the two formulas are a rearrangement |
| (1.2), first identity | `Harmonic.bitVar_final` | same | |
| (1.2), second identity | `bitMean_bitSum_mul_final` | same | as E[f L], and E f = 0 by `bitMean_bitSum`; for one bit `bitMean_centred_final` |
| Lemma 1, the inequality | `lemma_one` | same | with Var(L) multiplied to the other side |
| Lemma 1, equality for L = E[f given the sink] | `lemma_one_eq` | same | with Var(L) multiplied to the other side |
| The evolution of the waiting masses, from δ_0 to the law of L | `sum_massAfter`, `massAfter_univ`, `massAfter_nonneg`, `chain_le` | same | the masses are kept at the vertices, so two vertices at the same point are not merged |
| (1.3), the tent | `IsStep.pot_eq`, `IsStep.pot_nonneg`, `IsStep.pot_eq_zero` | replaced | the tent is nonnegative and vanishes at distance at least the length of D from y; the slopes are not stated |
| (1.4), t(y) = 2P s² D and the integral of t | `IsStep.pot_self`, `IsStep.integral_pot` | same | |
| Var(μ) as an integral of the potential | `IsLaw.integral_pot_sub` | replaced | the integral of u(x) − \|x\| over [−R, R] is the variance, if the atoms lie in [−R, R] |
| Profiles H, the duality (1.5) and the monotonicity (1.6) | `IsLaw.abs_le_pot`, `IsStep.pot_nonneg` | replaced | the Lean proof has no quantile functions; it uses \|x\| ≤ u(x) and that a step raises the potential |

### Sections 2 to 5

| Step of `proof.md` | Lean theorem | Relation | Remark |
|---|---|---|---|
| The functional Ψ, (2.1) | `energy` | replaced | the integral of the density above over [−R, R] |
| Lemma 2 | `hasDerivAt_energy` | replaced | the derivative of `energy` for e > 0 when the potential and the slope move linearly in time and the potential falls at no point |
| Lemma 3 | `integral_dstep_ge`, `IsStep.deriv_ge` | replaced | the lower bound for the derivative of `energy`, a term at y plus an integral of the tent, for e > 0 and all positions, the ends of the step included, in [−R, R] |
| Lemma 3, a step never lowers the functional | `IsStep.energy_step_mono` | replaced | for `energy` with e > 0 and all positions, the ends of the step included, in [−R, R] |
| Lemma 4 | `IsLaw.energy_diff_le`, `aStar_sq`, `aStar_cube` | replaced | the bound for `energy` of a law with mean 0 and variance 1, with the constant b₀³/9, the small term and a loss for the distance from u*, under the conditions on e, T, T₀ and R given above |
| Lemma 4, equality for the profile of a uniform distribution | `integral_starGain` | replaced | the integral that u* contributes to the bound is exactly b₀³/9 |
| (4.1) and (4.2) | `coef_cmp` | replaced | (α + β)/4 changes at most by the factors 1 ± κ when v + x and v − x change by at most κe |
| Lemma 5 | `IsStep.energy_step_gain` | replaced | gain of at least (1 − 3η) s² (P\|D\|)^{3/2} for `energy` if e > 0, 0 ≤ η ≤ 1/3, \|D\| ≤ ηe and all positions, the ends of the step included, lie in [−R, R]; P may be any mass that waits at y |
| Lemma 5, the last inequality between means | `gain_amgm` | replaced | P d √(P d) ≤ 2P² d a + P d²/(8a) for a > 0 |
| (5.1) | `sqrt_explainedVar_le` | replaced | combined with `flow_le`; the identity itself is in `exists_labels` and `bitMean_bitSum_mul_final` |
| Proposition 6 | `proposition_six` | same | |
| (5.2), (5.3) and the four classes of nodes | `flow_le` | replaced | two classes, \|D\| ≤ ηe and \|D\| > ηe |
| The two uses of Hölder's inequality, (5.4) | `sq_le_cube`, `flow_le` | replaced | x² ≤ 2x³/(3k) + k²/3 with k = κ^{1/4}/σ at the nodes with \|D\| ≤ ηe, the quadratic estimate at the others, and the bound for Λ above |
| Theorem 1(a) | `upper_bound` | same | |

### Section 6

| Step of `proof.md` | Lean theorem | Relation | Remark |
|---|---|---|---|
| The assumption p ≤ 1/2 | `exists_relaxed` | replaced | the construction works for every p with 0 < p < 1 |
| Every node tests its own feature | `realised_insert` | same | the node with number k tests the feature with number k |
| The splitting game and (6.1) | `le_explainedVar`, `exists_graph_of_realised` | replaced | a pair with second coordinate z belongs to a graph with explained variance at least w² z |
| Lemma 7 | `exists_graph_of_relaxed` | replaced | if a relaxed construction with m ≤ n nodes, whose ends may be any points of the convex hull, reaches a point z of the hull with second coordinate z₂, then some graph with at most m internal nodes has an explained variance of at least w² z₂; masses are not split |
| Lemma 8 | `Known.interpolate` | replaced | if values are known at two points, the linear interpolation is known between them, without extra nodes |
| Lemma 9 | `sweep`, `sweeps` | replaced | one sweep and successive sweeps from the sinks to the root, with the number of nodes and the values reached |
| Lemma 10 | `raise_parabola`, `round_cost` | replaced | one round raises a parabola, with explicit loss and an explicit bound for the number of nodes, under the conditions given above |
| 6.4, the planned process and the auxiliary nodes | `rounds` | replaced | the rounds after one another; there are no auxiliary nodes |
| 6.4, the number of main nodes, Λ and the variance | `exists_parameters`, `exists_relaxed` | replaced | the value (1 − δ)J²/3 needs at most 3J³/(8p(1 − p)) nodes, for all large J |
| 6.4, the conclusion | `exists_near_optimal`, `lower_bound` | same | |
| The fair-sign value | `cStar_eq`, `cStar_pow`, `exchangeScale_half` | same | (c*)³ = 256/243, and the scale is 2^{2/3} S^{2/3} |

### Section 7

| Step of `proof.md` | Lean theorem | Relation | Remark |
|---|---|---|---|
| L_k has mean 0 and variance 1 | `exists_labels`, `Harmonic.bitMean_final`, `Harmonic.bitMean_final_sq` | same | the value at the root is 0 and ∑ P s² D² = 1, and the two identities turn this into mean 0 and variance 1; for positive explained variance, which holds for all large k by `eventually_explainedVar_pos` |
| The functional of L_k tends to its maximal value, and r_k tends to M in measure | `tendsto_distSq` | replaced | the integral of (u_k − u*)² over [−T, T] tends to 0 |
| Convergence of the quantile functions | `tendsto_stdPot` | replaced | u_k(x) tends to u*(x) for every x |
| The limit is the uniform law | `uniformMean_abs`, `exists_hat_approx`, `tendsto_uniform` | replaced | u* is the potential of the uniform law on [−√3, √3], and convergence is stated for bounded continuous functions |

### Section 8

| Step of `proof.md` | Lean theorem | Relation | Remark |
|---|---|---|---|
| Theorem 3, upper bound | `explainedVar_le_size` | same | with the size of the graph in place of S |
| Theorem 3, lower bound | `realised_first_one` | replaced | the value of this graph is computed from the last node to the root; it is a lower bound for the explained variance |
| (1 − (1 − p)^S)/p ≥ S − pS(S − 1)/2 | `one_sub_pow_ge_quadratic` | same | multiplied by p |
| Theorem 3, the limit | `rare_ones_limit` | same | the proof uses `one_sub_pow_ge`, 1 − (1 − p)^S ≥ Sp(1 − Sp) |
| √EV = Σ w_i b_i | `exists_labels`, `sum_mul_corr` | same | |
| Bessel's inequality Σ b_i² ≤ 1 | `bitMean_mul_sq_le`, `bitMean_signSum_sq` | replaced | (E[(Σ c_i ξ_i) L])² ≤ (Σ c_i²) E[L²] |
| B ≤ 2Λ | `sum_abs_corr_le` | same | |
| B² ≤ (1 + δ')² c* S^{2/3} | `arbitrary_weights_bound` | replaced | inside this proof, with 1 + η in place of (1 + δ')² |
| The cases n ≤ d and n > d, and w_i ≤ (w_i − w_d)_+ + w_d | `exists_threshold`, `sum_le_of_threshold` | replaced | one threshold θ for both cases: the weight that follows the first d weights, or 0 if there is none |
| The last Cauchy–Schwarz inequality | `split_sq_le` | replaced | (√N + θβ)² ≤ (1 + c)(1 + η)W for the numbers of this step |
| Corollary 4 | `arbitrary_weights_bound` | same | |
| LIN = ⌈S^{2/3}⌉ and OPT/LIN → c* as S → ∞, for fair signs with all weights 1 and n(S) ≥ S | `equal_weights_ratio` | same | |
| No constant below c* can replace 1 + c* | `arbitrary_weights_constant` | same | |

### Section 9

Section 9 of `proof.md` describes an earlier test script, written together with the informal proof and not included in this package. No step of the proof rests on it, and it has no counterpart in Lean. The program of the paper, in the folder `paper` of this package, is another one. The section "Computations" of `README.md` says what it checks.
