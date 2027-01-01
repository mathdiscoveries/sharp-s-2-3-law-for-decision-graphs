# Sharp S^(2/3) law for decision graphs

Lean 4 (`v4.35.0`) and Mathlib (`v4.35.0`) formalization. All 12 theorems compared in
`comparator.json` are proved in the library `SharpLawExactWorthNodeDecision`, with 0 `sorry`, 0 `native_decide` and no
assumed result from the literature. `Challenge.lean` states the 12 theorems with 12 intentional `sorry` placeholders.
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Page of the result: https://mathdiscoveries.org/results/sharp-s-2-3-law-for-decision-graphs

## The model

- X_1, …, X_n are independent bits with Pr(X_i = 1) = p, 0 < p < 1. The target is f = w ∑ (X_i - p) with w > 0. Put s = √(p(1 - p)) and g = w² s². Fair signs ξ_i = 2X_i - 1 are the case p = 1/2.
- A decision graph is a finite directed acyclic graph with one root, internal nodes and sinks. Each internal node tests one bit and has two out-edges, one for each outcome. No path tests a bit twice, and branches may merge. The size is the number of internal nodes.
- The graph predicts E[f | sink]. Its explained variance is EV(G) = Var(E[f | sink]), and OPT(S) is the maximum of EV(G) over graphs with at most S internal nodes.
- κ = 4/3^(5/3) and c* = (256/243)^(1/3).
- For weights w_1 ≥ … ≥ w_n > 0, LIN(w, k) = w_1² + … + w_min(k, n)², and OPT(w, S) is the maximum for f = ∑ w_i ξ_i.

## Compared theorems

Theorem numbers in this list refer to the informal statement in `sources/target.md`.

1. `sharp_exchange_law` (Main result, Theorems 1 and 2 together). (1) 0.640999 < κ < 0.641, c* = 2^(2/3) κ and 1.017523 < c* < 1.017524. (2) For fair signs of weight 1 and any n(S) ≥ S, OPT(S)/S^(2/3) tends to c* as S → ∞. (3) For fixed 0 < p < 1, any n(S) ≥ S and any weights w(S) > 0, OPT(S)/(g (S/s)^(2/3)) tends to κ as S → ∞. (4) The upper bound of Theorem 1(a). (5) The lower bound of Theorem 1(b). (6) The convergence of Theorem 2.
2. `upper_bound` (Theorem 1(a)). For every δ > 0 there is M such that OPT(S) ≤ (1 + δ) κ g (S/s)^(2/3) for all n, all 0 < p < 1, all w > 0 and all S ≥ 1 with S p(1 - p) ≥ M.
3. `lower_bound` (Theorem 1(b)). For all 0 < p < 1 and δ > 0 there is S_0 such that OPT(S) ≥ (1 - δ) κ g (S/s)^(2/3) for all S ≥ S_0, all n ≥ S and all w > 0.
4. `exchange_rate_limit` (Theorem 1, fixed bias). Let 0 < p < 1 be fixed, and let n(S) ≥ S and w(S) > 0 be any functions of S. Then OPT(S)/(g (S/s)^(2/3)) tends to κ as S → ∞.
5. `fair_sign_limit` (Theorem 1, fair signs). For fair signs of weight 1 and any n(S) ≥ S, OPT(S)/S^(2/3) tends to c* as S → ∞. Moreover c* = 2^(2/3) κ and 1.017523 < c* < 1.017524.
6. `near_optimal_uniform` (Theorem 2). Let G_k be decision graphs with at most S_k internal nodes for parameters n_k, 0 < p_k < 1, w_k > 0, with S_k p_k(1 - p_k) → ∞ and EV(G_k)/(g_k (S_k/s_k)^(2/3)) → κ. Then E[f | sink]/√EV(G_k) converges in law to the uniform distribution on [-√3, √3]. For every fixed 0 < p < 1 such graphs exist with w = 1 and n = S.
7. `rare_ones_bounds` (Theorem 3, bounds). Let 0 < p ≤ 1/2, w > 0 and n ≥ S ≥ 1. Then g (1 - (1 - p)^S)/p ≤ OPT(S) ≤ g S.
8. `rare_ones_limit` (Theorem 3, limit). Along every sequence of parameters with 0 < p_k ≤ 1/2, w_k > 0, n_k ≥ S_k ≥ 1 and S_k p_k → 0, OPT(S_k)/(g_k S_k) tends to 1.
9. `arbitrary_weights_bound` (Corollary 4). For every δ > 0 there is S_1 such that for all S ≥ S_1, all n and all weights w_1 ≥ … ≥ w_n > 0, OPT(w, S) ≤ (1 + c* + δ) LIN(w, ⌈S^(2/3)⌉) for f = ∑ w_i ξ_i with fair signs ξ_i.
10. `arbitrary_weights_constant` (Corollary 4, the constant). The statement of Corollary 4 is false if 1 + c* is replaced by a constant C < c*.
11. `path_ends_at_sink` (Setting, paths). In every decision graph every input ends at a sink.
12. `optimum_attained` (Setting, the maximum). For every function f of the n bits, every real p and every S, some decision graph with at most S internal nodes attains the largest value of the finite sum `explainedVar p G f` over all such graphs, and `optEV p f S` is this value. For 0 < p < 1 the sum is the explained variance EV(G), and the value is OPT(S). For p < 0 or p > 1 the weights of the inputs can be negative, and the sum need not be a variance.

## Files

- `Challenge.lean`: the definitions and the 12 statements, importing only Mathlib.
- `Solution.lean`: imports the library, which proves the same statements.
- `SharpLawExactWorthNodeDecision/Main.lean`: the main result `sharp_exchange_law`. The table in `BARRIERS.md` names the
  modules of the other compared theorems.
- `SharpLawExactWorthNodeDecision/Remarks.lean`: further statements of the written proof that no compared theorem uses.
- `SharpLawExactWorthNodeDecision/Sanity.lean`: a witness for each compared theorem that takes variables or hypotheses
  (10 of the 12), one more witness for the hypotheses of Theorem 2, and at least one holding and one failing test for
  each definition and structure in `Defs.lean`.
- `SharpLawExactWorthNodeDecision/Verify.lean`: `#print axioms` for 394 explicitly listed declarations, which are
  328 theorems, the 12 compared ones among them, and 66 definitions, structures and inductive types. The answers
  contain only `propext`, `Classical.choice` and `Quot.sound`.
- `BARRIERS.md`: the status of each compared theorem.
- `sources/`: the informal statement and proof, the two search logs, and the places where the Lean proof
  takes another route.
- The folder `paper`: the programs of the paper. The README there names their edition, and the section on computations
  below says what they check.

Build with `lake exe cache get` and `lake build`.

## Computations

No proof in this package, written or in Lean, rests on a computation. Two different programs are mentioned.

- Section 9 of `sources/proof.md` and `sources/lean-proof.md` describe an earlier test script, written together with the
  informal proof. This package does not include it. What Section 9 of `sources/proof.md` says about exact and
  floating-point arithmetic is about that script only.
- The checking program in the folder `paper` is another one, written for the paper. It compares the constants in exact
  rational arithmetic. It tests the two identities behind the energy at 200 rational points. On 60 random graphs it tests, also in exact
  rationals, the two sum formulas (1) of the paper, the inequality of Lemma 1 in `sources/proof.md` and the bound of the
  explained variance by s² times the number of nodes reached. In floating point it tests the gain of a step and the
  final value of the energy on 200 random laws. It carries out two rounds of the construction, for p = 1/2 and
  p = 3/10, on exact grids with heights in floating point. It builds four explicit graphs for fair signs in floating point
  and computes an exact rational lower bound for the explained variance of the largest. It has no test of the
  embedding in Lemma 8 of `sources/proof.md`.

## Prior work

The searches of December 25, 2026 are listed in `sources/litsearch.md`, and those of December 26, 2026 in
`sources/litsearch-later.md`, which also names the services whose requests were stopped by our own daily limits, refused or not answered. The searches logged there did
not find the theorems of this package.

`sources/litsearch-later.md` stands as it was written. Five points in it need a correction.

- The claim at its head leaves out conditions. The law with the constant 4/3^(5/3) holds for each fixed 0 < p < 1 as S
  tends to infinity, with n ≥ S. The uniform law is a limit in law of the standardized predictions E[f | sink]/√EV(G_k).
  It is for decision graphs G_k with at most S_k internal nodes, 0 < p_k < 1 and w_k > 0, along sequences with
  S_k p_k(1 - p_k) → ∞ and EV(G_k)/(g_k (S_k/s_k)^(2/3)) → κ. It is not enough that each graph is optimal. If n = 1 and
  the bit is fair, the graph that tests this bit is optimal for every S ≥ 1, and its prediction has only two values.
- Candidate C9 (Tan, Agarwal and Yu, arXiv:2110.09626) is marked `core`. The CORE searches did not return it. It comes
  from the web search of December 25, candidate C6 in `sources/litsearch.md`.
- Candidate C10 (Zhu and Shoaran, arXiv:2110.00392) is marked `core`. The CORE searches did not return it. It comes from
  the arXiv search of December 25, candidate C5 in `sources/litsearch.md`.
- Candidate C11 (Mansour and McAllester) says "full text read". The full text was opened. Sections 1, 2 and 4 and
  Theorem 3.5 were read.
- The table lacks one search. OpenAlex was asked at 2026-12-26T04:30:01Z for "controlled diffusion on graphs toppling
  moves transport mass maximum overhang". It reported 24 works and returned 10. One of the 10 is related, the paper of
  Florescu, Peres and Rácz listed below.

The rows of `sources/litsearch.md` stand as they were written. Nine points in it need a correction.

- Restatement A, "Function & normalization", writes the explained variance as a sum over the sinks u that has the factor
  μ_p(A_u)^(-1), where μ_p(A_u) is the probability of the sink. The formula is for 0 < p < 1. Then every sink of a
  decision graph has positive probability, because every vertex can be reached from the root and no path tests a bit
  twice. For p = 0 or p = 1 a graph with one test already has a sink of probability 0 if its two edges lead to different
  sinks, and the factor is not defined.
- Restatement A, item 1 ends with "For fair signs (p = 1/2, unit weights), OPT(S)/S^(2/3) → c* = (256/243)^(1/3)". This
  sentence leaves out a condition. The limit is for S → ∞ with n(S) ≥ S. For a fixed n the explained variance is at most n,
  so the ratio tends to 0.
- Restatement A, item 3 begins with "For p ≤ 1/2 and n ≥ S ≥ 1". This leaves out 0 < p and w > 0. The bounds are for
  0 < p ≤ 1/2, w > 0 and n ≥ S ≥ 1, since the lower bound divides by p. The limit of OPT(S)/(g S) is along sequences of
  parameters with these conditions and S p → 0, since the ratio divides by g S and g = w² p(1 - p).
- Restatement A, "Search executed", says of ten results of Google Scholar that none of them "proves or implies" the law or
  the uniform limit. Three of the ten are candidates in that file: C1, C2 and C4. For the other seven the file records no
  reading, only that the search returned them.
- Restatement B leaves out conditions. The two-sided law is for each fixed p. The uniform limit law is for graphs
  with at most S_k internal nodes and S_k p_k(1 - p_k) → ∞ whose explained variance, divided by g_k (S_k/s_k)^(2/3), tends
  to κ. The limit for Sp → 0 needs 0 < p ≤ 1/2, w > 0 and n ≥ S ≥ 1.
- Candidate C2 gives the level-one bound of Lee, Pyne and Vadhan as Theorem 6. The form with the factor Pr[B = 0] is
  their Lemma 18. Theorem 6 is the bound for every level.
- Candidate C4 says that the lower bound of Brody and Verbin was "retracted in favor of Steinberger CCC 2013". Their notice
  retracts the proof only. It says that the lower bound still holds, by the later proof of Steinberger.
- Candidate C6 says that Tan, Agarwal and Yu do not analyze Bernoulli sums. Their abstract does not show that, and their
  Theorem 5.3 treats additive Boolean models with independent Bernoulli covariates. The difference from this package is
  another one. Their bounds are for the error of trees without merging, and the theorems here give the sharp law for graphs
  with merging.
- Candidates C3, C5 and C6 were read in abstract for that log, and the row of C4 names only the abstract and Section 1.
  What these rows say that the works do not contain is not shown by such a reading.

One more correction concerns both files. Under "Not searched", each has an entry on the ECCC server and the report of
Braverman, Garg and Zamir. `sources/litsearch.md` says that the report was "obtained and read in full", and
`sources/litsearch-later.md` says that it "was read in the NSF public-access copy instead". These are two readings of the
same copy.

- The reading of December 25, 2026 is recorded as a full one. Row C1 of `sources/litsearch.md` names Theorems 1.2, 5.2
  and 5.5 and Lemma 5.16. This package has no further record of what was read then.
- The reading of December 26, 2026, for the paper, was not a full one. The copy was opened, and Theorem 5.2, Lemma 5.16
  and Remark 4.6 were read. The description of the work in the list below rests on these places.

Six of the works below are in neither list of candidates: Braverman, Garg and Woodruff, Kalai, Chen, Lyu, Tal and Wu,
Lin Tao, Agrawal, and the work of Berg, Ordentlich and Shayevitz on hypothesis testing. Three of them were among the
results of logged searches. The Google Scholar search of December 25 returned Chen, Lyu, Tal and Wu, the OpenAlex search
of December 26 for "tight space complexity of the coin problem" returned Braverman, Garg and Woodruff, and arXiv searches
of December 26 returned Agrawal. They were not selected as candidates then. The saved results do not show the other three.
All six were opened directly on December 26, 2026.

The works below are related.

- Mark Braverman, Sumegha Garg and Or Zamir, *Tight Space Complexity of the Coin Problem* (2021), [ECCC version](https://eccc.weizmann.ac.il/report/2021/083). The size of ordered read-once programs with two final states that solve the coin problem is of order β^(-3) for the bias β, with unspecified constants. The proof uses a game of splitting and merging masses. The places read do not treat explained variance.
- Mark Braverman, Sumegha Garg and David P. Woodruff, *The Coin Problem with Applications to Data Streams* (2020), [doi:10.1109/FOCS46700.2020.00038](https://doi.org/10.1109/FOCS46700.2020.00038), [public-access copy](https://par.nsf.gov/servlets/purl/10249161). For algorithms that read fair bits in order, Theorem 13 bounds the variance of the number of ones that the last memory state explains by the information the states hold. The constants are unspecified, and test nodes are not counted.
- Lijie Chen, Xin Lyu, Avishay Tal and Hongxun Wu, *New PRGs for Unbounded-Width/Adaptive-Order Read-Once Branching Programs* (2023), [doi:10.4230/LIPIcs.ICALP.2023.39](https://doi.org/10.4230/LIPIcs.ICALP.2023.39). Corollary 21 bounds the sum of the absolute Fourier coefficients of a given level for adaptive read-once programs of bounded width with Boolean output.
- Adam Kalai, *Learning Monotonic Linear Functions* (2004), [doi:10.1007/978-3-540-27819-1_34](https://doi.org/10.1007/978-3-540-27819-1_34). Upper bounds for the size of regression graphs that reach a given squared error on monotone Lipschitz functions of additive functions (Theorem 1). The theorem states no lower bound for graphs and no sharp constant.
- Chin Ho Lee, Edward Pyne and Salil Vadhan, *Fourier Growth of Regular Branching Programs* (2022), [doi:10.4230/LIPIcs.APPROX/RANDOM.2022.2](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2022.2). Bounds the sum of the absolute Fourier coefficients of a given level for regular read-once branching programs with Boolean output.
- Gil Cohen, Anat Ganor and Ran Raz, *Two Sides of the Coin Problem* (2014), [doi:10.4230/LIPIcs.APPROX-RANDOM.2014.618](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.618). Concerns read-once branching programs of bounded width that distinguish biased from fair bits.
- Joshua Brody and Elad Verbin, *The Coin Problem, and Pseudorandomness for Branching Programs* (2010), [full version](https://www.cs.swarthmore.edu/~brody/papers/CoinProblemFullVersion.pdf). Studies the coin problem for read-once branching programs of bounded width.
- Bingzhao Zhu and Mahsa Shoaran, *Tree in Tree: from Decision Trees to Decision Graphs* (2021), [arXiv:2110.00392](https://arxiv.org/abs/2110.00392). A learning method that grows decision graphs for classification. The opening page, which was read, states no asymptotic law for explained variance.
- Yan Shuo Tan, Abhineet Agarwal and Bin Yu, *A cautionary tale on fitting decision trees to data from additive models: generalization lower bounds* (2021), [arXiv:2110.09626](https://arxiv.org/abs/2110.09626). Lower bounds for the squared error of decision trees, without merging, on sparse additive models.
- Mike Paterson, Yuval Peres, Mikkel Thorup, Peter Winkler and Uri Zwick, *Maximum Overhang* (2009), [doi:10.4169/000298909X474855](https://doi.org/10.4169/000298909X474855), [arXiv:0707.0093](https://arxiv.org/abs/0707.0093). Bounds the overhang of a stack of blocks through moves of mass. Its spread inequality, Lemma 4.4, gives the bound for every S in a remark of the companion paper, which is not a compared theorem.
- Laura Florescu, Yuval Peres and Miklós Z. Rácz, *Optimal Control for Diffusions on Graphs* (2018), [doi:10.1137/17M1125923](https://doi.org/10.1137/17M1125923), [arXiv:1703.09892](https://arxiv.org/abs/1703.09892). The number of moves that carry a given mass out of a ball in a graph. A move spreads some or all of the mass of a vertex equally over its neighbours.
- Lin Tao, *Transition Score Leakage in Finite-State Binary Testing* (2026), [hexagon:2612.04629](https://hexagonmath.org/abs/2612.04629v1). Lemma 7.1 concerns Markov transitions on an acyclic graph with at most N vertices, end vertices included. The law of the start does not depend on the parameter, the positive transition probabilities are differentiable at 0 with fixed support near 0, and their logarithmic derivatives at 0 have mean 0 and size at most D at every vertex that is not an end vertex. Then the derivative at 0 of the probability of a set of end vertices has size at most √2 D (N + 1)^(1/3). The proof uses splits and merges of mass. In the proof the second moment after L splits is at most (√2 L)^(2/3). The lemma states no sharp constant for explained variance and no limit law.
- Rohit Agrawal, *Coin Theorems and the Fourier Expansion* (2020), [arXiv:1906.03743](https://arxiv.org/abs/1906.03743). Proposition 2.1: for a function of n signs with values ±1 and |ε| ≤ 1/√n, its mean under independent signs of mean ε minus its mean under fair signs differs from ε times the sum of its first-level Fourier coefficients by at most nε².
- Tomer Berg, Or Ordentlich and Ofer Shayevitz, *Binary Hypothesis Testing with Deterministic Finite-Memory Decision Rules* (2020), [arXiv:2005.07445](https://arxiv.org/abs/2005.07445). Hypothesis tests by time-invariant machines with S states.
- Yishay Mansour and David McAllester, *Boosting Using Branching Programs* (2002), [doi:10.1006/jcss.2001.1796](https://doi.org/10.1006/jcss.2001.1796). Under a weak learning hypothesis an index that bounds the training error of greedily grown leveled branching programs is guaranteed to fall exponentially in the square root of the size (Theorem 3.5). The theorem gives no constant for a fixed target.
- Tomer Berg, Or Ordentlich and Ofer Shayevitz, *Deterministic Finite-Memory Bias Estimation* (2022), [arXiv:2206.09390](https://arxiv.org/abs/2206.09390), read only in abstract. Estimation of a bias by time-invariant machines with S states.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
