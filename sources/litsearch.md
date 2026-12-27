# Search log

> This package omits the external script described here.

Claim: The sharp S^(2/3) law: the exact worth of an S-node decision graph on sums of independent bits

## Restatements

### Restatement A (TCS / Boolean & Fourier Analysis of Read-Once Branching Programs)
- **Objects:** A decision graph $G$ with at most $S$ internal nodes, two out-edges per internal node, unrestricted sinks, and no repeated feature along any root-to-sink path is a general (non-oblivious) **read-once branching program (ROBP)** (equivalently, a **free binary decision diagram, FBDD**) of internal size $\le S$ with arbitrary output alphabet.
- **Function & normalization:** Under the product measure $\mu_p = \mathrm{Ber}(p)^{\otimes n}$ on $\{0,1\}^n$, $f(x) = w\sum_{i=1}^n (x_i - p)$ has single-coordinate variance $g = w^2 s^2$ where $s = \sqrt{p(1-p)}$. The explained variance $\mathrm{EV}(G) = \mathrm{Var}(\mathbb{E}[f \mid \text{sink}])$ equals the squared $L_2(\mu_p)$ norm of the orthogonal projection of $f$ onto the subspace of sink-measurable functions: $\sum_{u \in \text{sinks}} \mu_p(A_u) (\mathbb{E}[f \mid A_u])^2 = w^2 \sum_{u} \mu_p(A_u)^{-1} \left(\sum_{i=1}^n \mathrm{Cov}(\mathbf{1}_{A_u}, X_i)\right)^2$.
- **Statement & quantifiers:**
  1. Uniformly over all $n \ge 1, p \in (0,1), w > 0$, and $S \ge 1$ with $S p(1-p) \ge M(\delta)$, $\mathrm{OPT}_{n,p,w}(S) \le (1+\delta)\kappa g (S/s)^{2/3}$ with $\kappa = 4/3^{5/3}$; for fixed $p \in (0,1)$ and $n \ge S \ge S_0(p,\delta)$, $\mathrm{OPT}_{n,p,w}(S) \ge (1-\delta)\kappa g (S/s)^{2/3}$. For fair signs ($p=1/2$, unit weights), $\mathrm{OPT}(S)/S^{2/3} \to c^* = (256/243)^{1/3}$.
  2. For any sequence with $S_k p_k(1-p_k) \to \infty$ and $\mathrm{EV}(G_k)/(g_k (S_k/s_k)^{2/3}) \to \kappa$, $\mathbb{E}[f \mid \text{sink}]/\sqrt{\mathrm{EV}(G_k)} \Rightarrow \mathrm{Unif}[-\sqrt{3}, \sqrt{3}]$.
  3. For $p \le 1/2$ and $n \ge S \ge 1$, $g(1-(1-p)^S)/p \le \mathrm{OPT}_{n,p,w}(S) \le gS$, so $\mathrm{OPT}/(gS) \to 1$ as $Sp \to 0$.
  4. For fair signs with arbitrary weights $w_1 \ge \dots \ge w_n > 0$, $\mathrm{OPT}(w,S) \le (1 + c^* + \delta)\sum_{i=1}^{\min(\lceil S^{2/3}\rceil, n)} w_i^2$ for $S \ge S_1(\delta)$.
- **Search leads (uncertain translations):** level-1 Fourier weight / total influence of read-once branching programs; branching program size lower bounds for Majority, Threshold, and Sum; coin problem space/size complexity in ROBPs; correlation of FBDDs / ROBPs with linear functions.
- **Search executed:** `scholar` (Serper) with query `"read-once branching program" ("Fourier" OR "coin problem" OR "linear function")` -> 10 results returned (including Braverman-Garg-Zamir FOCS 2021 / ECCC TR21-083, Lee-Pyne-Vadhan RANDOM 2022, Brody-Verbin FOCS 2010, Reingold-Steinke-Vadhan 2013, Chen-Lyu-Tal-Wu ICALP 2023, Steinberger CCC 2013); none proves or implies the sharp explained-variance $S^{2/3}$ law or uniform prediction limit.

### Restatement B (Probability / Stochastic Control & Information Theory: Finite-State Adaptive Sampling & Martingale Compression)
- **Objects:** An $S$-node decision graph is a directed acyclic finite-state adaptive querying protocol with at most $S$ transient states and unrestricted absorbing states, querying distinct i.i.d. $\mathrm{Ber}(p)$ variables $X_1, \dots, X_n$ without replacement along each path.
- **Objective & normalization:** Predicting $\hat{f} = \mathbb{E}[f \mid \text{sink}]$ minimizes mean squared error $\mathbb{E}[(f - \hat{f})^2] = \mathrm{Var}(f) - \mathrm{EV}(G)$ among all estimators measurable with respect to the absorbing state; maximizing $\mathrm{EV}(G)$ is equivalent to maximizing the variance of the stopped/compressed random walk $f = w\sum_{i=1}^n (X_i - p)$ retained by an $S$-transient-state DAG.
- **Statement & quantifiers:** In the diffusive regime $S p(1-p) \to \infty$ (with $n \ge S$ for attainability), the maximum retained variance scales as $(\kappa + o(1)) g (S/s)^{2/3}$ with $\kappa = 4/3^{5/3}$, and any asymptotically optimal $S$-state DAG protocol yields standardized terminal predictions converging in law to $\mathrm{Unif}[-\sqrt{3}, \sqrt{3}]$. In the rare-event regime $Sp \to 0$, the optimum scales as $(1+o(1)) g S$.
- **Search leads (uncertain translations):** finite-memory / finite-state estimation of Bernoulli sums or coin bias (Cover-Hellman); space-time state complexity of random walks / Brownian motion; optimal quantization or trellis/DAG state complexity for linear regression / variance maximization.
- **Search executed:** Keyed `core` was unavailable due to daily cap (`CORE_DAY_CAP: 950 CORE requests today, UTC`); searched fallback on free source `arxiv` with query `("finite-state" OR "finite-memory" OR "bounded-memory" OR "branching program") AND (Bernoulli OR "random walk") AND variance` -> 6 results returned (all distinct topics: elephant random walks, correlated random walks, HMM importance sampling, discrete monitoring, birth-death processes, LM diversity); supplemental web searches on finite-state Bernoulli estimation and decision-tree additive-model lower bounds likewise returned no prior proof of this claim.

## Searches

| time_utc | engine | query | total | returned | out |
|---|---|---|---|---|---|
| 2026-12-25T19:03:53Z | arxiv | "decision graph" AND (variance OR linear OR Bernoulli) | 3 | 3 | records/20261225T190353Z-arxiv-decision-graph-and-variance-or-linear-or.json |
| 2026-12-25T19:04:08Z | hexagon | decision graph explained variance linear function | 0 | 0 | records/20261225T190408Z-hexagon-decision-graph-explained-variance-linear.json |
| 2026-12-25T19:04:10Z | datacite | ("decision graph" OR "branching program") AND (variance OR "linear function" OR "coin problem") | 5 | 5 | records/20261225T190410Z-datacite-decision-graph-or-branching-program-and.json |
| 2026-12-25T19:05:53Z | oeis | 6,4,0,9,9,9 | 2 | 2 | records/20261225T190553Z-oeis-6-4-0-9-9-9.json |
| 2026-12-25T19:05:54Z | zbmath | decision graph variance | 45 | 10 | records/20261225T190554Z-zbmath-decision-graph-variance.json |
| 2026-12-25T19:06:32Z | scholar | "read-once branching program" ("Fourier" OR "coin problem" OR "linear function") |  | 10 | records/20261225T190632Z-scholar-read-once-branching-program-fourier-or-c.json |
| 2026-12-25T19:06:39Z | arxiv | ("finite-state" OR "finite-memory" OR "bounded-memory" OR "branching program") AND (Bernoulli OR "random walk") AND variance | 6 | 6 | records/20261225T190639Z-arxiv-finite-state-or-finite-memory-or-bounded.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | scholar | https://eccc.weizmann.ac.il/report/2021/083 | Tight Space Complexity of the Coin Problem | relative | Theorem 1.2, Theorem 5.2, Theorem 5.5, Lemma 5.16 (full text via par.nsf.gov/servlets/purl/10332140): proves size complexity Theta(beta^-3) for ordered Skip-Forward Read-Once Programs (SF-ROPs) with two terminal states solving the beta-biased coin problem (Ber(1/2+beta) vs Ber(1/2-beta)) via an L1 Mass Split-and-Merge Game with unspecified universal constant c>0; does not study explained variance (L2^2), sharp constants kappa=4/3^(5/3) or c*=(256/243)^(1/3), general p in (0,1), adaptive variable ordering, unrestricted sinks, or the uniform prediction limit. |
| C2 | datacite | doi:10.4230/lipics.approx/random.2022.2 | Fourier Growth of Regular Branching Programs | relative | Theorem 6 (full text via LIPIcs PDF): bounds L1,k Fourier weight of read-once regular branching programs of width w with s accept states (L1,1(B) <= min{Pr[B(U_n)=1](w-1), s Pr[B(U_n)=0]}); restricted to regular layered ROBPs and L1 Fourier norms rather than general S-node adaptive decision graphs maximizing explained variance of linear sums. |
| C3 | datacite | doi:10.4230/lipics.approx-random.2014.618 | Two Sides of the Coin Problem | relative | Abstract (OpenAlex): shows any Santha-Vazirani source with bias b < O(1/(log n)^(w-2)) fools length-n width-w read-once branching programs; concerns width-bounded ROBPs for binary distinguishing rather than internal-node-bounded decision graphs maximizing explained variance. |
| C4 | scholar | https://www.cs.swarthmore.edu/~brody/papers/CoinProblemFullVersion.pdf | The Coin Problem, and Pseudorandomness for Branching Programs | relative | Abstract & Section 1 (full text): studies width-w length-n read-once branching programs distinguishing Ber(1/2+beta)^n from Ber(1/2-beta)^n (lower bound retracted in favor of Steinberger CCC 2013); does not address S-node decision graphs, explained variance of linear sums, or sharp S^(2/3) asymptotics. |
| C5 | arxiv | arXiv:2110.00392v3 | Tree in Tree: from Decision Trees to Decision Graphs | relative | Abstract (arXiv): introduces Tree in Tree (TnT) empirical ML framework extending decision trees to decision DAGs for classification with reduced model size; contains no asymptotic explained-variance law or theoretical analysis for sums of independent Bernoulli features. |
| C6 | web | arXiv:2110.09626 | A Cautionary Tale on Fitting Decision Trees to Data from Additive Models: Generalization Lower Bounds | relative | Abstract (arXiv): proves squared-error generalization lower bounds for decision trees (without node merging) on sparse C^1 additive models using rate-distortion theory; does not analyze merging decision graphs/DAGs, Bernoulli sums, or the S^(2/3) exchange law. |

## Unavailable

- core: the external script exit 3 at 2026-12-25T19:06:33Z: "refused: cap CORE_DAY_CAP: 950 CORE requests today, UTC (cap 950)"

## Not searched

- CORE API (`core`): daily cap (`CORE_DAY_CAP: 950`) was already exhausted for the UTC day; Restatement B was searched via free `arxiv` and web search instead.
- ECCC direct server (`eccc.weizmann.ac.il`): returned a "Temporarily unavailable" notice during the search; the full text of the mandatory prior-art report ECCC TR21-083 (Braverman, Garg, Zamir, FOCS 2021) was obtained and read in full via the NSF Public Access Repository (`https://par.nsf.gov/servlets/purl/10332140`).
- Paywalled print monographs, non-open-access IEEE/Springer/ACM conference proceedings without public preprints, and unindexed seminar notes or unpublished theses were not searched in full text.

## Corrections

Added on 2026-12-26. The rows above stand as they were written.

- Candidate C2: Theorem 6 of Lee, Pyne and Vadhan bounds every level. The bound in brackets for level one, with the factor Pr[B(U_n)=0], is their Lemma 18, not Theorem 6.
- Candidate C4: the notice of Brody and Verbin retracts the proof of their lower bound only. It says that the lower bound still holds, by the later proof of Steinberger (CCC 2013).
- Candidate C6: the abstract does not show that the work leaves out Bernoulli sums. Its Theorem 5.3 treats additive Boolean models with independent Bernoulli covariates. Its bounds are for the error of trees without merging. The claim of this log is about graphs with merging.
- Candidates C5 and C6 were read in abstract for this log. What these rows say that the works do not contain is not shown by an abstract.
