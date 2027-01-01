# Target statement

## Abstract

A decision graph is a decision tree whose branches may merge. How much of the variance of a sum of n independent fair coin flips can one with S test nodes explain? We find the exact asymptotic answer: with n >= S, the best graph is worth c*S^(2/3) coins, where c = (256/243)^(1/3) ≈ 1.0175. For coins of any fixed bias p, 0 < p < 1, the same law holds with an explicit constant. Take graphs with S p(1-p) → ∞ that explain (kappa + o(1)) g (S/s)^{2/3}, in the notation below. Their predictions, divided by their standard deviations, converge in law to the uniform distribution on [-sqrt(3), sqrt(3)], and not to a bell-shaped one.

## Setting

**Features and target.** Let n >= 1, 0 < p < 1, w > 0. Let X_1, ..., X_n be independent Bernoulli(p) variables and

    f = w * sum_{i=1}^n (X_i - p),   s = sqrt(p(1-p)),   g = w^2 s^2.

So g is the variance explained by one linear coefficient. The *fair-sign case* is f = w' * sum_i xi_i with independent uniform signs xi_i = 2X_i - 1; it is the case p = 1/2, w = 2w', and there g = w'^2.

**Decision graphs.** A decision graph G is a finite directed acyclic graph with one root, internal nodes and sinks. Each internal node tests one feature and has two out-edges, one per outcome. No root-to-sink path tests a feature twice. Several edges may enter the same node. The size of G is its number of internal nodes; the number of sinks is unrestricted. An input follows a path from the root to a sink. The graph predicts E[f | sink], and its explained variance is EV(G) = Var(E[f | sink]).

OPT_{n,p,w}(S) denotes the maximum of EV(G) over decision graphs with at most S internal nodes.

**The constant.** kappa = 4 / 3^{5/3} = 0.640999... .

## Theorem 1 (sharp exchange rate)

(a) *Upper bound, uniform in p.* For every delta > 0 there is M = M(delta) such that for all n >= 1, p in (0,1), w > 0 and all integers S >= 1 with S p(1-p) >= M,

    OPT_{n,p,w}(S) <= (1 + delta) * kappa * g * (S/s)^{2/3}.

(b) *Lower bound.* For every p in (0,1) and delta > 0 there is S_0 = S_0(p, delta) such that for all S >= S_0, n >= S and w > 0,

    OPT_{n,p,w}(S) >= (1 - delta) * kappa * g * (S/s)^{2/3}.

Consequently, for each fixed p, with n >= S, OPT_{n,p,w}(S) / (g (S/s)^{2/3}) tends to kappa as S -> infinity. In the fair-sign case with unit weights the limit reads

    OPT(S) / S^{2/3}  ->  c* = 2^{2/3} kappa = (256/243)^{1/3} = 1.017523... .

## Theorem 2 (near-optimal graphs make uniformly distributed predictions)

Let (n_k, p_k, w_k, S_k, G_k) be any sequence in which G_k is a decision graph with at most S_k internal nodes for the parameters (n_k, p_k, w_k), S_k p_k(1-p_k) -> infinity, and EV(G_k) / (g_k (S_k/s_k)^{2/3}) -> kappa. Then the standardized prediction E[f | sink] / sqrt(EV(G_k)) converges in law to the uniform distribution on [-sqrt 3, sqrt 3]. Here the standardized prediction is considered only for those k with EV(G_k) > 0; since kappa > 0, the last hypothesis makes this true for all sufficiently large k, and the finitely many other k play no role in the limit.

## Theorem 3 (the other end of the range)

For p <= 1/2 and all integers n >= S >= 1,

    g * (1 - (1-p)^S)/p  <=  OPT_{n,p,w}(S)  <=  g * S.

Hence, for p <= 1/2 and integers n >= S >= 1, OPT_{n,p,w}(S)/(gS) -> 1 whenever S p -> 0.

## Corollary 4 (fair signs, arbitrary weights)

Let xi_1, ..., xi_n be independent uniform signs, w_1 >= ... >= w_n > 0, f = sum_i w_i xi_i, LIN(w,k) = w_1^2 + ... + w_{min(k,n)}^2, and let OPT(w,S) be the maximum explained variance over decision graphs with at most S internal nodes. For every delta > 0 there is S_1(delta) such that for all S >= S_1(delta), all n and all w,

    OPT(w,S) <= (1 + c* + delta) * LIN(w, ceil(S^{2/3})),    1 + c* = 2.017523... .

No constant smaller than c* can replace 1 + c* here, by Theorem 1(b) with equal weights.
