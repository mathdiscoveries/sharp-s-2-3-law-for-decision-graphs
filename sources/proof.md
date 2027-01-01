# Proof

Notation of `target.md`; q = 1 - p. "Law" means a probability measure on R with finite support and mean 0, unless stated otherwise. Unreachable nodes are deleted.

Outline. Section 1 turns the problem into a game of splitting masses on a line. Section 2 introduces a functional Psi of the current mass distribution; Section 3 bounds Psi by the variance, with the sharp constant; Section 4 shows that a node of mass P and jump D raises Psi by at least about s^2 (P|D|)^{3/2}; Section 5 concludes the upper bound. Section 6 constructs graphs that attain it. Sections 7 and 8 contain the remaining statements.

## 1. Reduction to a splitting game

Let P(v) be the probability that node v is visited. A label is a real function L of the sink; for a node v let U(v) = E[L | v visited], and U(sink) = L(sink). Let v_1, v_0 be the ends of the out-edges of v for outcomes 1, 0, and D_v = U(v_1) - U(v_0).

No root-to-v path tests the feature of v (such a path extends to a root-to-sink path through v), and features tested at or below v are not tested above v. So, given that v is visited and given the path to v, the feature at v is a fresh Bernoulli(p), and the conditional mean of L is U(v). Hence

    U(v) = p U(v_1) + q U(v_0),   U(v_1) = U(v) + q D_v,   U(v_0) = U(v) - p D_v,          (1.1)

U along the path is a martingale, and

    Var(L) = sum_v P(v) s^2 D_v^2,     Cov(f, L) = w sum_v P(v) s^2 D_v.                      (1.2)

For the second identity: Cov(L, X_i - p) = E[L (X_i - p)]. On the event that i is not tested, the path does not depend on X_i, so this event contributes 0. A node v testing i contributes P(v)[pq U(v_1) - qp U(v_0)] = P(v) s^2 D_v.

**Lemma 1.** If Var(L) > 0, then EV(G) >= w^2 (sum_v P(v) s^2 D_v)^2 / Var(L), with equality for L = E[f | sink].

*Proof.* Cov(f, L) = Cov(E[f | sink], L); use Cauchy-Schwarz and (1.2). []

**Evolution of the mass.** Assume E L = 0. Process the internal nodes in topological order. Start with the law delta_0, unit mass at U(root) = 0. When v is processed, all mass P(v) of v is waiting at the point U(v); move q P(v) of it to U(v) - pD_v and p P(v) to U(v) + qD_v. The final law is the law of L. We call this a *step* (y, P, D) with y = U(v). At that time the current law has an atom at y of mass at least P (other nodes may wait at the same point).

**Potentials.** For a law mu let u_mu(x) = integral |z - x| dmu(z). It is convex, and u'' = 2 mu. A step changes u by the *tent*

    t(x) = P ( E|Y - x| - |y - x| ),   Y = y + qD w.p. p,  Y = y - pD w.p. q.                 (1.3)

If D = 0, the step moves nothing and t = 0 everywhere, so let D != 0. If D = 0, the step moves nothing and t = 0 everywhere, so (1.4) below holds with both sides 0. To derive (1.4) we may therefore let D != 0. By replacing (p, D) by (q, -D) if necessary we may write the step with D > 0 and up-probability pi in {p, q}, pi' = 1 - pi. Then t >= 0 vanishes outside [y - pi D, y + pi' D], is linear with slope 2P pi' on [y - pi D, y] and with slope -2P pi on [y, y + pi' D], so

    t(y) = 2 P s^2 D,    integral t dx = P s^2 D^2.                                            (1.4)

**Profiles.** For a probability measure mu on R with bounded support and mean 0, let X_mu(p) for p in (-1,1) be its quantile function in the variable p = 2F - 1, i.e. X_mu(p) = inf{x : 2 mu((-inf, x]) - 1 >= p}. (From here on the letter p as a variable in (-1,1) will always be written p only inside profiles; the feature bias enters only through s, pi, pi'.) Let

    H_mu(p) = integral_p^1 X_mu(z) dz.

H is concave, H(-1) = H(1) = 0, H' = -X. Since a random point uniform on (-1,1) is mapped by X_mu to the law mu, u_mu(x) = (1/2) integral |X_mu(z) - x| dz, and a direct computation gives, for x with p in the subdifferential of u_mu at x,

    u_mu(x) = H_mu(p) + x p,  hence  H_mu(p) = min_x ( u_mu(x) - x p ).                        (1.5)

Also Var(mu) = (1/2) integral_{-1}^1 X^2 dp = (1/2) integral H'^2 dp.

If mu_0, mu_1 are the laws before and after a step and mu_tau = (1-tau) mu_0 + tau mu_1, 0 <= tau <= 1, then u_tau := u_{mu_tau} = u_0 + tau t. Write H_tau, X_tau, F_tau for the corresponding profile, quantile and distribution function. By (1.5), for each fixed p, H_tau(p) = min_x (u_0(x) + tau t(x) - xp) is a minimum of functions affine in tau, hence concave in tau; wherever it is differentiable, its derivative is t(x) for every minimiser x, and x = X_tau(p) is a minimiser. So

    H_1(p) - H_0(p) = integral_0^1 t(X_tau(p)) dtau >= 0,                                       (1.6)

and the difference is at most max t.

## 2. The functional Psi

Let omega(p) = 1 - p^2. For a non-degenerate mu and p in (-1,1) put r(p) = r_mu(p) = sqrt(H_mu(p)/omega(p)), which is positive, and

    Psi(mu) = (2/3) integral omega r^3 dp + (1/2) integral omega^2 r r'^2 dp,                  (2.1)

integrals over (-1,1). Put Psi(delta_0) = 0. If mu is supported in [-R, R], then H(0)(1 - |p|) <= H(p) <= R(1 - |p|) by concavity and |X| <= R, so H(0)/2 <= r^2 <= R, with H(0) > 0. Since 2 omega r r' = H' + 2 p r^2, the second integrand equals (H' + 2p r^2)^2/(8r), which is bounded. So Psi is finite.

**Lemma 2 (smooth variation).** Let H_tau(p) = omega(p) r_tau(p)^2 with r_tau(p) > 0 smooth on [0,1] x [-1,1]. Then

    d/dtau Psi = integral (dH/dtau) [ r/2 + (-H'')/(4r) + omega r'^2/(4r) ] dp.

*Proof.* Write G = r^2, a dot for d/dtau. Then dPsi/dtau = integral 2 omega r^2 r. + (1/2) omega^2 r. r'^2 + omega^2 r r' r.' (r. is the tau-derivative of r). Integrate the last term by parts; omega vanishes at the ends, so it equals -integral (omega^2 r r')' r. = -(1/2) integral (omega^2 G')' r. . From H = omega G, H'' = -2G - 4pG' + omega G'', and (omega^2 G')' = omega(-4pG' + omega G'') = omega (H'' + 2G). Insert r. = H./(2 omega r): the three terms become integral H. r, integral H. omega r'^2/(4r), and integral H. (-H'' - 2r^2)/(4r) = integral H. [(-H'')/(4r) - r/2]. Add. []

**Lemma 3 (one step).** Let mu_0 -> mu_1 be a step with tent t, mu_0 non-degenerate, and p_tau(x) = 2F_tau(x) - 1. Then

    Psi(mu_1) - Psi(mu_0) >= integral_0^1 [ integral_{-1}^1 t(X_tau(p)) r_tau(p)/2 dp + integral_R t(x)/(4 r_tau(p_tau(x))) dx ] dtau.

Here the outer integral runs over 0 < tau < 1, and the integrand t(x)/(4 r_tau(p_tau(x))) is defined to be 0 wherever t(x) = 0. Where t(x) > 0 it is well defined: x then lies strictly between the two points to which the step moves mass, mu_tau has an atom at each of them because tau > 0, and so -1 < p_tau(x) < 1. (Outside the convex hull of the support of mu_tau one has p_tau(x) = -1 or 1, where r_tau is not defined, but there t(x) = 0.)

In particular Psi never decreases in a step (this is trivial if mu_0 = delta_0).

*Proof.* Let R exceed all atoms of mu_0, mu_1 in absolute value by at least 1. For 0 < h < 1 let phi_h be a smooth even probability density with support in [-h, h] and

    mu_j^h = (1-h) mu_j * phi_h + h Unif[-R, R],   j = 0, 1,

which have mean 0. Let mu_tau^h be their mixture and use the superscript h for all derived objects. Then u^h_tau = u^h_0 + tau t^h, with t^h = (1-h) t * phi_h >= 0. The density of mu_tau^h is smooth on [-R,R] and at least h/(2R) there, so X^h_tau(p) is smooth in (tau,p) on [0,1] x [-1,1], and H^h_tau vanishes to exactly first order at p = -1, 1 (its derivatives there are R and -R). So r^h is smooth and positive on [0,1] x [-1,1] and Lemma 2 applies. By (1.5), dH^h_tau/dtau (p) = t^h(X^h_tau(p)). Dropping the last term of Lemma 2, and substituting x = X^h_tau(p), -H'' dp = dx in the second,

    Psi(mu_1^h) - Psi(mu_0^h) >= integral_0^1 [ integral t^h(X^h_tau(p)) r^h_tau(p)/2 dp + integral_{-R}^R t^h(x)/(4 r^h_tau(p^h_tau(x))) dx ] dtau.

Let h -> 0. *Left side.* X^h -> X at continuity points of X, with |X^h| <= R, so H^h -> H uniformly and r^h -> r on (-1,1). As noted before Lemma 2, r^h is bounded above and below by positive constants (H^h(0) -> H(0) > 0), and the integrands (2/3) omega r^3 + (H' + 2pr^2)^2/(8r) are uniformly bounded. By dominated convergence the left side converges to Psi(mu_1) - Psi(mu_0). *Right side.* The integrands are non-negative. Fix tau in (0,1). t^h -> t uniformly. For almost every p, X_tau^h(p) -> X_tau(p), and r^h_tau(p) -> r_tau(p). For every x that is not an atom of mu_0 or mu_1, p^h_tau(x) -> p_tau(x); if x lies inside the interval where t > 0, then |p_tau(x)| < 1, since mu_tau charges both endpoints of this interval, and so r^h_tau(p^h_tau(x)) -> r_tau(p_tau(x)) by the uniform convergence of H^h. At the points x with t(x) = 0 the integrand on the right of the claim is 0, and the approximating integrand is non-negative. Fatou's lemma gives the claim. []

## 3. The sharp bound of Psi by the variance

**Lemma 4.** Let mu be a non-degenerate law, V = Var(mu), and let M > 0 satisfy V = (4/3) M^4. Then

    Psi(mu) <= (8/9) M^3 - integral omega(p) chi(r(p)) dp,                                      (3.1)

where chi(r) = M^3/6 - [ (2/3) r^3 - r^4/(2M) + (1/2) r^2 (M/2 - r)_+ ] is non-negative and vanishes only at r = M. In particular

    Psi(mu) <= C V^{3/4},   C = (8/9)(3/4)^{3/4},   and   C^{4/3} = 4/3^{5/3} = kappa.

*Proof.* *Variance.* With H = omega G, G = r^2: H'^2 = 4p^2 G^2 - 2p omega (G^2)' + omega^2 G'^2. Integrating the middle term by parts gives integral 2(1 - 3p^2) G^2, so integral H'^2 = integral 2 omega G^2 + omega^2 G'^2 and

    V = integral omega r^4 dp + 2 integral omega^2 r^2 r'^2 dp.                                 (3.2)

*Small r.* For c > 0, let zeta = (c - r)_+, a non-negative Lipschitz function. Since H'' <= 0 as a measure, (omega^2 G')' = omega(H'' + 2G) <= 2 omega G as a measure. Integrating against zeta and by parts,

    2 integral_{r<c} omega^2 r r'^2 = -integral omega^2 G' zeta' <= 2 integral omega r^2 (c - r)_+.   (3.3)

*Combination.* Split the second term of Psi at r = M/2. Where r >= M/2, (1/2) r <= r^2/M. Where r < M/2 use (3.3) with c = M/2. So

    Psi <= integral omega [ (2/3) r^3 + (1/2) r^2 (M/2 - r)_+ ] + (1/M) integral omega^2 r^2 r'^2
         = V/(2M) + integral omega [ (2/3) r^3 - r^4/(2M) + (1/2) r^2 (M/2 - r)_+ ]

by (3.2). Here V/(2M) = (2/3) M^3 and integral omega M^3/6 = (2/9) M^3, whose sum is (8/9) M^3. This is (3.1).

*Sign of chi.* By scaling let M = 1. For r >= 1/2 the bracket is (2/3) r^3 - r^4/2, whose derivative 2r^2(1 - r) shows a unique maximum 1/6 at r = 1. For r < 1/2 it is r^2/4 + r^3/6 - r^4/2 <= 1/16 + 1/48 = 1/12 < 1/6. So chi >= 0 with equality only at r = 1.

Finally (8/9) M^3 = (8/9)(3V/4)^{3/4}, and C^{4/3} = (8/9)^{4/3} (3/4) = 16/3^{8/3} * 3/4 = 4/3^{5/3}. []

(Equality holds when r is constant, i.e. H = M^2 (1 - p^2), the profile of a uniform distribution.)

## 4. The gain of a typical step

We use: *if theta > 0, h >= 0 is concave on [-1,1], |c| <= 1 - theta, |p - c| <= gamma, |p| <= 1, then*

    (1 - gamma/theta) h(c) <= h(p) <= (1 + gamma/theta) h(c).                                   (4.1)

Indeed 1 + c and 1 - c are at least theta, hence positive. For p > c, concavity on [-1, p] and on [c, 1] gives h(p) <= h(c)(1+p)/(1+c) and h(p) >= h(c)(1-p)/(1-c); the case p < c is symmetric.

For a step (y, P, D) with D > 0, up-probability pi, from mu_0, define

    c = 2 mu_0((-inf, y)) - 1 + 2P pi'.

For tau in [0,1], mu_tau((-inf,y)) = mu_0((-inf,y)) + tau P pi' and mu_tau((-inf,y]) = mu_0((-inf,y]) - tau P pi >= mu_0((-inf,y)) + P - tau P pi. So X_tau(p) = y for all p in the interior of

    I_tau = [ c - 2(1-tau) P pi',  c + 2(1-tau) P pi ],    |I_tau| = 2(1-tau) P,                (4.2)

and moreover p_tau(x) <= c for x < y and p_tau(x) >= c for x >= y.

**Lemma 5.** Let 0 < delta <= 1/2, 0 < theta < 1/2, 0 < eps < 1. There are gamma in (0, theta/2] and eta in (0, min(gamma/4, eps gamma/2)], depending only on delta, theta, eps, such that every step with

    P <= eta,  D <= eta,  |c| <= 1 - theta,  H_0(c) >= eps

satisfies Psi(mu_1) - Psi(mu_0) >= (1 - delta) s^2 (P D)^{3/2}.

*Proof.* Let r_c = r_0(c); r_c^2 = H_0(c)/omega(c) >= eps. By (1.6), 0 <= H_tau - H_0 <= t(y) = 2Ps^2D <= eta^2/2. Apply (4.1) to H_0 and to omega: for |p - c| <= gamma, r_tau(p)^2/r_c^2 lies between (1-gamma/theta)/(1+gamma/theta) and (1 + gamma/theta + eta^2/(2 eps))/(1 - gamma/theta). Choose gamma, then eta, so small that

    1 - delta <= r_tau(p)/r_c <= 1/(1-delta)   for |p - c| <= gamma,   and   eta <= gamma/4,  eta <= eps gamma/2.

We bound the right side of Lemma 3 from below for fixed tau in (0,1).

*Main part of the first integral.* I_tau lies within 2 eta <= gamma of c, so it contributes at least (1-delta)(r_c/2) t(y) * 2(1-tau)P.

*Second integral, right half* x in [y, y + pi' D]. There p_tau(x) >= c. Let x_1 be the infimum of the x in this interval with p_tau(x) > c + gamma, if there are any. For x < x_1 the integrand is at least (1-delta) t(x)/(4 r_c). The part x >= x_1 may be smaller; what is missing from (1-delta) t/(4r_c) is at most t(x_1) D/(4 r_c), because t is non-increasing on [y, inf). It is compensated by the first integral over c + 2P < p < c + gamma, a set disjoint from I_tau: there y <= X_tau(p) <= x_1, so t(X_tau(p)) >= t(x_1), and the contribution is at least

    (1-delta)(r_c/2) t(x_1) (gamma - 2 eta) >= (1/2)(r_c/2) t(x_1)(gamma/2) = r_c gamma t(x_1)/8 >= eta t(x_1)/(4 r_c),

where the last step uses r_c^2 gamma >= eps gamma >= 2 eta. *Left half:* the same argument with p < c and the range c - gamma < p < c - 2P.

Altogether the bracket in Lemma 3 is at least (1-delta)[ r_c (1-tau) P t(y) + (1/(4r_c)) integral t dx ]. Integrate over tau and use (1.4):

    Psi(mu_1) - Psi(mu_0) >= (1-delta) [ r_c P^2 s^2 D + P s^2 D^2/(4 r_c) ] >= (1-delta) s^2 (PD)^{3/2},

by the inequality of arithmetic and geometric means. []

## 5. Upper bound (Theorem 1(a))

Let G have at most S nodes and EV(G) > 0. Take L = E[f | sink]/sqrt(EV(G)), so E L = 0, Var L = 1, and by Lemma 1

    sqrt(EV(G)) = w sum_v P(v) s^2 D_v <= w Lambda,   Lambda := sum_v P(v) s^2 |D_v|.             (5.1)

**Proposition 6.** For every delta' > 0 there is M(delta') such that for every decision graph with at most S nodes, every p with S s^2 >= M(delta') and every label L with mean 0 and variance 1,

    Lambda <= (1 + delta') sqrt(kappa) (S s^2)^{1/3}.

*Proof.* Fix delta, theta, eps as in Lemma 5, with gamma, eta from that lemma. Run the evolution of Section 1. All laws have variance at most 1 (martingale), so integral X^2 dp <= 2 and by Cauchy-Schwarz, for every profile H that occurs,

    H(p) <= sqrt(2(1 - |p|)),    integral H dp <= 4 sqrt2/3 < 2.                                 (5.2)

By (1.6) and (4.2), a step (y,P,D) satisfies, for every measurable set E containing all I_tau,

    integral_E (H_1 - H_0) dp >= integral_0^1 |I_tau| t(y) dtau = P t(y) = 2 P^2 s^2 |D|.        (5.3)

In particular sum_v P^2 s^2 |D| <= (1/2) integral H_final <= 1. Nodes with D_v = 0 contribute nothing and are ignored. Divide the others into four classes.

* *Large:* P > eta or |D| > eta. Their contribution to Lambda is at most (1/eta)( sum P^2 s^2|D| + sum P s^2 D^2 ) <= 2/eta.
* *Edge:* not large, |c| > 1 - theta. Then I_tau lies in E = {|p| > 1 - 2theta}, since 2 eta <= theta. By (5.3) and (5.2), sum_edge 2P^2 s^2|D| <= integral_E H_final <= 2 integral_0^{2theta} sqrt(2z) dz = (16/3) theta^{3/2}.
* *Low:* neither large nor edge, H_0(c) < eps. For p in I_tau, |p - c| <= 2 eta <= gamma, so H_0(p) <= 2 eps by (4.1). Take E = {p : H_0(p) <= 2 eps} in (5.3). For a fixed p, the increments of H(p) in those steps that start with H(p) <= 2 eps add up to at most 2 eps plus the largest single increment, and that is at most t(y) <= eta^2/2 <= eps: Lemma 5 provides eta <= eps gamma/2, and gamma < 1, so eta <= eps < 1 and eta^2/2 <= eps. So sum_low 2P^2 s^2|D| <= 2 * 3 eps.
* *Good:* all others. Lemma 5 applies.

*Edge and low.* By Hoelder with P s^2|D| = (s^2)^{1/3} (P^2 s^2|D|)^{1/3} (P s^2 D^2)^{1/3}, and sum P s^2 D^2 = 1, their contribution to Lambda is at most (S s^2)^{1/3} ( 3 eps + (8/3) theta^{3/2} )^{1/3}.

*Good.* Psi starts at 0, never decreases, and ends at most at C (Lemma 4 with V = 1). By Lemma 5, sum_good s^2 (P|D|)^{3/2} <= Psi(law of L)/(1-delta). By Hoelder their contribution is at most

    S^{1/3} ( sum_good (P s^2 |D|)^{3/2} )^{2/3} = (S s^2)^{1/3} ( sum_good s^2 (P|D|)^{3/2} )^{2/3},

because (s^2)^{3/2} = s * s^2 and s^{2/3} = (s^2)^{1/3}. Altogether

    Lambda/(S s^2)^{1/3} <= ( Psi(law of L)/(1-delta) )^{2/3} + ( 3 eps + (8/3) theta^{3/2} )^{1/3} + 2/( eta (S s^2)^{1/3} ).     (5.4)

Here Psi(law of L)^{2/3} <= C^{2/3} = sqrt(kappa). Choose delta, theta, eps small, which fixes eta, and then S s^2 large. []

By (5.1) and Proposition 6, EV(G) <= w^2 (1+delta')^2 kappa (S s^2)^{2/3} = (1+delta')^2 kappa g (S/s)^{2/3}, since w^2 s^{4/3} = g s^{-2/3}. This proves Theorem 1(a). []

## 6. Lower bound (Theorem 1(b))

Fix p; exchanging the two outcomes, assume p <= 1/2. Since n >= S we let every node test its own feature, so the read-once condition holds automatically.

By Lemma 1 it is enough to describe a *splitting game*: start with mass 1 at the point 0; a node takes a collection of waiting edges, all at the same point y, of total mass P, chooses D >= 0, and emits an edge of mass qP at y - pD and one of mass pP at y + qD. Edges never taken end in sinks, whose label L is their position. By (1.1) and induction from the sinks, U(v) is the position of v. So for every such game

    EV Var(L) >= w^2 Lambda^2,   Lambda = sum_v P(v) s^2 D_v.                                     (6.1)

If Var(L) > 0, this is Lemma 1. If Var(L) = 0, then by (1.2) D_v = 0 at every node with P(v) > 0, so Lambda = 0 and both sides of (6.1) are 0; this happens for instance when all nodes choose D = 0, and (6.1) then says nothing about EV. Conversely, if Lambda > 0, then D_v > 0 at some node with P(v) > 0, so Var(L) >= P(v) s^2 D_v^2 > 0 by (1.2), and (6.1) may be divided by Var(L).

### 6.1 Splitting to two prescribed points

**Lemma 7.** Let an amount of mass m wait at x, let y_- < x < y_+, and K >= 1. With K nodes one can move mass to y_- and to y_+, at most m(y_+ - x)/(y_+ - y_-) and at most m(x - y_-)/(y_+ - y_-) respectively, with all but at most (1-p)^K m of the mass moved. The rest ends in a sink in (y_-, y_+). In the same way mass waiting at one point can be divided, without moving it, into two collections of edges of prescribed masses, up to the same error: neither collection exceeds its prescribed mass, and at most (1-p)^K m is left over.

*Proof.* At z in (y_-, y_+) use D = min((y_+ - z)/q, (z - y_-)/p). Both outcomes stay in [y_-, y_+] and at least one is an endpoint, so at least a fraction min(p,q) = p of the mass at z arrives. Continue with the other outcome, at most K times. Since the motion is a martingale, the planned final amounts are the arrived amounts plus a non-negative share of what is left. For the second statement perform the same chain with virtual positions, starting at the prescribed fraction in (0,1), and with D = 0 for the true positions. []

We shall describe a *planned process* in which these splits are exact, with K nodes counted for each split. In the real process the left-over masses ("diverted mass") go to sinks. The planned process is linear and monotone in the masses, so in the real process each node receives at most its planned mass, and at least its planned mass minus the total diverted mass. The real label is the planned process stopped earlier, so its variance is at most that of the planned final law.

**Lemma 8 (embedding).** Let mu, nu be laws with a and b atoms and u_mu <= u_nu. Then nu can be reached from mu by at most a + 2b exact splits as in Lemma 7.

*Proof.* Let l_1, ..., l_{b-1} be the lines that carry u_nu between consecutive atoms of nu; u_nu is the maximum of these lines and of the two lines x, -x. (Both u_nu and u_mu are |x| outside the convex hull of the support of nu, because the means are 0 and |x| <= u_mu <= u_nu.) Replace u = u_mu successively by max(u, l_j). The set {l_j > u} is empty or a bounded open interval (d, e), since l_j <= u_nu = u far out. The replacement makes u linear on [d,e] and changes nothing else, which means that every atom in (d,e) is split to the points d and e. Each split removes an atom, and each replacement creates at most 2 new atoms, so there are at most a + 2(b-1) splits. At the end the potential is the maximum of u_mu and of all lines, i.e. u_nu. []

### 6.2 Sweeps

Let P, D > 0, N, n >= 1, z_0 real, z_j = z_0 - j pD. The *active input* consists of mass pP at each z_j, 0 <= j <= N-1, and mass qP at each z_0 + k qD, 0 <= k <= n-1. For k = 0, ..., n-1 perform the k-th sweep: for j = 0, 1, ..., N-1 in this order, one node takes the mass at z_j + kqD.

**Lemma 9.** Every one of the nN nodes takes mass exactly P. The *active output* consists of mass qP at each a' + k qD, 0 <= k <= n-1, and mass pP at each z_j + n qD, 0 <= j <= N-1, where a' = z_0 - N pD. Let b' = z_0 + n qD. The potential increases by a function W with

    W = 0 outside [a', b'],   0 <= W <= P * nqD + PD,    integral W dx = nN P s^2 D^2 = P (N pD)(n qD).

*Proof.* Before sweep k, mass pP rests at each z_j + kqD. The first node of the sweep takes this mass at z_0 + kqD and the packet qP waiting there. A node at z_j + kqD sends qP to z_{j+1} + kqD, where the next node takes it together with the resident mass pP, and sends pP to z_j + (k+1)qD. After the sweep the residents have moved up by qD and the packet qP is at z_N + kqD = a' + kqD. This proves the first two claims. W is a sum of nN tents (1.3), each of integral P s^2 D^2, supported in [a', b'].

Upper bound for W: let r0 = P/D and let lambda be the measure r0 dx on [a', b']. Divide [a', z_0] into N cells of length pD and [z_0, b'] into n cells of length qD, and move the mass of each cell to its two endpoints, half to each. This gives a measure S_1. Alternatively divide [a', z'] with z' = a' + nqD into n cells of length qD and [z', b'] into N cells of length pD; this gives S_2. Moving the mass r0 l of a cell of length l to its endpoints raises the potential, only inside the cell, by at most r0 l^2/4 <= PD/4. So the potentials of S_1 and S_2 differ by at most PD/4. Comparing atoms,

    input  = S_1 + (P/2) delta_{z_0} - (pP/2) delta_{a'} - (qP/2) delta_{b'},
    output = S_2 + (qP/2) delta_{a'} + (pP/2) delta_{b'} - (P/2) delta_{z'},

so W is the potential of S_2 - S_1 plus (P/2)( |x-a'| + |x-b'| - |x-z_0| - |x-z'| ). As a' + b' = z_0 + z', the last function is a trapezoid that vanishes outside [a',b'], has slopes of absolute value at most P, and height P min(NpD, nqD). []

### 6.3 One layer

Let u^l(x) = (x^2 + l^2)/(2l) for |x| <= l and |x| otherwise: the potential of the uniform law on [-l, l], of density 1/(2l). Its derivative in l is (1 - x^2/l^2)_+/2 >= 0, and its variance is l^2/3.

Fix beta in (0, 1/2], eps in (0,1), lam in (0, eps]. Let tau > 0 tend to 0. Constants in O(.), and the o(1) below, may depend on p, beta, eps, lam; the constant A below depends only on eps. Put

    I = ceil((1-eps) tau^{-5/8}),  Delta = (1-eps)/I <= tau^{5/8},  l_i = eps + i Delta  (0 <= i <= I),  l_I = 1,
    rho_i = 1/(2 l_i),   P_i D_i = tau,   P_i/D_i = (1-beta) rho_i.

So P_i, D_i are of exact order sqrt(tau). Write u_i = u^{l_i} and G_i = u_{i+1} - u_i. On [-l_i, l_i], G_i decreases in |x|, so for small tau (when l_{i+1} <= 2 l_i)

    G_i >= G_i(l_i) = Delta^2/(2 l_{i+1}) >= rho_i Delta^2/4  on [-l_i, l_i],   G_i = Delta ( (1 - x^2/l_i^2)/2 + o(1) ) uniformly.     (6.2)

**Lemma 10.** For small tau and each i < I there are laws In_i and Out_i with O(tau^{-5/8}) atoms such that

    u_i <= u_{In_i},    u_{Out_i} <= u_{i+1},

and Out_i arises from In_i by N_i nodes, each of mass P_i and jump D_i, and O(tau^{-5/8}) exact divisions of mass, with

    (1 - A lam - o(1)) * (l_{i+1}^2 - l_i^2)/3  <=  N_i P_i s^2 D_i^2  <=  (l_{i+1}^2 - l_i^2)/3.

*Proof.* Drop the index i from P, D, rho, G, l. Let kap = (1-beta)D/(2 beta), so beta rho kap = P/2. Cut [-l, l] into tiles of length lam and a remainder of length less than lam. For a tile J = [a,b] let m_J = min_J G and

    n = floor( (m_J - 2PD/beta) / (P qD) ),   b' = b - kap,  z_0 = b' - n qD,   N = floor( (z_0 - a - kap)/(pD) ),   a' = z_0 - N pD.

Call J *active* if n >= 1 (and N >= 1). Then a + kap <= a' and [z_0 - kap, z_0 + kap] is contained in J.

*Definition of In.* Start from the uniform law, density rho on [-l,l]. In each active tile split the density on [a',b'] into (1-beta) rho = P/D and beta rho.

1. The density P/D on [a', b'] is moved to cell endpoints as S_1 in Lemma 9. This gives mass pP at z_1, ..., z_{N-1}, mass qP at z_0 + kqD for 1 <= k <= n-1, mass P/2 at z_0, and masses pP/2, qP/2 at a', b'.
2. The density beta rho on [z_0 - kap, z_0] and on [z_0, z_0 + kap] is moved to the endpoints of these two intervals. (Outside [a',b'] only this part of the density rho is used.) This brings the additional mass 2 * beta rho kap/2 = P/2 to z_0. So z_0 now carries mass P at least, and the active input of Lemma 9 is present.
3. The remaining density is piecewise constant and at most rho. Cut its intervals of constancy into intervals of length at most Delta and move the mass of each to its endpoints.

Outside the active tiles only item 3 is used, with density rho. Each of these operations raises the potential, so u_i <= u_{In}, and In has O(1/Delta + 1/D) = O(tau^{-5/8}) atoms.

*Size of u_In - u_i.* Moving a density sigma on an interval of length e to the endpoints raises the potential by at most sigma e^2/4, inside the interval. Outside active tiles this is at most rho Delta^2/4 <= G by (6.2), so u_In <= u_{i+1} there. In an active tile the total is at most PD/4 + beta rho kap^2/4 + rho Delta^2/4. The second term is P kap/8 <= PD/(16 beta), and the third is at most rho D^2/4 <= PD/2 for small tau, as Delta <= D. As 1/beta >= 2, the sum is at most PD/beta.

*Output.* In every active tile designate the active input (this needs at most two divisions at each atom, into resident, packet and spectator mass) and perform the sweeps of Lemma 9; the other mass rests. The potential rises by W, and in the tile

    u_Out - u_i <= PD/beta + P nqD + PD <= 2PD/beta + P n qD <= m_J <= G.

So u_Out <= u_{i+1} everywhere. (All added functions vanish outside the tile.)

*Counting.* N_i P s^2 D^2 is the sum over tiles of integral W. It is at most integral (u_{i+1} - u_i) dx = (l_{i+1}^2 - l_i^2)/3. For the lower bound, P nqD >= m_J - 3PD/beta (true also for tiles that are not active because n < 1) and N pD >= lam - 2 kap - nqD - D. Here n qD <= G/P = O(tau^{5/8 - 1/2}) = o(1) and kap, D = o(1), so N pD = lam (1 - o(1)); PD = tau = o(Delta). The number of tiles is O(1). Hence

    N_i P s^2 D^2 >= (1 - o(1)) sum_J lam m_J - o(Delta).

By (6.2), G = Delta((1 - x^2/l^2)/2 + o(1)), whose modulus of continuity gives sum_J lam m_J >= integral G dx - A_1 lam Delta - o(Delta), where A_1 depends on eps only. Since integral G dx = (l_{i+1}^2 - l_i^2)/3 >= (2 eps/3) Delta, the claim follows. []

### 6.4 The graph

Planned process: delta_0 -> In_0 -> Out_0 -> In_1 -> Out_1 -> ... -> Out_{I-1}. The steps In_i -> Out_i are those of Lemma 10. The steps delta_0 -> In_0 and Out_i -> In_{i+1} are embeddings by Lemma 8, which applies because |x| <= u_0 <= u_{In_0} and u_{Out_i} <= u_{i+1} <= u_{In_{i+1}}.

*Auxiliary nodes.* There are O(tau^{-5/8}) layers with O(tau^{-5/8}) exact splits or divisions each, so O(tau^{-5/4}) in total. With K = ceil(A' log(1/tau)), A' = A'(p) large, the total diverted mass is at most tau^2. The number of auxiliary nodes is O(tau^{-5/4} log(1/tau)) = o(tau^{-3/2}).

*Main nodes.* By Lemma 10 and P_i D_i^2 = tau D_i, D_i = sqrt(2 l_i tau/(1-beta)), their number is at most

    (1/(s^2 tau)) sum_i (l_{i+1}^2 - l_i^2)/(3 D_i) = (1+o(1)) (1/(s^2 tau^{3/2})) sqrt((1-beta)/2) integral_eps^1 (2l/3) l^{-1/2} dl
        <= (1+o(1)) S_*,    S_* := (2 sqrt2/9) s^{-2} tau^{-3/2}.

So the graph has S(tau) <= (1+o(1)) S_* internal nodes.

*Lambda.* Main nodes have true mass at least P_i - tau^2 >= (1 - tau) P_i for small tau, and all D_v >= 0. So

    Lambda >= (1-tau) sum_i N_i P_i s^2 D_i >= (1 - A lam - o(1)) sum_i (l_{i+1}^2 - l_i^2)/(3 D_i)
           = (1 - A lam - o(1)) sqrt(1-beta) (1 - eps^{3/2}) (2 sqrt2/9) tau^{-1/2}.

*Variance.* The planned final law has potential at most u^1, so Var(L) <= integral (u^1 - |x|) dx = 1/3.

*Conclusion.* The constant A depends only on eps, so once eps is fixed we can and do choose lam in (0, eps] with A lam < 1. Then 1 - A lam is a fixed positive number, and for all sufficiently small tau the factor 1 - A lam - o(1) in the lower bound for Lambda is positive too. So this lower bound is positive and may be squared. In particular Lambda > 0, hence 0 < Var(L) <= 1/3, and (6.1) may be divided by Var(L). With E_0 = (1 - A lam)^2 (1-beta)(1 - eps^{3/2})^2,

    EV/w^2 >= Lambda^2/Var(L) >= 3 Lambda^2 >= (1 - o(1)) E_0 * 3 (8/81) tau^{-1} = (1-o(1)) E_0 * 3 (8/81)^{2/3} (S_* s^2)^{2/3} = (1 - o(1)) E_0 kappa (S_* s^2)^{2/3},

because tau^{-1} = (S_* s^2)^{2/3} (81/8)^{1/3} and 3 (8/81)^{2/3} = 12/3^{8/3} = 4/3^{5/3} = kappa. Given delta > 0, first choose eps and beta small, then lam in (0, eps] with A lam < 1 and so small that E_0 >= 1 - delta/3. For large S choose tau with S_* = S/(1 + delta/3); then S(tau) <= S for large S, and EV >= (1-delta) kappa w^2 (S s^2)^{2/3} = (1-delta) kappa g (S/s)^{2/3} for all large S. This proves Theorem 1(b).

The fair-sign value: with p = 1/2, s = 1/2, g = w'^2 = 1, kappa (2S)^{2/3} = 2^{2/3} kappa S^{2/3}, and (2^{2/3} kappa)^3 = 4 * 64/243 = 256/243. []

## 7. Theorem 2

By hypothesis EV(G_k)/(g_k (S_k/s_k)^{2/3}) -> kappa > 0, and the denominators are positive, so there is k_0 with EV(G_k) > 0 for all k >= k_0. The standardized prediction is considered only where EV(G_k) > 0. This can fail for finitely many k < k_0: for example, the graph that tests X_1, then X_2 on either branch, and merges the four outcomes into two sinks by the parity of X_1 + X_2 has E[f | sink] = 0 at both sinks when p = 1/2, so EV = 0. Finitely many indices do not affect convergence in law, so let k >= k_0 from now on.

Let L_k = E[f | sink]/sqrt(EV(G_k)), which has mean 0 and variance 1, with profile H_k and r_k = sqrt(H_k/omega). By (5.1), Lambda_k/(S_k s_k^2)^{1/3} >= sqrt(EV(G_k))/(w_k (S_k s_k^2)^{1/3}) -> sqrt(kappa) = C^{2/3}. Let k -> infinity in (5.4) with fixed delta, theta, eps, and then let these tend to 0: liminf Psi(L_k) >= C. With V = 1, i.e. M = (3/4)^{1/4}, (8/9)M^3 = C, so (3.1) gives integral omega chi(r_k) dp -> 0. The function chi is continuous and non-negative on [0, inf), vanishes only at M and tends to infinity at infinity, so r_k -> M in measure, and H_k -> M^2 omega in measure on (-1,1). The H_k are concave and bounded by sqrt 2, so every subsequence has a further subsequence converging locally uniformly on (-1,1), necessarily to M^2 omega. For concave functions this implies convergence of the derivatives at points where the limit is differentiable: X_k(p) = -H_k'(p) -> 2M^2 p = sqrt(3) p for almost every p. As L_k has the law of X_k at a uniform random point of (-1,1), it converges in law to the uniform distribution on [-sqrt 3, sqrt 3]. []

## 8. Theorem 3 and Corollary 4

**Theorem 3.** Throughout, p <= 1/2 and S and n are integers with n >= S >= 1. The construction for the lower bound has exactly S nodes, and the identity (1 - (1-p)^S)/p = sum_{j<S} (1-p)^j used for it is that of a sum with S terms, so both need S to be an integer. (For a cap S that is not an integer the maximum is the one for floor(S), and the bounds are to be read with floor(S) in place of S. For example, one node explains at most g, so with the cap 3/2 the maximum is g, and not close to 3g/2, however small p is.) *Upper bound.* Let G have at most S nodes. If EV(G) = 0, the bound is trivial. Otherwise take L = E[f | sink]/sqrt(EV(G)) as in Section 5, so that sum_v P(v) s^2 D_v^2 = Var L = 1 by (1.2). By (5.1), (1.2) and Cauchy-Schwarz, EV <= w^2 (sum_v P(v) s^2)(sum_v P(v) s^2 D_v^2) <= w^2 s^2 S = gS. *Lower bound.* Test X_1, X_2, ..., X_S in turn, stopping at the first outcome 1, each edge that stops leading to its own sink. The sink determines all tested values, so EV = sum_{j=1}^S g Pr(X_j is tested) = g sum_{j<S} (1-p)^j = g (1 - (1-p)^S)/p. *Limit.* For j >= 0 an integer, (1-p)^j >= 1 - jp by Bernoulli's inequality, and summing over the integers 0 <= j < S gives (1 - (1-p)^S)/p >= S - pS(S-1)/2. With the two bounds, 1 - p(S-1)/2 <= OPT_{n,p,w}(S)/(gS) <= 1 for all integers n >= S >= 1, so this ratio tends to 1 when S runs through integers S >= 1 and Sp -> 0. []

**Corollary 4.** Here p = 1/2, s^2 = 1/4. Let G have at most S nodes, EV(G) > 0, L = E[f | sink]/sqrt(EV(G)), b_i = E[L xi_i]. As f = sum w_i xi_i, sqrt(EV(G)) = E[L f] = sum_i w_i b_i, and sum b_i^2 <= 1 by Bessel's inequality. Since xi_i = 2(X_i - 1/2), the computation after (1.2) gives b_i = 2 sum_{v tests i} P(v) s^2 D_v, so B := sum_i |b_i| <= 2 Lambda. The derivation of Proposition 6 does not involve the weights, so for S large, B^2 <= 4(1+delta')^2 kappa (S/4)^{2/3} = (1+delta')^2 c* S^{2/3} <= (1+delta')^2 c* d, with d = ceil(S^{2/3}), because 4^{1/3} kappa = 2^{2/3} kappa = c*.

If n <= d, then EV(G) <= Var(f) = LIN(w,d). If n > d, use w_i <= (w_i - w_d)_+ + w_d and put a^2 = sum_{i<=d} (w_i - w_d)^2. Then sqrt(EV(G)) <= a + w_d B, and by Cauchy-Schwarz EV(G) <= (a^2 + d w_d^2)(1 + B^2/d). As (w_i - w_d)^2 + w_d^2 <= w_i^2 for i <= d, the first factor is at most LIN(w,d). So EV(G) <= (1 + (1+delta')^2 c*) LIN(w,d).

For the last remark take w_1 = ... = w_n = 1 and n >= S: LIN = ceil(S^{2/3}) and OPT/LIN -> c*. []

## 9. Role of the computation

No step of the proof relies on a computation. An earlier test script, written together with this proof and not included in this package, checks the constants, tests Lemmas 1, 3, 4, 5, 8, 9 and 10 on concrete data (Lemmas 8 and 9 in exact rational arithmetic), and builds explicit fair-coin decision graphs whose explained variance it evaluates numerically, node by node. What this section says about tests and arithmetic is about that earlier script only. The paper has another program, in the folder `paper` of this package. The section "Computations" of `README.md` says what that one checks.

For these graphs f is a sum of fair signs. For a node or sink v let P(v) be the probability of visiting v and Q(v) = E[f 1{v visited}]. The root has P = 1 and Q = 0. A node v sends P(v)/2 and Q(v)/2 + P(v)/2 along its edge for the sign +1, and P(v)/2 and Q(v)/2 - P(v)/2 along its edge for the sign -1, and the pairs arriving at a node or sink are added. As E f = 0, EV(G) is the sum of Q(v)^2/P(v) over the sinks v with P(v) > 0. In exact arithmetic this recurrence gives EV(G) exactly, as a rational number. The earlier script carries it out in double precision floating point, so the values of EV(G) that it prints, and the bounds from Lemma 1 printed beside them, are numerical approximations subject to rounding errors.
