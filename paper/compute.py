"""Check the constants, lemmas and examples of the paper.

The exact parts use rational numbers. The others use floating point and
are tests on examples. No proof in the paper depends on them.
"""

# Standard Library
import math
from fractions import Fraction as Fr
from itertools import product
from random import Random

# First Party
from ouropen_emit import Emitter

KAPPA = 4 / 3 ** (5 / 3)
C_STAR = (256 / 243) ** (1 / 3)
B_ZERO = math.sqrt(2 * math.sqrt(3))
GAMMA = B_ZERO ** 3 / 9
ONE = 1 << 160  # the unit mass in the integer record of a graph


def check_constants(out):
    """Compare third and fourth powers of the constants."""
    kappa3, star3 = Fr(4 ** 3, 3 ** 5), Fr(256, 243)
    out.check('star_from_kappa', 4 * kappa3 == star3)
    # b_0^4 = 12, so (b_0^3/9)^4 = 12^3/9^4 = kappa^3.
    out.check('gamma_from_kappa', Fr(12 ** 3, 9 ** 4) == kappa3)
    # (1/3)(8/3)^(2/3) is the constant of the construction.
    out.check('construction', Fr(1, 27) * Fr(8, 3) ** 2 == kappa3)
    out.check('kappa_digits',
              Fr(640999, 10 ** 6) ** 3 < kappa3 < Fr(641, 1000) ** 3)
    out.check('star_digits', Fr(1017523, 10 ** 6) ** 3 < star3
              < Fr(1017524, 10 ** 6) ** 3)
    # The bound for every S has the constant 3^(-1/3).
    ratio3 = Fr(1, 3) / kappa3
    out.check('spread_ratio',
              Fr(1081, 1000) ** 3 < ratio3 < Fr(1082, 1000) ** 3)
    out.emit('spread_constant', f'{3 ** (-1 / 3):.3f}',
             note='3^(-1/3), the constant of the bound for every S')
    out.emit('spread_ratio', f'{math.ceil(1000 * 3 ** (4 / 3) / 4) / 1000}',
             note='3^(4/3)/4 rounded up to three decimals')


def check_identities(out, rng):
    """Test the two identities behind the energy at rational points."""
    good = True
    for _ in range(200):
        al, be = Fr(rng.randint(1, 60), 7), Fr(rng.randint(1, 60), 11)
        q = Fr(rng.randint(-20, 20), 20)
        a, d, x = al + be, al - be, (al ** 2 - be ** 2) / 2
        g = a / 8 + x ** 2 / (6 * a ** 3)
        good &= (al ** 2 + be ** 2) / 2 == a ** 2 / 4 + x ** 2 / a ** 2
        # Derivative of the energy along a step.
        left = (a * (1 + q * q) - 2 * q * d) / (16 * al * be)
        good &= left == 1 / (4 * a) + (a * q - d) ** 2 / (16 * al * be * a)
        # Completion of the square.
        dens = a * (1 - q * q) / 8 + g
        good &= (dens + (a + q * d) / 4
                 == 4 * g - (a * q - d) ** 2 / (8 * a))
    out.check('energy_identities', good)


def random_graph(rng, n):
    """Return a layered table of tests on n bits, with merging.

    The part that is reachable from (0, 0) is a read-once graph. The table
    can hold other entries, and check_graphs uses only the reachable ones.
    """
    order = rng.sample(range(n), n)
    widths = [1] + [rng.randint(1, 4) for _ in range(n - 1)] + [0]
    nodes = {}
    for level, bit in enumerate(order):
        for i in range(widths[level]):
            ends = []
            for side in (0, 1):
                j = rng.randint(0, widths[level + 1])
                ends.append((level + 1, j) if j < widths[level + 1]
                            else ('sink', level, rng.randint(0, 1)))
            nodes[level, i] = (bit, ends)
    return nodes


def check_graphs(out, rng):
    """Test three facts on random graphs in exact arithmetic.

    They are the two sum formulas (1) of the paper, the inequality of
    Lemma 1 in sources/proof.md of the Lean package, and the bound of the
    explained variance by s^2 times the number of nodes that are reached.
    Here w = 1.
    """
    good = True
    for _ in range(60):
        n, p = rng.randint(2, 6), Fr(rng.randint(1, 9), 10)
        s2, nodes = p * (1 - p), random_graph(rng, n)
        reach, tally = {}, {}
        for bits in product((0, 1), repeat=n):
            prob = math.prod(p if b else 1 - p for b in bits)
            at = (0, 0)
            while at in nodes:
                reach[at] = reach.get(at, 0) + prob
                bit, ends = nodes[at]
                at = ends[bits[bit]]
            mass, total = tally.get(at, (0, 0))
            tally[at] = mass + prob, total + prob * (sum(bits) - n * p)
        label = {t: Fr(rng.randint(-9, 9)) for t in tally}
        value = dict(label)
        for at in sorted(reach, reverse=True):
            low, high = nodes[at][1]
            value[at] = p * value[high] + (1 - p) * value[low]
        jump = {at: value[nodes[at][1][1]] - value[nodes[at][1][0]]
                for at in reach}
        mean = sum(m * label[t] for t, (m, _) in tally.items())
        var = sum(m * (label[t] - mean) ** 2 for t, (m, _) in tally.items())
        cov = sum(c * label[t] for t, (_, c) in tally.items())
        ev = sum(c * c / m for m, c in tally.values())
        good &= var == sum(reach[v] * s2 * jump[v] ** 2 for v in reach)
        good &= cov == sum(reach[v] * s2 * jump[v] for v in reach)
        good &= ev * var >= cov ** 2 and ev <= s2 * len(reach)
    out.check('graph_identities', good)


def legendre_rule(size):
    """Return the nodes and weights of Gauss-Legendre quadrature."""
    nodes, weights = [], []
    for k in range(size):
        x = math.cos(math.pi * (k + .75) / (size + .5))
        for _ in range(100):
            p0, p1 = 1., x
            for j in range(2, size + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = size * (x * p1 - p0) / (x * x - 1)
            x, old = x - p1 / dp, x
            if abs(x - old) < 1e-15:
                break
        nodes.append(x)
        weights.append(2 / ((1 - x * x) * dp * dp))
    return nodes, weights


RULE = legendre_rule(16)


def potential(points, masses, x):
    """Return E|Y - x| and its slope at x."""
    u = sum(m * abs(x - z) for z, m in zip(points, masses))
    q = sum(m * ((x > z) - (x < z)) for z, m in zip(points, masses))
    return u, q


def energy(points, masses, shift, radius):
    """Integrate the density of the functional over [-radius, radius]."""
    cuts = sorted(set(points) | {-radius, 0., radius})
    total = 0.
    for left, right in zip(cuts, cuts[1:]):
        mid, half = (left + right) / 2, (right - left) / 2
        for node, weight in zip(*RULE):
            x = mid + half * node
            u, q = potential(points, masses, x)
            a = math.sqrt(u + shift + x) + math.sqrt(u + shift - x)
            total += half * weight * (a * (1 - q * q) / 8 + a / 8
                                      + x * x / (6 * a ** 3))
    return total


def random_law(rng, size):
    """Return a law on [-8, 8] with mean 0 and variance 1."""
    while True:
        points = [rng.gauss(0, 1) * math.exp(rng.gauss(0, 1))
                  for _ in range(size)]
        shape = rng.choice([.3, 1, 5])
        masses = [rng.gammavariate(shape, 1) for _ in range(size)]
        masses = [m / sum(masses) for m in masses]
        mean = sum(m * z for z, m in zip(points, masses))
        points = [z - mean for z in points]
        scale = math.sqrt(sum(m * z * z for z, m in zip(points, masses)))
        points = [z / scale for z in points]
        if max(map(abs, points)) <= 8:
            return points, masses


def check_energy(out, rng):
    """Test the gain of a step and the final value on random laws."""
    gain, final = True, True
    for _ in range(200):
        points, masses = random_law(rng, rng.randint(2, 11))
        shift = rng.choice([1e-3, .03, .5])
        radius = max(map(abs, points)) + 2
        start = energy([0.], [1.], shift, radius)
        value = energy(points, masses, shift, radius)
        final &= value - start <= GAMMA + 3 * math.sqrt(shift) + 1e-9
        p, eta = rng.uniform(.05, .95), rng.uniform(.01, 1 / 3)
        j, part = rng.randrange(len(points)), rng.choice([.4, 1])
        moved, jump = masses[j] * part, eta * shift
        after = masses[:j] + [masses[j] - moved] + masses[j + 1:]
        new = points + [points[j] + (1 - p) * jump, points[j] - p * jump]
        after += [p * moved, (1 - p) * moved]
        rise = energy(new, after, shift, radius) - value
        bound = (1 - 3 * eta) * p * (1 - p) * (moved * jump) ** 1.5
        gain &= rise >= bound - 1e-12
    out.check('step_gain', gain)
    out.check('final_value', final)
    grid = [((k + .5) / 200 - 1) * math.sqrt(3) for k in range(400)]
    flat = energy(grid, [1 / 400] * 400, 1e-7, 3.)
    zero = energy([0.], [1.], 1e-7, 3.)
    out.check('final_value_uniform', abs(flat - zero - GAMMA) < 2e-3)


def floor_plus_root(r, m):
    """Return the floor of r + sqrt(m) for rational r and m >= 0."""
    d = r.denominator
    return (r.numerator + math.isqrt(math.floor(m * d * d))) // d


def round_grids(p, loss, scale, width, rate):
    """Return H and the first and last index of each sweep, exactly.

    The parameters are rational. Sweep k has its nodes at the points
    i p D - k q D of [-l_k - (H + 2) p D, l_k + p D].
    """
    q = 1 - p
    s2, jump = p * q, Fr(4) / (3 * scale)
    warm = 1
    while q ** warm > 2 * loss * s2 / 3:
        warm += 1
    if rate * width > (1 - loss) * q / (3 * (warm + 3)):
        raise ValueError('The lemma does not cover these parameters')
    lift = 2 * (1 - loss) * q * jump / 3
    grids = []
    for k in range(1, math.floor(rate * width ** 2 / lift) + 1):
        shift = k * q / p
        root = (width ** 2 - k * lift / rate) / (p * jump) ** 2
        grids.append((-floor_plus_root(warm + 2 - shift, root),
                      floor_plus_root(shift + 1, root)))
    return warm, grids


def check_round(out, p, loss, scale, width, rate):
    """Carry out one round of the construction and test its lemma.

    The grids are exact, and the heights are in floating point.
    """
    warm, grids = round_grids(p, loss, scale, width, rate)
    p, loss, scale, rate = map(float, (p, loss, scale, rate))
    q = 1 - p
    s2, jump = p * q, 4 / (3 * scale)
    lift = 2 * (1 - loss) * q * jump / 3
    ok, sweeps = True, len(grids)
    old, high, count = None, None, 0

    def known(x):
        """Return the raise known at x from the previous sweep."""
        if old is None:
            return 0.
        i = (x - old) / (p * jump)
        k = round(i)
        if abs(i - k) < 1e-6:
            return high[k]
        k = math.floor(i)
        left, right = old + k * p * jump, old + (k + 1) * p * jump
        t = (x - left) / (right - left)
        line = (1 - t) * (high[k] - scale * left ** 2)
        line += t * (high[k + 1] - scale * right ** 2)
        return line + scale * x * x

    for k, (j, last) in enumerate(grids, 1):
        edge = math.sqrt(max(0., width ** 2 - k * lift / rate))
        first = j * p * jump - k * q * jump
        size = last - j + 1
        row, before = [], known(first - p * jump)
        for i in range(size):
            x = first + i * p * jump
            before = (p * known(x + q * jump) + q * before
                      + 2 * s2 * jump * (1 - scale * jump / 2))
            row.append(before)
            if x >= -edge - p * jump:
                ok &= before >= k * lift - 1e-7
        old, high, count = first, row, count + size
    bound = 9 * scale ** 2 * rate * width ** 3 / (8 * (1 - loss) * s2)
    ok &= count <= bound + (warm + 4) * sweeps and sweeps > 5
    out.check(f'round_{round(100 * p)}', bool(ok))


def least_worth(sinks, nodes):
    """Bound the explained variance of a graph from below, exactly.

    The sinks come with their label h in floating point and with their
    mass a and first moment b as integers in units of 1/ONE. A node
    rounds four halves by at most half a unit each. So the masses are off
    by at most `nodes` units in total, and the first moments by at most
    nodes (nodes + 1) units. For every h the explained variance is at
    least 2 E[f h] - E[h^2]. The answer is an integer in units of
    1/(ONE 2^40).
    """
    total, most = 0, 0
    for label, _, a, b in sinks:
        h = round(label * 2 ** 20)
        most = max(most, abs(h))
        total += 2 ** 21 * h * b - h * h * a
    return (total - 2 ** 21 * most * nodes * (nodes + 1)
            - most * most * nodes)


def fair_graph(m, beta, grow, start, chain=16):
    """Build a graph for fair signs of weight 1, one new sign per node.

    Each stage has a length l <= 1 and a grid of spacing d. A node at a
    grid point moves its mass half to each neighbour, if the mass is at
    least (1 - beta) d / l and the potential at that point stays at most
    the target there. This is the potential of the masses on the grid. The
    code tests it only at the grid point that the mass leaves, and not
    between grid points.
    When a stage begins, some masses can lie off its grid. They are halved
    in up to `chain` rounds, whatever their size. Each mass still off the
    grid gets its own node in that round, and at least one of its halves
    reaches the grid. What is off the grid after the last round does not
    move again: each of these masses gets a sink of its own. The choices
    use floating point. The masses and first moments are also kept as
    integers for a bound without rounding error.
    Return the number of nodes, the explained variance, the positions and
    masses of the predictions and the bound of least_worth.
    """
    ell, count = start, 0
    pos, mass, first = [0.], [1.], [0.]
    whole, moment = [ONE], [0]
    done, value = [], 0.
    while ell < 1 - 1e-12:
        after = min(1., ell * grow)
        d = math.sqrt(after) / m
        n = math.ceil(after / d) + 2
        size = 2 * n + 1
        x = [(j - n) * d for j in range(size)]
        big, lin = [0.] * size, [0.] * size
        num, mom = [0] * size, [0] * size
        rest = []
        for y, a, b, ia, ib in zip(pos, mass, first, whole, moment):
            i = math.floor(y / d + 1e-9)
            f = y / d - i
            if abs(f) < 1e-7:
                big[i + n] += a
                lin[i + n] += b
                num[i + n] += ia
                mom[i + n] += ib
            else:
                rest.append((i, f, a, b, ia, ib))
        for _ in range(chain):
            if not rest:
                break
            count += len(rest)
            keep = []
            for i, f, a, b, ia, ib in rest:
                h = min(f, 1 - f)
                for sign in (-1, 1):
                    g, half, part = f + sign * h, a / 2, b / 2 + sign * a / 2
                    ih, ip = ia >> 1, (ib + sign * ia) >> 1
                    if 1e-9 <= g <= 1 - 1e-9:
                        keep.append((i, g, half, part, ih, ip))
                        continue
                    j = i + n + (g > .5)
                    big[j] += half
                    lin[j] += part
                    num[j] += ih
                    mom[j] += ip
            rest = keep
        for i, f, a, b, ia, ib in rest:
            value += b * b / a
            done.append((b / a, a, ia, ib))
        total = sum(big)
        u = [0.] * size
        u[0] = sum(bj * xj for bj, xj in zip(big, x)) - total * x[0]
        cum = 0.
        for j in range(1, size):
            cum += big[j - 1]
            u[j] = u[j - 1] + (2 * cum - total) * d
        room = [((xj * xj + after ** 2) / (2 * after) if abs(xj) < after
                 else abs(xj)) - uj for xj, uj in zip(x, u)]
        least, idle, side = (1 - beta) * d / after, 0, 0
        while idle < 2:
            o = 1 + side
            side ^= 1
            fired = [j for j in range(o, size - 1, 2)
                     if big[j] >= least and big[j] * d <= room[j]]
            if not fired:
                idle += 1
                continue
            idle = 0
            count += len(fired)
            for j in fired:
                move, part = big[j], lin[j]
                big[j] = lin[j] = 0.
                room[j] -= move * d
                big[j - 1] += move / 2
                big[j + 1] += move / 2
                lin[j - 1] += (part - move) / 2
                lin[j + 1] += (part + move) / 2
                move, part = num[j], mom[j]
                num[j] = mom[j] = 0
                num[j - 1] += move >> 1
                num[j + 1] += move >> 1
                mom[j - 1] += (part - move) >> 1
                mom[j + 1] += (part + move) >> 1
        pos = [xj for xj, bj in zip(x, big) if bj > 0]
        mass = [bj for bj in big if bj > 0]
        first = [lj for lj, bj in zip(lin, big) if bj > 0]
        whole = [aj for aj, bj in zip(num, big) if bj > 0]
        moment = [mj for mj, bj in zip(mom, big) if bj > 0]
        ell = after
    value += sum(b * b / a for a, b in zip(mass, first))
    done.extend((b / a, a, ia, ib)
                for a, b, ia, ib in zip(mass, first, whole, moment))
    points, masses = [z[0] for z in done], [z[1] for z in done]
    return count, value, points, masses, least_worth(done, count)


SIZES = ((10, .1, 1.5), (30, .1, 1.5), (100, .2, 1.3), (400, .1, 1.15))


def check_examples(out):
    """Compute explicit graphs, counting graphs and the bound for trees."""
    ratios = []
    for args in SIZES:
        nodes, value, points, masses, least = fair_graph(*args, .05)
        ratios.append(value / nodes ** (2 / 3))
        k = len(ratios)
        out.emit(f'figure_nodes_{k}', nodes, auxiliary=True,
                 note=f'Nodes of explicit graph {k} of the figure')
        out.emit(f'figure_worth_{k}', f'{value:.3f}', auxiliary=True,
                 note=f'Explained variance of explicit graph {k}')
    out.check('graphs_below_limit', max(ratios) < C_STAR)
    # The histogram of the figure: 48 bins of width 0.1 from -2.4 to 2.4.
    bins = [0.] * 48
    for z, m in zip(points, masses):
        k = math.floor(10 * z / math.sqrt(value) + 24)
        if 0 <= k < 48:
            bins[k] += m
    out.check('figure_bins', abs(sum(bins) - 1) < 1e-3)
    out.emit('figure_bins', ' '.join(f'{b:.6f}' for b in bins),
             auxiliary=True,
             note='Probability of the sinks in each bin of the histogram')
    out.check('graph_mass', abs(sum(masses) - 1) < 1e-9)
    second = sum(m * z * z for z, m in zip(points, masses))
    out.check('graph_variance', abs(second - value) < 1e-6 * value)
    # The bound has no rounding error, and it is close to the value.
    bound = Fr(least, ONE << 40)
    out.check('graph_bound', abs(Fr(value) - bound) < Fr(1, 1000))
    count = (math.isqrt(8 * nodes + 1) - 1) // 2
    out.emit('graph_nodes', f'{nodes:,}'.replace(',', '{,}'),
             note='Nodes of the largest explicit graph')
    out.emit('graph_worth', f'{math.floor(bound):,}'.replace(',', '{,}'),
             note='Exact lower bound of its explained variance, rounded down')
    out.emit('graph_ratio', f'{ratios[-1]:.3f}',
             note='Explained variance over S^(2/3)')
    out.emit('count_worth', f'{count:,}'.replace(',', '{,}'),
             note='Signs that a counting graph of this size counts')
    out.emit('tree_worth', f'{math.log2(nodes + 1):.1f}',
             note='log2(S+1), the bound for trees of this size')


def main():
    out = Emitter()
    check_constants(out)
    check_identities(out, Random(1))
    check_graphs(out, Random(2))
    check_energy(out, Random(3))
    loss, rate = Fr(3, 10), Fr(1, 200000)
    check_round(out, Fr(1, 2), loss, Fr(1), 1500, rate)
    check_round(out, Fr(3, 10), loss, Fr(7, 5), 1500, rate)
    check_examples(out)
    out.save()


if __name__ == '__main__':
    main()
