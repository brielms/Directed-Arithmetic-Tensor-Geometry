#!/usr/bin/env python3
"""Exact finite witnesses and arithmetic checks for the Astra 123 paper proof.

No external files or solvers.  Run with python3 -B -W error.
"""

from fractions import Fraction as F
from itertools import combinations
from math import factorial


def empty(n):
    return [set() for _ in range(n)]


def vertices(g):
    return set(range(len(g)))


def mass(w, s):
    return sum(w[x] for x in s)


def step(g, s):
    return set().union(*(g[x] for x in s))


def layers(g, x, radius):
    seen = frontier = {x}
    result = []
    for _ in range(radius):
        frontier = step(g, frontier) - seen
        seen = seen | frontier
        result.append(frontier)
    return result


def ball(g, x, radius):
    return set().union(*layers(g, x, radius))


def cloud(g, s, j):
    if not j:
        return set()
    a = set(s)
    for _ in range(j - 1):
        a |= step(g, a)
    return a


def reverse(g):
    h = empty(len(g))
    for x, row in enumerate(g):
        for y in row:
            h[y].add(x)
    return h


def qfree(g, q):
    for x in range(len(g)):
        frontier = seen = {x}
        for _ in range(q):
            nxt = step(g, frontier)
            if x in nxt:
                return False
            frontier = nxt - seen
            if not frontier:
                break
            seen = seen | frontier
    return True


def validate(g, w, q, d, *, strong=False, regular=False):
    assert len(w) == len(g) and min(w) >= 1 and d > 0
    v = vertices(g)
    for x, row in enumerate(g):
        assert row <= v and x not in row and mass(w, row) >= d
        if regular:
            assert len(row) == d
    assert qfree(g, q)
    if strong:
        for h in (g, reverse(g)):
            reached = {0}
            while (new := step(h, reached) - reached):
                reached |= new
            assert reached == v


def outprime(g):
    # Close each pair under all differences from the first row.
    n = len(g)
    for a, b in combinations(range(n), 2):
        m = {a, b}
        todo = [b]
        while todo and len(m) < n:
            new = (g[a] ^ g[todo.pop()]) - m
            m.update(new)
            todo.extend(new)
        if len(m) != n:
            return False
    return True


def lp_certificate(g, w, support, d, bump, dual, value):
    # Matching feasible objectives are a certificate of optimality.
    assert set(bump) <= support and set(dual) <= support
    assert all(t >= 0 for t in (*bump.values(), *dual.values()))
    load = dict.fromkeys(support, 0)
    objective = 0
    for x in support:
        row = g[x] & support
        deficit = d - mass(w, row)
        assert sum(bump.get(y, 0) for y in row) >= deficit
        objective += dual.get(x, 0) * deficit
        for y in row:
            load[y] += dual.get(x, 0)
    assert max(load.values()) <= 1 and sum(bump.values()) == objective == value


def nonempty_subsets(s):
    for k in range(1, len(s) + 1):
        for u in combinations(sorted(s), k):
            yield set(u)


def lp_examples():
    for q in range(3, 10):
        d = q
        n = q * d + 1
        for cyclic in (False, True):
            k = d + int(cyclic)
            a = set(range(n, n + k))
            p = set(range(n))
            exit_v = n + k
            o = exit_v + 1
            start = o + 1
            g = empty(start + q + 1)
            w = [1] * start + [d] * (q + 1)
            w[exit_v] = d - 1 - int(cyclic)
            for x in p:
                g[x] = {(x + h) % n for h in range(1, d + 1)}
            g[o] = set(p)
            g[0] |= a
            g[exit_v] = {start}
            for h in range(q + 1):
                g[start + h] = {start + (h + 1) % (q + 1)}
            for h in range(k):
                g[n + h] = {exit_v, 1 if cyclic else h + 1}
                if cyclic:
                    g[n + h].add(n + (h + 1) % k)
            validate(g, w, q, d)
            assert layers(g, o, 3) == [p, a, {exit_v}]
            if cyclic:
                assert len(a) < d + 2 and not qfree(g, q + 1)
                assert all(len(g[x] & a) == 1 and 1 in g[x] for x in a)
                lp_certificate(g, w, p | a, d, {1: d - 2}, {n: 1}, d - 2)
            else:
                for keep in [set(), *nonempty_subsets(a)]:
                    lp_certificate(g, w, p | keep, d,
                                   {x - n + 1: d - 1 for x in keep},
                                   dict.fromkeys(keep, 1), len(keep) * (d - 1))
        ring = [{(x + 1) % (q + 1)} for x in range(q + 1)]
        v = vertices(ring)
        assert qfree(ring, q)
        for k in range(1, q + 1):
            w = [d] * (q + 1)
            for x in range(k):
                w[x + 1] = 1
            lp_certificate(ring, w, v, d, {x + 1: d - 1 for x in range(k)},
                           dict.fromkeys(range(k), 1), k * (d - 1))
            assert sum(w) + k * (d - 1) == (q + 1) * d > q * d + 1
            if k == q:
                assert sum(w) == 2 * q
        for u in nonempty_subsets(v):
            if u != v:
                assert any(not (ring[x] & u) for x in u)
        lp_certificate(ring, [1] * len(v), v, d, dict.fromkeys(v, d - 1),
                       dict.fromkeys(v, 1), (q + 1) * (d - 1))
        assert 2 not in ring[0] and 2 in ring[1]
    print("LP primal and dual certificates, support deletions and non-DAG layers passed")


def return_constraint(g, w, q, d):
    # Formula (5) on the failed second ball, with t = r = 1.
    if q < 3:
        return
    inside, outside = layers(g, 0, 2)
    excess = mass(w, inside) - d
    deficit = 2 * d - mass(w, inside | outside)
    assert excess >= 0 and deficit > 0
    s = {x: mass(w, g[x] & inside) for x in inside}
    lhs = 0
    for z in outside:
        eligible = inside & ball(g, z, q - 2)
        assert not eligible
        lhs += w[z] * max((w[y] + s[y] for y in eligible), default=0)
    assert lhs <= sum(w[x] * (s[x] - excess - deficit) for x in inside)


def weighted_example(q, d):
    base = min(d, q + 2)
    factor = F(d, base)
    b, c = q + 2, q + 3
    g = empty(2 * q + 3)
    t = set(range(1, q + 2))
    path = list(range(q + 4, len(g))) + [0]
    w = [base] * len(g)
    g[0] = t
    for x in t:
        w[x] = 2 if x == 2 else 1
        g[x] = {1 + x % (q + 1), c}
        if x != 1:
            g[x].add(b)
    w[b], w[c] = 1, base - 2
    g[b], g[c] = {c, path[1]}, {path[0]}
    for x, y in zip(path, path[1:]):
        g[x] = {y}
    w = [factor * y for y in w]
    validate(g, w, q, d, strong=True)
    assert outprime(g)
    h = mass(w, ball(g, 0, 2))
    assert h == factor * (q + 1 + base) < 2 * d
    assert sum(w) >= q * d + 1
    return_constraint(g, w, q, d)


def plain_example(q, d):
    n = q * d + 1
    start = d + 1
    g = empty(start + n)
    g[0] = set(range(1, d + 1))
    for x in g[0]:
        g[x] = {1 + x % d} | set(range(start, start + d - 1))
    g[1].remove(start)
    g[1].add(d - q + 1)
    for r in range(n):
        g[start + r] = {start + (r + k) % n for k in range(1, d + 1)}
    g[-1].remove(start)
    g[-1].add(0)
    validate(g, [1] * len(g), q, d, strong=True, regular=True)
    assert outprime(g) and len(ball(g, 0, 2)) == 2 * d - 1
    assert len(g) >= q * d + 1
    return_constraint(g, [1] * len(g), q, d)


def global_examples():
    for q in range(6, 15):
        d, l, i = q, (q + 1) // 2, q // 2
        cells = [set(range(h * d, (h + 1) * d)) for h in range(q + 1)]
        z = list(range(d * (q + 1), d * (q + 1) + l))
        g = empty(z[-1] + 3)
        for h, cell in enumerate(cells):
            for x in cell:
                g[x] = set(cells[(h + 1) % (q + 1)])
        y = min(cells[q])
        g[y].remove(0)
        g[y].add(z[0])
        for h in range(l - 1):
            g[z[h]] = set(sorted(cells[h + 1])[1:]) | {z[h + 1]}
        extras = {z[-1] + 1, z[-1] + 2}
        g[z[-1]] = extras | set(sorted(cells[l])[2:])
        for x in extras:
            g[x] = set(cells[l + 1])
        validate(g, [1] * len(g), q, d, strong=True, regular=True)
        rev = reverse(g)
        sizes = [len(ball(g, x, l)) for x in range(len(g))]
        assert max(sizes) == l * d + l == sizes[z[0]] and sizes.count(max(sizes)) == 1
        assert min(sizes) == l * d == sizes[z[-1]]
        assert min(len(layers(g, x, l)[-1]) for x in range(len(g))) == d
        assert len(ball(rev, z[0], i)) == 1 + (i - 1) * d
        assert len(ball(rev, z[-1], i)) == i
        for x in (z[0], z[-1]):
            assert sizes[x] + len(ball(rev, x, i)) < q * d
        for h in (g, rev):
            for r in range(1, i + 1):
                assert len(ball(h, z[-1], 2 * r)) >= 2 * len(ball(h, z[-1], r))
        for x in range(len(g)):
            assert not (ball(g, x, l) & ball(rev, x, i))
        assert sum(sizes) + sum(len(ball(rev, x, i)) for x in range(len(g))) >= len(g) * q * d

    q = d = 6
    n = 512
    b = set(range(n, n + d - 1))
    start = n + d - 1
    m = 2 * q + 1
    c = set(range(start, start + m))
    first = start + m
    cells = [set(range(first, first + d - 2))]
    for _ in range(q):
        a = max(cells[-1]) + 1
        cells.append(set(range(a, a + d)))
    g = empty(max(cells[-1]) + 1)
    for x in range(n):
        g[x] = b | {x + 1 if x < n - 1 else start}
    for h, x in enumerate(sorted(b)):
        g[x] = {start + (h * d + k) % m for k in range(d)}
    for x in c:
        g[x] = cells[0] | {start + (x - start + k) % m for k in (1, 2)}
    for h, cell in enumerate(cells):
        for x in cell:
            g[x] = cells[h + 1] if h < q else b | {0}
    validate(g, [1] * len(g), q, d, strong=True, regular=True)
    rows = [[len(s) for s in layers(g, x, 3)] for x in range(len(g))]
    assert all(r == [d, m + 1, d - 1] for r in rows[:n - 3])
    total = sum(r[2] for r in rows)
    assert total < len(g) * d and sum(map(sum, rows)) >= len(g) * 3 * d
    print("Extremal roots, simultaneous SNC and average shells passed.",
          "Third-shell sum", total, "<", len(g) * d)


def cycles(g, length):
    """Enumerate vertex sets of shortest cycles, without assuming common exits."""
    found = set()

    def visit(path):
        if len(path) == length:
            if path[0] in g[path[-1]]:
                found.add(frozenset(path))
            return
        for v in g[path[-1]]:
            if v > path[0] and v not in path:
                visit(path + [v])

    for start in range(len(g)):
        visit([start])
    return found


def charges(g, w, q, d):
    light = {}
    for t in cycles(g, q + 1):
        b = step(g, t) - t
        cost = 2 * d - mass(w, t) - mass(w, b)
        if cost > 0:
            assert 0 < cost <= 1 and b
            assert all(g[x] - t == b and w[x] < 2 and mass(w, g[x]) < d + 1
                       for x in t)
            assert all(t.isdisjoint(other) for other in light)
            light[t] = cost
    return light


def count(light, s):
    return sum(v for t, v in light.items() if t <= s)


def merge(g, w, u, z):
    assert u != z and u not in g[z]
    keep = sorted(vertices(g) - {u})
    label = {x: a for a, x in enumerate(keep)}
    label[u] = label[z]
    h = [{label[b] for b in g[x]} for x in keep]
    wt = [w[x] for x in keep]
    wt[label[z]] += w[u]
    return h, wt, keep


def transfers():
    # The entry p is the only third-layer ancestor. The arc a -> z is new.
    for q in range(3, 25):
        p, y, a, u, c, z = range(6)
        g = empty(q + 4)
        g[p], g[y], g[a], g[u], g[c] = {a, y}, {z, u}, {u}, {c}, {z}
        for x in range(z, len(g)):
            g[x] = {x + 1 if x + 1 < len(g) else p}
        w = [1 + F(k % 3, 4) for k in range(len(g))]
        assert qfree(g, q)
        assert layers(reverse(g), c, 3) == [{u}, {y, a}, {p}]
        h, wt, keep = merge(g, w, u, z)
        assert qfree(h, q) and sum(wt) == sum(w)
        assert z not in g[a] and keep.index(z) in h[keep.index(a)]
        assert all(mass(wt, h[j]) >= mass(w, g[x]) for j, x in enumerate(keep))
        for j in range(1, q + 1):
            old = cloud(g, {c, y, a}, j)
            new = cloud(h, {keep.index(x) for x in (c, y, a)}, j)
            assert {keep[x] for x in new} <= old
            if j >= 2:
                assert mass(wt, new) <= mass(w, old)
    print("Backward singleton entry, actual rerouting, girth and mass checks passed")


def charged_rings():
    checks = merges = 0
    for q in range(2, 6):
        size = q + 1
        blocks = [set(range(a * size, (a + 1) * size)) for a in range(size)]
        g = empty(size * size)
        for a, t in enumerate(blocks):
            b = blocks[(a + 1) % size]
            for x in t:
                g[x] = (b - {max(b)}) | {a * size + (x + 1) % size}
        for extra in (F(0), F(1, 7)):
            w = [1 + (extra if (x + 1) % size == 0 else 0) for x in range(len(g))]
            d = size - extra
            validate(g, w, q, d, strong=True)
            light = charges(g, w, q, d)
            assert set(light) == set(map(frozenset, blocks))
            assert all(v == 1 - 3 * extra for v in light.values())
            small = q // 2
            large = q - small
            seeds = list(g) + blocks + [step(g, t) - t for t in blocks]
            seeds.extend({x} for x in range(len(g)))
            seeds.extend(set(pair) for pair in combinations(range(len(g)), 2))
            if q == 2:
                seeds.extend(nonempty_subsets(vertices(g)))
            for s in seeds:
                for j in range(1, q + 1):
                    if j > 1 and 2 * (q - j + 2) < d:
                        continue
                    y, x = cloud(g, s, j), cloud(g, s, j - 1)
                    assert mass(w, y) + count(light, x) >= (j - 1) * d + min(
                        mass(w, s), d, 2 * (q - j + 1))
                    checks += 1
            weighted_pairs = 0
            for t, lam in light.items():
                b = step(g, t) - t
                v = d - mass(w, b)
                for k in (small, large):
                    m = q - k + 1
                    exclusion = cloud(g, b, m)
                    assert t.isdisjoint(exclusion)
                    weighted_pairs += lam * count(light, cloud(g, b, m - 1))
                    for x in range(len(g)):
                        h = ball(g, x, k - 1)
                        if t <= h:
                            assert x not in t | exclusion
                        if x in t:
                            assert mass(w, ball(g, x, k)) + count(light, h) >= k * d + k - v
            assert weighted_pairs <= (len(light) - 1) * sum(light.values())
            if q <= 3:
                for u in range(len(g)):
                    for z in range(len(g)):
                        if z == u or u in g[z]:
                            continue
                        h, wt, keep = merge(g, w, u, z)
                        if qfree(h, q):
                            validate(h, wt, q, d)
                            for t, cost in charges(h, wt, q, d).items():
                                assert cost <= light[frozenset(keep[x] for x in t)]
                            merges += 1
    assert checks > 1000 and merges > 0
    print("Light cycles, virtual-seed inequalities and coupling passed.",
          checks, "ball tests and", merges, "legal transfers")


def universal_arithmetic():
    for q in range(1, 10):
        for d in range(1, q + 2):
            n = q * d + 1
            g = [{(x + h) % n for h in range(1, d + 1)} for x in range(n)]
            validate(g, [1] * n, q, d, strong=True, regular=True)
            for j, level in enumerate(layers(g, 0, q), start=1):
                assert level == set(range((j - 1) * d + 1, j * d + 1))
    for d, margin in ((82, -F(1413, 125)), (83, F(25829, 2250))):
        c, e = d + 3, d
        old_bill = (F((d - 1) * d, 2) + 3 - c - e
                    + max(0, c - (d - 8)) * (1 + 2 * (d - 1))
                    + F(2, 9) * e * (d - 1) + F(693, 250) * (3 * d + 3 - c - e))
        assert d * (d - 1) - old_bill == margin
    # j <= ceil(q/2) and its extra radius, q = 2r + bit.
    # Each list contains intercept and slope at r=1 for a linear lower bound.
    for bit in (0, 1):
        def margins(r):
            q = 2 * r + bit
            l = r + bit
            i = r
            assert i + l == q and (q - i + 1) + (q - l + 1) == q + 2
            assert max(0, q + 1 - 2 * i) + max(0, q + 1 - 2 * l) <= 2
            return (2 * (q - l + 1) - q - 1, q - l - 1,
                    2 * (q - (l + 1) + 2) - q - 1)
        assert all(y >= x >= 0 for x, y in zip(margins(1), margins(2)))
    # q>=4, D=q+1. 2D/q^2 decreases. Constant gap q-3.
    assert F(2 * 5, 4 ** 2) == F(5, 8) < 1
    # Polynomial identities after expansion, coefficients in ascending powers of q.
    # (q+1)(q-2) - (q-4)(q+1) - q - 5 = q - 3.
    assert (-2 + 4 - 5, -1 + 3 - 1, 1 - 1) == (-3, 1, 0)
    # q=3. Left bound 4-5a/3, right at most 4-3a-3e.
    assert -1 - F(2, 3) == -F(5, 3) > -3 and 4 * F(3, 4) == 3
    for q in range(3, 40):
        D = q + 1
        for a in (0, F(1, 2), F(D, q)):
            for e in (0, 1 - F(q * a, D)):
                v = 1 + F(a, D)
                lam = v - a - e
                assert 0 <= lam <= 1
                assert (D + a) * (q - 2 * v) >= lam * (
                    (q - 4) * (D - e) + 2 + 2 * lam + 2 + q - 1)
    print("Parity, extra radius and light-cycle payment inequalities passed")


def taylor(x, degree):
    return sum(F(x ** k, factorial(k)) for k in range(degree + 1))


def quadratic_arithmetic():
    # q >= Q, q <= delta <= q^2/56.  All ratios are dimensionless.
    Q = 10 ** 9
    a, b, s, h = (F(k, 1000) for k in (68, 165, 167, 1))
    u, v = F(18, 1000), F(36, 1000)
    cap = F(1, 56)
    assert cap + F(b, Q) < u and 2 * cap + F(a, Q) < v
    assert 0 < u < v < F(1, 2) and s - h > v
    assert 36 * 10 ** 6 <= Q and F(1, 56) * Q >= 1
    assert taylor(1, 4) * F(37, 100) > 1
    bills = []
    for t, mult, gap in ((F(1, 10), F(18, 7), a - u),
                         (F(18, 100), F(2), b - v),
                         (F(185, 1000), F(2), s - h - v)):
        assert taylor(F(gap, t), 3) >= F(mult, mult - 1)
        assert taylor(F(1, t), 3) >= F(mult, F(37, 100) * t)
        if gap == a - u:
            endpoint = (2 + b, cap + F(b, Q))
        elif gap == b - v:
            endpoint = (3, 2 * cap)
        else:
            continue
        tax = F(37, 100) * t
        bills += [tax * endpoint[0], F(mult, t) * endpoint[1] + tax]
    assert max(bills) < F(497, 1000)
    assert a + s == F(235, 1000)
    assert F(Q, 10 ** 6) ** 8 >= factorial(8) * Q ** 2
    assert F(2, Q) + F(a + s, 10 ** 6 * h) <= F(1, 4000)
    t = F(185, 1000)
    corners = []
    # (a_layer, c_layer) endpoints; last coordinate bounds |Z|/delta.
    for keep, cmax, tax in ((0, 0, 3 + a), (0, 2 * cap + F(a, Q), 1),
                            (a + s, 0, 2), (a + s, cap, 1)):
        corners.append(F(1, Q) + keep + F(1, 2000) + F(2 * cmax, t)
                       + F(37, 100) * t * tax)
    assert max(corners) < F(498, 1000)
    assert F(Q + 1, 2 * Q) + F(498, 1000) < F(999, 1000)
    print("Quadratic window rational maxima", max(bills), max(corners))


def main():
    universal_arithmetic()
    lp_examples()
    transfers()
    charged_rings()
    global_examples()
    for q in range(2, 12):
        for d in (q + 1 + F(1, 1009), q + F(4, 3), q + 2, 2 * q + 8):
            weighted_example(q, d)
    for q in range(2, 9):
        for d in (q + 2, q + 4, q + 6):
            plain_example(q, d)
    print("Strong out-prime sharpness families passed")
    quadratic_arithmetic()
    print("All Astra 123 exact checks passed")


if __name__ == "__main__":
    main()
