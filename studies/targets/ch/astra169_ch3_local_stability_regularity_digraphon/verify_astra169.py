#!/usr/bin/env python3
"""Exact finite replays for Astra 169. Only the standard library is used."""

from fractions import Fraction as F
from itertools import combinations, product


def check_graph(rows):
    for i, row in enumerate(rows):
        assert i not in row
        for j in row:
            assert i not in rows[j]
            assert all(i not in rows[k] for k in rows[j])


def interval(n, d):
    return [{(i + h) % n for h in range(1, d + 1)} for i in range(n)]


def substitute(base, inside):
    k = len(inside)
    return [{k * j + v for j in row for v in range(k)}
            | {k * i + v for v in small}
            for i, row in enumerate(base) for small in inside]


def replay_interval():
    for d in range(1, 19):
        n = 3 * d + 1
        base = interval(n, d)
        check_graph(base)
        for x in range(n):
            for t in range(d + 1, n):
                y = (x + t) % n
                strip = {z for z in base[y] if x in base[z]}
                assert len(strip) == min(t - d, n - t - 1)
        inside = interval(4, 1)
        lifted = substitute(base, inside)
        target = interval(4 * n, 4 * d + 1)
        check_graph(lifted)
        for row, other in zip(lifted, target):
            assert len(row) == 4 * d + 1
            assert len(row ^ other) <= 12
        parts = [set(range(d)), set(range(d, 2 * d)), set(range(2 * d, n))]
        h, loss, mult, _ = quantile_test(base, parts)
        assert (h, loss, mult) == (0, 0, 1)
    for depth in range(1, 5):
        power = [set()]
        for _ in range(depth):
            power = substitute(interval(4, 1), power)
        check_graph(power)
        assert all(3 * len(row) == len(power) - 1 for row in power)
    print("Interval strips, finite partitions, substitutions and four-cycle powers passed")


def quantile_test(rows, parts):
    n = len(rows)
    m = min(map(len, rows))
    sector = []
    holes = loss = mult = 0
    for i, part in enumerate(parts):
        prev = parts[i - 1]
        degrees = [len(rows[x] & part) for x in sorted(part)]
        backward = [len(rows[x] & prev) for x in sorted(part)]
        t = [d + ell for d, ell in zip(degrees, backward)]
        h = len(part) * (len(part) - 1) // 2 - sum(degrees)
        assert h >= 0
        assert sum(max(0, d - k) for k, d in enumerate(sorted(degrees))) <= h
        assert sum(max(0, d - k) for k, d in enumerate(sorted(t))) <= h + sum(backward)
        sector.append(t)
        holes += h
        loss += sum(backward)
        mult = max(mult, max(t.count(v) for v in t))
    energy = end = 0
    for i, part in enumerate(parts):
        nxt = (i + 1) % 3
        b, c = len(parts[nxt]), len(parts[i - 1])
        scores = sorted(sector[nxt])
        for x, t in zip(sorted(part), sector[i]):
            s = sum(x in rows[y] for y in parts[i - 1])
            u = b - m + t
            assert u >= 0
            if u < b:
                e = max(0, scores[u] - u)
                energy += e
            else:
                e = max(0, m - u)
                end += e
            assert s <= b + c - 2 * m + t + e
    lhs = n * (3 * m - n + 1)
    assert lhs + 2 * holes <= 2 * loss + energy + end
    assert energy <= mult * (holes + loss)
    assert lhs + (2 - mult) * holes <= (2 + mult) * loss + end
    return holes, loss, mult, end


def enumerate_quantiles():
    pairs = list(combinations(range(5), 2))
    checked = endpoints = 0
    for code in product(range(3), repeat=len(pairs)):
        rows = [set() for _ in range(5)]
        for (i, j), value in zip(pairs, code):
            if value == 1:
                rows[i].add(j)
            elif value == 2:
                rows[j].add(i)
        if any(i in rows[k] for i, row in enumerate(rows) for j in row for k in rows[j]):
            continue
        checked += 1
        for parts in (({0}, {1, 2}, {3, 4}), ({0}, {1}, {2, 3, 4})):
            endpoints += int(quantile_test(rows, parts)[3] > 0)
    # A deliberately uneven partition hits the endpoint correction.
    large = interval(10, 3)
    assert quantile_test(large, [{0, 1, 2, 3}, {4}, set(range(5, 10))])[3] > 0
    # All three internal graphs cyclic, with arbitrary forward deletions.
    cyclic = substitute(interval(4, 1), interval(4, 1))
    check_graph(cyclic)
    quantile_test(cyclic, [set(range(4)), set(range(4, 8)), set(range(8, 16))])
    print("Quantile tests on", checked, "labeled graphs, two partitions each,",
          endpoints, "small endpoint charges plus a positive ten-vertex charge")


def weighted_quantile(rows, parts, weights, self_charge):
    # Whole-cell kernel form. Each score has an atom of the prescribed weight.
    mass = lambda subset: sum((weights[i] for i in subset), F(0))
    n = sum(weights)
    d = [mass(row) + self_charge * weights[i] for i, row in enumerate(rows)]
    m = min(d)
    energy = loss = holes = F(0)
    for i, part in enumerate(parts):
        nxt = parts[(i + 1) % 3]
        a, b, c = map(mass, (part, nxt, parts[i - 1]))
        scores = sorted((d[y] - mass(rows[y] & parts[i - 1]), weights[y]) for y in nxt)
        for x in part:
            t = d[x] - mass(rows[x] & nxt)
            u = b - m + t
            assert u >= 0
            if u < b:
                total = F(0)
                for score, weight in scores:
                    total += weight
                    if total > u:
                        e = max(0, score - u)
                        break
                else:
                    raise AssertionError("missing quantile")
            else:
                e = max(0, m - u)
            s = mass({z for z in parts[i - 1] if x in rows[z]})
            assert s <= b + c - 2 * m + t + e
            energy += weights[x] * e
            loss += weights[x] * mass(rows[x] & parts[i - 1])
            holes -= weights[x] * (mass(rows[x] & part) + self_charge * weights[x])
        holes += F(1, 2) * a * a
    assert 3 * n * m - n * n + 2 * holes <= 2 * loss + energy


def replay_weights():
    for d in range(1, 10):
        n = 3 * d + 1
        rows = interval(n, d)
        for j in range(1, 9):
            weights = [F((x * j + 7) % 13 + 1, j + 1) for x in range(n)]
            for parts in ([set(range(i, n, 3)) for i in range(3)],
                          [set(range(d)), set(range(d, 2 * d)), set(range(2 * d, n))]):
                for charge in (F(0), F(1, 3)):
                    weighted_quantile(rows, parts, weights, charge)
    print("Weighted independent and circle cells passed")


K = ((12, -66, 53), (135, 12, -148), (-115, 98, 16))


def ghost(d):
    return [[F(d - k, 3 * d) for k in row] for row in K]


def replay_ghost():
    assert list(map(sum, K)) == [-1] * 3
    assert list(map(sum, zip(*K))) == [32, 44, -79]
    neg_inverse = ((14696, 6250, 9132), (14860, 6287, 8931), (14610, 6414, 9054))
    for i, j in product(range(3), repeat=2):
        assert sum(K[i][r] * neg_inverse[r][j] for r in range(3)) == -30078 * int(i == j)
    assert all(sum(map(abs, row)) == 30078 for row in neg_inverse)
    for i, j in combinations(range(3), 2):
        det = K[i][i] * K[j][j] - K[i][j] * K[j][i]
        assert 40 * max(K[j][j] + abs(K[i][j]), K[i][i] + abs(K[j][i])) < abs(det)
    assert 12 * 28 - 296 > 10
    for d in (263, 674):
        assert -d * d + 937 * d - 21904 > 0
    for d in [*range(263, 916), 1000, 10 ** 9]:
        p = ghost(d)
        a, b, c, f, internal = p[1][2], p[2][0], p[0][1], p[2][1], p[1][1]
        tau = 2 * a + b - 1
        assert [3 * d * gap for gap in (tau, 2 * c + b - 1, 2 * a + f - 1)] == [411, 247, 198]
        assert 4 * internal > 1
        assert (2 * tau > a) == (d < 674)
        assert (tau - a * a) * (3 * d) ** 2 == -d * d + 937 * d - 21904
        if d < 674:
            assert a * a < tau
        capacities = [[F(1, 2)] * 3 for _ in range(3)]
        capacities[1][2], capacities[2][1] = a, 1 - a
        for i, j in product(range(3), repeat=2):
            assert 0 < p[i][j] <= capacities[i][j]
            assert 3 * d * (p[i][j] + p[j][i] - 1) <= 0
        for i, j, value in ((0, 2, 46), (2, 0, 50), (1, 2, 34), (2, 1, 38)):
            assert 3 * d * (p[j][j] + p[i][j] + p[j][i] - 1) == value
        for k in (4, 7, 22):
            other = ghost(k * d)
            assert all(F((k - 1) // 3 + p[i][j], k) == other[i][j]
                       for i, j in product(range(3), repeat=2))
    print("Ghost overlap polynomial, endpoints, feedback floors and rescaling passed")


def replay_ordering():
    # The finite order comparison in the inverse bound. Enumerate small
    # graphs against the identity order, covering other orders by relabeling.
    pairs = list(combinations(range(4), 2))
    for code in product(range(3), repeat=len(pairs)):
        rows = [set() for _ in range(4)]
        for (i, j), value in zip(pairs, code):
            if value == 1:
                rows[i].add(j)
            elif value == 2:
                rows[j].add(i)
        if any(i in rows[k] for i, row in enumerate(rows) for j in row for k in rows[j]):
            continue
        remaining = set(range(4))
        order = []
        while remaining:
            i = next(x for x in sorted(remaining)
                     if 2 * len(rows[x] & remaining) + sum(x in rows[y] for y in remaining)
                     < len(remaining))
            order.append(i)
            remaining.remove(i)
        h = code.count(0)
        error = sum(abs(len(row) - i) for i, row in enumerate(rows))
        assert sum(abs(len(rows[x]) - r) for r, x in enumerate(order)) <= 3 * h
        inversions = sum(order[i] > order[j] for i, j in pairs)
        assert inversions <= 2 * sum(abs(x - r) for r, x in enumerate(order))
        assert h + 2 * code.count(1) <= 15 * h + 4 * error
    print("Finite rank movement and linear edit estimates passed")


def replay_cells():
    # All compositions of lengths up to six, with every possible shift
    # in thirds that can put a source atom in a target interval.
    profiles = []
    for n in range(1, 7):
        for mask in range(1 << (n - 1)):
            cuts = [0] + [j for j in range(1, n) if mask & (1 << (j - 1))] + [n]
            cells = [(left, right - left) for left, right in zip(cuts, cuts[1:])]
            profiles.append((cells, sum(a * a for _, a in cells)))
    checks = 0
    for (src, ja), (dst, jb) in product(profiles, repeat=2):
        for shift in range(-18, 19):
            total = defect = used = 0
            for left, b in dst:
                group = [(3 * (x - left) + a + shift, a) for x, a in src
                         if 0 <= 3 * (x - left) + a + shift < b]
                mass = sum(a for _, a in group)
                square = sum(a * a for _, a in group)
                moment = sum(z * a for z, a in group)
                assert moment >= mass * mass - square
                total += b * mass - moment
                defect += (b - mass) ** 2 + mass * mass - square
                used += square
            assert used <= ja
            assert 2 * total + defect <= used + jb <= ja + jb
            checks += 1
    print("Shifted cell transport with squared-mass defects:", checks, "tests passed")


def matrix(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def make_lift(p, w, m):
    n = len(w)
    q = 64 * n * n
    assert 1 <= m <= q ** (n * (n - 1) // 2)
    counts = matrix(n)
    for i, j in combinations(range(n), 2):
        if not (p[i][j] or p[j][i]):
            continue
        assert p[i][j] + p[j][i] == 1
        x = m * p[i][j]
        if w[j] > 8 * n * w[i]:
            k = -((-x.numerator) // x.denominator)
        elif w[i] > 8 * n * w[j]:
            k = x.numerator // x.denominator
        else:
            k = round(x)
            assert abs(x - k) * q <= 1
        assert 0 <= k <= m
        counts[i][j], counts[j][i] = k, m - k
    rows = [set() for _ in range(4 * n * m)]
    for i, j in combinations(range(n), 2):
        if not (counts[i][j] or counts[j][i]):
            continue
        for a, b in product(range(m), repeat=2):
            v, u = 4 * (m * i + a), 4 * (m * j + b)
            if (b - a) % m >= counts[i][j]:
                v, u = u, v
            for r in range(4):
                rows[v + r].update(range(u, u + 4))
    for i in range(n * m):
        for j in range(4):
            rows[4 * i + j].add(4 * i + (j + 1) % 4)
    # Bit masks test two-step returns without materializing paths.
    outgoing = [sum(1 << j for j in row) for row in rows]
    incoming = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in row:
            incoming[j] |= 1 << i
    for i, row in enumerate(rows):
        assert i not in row and not outgoing[i] & incoming[i]
        assert all(not outgoing[j] & incoming[i] for j in row)
        root = i // (4 * m)
        before = sum(x * y for x, y in zip(p[root], w))
        after = F(sum(w[j // (4 * m)] for j in row), 4 * m)
        assert after >= before + F(w[root], 8 * m)


def flow_test(p):
    # At equal unit weights, twelfths suffice for every cut denominator
    # at n = 4. Check feasibility via integral augmenting paths.
    n = len(p)
    forced = [row.count(1) for row in p]
    flexible = [(i, j) for i, j in combinations(range(n), 2) if p[i][j] and p[j][i]]
    bound = min(F(sum(forced[i] for i in s) + sum(i in s or j in s for i, j in flexible), k)
                for k in range(1, n + 1) for s in combinations(range(n), k))
    assert (12 * bound).denominator == 1

    def feasible(target):
        sink = n + len(flexible)
        source = sink + 1
        cap = [[0] * (source + 1) for _ in range(source + 1)]
        for pos, (i, j) in enumerate(flexible, n):
            cap[source][pos] = cap[pos][i] = cap[pos][j] = 12
        for i in range(n):
            cap[i][sink] = max(0, target - 12 * forced[i])
        while True:
            seen = {source: -1}
            queue = [source]
            for v in queue:
                for u, count in enumerate(cap[v]):
                    if count and u not in seen:
                        seen[u] = v
                        queue.append(u)
            if sink not in seen:
                return all(cap[i][sink] == 0 for i in range(n))
            u = sink
            while u != source:
                v = seen[u]
                cap[v][u] -= 1
                cap[u][v] += 1
                u = v

    assert feasible(int(12 * bound))
    assert not feasible(int(12 * bound) + 1)


def replay_digons():
    n = 4
    pairs = list(combinations(range(n), 2))
    tested = fractional = 0
    for code in product(range(4), repeat=len(pairs)):
        p = matrix(n)
        for (i, j), value in zip(pairs, code):
            if value == 1:
                p[i][j] = F(1)
            elif value == 2:
                p[j][i] = F(1)
            elif value == 3:
                p[i][j] = p[j][i] = F(1, 2)
        if any(p[i][j] and p[j][k] and p[k][i] for i, j, k in product(range(n), repeat=3)):
            continue
        tested += 1
        fractional += int(3 in code)
        flow_test(p)
        make_lift(p, [1, 2, 3, 7], 2 if 3 in code else 1)
    # Inexact rounding on comparable pairs and one-sided rounding on
    # extremely unequal pairs. The support is a four-cycle of digons.
    p = matrix(4)
    for i, j, value in ((0, 1, F(1, 3) + F(1, 100000)),
                        (1, 2, F(2, 5) - F(1, 100000)),
                        (2, 3, F(7, 13)), (0, 3, F(1, 17))):
        p[i][j], p[j][i] = value, 1 - value
    make_lift(p, [1, 2, 3, 1001], 15)
    # A single fractional edge with unequal external loads. The optimal
    # contact point is an interior split, also checked by direct scanning.
    w = [3, 5]
    forced = [2, 1]
    opt = F(3 * 2 + 5 * 1 + 15, 8)
    split = F(opt - 2, 5)
    assert 0 < split < 1 and 1 + (1 - split) * 3 == opt
    assert max(min(forced[0] + w[1] * F(k, 100), forced[1] + w[0] * (1 - F(k, 100)))
               for k in range(101)) == opt
    print("Flow and lift tests on", tested, "legal supports including", fractional, "with digons")


def replay_curvature():
    # Independent identity check on a three-edge path, with a skew
    # perturbation whose product with w is an arbitrary zero-price load.
    w = [2, 3, 5, 7]
    p = matrix(4)
    for i in range(3):
        p[i][i + 1] = p[i + 1][i] = F(1, 2)
    for first in product(range(-2, 3), repeat=3):
        z = [*first, F(-sum(a * b for a, b in zip(w, first)), w[-1])]
        # Solve P h = z by the two end equations and two inner equations.
        h = [2 * (z[1] - z[3]), 2 * z[0], 2 * z[3], 2 * (z[2] - z[0])]
        assert all(sum(a * b for a, b in zip(row, h)) == target for row, target in zip(p, z))
        s = F(1, 100)
        moved = [a + s * b for a, b in zip(w, h)]
        errors = [s * a * b for a, b in zip(moved, z)]
        surplus = s * s * sum(a * b for a, b in zip(z, h))
        assert sum(errors) == surplus
        for i in range(3):
            transfer = errors[i]
            assert 2 * abs(transfer) < moved[i] * moved[i + 1]
            errors[i + 1] += transfer
            errors[i] -= transfer
        assert errors == [0, 0, 0, surplus]
    print("Component surplus identity and tree rebalancing passed")


if __name__ == "__main__":
    replay_interval()
    enumerate_quantiles()
    replay_weights()
    replay_cells()
    replay_ordering()
    replay_ghost()
    replay_digons()
    replay_curvature()
