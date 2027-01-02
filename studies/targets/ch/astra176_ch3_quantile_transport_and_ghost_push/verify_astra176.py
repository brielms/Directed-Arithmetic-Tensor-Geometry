"""Exact finite checks for Astra 176. No generated inputs or third-party modules."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def positive(x):
    return max(0, x)


def area(scores, masses):
    # Exact integral on the piecewise constant increasing rearrangement.
    rank = twice = 0
    for value, size in sorted(zip(scores, masses)):
        twice += positive(value - rank) ** 2 - positive(value - rank - size) ** 2
        rank += size
    return Q(twice, 2)


def transport():
    # Integer score heights, unit rank intervals. Store twice the integrals.
    laws = []
    for n in range(1, 5):
        for q in combinations_with_replacement(range(n + 1), n):
            p = 2 * area(q, [1] * n)
            m = p + n * n - 2 * sum(q)
            assert min(p, m) >= 0
            laws.append((q, int(p), int(m)))
    count = tight = 0
    for q, p, m in laws:
        for r, f, _ in laws:
            for shift in range(-len(q), len(r) + 1):
                cost = sum(positive(r[y] - y) for x in q
                           if 0 <= (y := x + shift) < len(r))
                assert 4 * cost <= 2 * p + m + 6 * f
                tight += int(cost > 0 and 4 * cost == 2 * p + m + 6 * f)
                # Optimize (14) by squaring only positive residuals.
                if m >= f:
                    rem = positive(cost * cost - f * (p + m))
                    assert rem * rem <= 4 * f * f * p * m
                else:
                    assert positive(2 * cost - m - f) ** 2 <= 4 * p * f
                count += 1
    assert tight > 0
    scores = [Q(i, 3) for i in (4, 4, 7, 5)]
    weights = [1, 1, 1, 2]
    assert scores == [Q(w, 3) + weights[(i + 1) % 4] for i, w in enumerate(weights)]
    h = Q(25, 2) - sum(w * d for w, d in zip(weights, scores))
    assert 18 * area(scores, weights) == 16 and 6 * h == 25
    assert 3 * scores[0] > 2 and 3 * scores[3] > 4 and 3 * scores[2] > 5
    offset = Q(9, 25)
    charge = 0
    for phase in range(3):
        start = Q(phase, 3)
        other = Q((phase + 1) % 3, 3)
        for j in range(8):
            x = start + j + offset
            assert 3 * x <= 10 + 2 * (start + j)
            if other <= x < other + 8:
                charge += positive(other + (x - other) // 1 + offset - x)
    assert Q(1, 2) - offset == Q(7, 50) >= Q(offset ** 2, 2)
    assert charge == Q(23, 3) > 48 * Q(7, 50)
    print("Transport comparisons", count, "positive equalities", tight)


def ghost():
    matrix = ((12, -66, 53), (135, 12, -148), (-115, 98, 16))
    assert all(sum(row) == -1 for row in matrix)
    assert all(len(set(column)) == 3 for column in zip(*matrix))
    assert all(matrix[i][j] != matrix[j][i] for i, j in combinations(range(3), 2))
    floors = [-matrix[j][j] - matrix[i][j] - matrix[j][i]
              for i, j in ((0, 2), (2, 0), (1, 2), (2, 1))]
    assert floors == [46, 50, 34, 38]

    def gap(d):
        return 411 * (2 * d - 115) * (2 * d - 66) - (d + 148) ** 2 * (d - 181)

    assert -3 * 263 ** 2 + 3058 * 263 - 117110 > 0
    assert gap(263) > 0 and gap(1451) == 1378782 and gap(1452) == -620198
    for d in range(263, 1453):
        n = 3 * d
        a, b, c, p, f = [d + i for i in (148, 115, 66, -12, -98)]
        tau, sigma, rho = 2 * a + b - n, 2 * c + b - n, 2 * b + a - n
        assert (tau, sigma, rho) == (411, 247, 378)
        assert 2 * a + f > n and 2 * c + a > n and c > n - 2 * p
        assert gap(d) == -d ** 3 + 1529 * d ** 2 - 117110 * d + 7084114
        assert gap(d) == tau * (n - b) * (n - c) - a ** 2 * (n - b - c)
        assert (gap(d) > 0) == (d <= 1451)
        assert (tau * n > a * a) == (d <= 913)
        assert (2 * tau > a) == (d < 674)
        strip = n - 2 * a
        assert (2 * rho > strip) == (d < 1052)
        assert b * b < 2 * c * c
        if d < 1052:
            assert 4 * c ** 2 * rho > strip * b ** 2
    for k in range(4, 80, 3):
        d = 1117 * k
        for row in matrix:
            for entry in row:
                assert k * Q(d - entry, 3 * d) - (k - 1) // 3 == Q(1117 - entry, 3 * 1117)
    print("Ghost gap, strip, induced floors and inverse scaling passed")


def legal(rows):
    # Bit rows. A two-step return using a third index is forbidden.
    for i, row in enumerate(rows):
        for j, other in enumerate(rows):
            if (row >> j) & 1:
                for k, third in enumerate(rows):
                    if ((other >> k) & 1) and ((third >> i) & 1):
                        return False
    return True


def supports(n, values):
    pairs = list(combinations(range(n), 2))
    for codes in product(values, repeat=len(pairs)):
        rows = [0] * n
        for (i, j), code in zip(pairs, codes):
            if code & 1:
                rows[i] |= 1 << j
            if code & 2:
                rows[j] |= 1 << i
        if legal(rows):
            yield rows


def roots_and_sectors():
    # Rooted partitions on the original independent unit cells include the
    # root's whole cell in the nonneighbor class.
    count = 0
    for rows in supports(5, range(3)):
        adj = [[(r >> j) & 1 for j in range(5)] for r in rows]
        forks = transitive = leakage = 0
        for v in range(5):
            labels = [1 - adj[v][x] + adj[x][v] for x in range(5)]
            forks += sum(adj[v]) ** 2 + sum(r[v] for r in adj) ** 2
            for x in range(5):
                for y in range(5):
                    if adj[x][y]:
                        assert (labels[x], labels[y]) != (0, 2)
                        leakage += (labels[x] - labels[y]) % 3 == 1
                        transitive += adj[v][x] * adj[v][y]
        assert leakage == forks - 4 * transitive
        count += 1
    assert count == 30535
    print("Rooted fork identities on oriented five-state supports", count)


def circle_sectors():
    # Exact degree N/3. Each cell has mass 3 and internal row 1.
    # Randomized order is unnecessary. These are cyclic interval substitutions.
    count = 0
    for n in (4, 7, 10, 13):
        for d in (1, 2, 3):
            # Split original vertices into 3d subcells with equal internal
            # circle profiles via an independent copy coordinate.
            copies = 3 * d
            num = n * copies
            for mult in range(1, num):
                order = [(i * mult) % num for i in range(num)]
                if len(set(order)) < num:
                    continue
                typ = [i // copies for i in order]
                # Units of one third of a subcell mass.
                h = p = leak = missing = 0
                for sector in range(copies):
                    scores = []
                    for pos in range(n * sector, n * (sector + 1)):
                        degree = 0
                        for dest, target in enumerate(typ):
                            jump = (dest // n - sector) % copies
                            distance = (target - typ[pos]) % n
                            arc = 1 if distance == 0 else 3 * (distance <= n // 3)
                            if jump == 0:
                                degree += arc
                            elif jump < d:
                                missing += 3 - arc
                            elif jump > d:
                                leak += 3 * arc
                        scores.append(degree)
                    h += Q(9 * n * n, 2) - 3 * sum(scores)
                    p += area(scores, [3] * n)
                assert 3 * missing + Q(3, 2) * (h - 3 * p) <= 6 * leak
                count += 1
    print("Equal-floor multisector tests", count)


def unequal():
    # A circle substituted into each vertex of I(7,2), vertex masses 3.
    # Include empty and highly unbalanced sectors.
    count = 0
    n = 7
    for colors in product(range(3), repeat=n):
        h = p = leak = charge = 0
        for col in range(3):
            cells = [i for i, c in enumerate(colors) if c == col]
            size = 3 * len(cells)
            charge += positive(n - size) ** 2
            scores = []
            for i in cells:
                scores.append(1 + 3 * sum(0 < (j - i) % n <= 2 for j in cells))
                leak += 9 * sum(colors[(i + j) % n] == (col - 1) % 3 for j in (1, 2))
            h += Q(size * size, 2) - 3 * sum(scores)
            p += area(scores, [3] * len(cells))
        assert h - 3 * p <= 4 * leak + charge
        count += 1
    print("Unequal-sector tests", count)


def strong(rows):
    n = len(rows)
    for i in range(n):
        seen = 1 << i
        for _ in range(n):
            old = seen
            for j, row in enumerate(rows):
                if (seen >> j) & 1:
                    seen |= row
            if seen == old:
                break
        if seen != (1 << n) - 1:
            return False
    return True


def small_supports():
    for n in range(2, 6):
        total = digons = connected = split = 0
        pairs = list(combinations(range(n), 2))
        for rows in supports(n, range(4)):
            total += 1
            reverse = [sum(((r >> j) & 1) << i for i, r in enumerate(rows))
                       for j in range(n)]
            adj = [a | b for a, b in zip(rows, reverse)]
            flex = [a & b for a, b in zip(rows, reverse)]
            digons += any(flex)
            for nb in flex:
                for j in range(n):
                    if (nb >> j) & 1:
                        assert not (adj[j] & nb)
            if not strong(rows):
                continue
            connected += 1
            missing = [(i, j) for i, j in pairs if not ((adj[i] >> j) & 1)]
            if any(all(((mask >> i) ^ (mask >> j)) & 1 for i, j in missing)
                   for mask in range(1 << (n - 1))):
                split += 1
            else:
                assert all(not (adj[i] & adj[j]) for i, j in pairs if (adj[i] >> j) & 1)
        if n == 4:
            assert (total, digons) == (1699, 1150)
        print("Order, legal, fractional, strong, strong two-clique",
              n, total, digons, connected, split)


def collision():
    # The half-oriented 6-cycle has a convex collision. It is a saddle
    # for its fixed matrix, without any claim of global optimality.
    n = 6
    x = (0, 1, 0, -1, 0, 0)
    z = [Q(x[i - 1] + x[(i + 1) % n], 2) for i in range(n)]
    assert sum(z) == 0 and any(z) and all(a * b == 0 for a, b in zip(x, z))
    # A spanning path suffices for transfers in the connected component.
    for j in range(1, 17):
        s = Q(j, 16)
        w = [1 + s * v for v in x]
        mass = [Q(w[i] * w[(i + 1) % n], 2) for i in range(n)]
        flow = [Q(0)] * n
        for i in range(n - 1):
            flow[i] = flow[i - 1] - s * w[i] * z[i]
        assert all(w[i] * (1 + s * z[i]) + flow[i] - flow[i - 1] == w[i]
                   for i in range(n))
        if s <= Q(1, 2):
            assert all(abs(y) <= b for y, b in zip(flow, mass))
        if s == Q(1, 2):
            assert all(w) and any(abs(y) == b for y, b in zip(flow, mass))
    print("Convex collision routed to an endpoint at fixed order")


def trimming():
    # Exhaustively evaluate the optimized sublevel cost on weighted lists.
    count = 0
    for scores in product(range(-2, 3), repeat=4):
        for weights in product((1, 2), repeat=4):
            a = sum(weights)
            # An abstract internal row budget with a common parent floor.
            deg = [max(0, 2 - e) for e in scores]
            floor = min(e + d for e, d in zip(scores, deg))
            costs = []
            gaps = []
            for s in set(scores):
                r = sum(w for e, w in zip(scores, weights) if e > s)
                costs.append(3 * s + 2 * r)
                retained = min(positive(d - r) for d, e in zip(deg, scores) if e <= s)
                gaps.append(3 * retained - (a - r))
            assert max(gaps) >= 3 * floor - a - min(costs)
            # For a nonnegative external score the integral dominates G
            # at the minimum sublevel price. Shift the lists to [0,4].
            price = min(costs) + 6
            external = sum(w * (e + 2) for w, e in zip(weights, scores))
            assert 12 * external >= price ** 2 - positive(price - 2 * a) ** 2
            count += 1
    print("Weighted sublevel tests", count)


if __name__ == "__main__":
    transport()
    ghost()
    roots_and_sectors()
    circle_sectors()
    unequal()
    trimming()
    collision()
    small_supports()
