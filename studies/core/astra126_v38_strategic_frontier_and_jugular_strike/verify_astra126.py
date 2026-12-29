#!/usr/bin/env python3
"""Astra 126. Exact finite induction checks and separate small-instance tests."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb

MASKS = range(8)
SIZE = tuple(x.bit_count() for x in MASKS)
SIDES = ((0, 1), (1, 2), (0, 2))
ZERO = (0,) * 8


def restrictions(base, spokes, partition):
    """Faces ordered uv, uz, vz. Each packed spoke is offered to one child."""
    out = []
    for i, (u, v) in enumerate(SIDES):
        # First occurrence of a spoke uses its bit, second uses the complement.
        pu = ((spokes >> u) & 1) ^ int(partition and i != 0)
        pv = ((spokes >> v) & 1) ^ int(partition and i == 2)
        out.append(((base >> i) & 1) + 2 * pu + 4 * pv)
    return tuple(out)


COVER, PACK = (tuple(tuple(restrictions(x, w, partition) for w in MASKS)
                     for x in MASKS) for partition in (False, True))


def check_restrictions():
    for x in MASKS:
        for tables in (COVER, PACK):
            assert len(set(tables[x])) == 8
            for w, row in enumerate(tables[x]):
                counts = [0, 0, 0]
                for j, (u, v) in enumerate(SIDES):
                    assert row[j] & 1 == (x >> j) & 1
                    counts[u] += (row[j] >> 1) & 1
                    counts[v] += (row[j] >> 2) & 1
                assert counts == ([1] * 3 if tables is PACK else
                                  [2 * ((w >> j) & 1) for j in range(3)])


def pay(raw):
    return tuple(min(raw[z] + SIZE[z ^ x] for z in MASKS if z & x == x)
                 for x in MASKS)


def profile_proof(a, oriented=False):
    """Build the finite invariant and check seeds, closure and all root scores."""
    b = a + 1
    sorts = tuple(product(range(1, b), repeat=3))
    if oriented:
        assert a == 3
        sorts = ((1, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 1))
    ids = range(len(sorts))

    def legal(x, y, z):
        total = x + y + z
        return 2 * max(x, y, z) <= total and (total % 2 == 0 or total >= 2 * a + 1)

    def parents(x, y, z):
        # Coordinates are at the corners OPPOSITE each edge of a face.
        if not legal(x[0], y[0], z[0]):
            return 0
        return sum(1 << i for i, (u, v, w) in enumerate(sorts)
                   if legal(u, y[1], z[1]) and legal(v, x[2], z[2])
                   and legal(w, x[1], y[2]))

    relation = [[[parents(x, y, z) for z in sorts] for y in sorts] for x in sorts]
    if oriented:
        # Independently map every direction assignment on a filled K4 to sorts.
        pairs = tuple(combinations(range(4), 2))
        actual = set()
        for bits in range(1 << len(pairs)):
            arcs = {e if bits >> i & 1 else e[::-1] for i, e in enumerate(pairs)}

            def corner(u, v, w):
                return 1 + int(((w, u) in arcs) == ((w, v) in arcs))

            face = tuple(sorts.index((corner(u, v, 3), corner(u, 3, v), corner(v, 3, u)))
                         for u, v in SIDES)
            base = sorts.index((corner(0, 1, 2), corner(1, 2, 0), corner(0, 2, 1)))
            actual.add(face + (base,))
        assert actual == {(i, j, k, p) for i, j, k, p in product(ids, repeat=4)
                          if relation[i][j][k] >> p & 1}

    def union(bits):
        mask = 0
        for item in bits:
            mask |= item
        return mask

    @cache
    def first(left):
        return [[union(relation[i][j][k] for i in left) for k in ids] for j in ids]

    @cache
    def second(left, middle):
        rows = first(left)
        return [union(rows[j][k] for j in middle) for k in ids]

    @cache
    def tags(left, middle, right):
        rows = second(left, middle)
        return union(rows[k] for k in right)

    def normal(offset, cover, pack):
        return (offset + a * cover[0] - b * pack[0],
                tuple(c - cover[0] for c in cover),
                tuple(p - pack[0] for p in pack))

    def join(left, right):
        d, f, g = left
        e, h, k = right
        return normal(d + e, pay([f[x] + h[x] for x in MASKS]),
                      [max(g[u] + k[y ^ u] for u in MASKS if u & y == u)
                       for y in MASKS])

    @cache
    def cover_fold(f, h, l):
        return pay([min(SIZE[w] + f[i] + h[j] + l[k]
                        for w, (i, j, k) in enumerate(row)) for row in COVER])

    @cache
    def pack_fold(g, k, r):
        return tuple(max(g[u] + k[v] + r[w] for u, v, w in row) for row in PACK)

    def fold(left, middle, right):
        d, f, g = left
        e, h, k = middle
        m, l, r = right
        return normal(d + e + m, cover_fold(f, h, l), pack_fold(g, k, r))

    @cache
    def below(x, y):
        d, f, g = x
        e, h, k = y
        return (d <= e and d + a * max(i - j for i, j in zip(f, h))
                + b * max(j - i for i, j in zip(g, k)) <= e)

    empty = (0, ZERO, ZERO)
    triangle = (a, (0,) + (-1,) * 7, (0,) * 7 + (1,))
    antichain = [[empty] for _ in sorts]
    assert sorts[0] == (1, 1, 1)
    antichain[0].append(triangle)
    seen = {}

    def include(mask, state):
        new = mask & ~seen.get(state, 0)
        if not new:
            return
        seen[state] = seen.get(state, 0) | new
        while new:
            bit = new & -new
            i = bit.bit_length() - 1
            new -= bit
            if not any(below(state, y) for y in antichain[i]):
                antichain[i] = [y for y in antichain[i] if not below(y, state)] + [state]

    def snapshot():
        return tuple(tuple(row) for row in antichain)

    def transitions(rows, accept):
        occurrences = {}
        for i, row in enumerate(rows):
            for x in row:
                occurrences.setdefault(x, []).append(i)
                for y in row:
                    accept(1 << i, join(x, y))
        tagged = [(x, tuple(indices)) for x, indices in occurrences.items()]
        count = 0
        for (x, left), (y, middle), (z, right) in product(tagged, repeat=3):
            parent_mask = tags(left, middle, right)
            if parent_mask:
                count += parent_mask.bit_count()
                accept(parent_mask, fold(x, y, z))
        return (len(tagged), sum(map(len, rows)), sum(len(row) ** 2 for row in rows), count)

    for _ in range(10):
        old = snapshot()
        transitions(old, include)
        if old == snapshot():
            break
    else:
        raise AssertionError("discovery did not close")

    # Fresh read-only closure pass. No reliance on the discovery cache or order.
    fixed = snapshot()
    seen.clear()

    def certify(mask, state):
        new = mask & ~seen.get(state, 0)
        if not new:
            return
        seen[state] = seen.get(state, 0) | new
        while new:
            bit = new & -new
            i = bit.bit_length() - 1
            new -= bit
            assert any(below(state, y) for y in fixed[i])

    certify((1 << len(sorts)) - 1, empty)
    certify(1, triangle)
    counts = transitions(fixed, certify)
    expected = {2: (43, 225, 6441, 617384), 3: (86, 1009, 38011, 16246464)}
    assert counts == ((60, 129, 4251, 618821) if oriented else expected[a])
    sizes = [len(row) for s, row in zip(sorts, fixed) if tuple(sorted(s)) == s]
    assert sizes == ([24, 35] if oriented else
                     {2: [21, 26, 31, 33],
                      3: [27, 34, 34, 38, 39, 36, 36, 42, 41, 37]}[a])
    assert max(d - b * g[7] for row in fixed for d, _, g in row) == 0
    print("PROOF", a, "oriented" if oriented else "links",
          "distinct, tagged, joins, folds", counts, "root max 0")


def triangles(arcs):
    """Each directed row appears once, rooted at its least vertex."""
    vertices = sorted({v for e in arcs for v in e})
    rows = set()
    for a, b, c in combinations(vertices, 3):
        for u, v in ((b, c), (c, b)):
            row = frozenset(((a, u), (u, v), (v, a)))
            if row <= arcs:
                rows.add(row)
    return tuple(sorted(rows, key=sorted))


def optimizers(rows):
    """Independent branch recurrences on row sets, with no width assumptions."""
    masks = {e: sum(1 << i for i, t in enumerate(rows) if e in t)
             for e in set().union(*rows)}
    incident = [tuple(masks[e] for e in row) for row in rows]

    @cache
    def optimum(s):
        if not s:
            return 0, 0
        bit = s & -s
        x, y, z = incident[bit.bit_length() - 1]
        nu = max(optimum(s ^ bit)[0], 1 + optimum(s & ~(x | y | z))[0])
        tau = 1 + min(optimum(s & ~mask)[1] for mask in (x, y, z))
        return nu, tau

    def maxima(s):
        if not s:
            yield ()
            return
        bit = s & -s
        i = bit.bit_length() - 1
        x, y, z = incident[i]
        rest = s & ~(x | y | z)
        if optimum(s)[0] == optimum(rest)[0] + 1:
            for indices in maxima(rest):
                yield (i,) + indices
        if optimum(s)[0] == optimum(s ^ bit)[0]:
            yield from maxima(s ^ bit)

    return optimum, maxima


def check_active(rows, packing, tau):
    centers = [rows[i] for i in packing]
    support = set().union(*centers)
    assert len(support) == 3 * len(centers)
    private = [[t for t in rows if len(t & support) == 1 and t & p] for p in centers]
    active = [i for i, group in enumerate(private) if group]
    bought = set()
    for i, center in enumerate(centers):
        if private[i]:
            shared = center.intersection(*private[i])
            assert len(shared) == 1
            bought.update(shared)
        else:
            bought.update(center)
    matched = set()
    extras = set()
    for t in rows:
        if t & bought:
            continue
        touched = [i for i in active if t & centers[i]]
        assert 2 <= len(touched) <= 3
        pairs = [(i, j) for i, j in combinations(touched, 2)
                 if any(p & q for p in private[i] for q in private[j])]
        assert len(pairs) == 1
        i, j = pairs[0]
        assert len(private[i]) == len(private[j]) == 1
        assert not matched.intersection((i, j))
        matched.update((i, j))
        extras.update(t & centers[i])
    assert all(t & (bought | extras) for t in rows)
    singletons = sum(len(group) == 1 for group in private)
    assert tau <= len(bought | extras) <= 3 * len(centers) - 2 * len(active) + singletons // 2
    return len(active), len(extras)


def elimination(arcs, order):
    edges = {tuple(sorted(e)) for e in arcs}
    for v in order:
        nbr = {x for e in edges if v in e for x in e if x != v}
        assert len(nbr) <= 3 and set(combinations(sorted(nbr), 2)) <= edges
        edges = {e for e in edges if v not in e}
    assert not edges


def wheels_and_examples():
    for k in (3, 5, 7):
        rows = tuple(frozenset(((0, i + 1), (0, (i + 1) % k + 1),
                                tuple(sorted((i + 1, (i + 1) % k + 1)))))
                     for i in range(k))
        optimum, _ = optimizers(rows)
        assert optimum((1 << k) - 1) == (k // 2, k // 2 + 1)
    d7 = {(0, 1), (1, 3), (3, 0), (0, 2), (1, 2), (3, 2),
          (2, 4), (3, 4), (4, 1), (0, 5), (2, 5), (5, 3),
          (2, 6), (6, 1), (6, 3)}
    d5 = {(0, 1), (1, 0), (1, 3), (3, 0), (0, 2),
          (3, 2), (2, 1), (0, 4), (4, 1), (4, 3)}
    i5 = {(i, (i + j) % 5) for i in range(5) for j in (1, 2)}
    elimination(d7, [6, 5, 4, 3, 2, 1, 0])
    elimination(d5, [4, 2, 3, 1, 0])
    assert len({tuple(sorted(e)) for e in d5}) == len(d5) - 1
    assert all((v, u) not in d7 for u, v in d7)
    orders = ((d7, "013 134 124 612 632 325 305", (3, 4)),
              (d5, "013 213 210 041 043", (2, 3)),
              (i5, "013 230 402 124 341", (2, 3)))
    for arcs, words, answer in orders:
        rows = triangles(arcs)
        cycle = [frozenset(((i, j), (j, k), (k, i))) for i, j, k in
                 (map(int, word) for word in words.split())]
        n = len(cycle)
        assert set(cycle) == set(rows)
        assert all(t & cycle[i - 1] for i, t in enumerate(cycle))
        optimum, _ = optimizers(rows)
        assert len(rows) == n and optimum((1 << n) - 1) == answer
        assert all(sum(bool(t & q) for q in rows if q != t) == 2 for t in rows)
        if arcs is i5:
            assert check_active(rows, [rows.index(cycle[j]) for j in (0, 2)], 3) == (2, 1)
    # A chorded pentagon in the conflict graph of a K5-free oriented graph.
    book = {(0, 1), (0, 2), (3, 0), (4, 0), (1, 5), (5, 0)}
    book.update(product((1, 2), (3, 4)))
    rows = triangles(book)
    assert len(rows) == 5 and max(Counter(e for t in rows for e in t).values()) == 3
    assert any(all(p[i] & p[(i + 1) % 5] for i in range(5)) for p in permutations(rows))
    assert sum(bool(t & q) for t, q in combinations(rows, 2)) == 6
    assert not any(all((u, v) in book or (v, u) in book for u, v in combinations(s, 2))
                   for s in combinations(range(6), 4))
    print("TEST wheels 3,5,7; D7, D5, I5; chorded conflict pentagon verified")


def tournament_tests():
    edges = list(combinations(range(6), 2))
    count = paired = 0
    for word in range(1 << len(edges)):
        arcs = {e if word >> i & 1 else e[::-1] for i, e in enumerate(edges)}
        rows = triangles(arcs)
        optimum, maxima = optimizers(rows)
        full = (1 << len(rows)) - 1
        nu, tau = optimum(full)
        assert not nu or tau < 2 * nu
        for indices in maxima(full):
            _, extra = check_active(rows, indices, tau)
            count += 1
            paired += int(extra > 0)
    assert paired > 0
    print("TEST all 32768 labelled tournaments of order 6, maximum packings", count,
          "with residual pairs", paired)


def local_events(rows, d):
    assert max(Counter(e for t in rows for e in t).values()) <= d
    cap = comb(3 * d, 2)
    events = []
    for t in rows:
        inside = {v for q in rows if q & t for e in q for v in e}
        assert len(inside) <= 3 * d
        local = [q for q in rows if all(set(e) <= inside for e in q)]
        component = {t}
        while True:
            arcs = set().union(*component)
            grown = {q for q in local if arcs & q}
            if grown == component:
                break
            component = grown
        outside = {v for q in rows if q & arcs for e in q for v in e} - inside
        m = len(arcs)
        assert m <= min(cap, 2 * len(component) + 1)
        assert len(outside) <= d * m - 3 * len(component)
        events.append((inside, outside))
    return events


def peeling_tests():
    # Step through all orders of a thin circulant. Use a smaller local threshold
    # than the uniform theorem to exercise separation before the final pivot.
    n = 7
    arcs = {(v, (v + j) % n) for v in range(n) for j in (1, -2)}
    rows = triangles(arcs)
    events = local_events(rows, 2)
    assert len(rows) == 7 and all((len(s), len(b)) == (5, 2) for s, b in events)
    optimum, maxima = optimizers(rows)
    full = (1 << n) - 1
    roots = set(next(maxima(full)))
    hits = [0] * n

    @cache
    def components(mask):
        result = []
        while mask:
            part = mask & -mask
            while True:
                edges = set().union(*(q for i, q in enumerate(rows) if part >> i & 1))
                nxt = sum(1 << i for i, t in enumerate(rows) if mask >> i & 1 and edges & t)
                if nxt == part:
                    break
                part = nxt
            result.append((part, len(edges)))
            mask ^= part
        return result

    @cache
    def step(mask, v):
        link = [i for i, t in enumerate(rows) if mask >> i & 1 and any(v in e for e in t)]
        choices = [c for r in range(len(link) + 1) for c in combinations(link, r)
                   if all(not rows[i] & rows[j] for i, j in combinations(c, 2))]
        matching = max(choices, key=len)
        opposite = {e for i in matching for e in rows[i] if v not in e}
        new = sum(1 << i for i, t in enumerate(rows)
                  if mask >> i & 1 and i not in link and not t & opposite)
        assert optimum(mask)[0] >= len(matching) + optimum(new)[0]
        assert optimum(mask)[1] <= 2 * len(matching) + optimum(new)[1]
        return new

    for order in permutations(range(n)):
        successes = set()
        for i, (s, b) in enumerate(events):
            if max(map(order.index, b)) < min(map(order.index, s)):
                hits[i] += 1
                successes.add(i)
        mask = full
        paid = peeled = 0
        for v in order:
            for part, size in components(mask):
                if size <= 7:
                    nu, tau = optimum(part)
                    assert tau < 2 * nu
                    paid |= part
                    peeled += 1
                    mask ^= part
            mask = step(mask, v)
        assert not mask and all(paid >> i & 1 for i in successes)
        assert len(roots & successes) <= 2 * peeled
        assert peeled <= 2 * optimum(full)[0] - optimum(full)[1]
    assert hits == [240] * n
    for d in range(2, 31):
        cap = comb(3 * d, 2)
        bound = ((2 * d - 3) * cap + 3) // 2
        assert all(d * m - 3 * (m // 2) <= bound for m in range(3, cap + 1))
    assert 12 * comb(63, 9) == 284012277780
    print("TEST 5040 pivot orders, 240 successes per root; uniform d=3 denominator",
          12 * comb(63, 9))


def quotient_test(matrix, loads, masses):
    """Check load, stationary law, both tilts and the nonedge identity."""
    ids = range(3)
    assert sum(masses) == 1 and min(masses + loads) > 0
    m = matrix
    assert all(sum(m[i][j] * loads[j] for j in ids) == 1 for i in ids)
    h = [sum(m[j][i] * masses[j] for j in ids) for i in ids]
    assert all(h[i] * loads[i] == masses[i] for i in ids)
    c = sum(h[i] * masses[i] for i in ids)
    gap = [sum(loads) - 1 - F(1, 3) * sum((m[j][i] - m[i][j]) * loads[j]
                                          for j in ids) for i in ids]
    u1 = sum(masses[i] * gap[i] for i in ids)
    u2 = sum(masses[i] * h[i] * gap[i] for i in ids)
    energy = sum((1 - F(1, 3) * (m[i][j] + m[j][i])) * loads[i] * loads[j]
                 * (h[i] - h[j]) ** 2 for i, j in combinations(ids, 2))
    assert u2 == 1 - c + energy
    return c, u1, u2, energy


def bridge_test():
    old = [[1, F(3, 2), 0], [F(3, 4), 1, F(3, 2)], [F(3, 2), 0, F(1, 4)]]
    wrong = [F(i, 107) for i in (71, 24, 19)]
    assert [sum(x * y for x, y in zip(row, wrong)) for row in old] == [
        1, F(423, 428), F(445, 428)]
    c, u1, u2, energy = quotient_test(old, [F(i, 107) for i in (68, 26, 20)],
                                      [F(i, 745) for i in (459, 221, 65)])
    assert (c, u1, u2, energy) == (F(555116, 555025), F(6853, 159430),
                                   F(134071, 4440200), F(134799, 4440200))
    assert u1 != u2 and energy > c - 1 > 0
    print("TEST Carbon bridge C, U1, U2, E2", str(c), str(u1), str(u2), str(energy))

    for n, degree, reverse, load, mass in (
            (4, 2, 1, [F(i, 199) for i in (124, 112, 52)],
             [F(i, 4231) for i in (1767, 1736, 728)]),
            (12, 5, 3, [F(i, 3241) for i in (2532, 2424, 912)],
             [F(i, 503613) for i in (213743, 213110, 76760)]),
            (16, 8, 7, [F(i, 1903) for i in (1264, 1216, 112)],
             [F(i, 100399) for i in (48111, 48032, 4256)]),
            (20, 10, 9, [F(i, 26191) for i in (17420, 16880, 1220)],
             [F(i, 15225159) for i in (7359079, 7351240, 514840)])):
        groups = [range(j * n, (j + 1) * n) for j in range(3)]
        half = n // 2
        arcs = set()
        for i, j, flip, count in ((0, 1, 0, degree), (1, 2, 1, degree),
                                  (2, 0, 0, degree), (1, 0, 1, reverse)):
            for v in groups[i]:
                side = (v % n) // half
                for offset in range(count):
                    w = n * j + (side ^ flip) * half + (v + offset) % half
                    arcs.add((v, w))
        assert all(u != v and (v, u) not in arcs for u, v in arcs)
        assert not triangles(arcs)
        m = []
        for i, src in enumerate(groups):
            row = []
            for j, dst in enumerate(groups):
                values = {sum((u, v) in arcs for u in src) for v in dst}
                values.update(sum((u, v) in arcs for v in dst) for u in src)
                assert len(values) == 1
                row.append(F(3 * values.pop() + int(i == j), n))
            m.append(row)
        assert 5 * degree > 2 * n and 2 * degree + reverse > n
        assert m[1][0] < m[2][0] and m[1][1] < 3 - 2 * m[1][0]
        assert max(0, m[0][1] + m[1][0] - 2) ** 2 < 4 * (1 - m[0][0]) * (1 - m[1][1])
        c, u1, u2, _ = quotient_test(m, load, mass)
        assert u1 >= 1 - c > 0 and u2 >= 1 - c
        for v in groups[0]:
            left = {w for w in groups[1] if (v, w) in arcs}
            right = {w for w in groups[2] if (w, v) in arcs}
            for u in groups[0]:
                same = u // half == v // half
                assert same == any((u, w) in arcs for w in left)
                assert same == any((w, u) in arcs for w in right)
        print("TEST finite bridge", 3 * n, "vertices", len(arcs), "arcs, C", str(c))

    # Independent sanity check of the scalar stationary-law comparison.
    for t, u in product((F(i, 40) for i in range(1, 65)), repeat=2):
        assert (1 - t) * (u - 1) * u <= (t - 1) ** 2 * u + (u - 1) ** 2 * t


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    check_restrictions()
    wheels_and_examples()
    peeling_tests()
    bridge_test()
    tournament_tests()
    profile_proof(3, oriented=True)
    for a in (2, 3):
        profile_proof(a)
    print("Astra 126 complete")


if __name__ == "__main__":
    main()
