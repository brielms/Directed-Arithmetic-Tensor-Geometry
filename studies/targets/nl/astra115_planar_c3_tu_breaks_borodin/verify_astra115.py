#!/usr/bin/env python3
"""Exact finite certificates for DATG #115. Run with python3 -B -W error."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def masks(n, k):
    return tuple(sum(1 << i for i in sub) for sub in combinations(range(n), k))


def adjacency(n, arcs):
    out = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
    return out


def dag(out, mask):
    while mask:
        for i in bits(mask):
            if not (out[i] & mask):
                mask ^= 1 << i
                break
        else:
            return False
    return True


def triangles(n, arcs):
    out = adjacency(n, arcs)
    return tuple(t for t in masks(n, 3) if not dag(out, t))


def transversal_gap():
    # 0=a, 1=b, 2=x, 3=y, 4=z. The first four span K4.
    arcs = ((0, 1), (1, 2), (1, 3), (2, 0), (3, 0), (2, 3), (3, 4), (4, 2))
    tri = triangles(5, arcs)
    assert set(tri) == {7, 11, 28}
    hits = {s for s in range(32) if all(s & t for t in tri)}
    assert min(s.bit_count() for s in hits) == 2
    law = (12, 17, 18, 5, 10)
    assert set(law) <= hits
    assert all(sum(s >> i & 1 for s in law) == 2 for i in range(5))
    vertex = [[t >> v & 1 for v in range(5)] for t in tri]
    arc = [[(t >> u & 1) * (t >> v & 1) for u, v in arcs] for t in tri]

    def max_minor(matrix):
        def det(rows, cols):
            if not rows:
                return 1
            return sum((-1) ** i * matrix[rows[0]][c]
                       * det(rows[1:], cols[:i] + cols[i + 1:])
                       for i, c in enumerate(cols))
        return max(abs(det(rows, cols)) for k in range(1, 4)
                   for rows in combinations(range(3), k)
                   for cols in combinations(range(len(matrix[0])), k))

    assert max_minor(arc) == 1 and max_minor(vertex) == 2
    print("Transversals: fractional 1/3, random integral 2/5, max minors 1 and 2")


def bag_checks():
    # Integer units of 1/12. For every bag multinomial, reconstruct all atoms.
    vectors = {(8,), (8, 0), (0, 8), (3, 6, 3), (3, 3, 6, 3)}
    count = 0
    for p in vectors:
        for k in range(1, 4):
            for gaps in product(range(len(p)), repeat=k):
                x = [p[i] for i in gaps]
                q = {(i, j): x[i] // 2 if gaps[i] == gaps[j] else 0
                     for i, j in combinations(range(k), 2)}
                atoms = {0: 12 - sum(x) + sum(q.values())}
                for (i, j), mass in q.items():
                    atoms[(1 << i) | (1 << j)] = mass
                for i in range(k):
                    atoms[1 << i] = x[i] - sum(m for ij, m in q.items() if i in ij)
                assert min(atoms.values()) >= 0 and sum(atoms.values()) == 12
                for i in range(k):
                    assert sum(m for a, m in atoms.items() if a >> i & 1) == x[i]
                for (i, j), mass in q.items():
                    assert sum(m for a, m in atoms.items() if a >> i & a >> j & 1) == mass
                count += 1

    def fit(t, order, p):
        # +1 is apex -> core, -1 is core -> apex.
        assert len(p) == len(order) + 1
        return max((val for i, val in enumerate(p)
                    if all(t[a] >= 0 for a in order[:i])
                    and all(t[a] <= 0 for a in order[i:])), default=0)

    pairs = ((0, 1), (1, 2), (2, 0))
    # Multiplier, ordered apex subset, gap vector. None means full-contact only.
    cert = ((117, (), (8,)), (36, (0,), (8, 0)), (36, (2,), (0, 8)),
            (40, (0, 1), (3, 6, 3)), (40, (1, 2), (3, 6, 3)),
            (56, (0, 1, 2), (3, 3, 6, 3)), (10, (1,), None), (14, (0, 2), None))
    assert sum(s for s, _, _ in cert) == 349
    assert all(sum(s for s, subset, _ in cert if a in subset) >= 146 for a in range(3))
    assert all(sum(a in pair for pair in pairs) == 2 for a in range(3))
    for t in product((-1, 0, 1), repeat=3):
        full = 0 not in t
        marg = [fit(t, pair, (3, 6, 3)) for pair in pairs]
        base = Q(sum(marg), 36)
        assert base >= (Q(1, 4) if full else Q(1, 3))
        repair = Q(sum(m > 0 for m in marg), 3) if full else Q(0)
        plane = Q(8, 9) * base + Q(1, 9) * repair
        assert plane >= Q(8, 27)
        assert Q(3, 2) * base + Q(15, 16) * Q(2, 3) >= 1
        assert Q(3, 2) * plane + Q(5, 6) * Q(2, 3) >= 1
        total = 0
        for s, order, p in cert:
            if p is None:
                total += s * full * fit(t, order, (12,) * (len(order) + 1))
            else:
                assert p in vectors
                total += s * fit(t, order, p)
        assert total >= 146 * 12, (t, total)
    assert Q(3, 2) + Q(15, 16) == Q(39, 16)
    assert Q(3, 2) + Q(5, 6) == Q(7, 3)
    print(f"Apex: {count} bag laws, 27 types, bounds 39/16, 7/3, 349/146")


def connected(adj, sub):
    seen = sub & -sub
    while True:
        larger = seen
        for i in bits(seen):
            larger |= adj[i] & sub
        if larger == seen:
            return seen == sub
        seen = larger


def six_endpoints():
    # All labeled extensions of 0->1, 2->3, 4->5 with at most 12 arcs.
    matching = ((0, 1), (2, 3), (4, 5))
    other = [e for e in combinations(range(6), 2) if e not in matching]
    four = masks(6, 4)
    transversals = tuple(a | b | c for a, b, c in product((1, 2), (4, 8), (16, 32)))
    counts = Counter()
    for size in range(10):
        for extra in combinations(other, size):
            adj = [1 << (i ^ 1) for i in range(6)]
            for i, j in extra:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            if not connected(adj, 63):
                counts["disconnected"] += 1 << size
                continue
            candidates = [s for s in four if connected(adj, s)]
            for direction in range(1 << size):
                out = [2, 0, 8, 0, 32, 0]
                for b, (i, j) in enumerate(extra):
                    if direction >> b & 1:
                        i, j = j, i
                    out[i] |= 1 << j
                if any(not dag(out, t) for t in transversals):
                    counts["uncovered"] += 1
                    continue
                assert any(dag(out, s) for s in candidates), (extra, direction)
                counts["passed"] += 1
    assert counts == {"disconnected": 241, "passed": 273044, "uncovered": 161900}
    print("Six endpoints:", dict(sorted(counts.items())))


def tournament_data():
    # One representative for each K4 tournament up to permutation and reversal.
    edges = tuple(combinations(range(4), 2))
    reps = tuple(frozenset((v, u) if (u, v) == flip else (u, v) for u, v in edges)
                 for flip in (None, (0, 2), (0, 3)))
    names = {}
    for index, rep in enumerate(reps):
        for perm in permutations(range(4)):
            mapped = frozenset((perm[i], perm[j]) for i, j in rep)
            for graph in (mapped, frozenset((v, u) for u, v in mapped)):
                previous = names.setdefault(graph, (index, perm))
                assert previous[0] == index
    assert len(names) == 64

    def facet(graph, omitted):
        keep = [i for i in range(5) if i != omitted]
        local = frozenset((i, j) for i, j in permutations(range(4), 2)
                          if (keep[i], keep[j]) in graph)
        index, perm = names[local]
        relabel = tuple(sum(((m >> keep[perm[i]]) & 1) << i for i in range(4))
                        for m in range(32))
        return index, relabel

    extensions = []
    for rep in reps:
        choices = []
        for pat in range(16):
            graph = rep | {(i, 4) if pat >> i & 1 else (4, i) for i in range(4)}
            out = adjacency(5, graph)
            valid = tuple(dag(out, m) for m in range(32))
            choices.append((valid, tuple(facet(graph, i) for i in range(4))))
        extensions.append(choices)
    return reps, extensions


def states(palette, multiplicity):
    # Vertices in a column have the same color. Equal columns are interchangeable.
    @lru_cache(None)
    def augmentations(repeats):
        return tuple(mask for mask in masks(palette, multiplicity)
                     if not (repeats & mask & ~(mask << 1)))

    def extend(s, bit):
        repeats = sum(1 << i for i in range(1, palette) if s[i] == s[i - 1])
        for mask in augmentations(repeats):
            yield tuple(m | bit if mask >> i & 1 else m for i, m in enumerate(s))

    layers = {(0,) * palette}
    for i in range(4):
        layers = {tuple(sorted(t)) for s in layers for t in extend(s, 1 << i)}
    return layers, extend


def palette_game():
    reps, patterns = tournament_data()

    def cut_condition(rep, s):
        rows = [sum(1 << j for j, m in enumerate(s) if m >> i & 1) for i in range(4)]
        if len(set(rows)) != 4:
            return False
        for cut in range(16):
            forbidden = 0
            for i, j in rep:
                if cut >> i & 1 and not cut >> j & 1:
                    forbidden |= rows[i] & rows[j]
            if forbidden.bit_count() > 4:
                return False
        return True

    def live_states(universe):
        return [{s for s in universe if all(dag(adjacency(4, rep), m) for m in s)}
                for rep in reps]

    def prune(live, extend):
        def survives(i, s):
            options = tuple(extend(s, 16))
            for valid, facets in patterns[i]:
                for t in options:
                    if all(valid[m] for m in t) and all(
                            tuple(sorted(rename[m] for m in t)) in live[idx]
                            for idx, rename in facets):
                        break
                else:
                    return False
            return True
        return [{s for s in group if survives(i, s)} for i, group in enumerate(live)]

    universe, extend = states(7, 3)
    live = live_states(universe)
    assert len(universe) == 577 and sum(map(len, live)) == 1079
    good = [{s for s in group if cut_condition(reps[i], s)} for i, group in enumerate(live)]
    assert [len(group) for group in good] == [373, 227, 153]
    assert prune(good, extend) == good
    print("Partial 4-trees: 753 invariant states, all 12048 extension demands passed")

    # Negative certificate only for this palette, not a fractional lower bound.
    universe, extend = states(9, 4)
    live = live_states(universe)
    sizes = [sum(map(len, live))]
    while sizes[-1]:
        live = prune(live, extend)
        sizes.append(sum(map(len, live)))
        assert sizes[-1] < sizes[-2]
    assert sizes == [4023, 3278, 2309, 1103, 547, 272, 124, 1, 0]
    print("Partial 4-trees: (9,4) survival counts", sizes)


def weighted_blossoms():
    # I(5,2). Its unit private arcs are the five step-one arcs.
    arcs = [(i, (i + d) % 5) for d in (1, 2) for i in range(5)]
    tri = triangles(5, arcs)
    rows = [tuple(j for j, (u, v) in enumerate(arcs) if t >> u & t >> v & 1)
            for t in tri]
    assert len(rows) == 5
    assert Counter(j for r in rows for j in r) == Counter({i: 1 + (i >= 5) for i in range(10)})
    assert all(r[0] < 5 <= r[1] for r in rows)
    assert min(s.bit_count() for s in range(1024)
               if all(any(s >> j & 1 for j in r) for r in rows)) == 3
    assert max(len(p) for k in range(6) for p in combinations(rows, k)
               if len(set().union(*p)) == 3 * k) == 2
    edges = tuple((1 << (i - 5)) | (1 << (j - 5)) for _, i, j in rows)
    assert len(set(edges)) == 5
    independent = [s for s in range(32) if all(s & e != e for e in edges)]
    checked = 0
    for b in product((1, 2, 3), repeat=5):
        cost = [sum(b[i] for i in bits(s)) for s in range(32)]
        for u in range(32):
            crossing = [e for e in edges if (u & e).bit_count() == 1]
            eligible = [s for s in independent if s & u == s]
            # 0 means absent from F. Positive entries are private capacities.
            for charges in product((0, 1, 2), repeat=len(crossing)):
                f = [(e, price) for e, price in zip(crossing, charges) if price]
                rhs = (cost[u] + sum(charges)) // 2
                cover = min(cost[u ^ s] + sum(price for e, price in f if e & s)
                            for s in eligible)
                assert 2 * cover <= 3 * rhs
                checked += 1
    print(f"Tuza: I(5,2) ratio 3/2, {checked} weighted blossom replacements")


def transport_constants():
    # 84 times the incidence multipliers and the bonus for each heavy color.
    table = ((9, 19, 7, 21), (-1, 1, -1, 9), (-11, -3, -7, 1))
    bonus = (0, 36, 44, 28, 24)

    def multiplier(heavy, opposite, partner, unused):
        col = 2 * (partner in heavy) + (unused in heavy)
        return table[len(heavy & opposite)][col]

    def subsets(colors):
        return [set(s) for k in range(len(colors) + 1) for s in combinations(colors, k)]

    others = {1, 2, 3, 4}
    for h in subsets(others):
        total = sum(multiplier(h, others - {j, l}, j, l)
                    for j, l in permutations(others, 2))
        assert total + len(h) * bonus[len(h)] == 108
    # Lighter endpoint color 0, heavier endpoint color 1. Both sets
    # can contain arbitrary other colors, including 0 on the heavier side.
    tests = 0
    for h in subsets(others):
        if 1 not in h:
            continue
        for g in subsets({0, 2, 3, 4}):
            charge = bonus[len(h)]
            for j, k, l in permutations((2, 3, 4)):
                charge += max(0, multiplier(h, {1, k}, j, l)
                              + multiplier(g, {0, j}, k, l))
            assert charge <= 84
            tests += 1
    assert tests == 128 and max(max(row) for row in table) == 21
    assert Q(216, 84) == Q(18, 7) and Q(21 * 60, 84) == 15
    assert Q(2, 5) + Q(Q(18, 7) - Q(5, 2), 15) == Q(17, 42)
    print("Pair transport: 16 vertex identities, 128 edge inequalities, bound 42/17")


def arithmetic():
    # If a=max DAG weight, each line represents c + m*a <= 0.
    # Nonpositive left sides give a >= -c/m for m < 0.
    def bound(c, m):
        assert m < 0
        return Q(-c, m)

    assert bound(3, -6 - 1) == Q(3, 7)
    # Two vertex hits: 14a >= 11(2-4a)+2.
    assert bound(24, -58) == Q(12, 29)
    assert bound(15, -36) == Q(5, 12) > Q(12, 29)
    # Three disjoint arcs. Every endpoint >= 1-7a/3. A four-set weighs >= 2-4a.
    assert bound(2 + 1, -4 - Q(7, 3) - 1) == Q(9, 22)
    assert bound(1 + 1 + 3 * 2, -Q(7, 3) - 3 * 4 - 4 - Q(3, 2)) == Q(48, 119)
    assert min(Q(3, 7), Q(12, 29), Q(9, 22)) > Q(48, 119) > Q(2, 5)
    # Source/sink extensions, weight bins, and the four-color packing inequality.
    r = Q(19, 18)
    floor = Q(Q(4, 9), r)
    factor = Q(r, r - 1)
    assert floor == Q(8, 19) and factor == 19
    eps = Q(floor - Q(2, 5), 1 + factor * 15)
    assert Q(2, 5) + eps == Q(1087, 2717) > Q(2, 5)
    assert Q(3 - Q(3, 6) - Q(1, 12), 6) == Q(29, 72) > Q(2, 5)
    for colors in product(range(4), repeat=3):
        if len(set(colors)) < 3:
            assert any(set(colors).isdisjoint(b) for b in combinations(range(4), 2))
        else:
            for color in colors:
                assert any(set(colors).intersection(b) == {color}
                           for b in combinations(range(4), 2))
    for k in (3, 5):
        exponent = Q(5, 4) - k
        assert 2 * k - 2 + 2 * exponent == Q(1, 2)
        assert 3 * k - 3 + 3 * exponent == Q(3, 4)
        assert Q(k * 39, 40) + exponent >= Q(9, 8)
    print("Dual bounds: 7/3, 29/12, 119/48, 2717/1087, 72/29")


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization so that certificate checks are enabled.")
    transversal_gap()
    bag_checks()
    six_endpoints()
    palette_game()
    weighted_blossoms()
    transport_constants()
    arithmetic()
    print("ALL PASSED")


if __name__ == "__main__":
    main()

