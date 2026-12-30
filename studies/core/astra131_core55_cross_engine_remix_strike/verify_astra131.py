#!/usr/bin/env python3
"""Exact replay of the finite steps in the Astra 131 DATG paper proofs.

Run with assertions enabled. No solver, numeric tolerance, data download,
or dependence on any other study script is used.
"""

def check_css():
    """Check square inequalities, the full quintic and independent finite graph tests."""
    from fractions import Fraction as Q
    from itertools import product, combinations, combinations_with_replacement

    # Coefficients of the two single-arc and atom estimates.
    lam, mix, bias = Q(15, 11), Q(8, 11), Q(4, 15)
    assert bias * lam == lam - 1 and mix == 2 * (lam - 1)
    p = lam * mix * Q(1, 4)
    abc = (mix - p * bias**2, -bias * (1 - 2 * p), 1 - p - mix)
    assert tuple(1815 * v for v in abc) == (1288, -244, 45)
    assert 4 * abc[0] * abc[2] > abc[1]**2
    # X^2 = 3X - 1 for the large square-free multiplier X.
    def q5_mul(x, y):
        a, b = x
        c, d = y
        return a * c + 5 * b * d, a * d + b * c
    root = (Q(3, 2), Q(1, 2))
    assert q5_mul((root[0] - 1, root[1]), (root[0] - 1, root[1])) == root
    assert q5_mul(root, (root[0], -root[1])) == (1, 0)

    # Pull back the homogeneous quintic to 9 nonnegative coordinates.
    corners = [(27,) * 4]
    for bits in product((0, 1), repeat=3):
        row = [0]
        for bit in bits:
            assert (108 - row[-1]) % 3 == 0
            row.append(bit * ((108 - row[-1]) // 3))
        corners.append(tuple(row))
    assert len(set(corners)) == 9
    assert all(x + 3 * y <= 108 for v in corners for x, y in zip(v, v[1:] + v[:1]))
    cols = list(zip(*corners))
    unit = (108,) * 9
    coeff = {k: 0 for k in combinations_with_replacement(range(9), 5)}
    for j in range(4):
        a, b, c = (cols[(j + i) % 4] for i in range(3))
        ab = tuple(u + v for u, v in zip(a, b))
        wb = tuple(108 + 2 * x for x in b)
        for scalar, factors in ((3, (a, c, unit, unit, unit)),
                                (-18, (a, b, c, unit, unit)),
                                (8, (a, b, c, ab, wb))):
            poly = {(): scalar}
            for linear in factors:
                new = {}
                for k, val in poly.items():
                    for i, x in enumerate(linear):
                        if x:
                            m = tuple(sorted(k + (i,)))
                            new[m] = new.get(m, 0) + val * x
                poly = new
            for k, val in poly.items():
                coeff[k] += val
    assert len(coeff) == 1287 and min(coeff.values()) == 0
    assert sum(v > 0 for v in coeff.values()) == 1169
    assert sum(coeff.values()) == 82478468298240

    def test_graph(rows, weights, diagonal):
        n = len(rows)
        vs = range(n)
        incoming = [{i for i in vs if j in rows[i]} for j in vs]
        assert all(i not in rows[i] and rows[i].isdisjoint(incoming[i]) for i in vs)
        assert all(rows[j].isdisjoint(incoming[i]) for i in vs for j in rows[i])
        missing = [(i, j) for i, j in combinations(vs, 2)
                   if j not in rows[i] and i not in rows[j]]
        assert max(len(rows[i] & incoming[j]) * len(rows[j] & incoming[i])
                   for i, j in missing) == diagonal
        # Reconstruct the opposite-square sum and the actual mixed placement margin.
        R = [set(vs) - rows[i] - incoming[i] - {i} for i in vs]
        mass = lambda S: sum(weights[i] for i in S)
        harmonic = atom = bound = 0
        d = {}
        for i in vs:
            for j in R[i]:
                k = mass(rows[i] & incoming[j])
                ell = mass(rows[j] & incoming[i])
                d[i, j] = Q(k - ell, k + ell) if k + ell else Q(0)
                rho = 1 - d[i, j] ** 2
                wt = weights[i] * weights[j]
                harmonic += wt * rho * Q(k + ell, 2)
                atom += wt * Q(weights[i] + weights[j], 2)
                bound += wt * rho * Q(mass(R[i] | R[j]), 2)
        assert harmonic <= bound
        if diagonal <= 1:
            assert harmonic <= atom
        for multiplier, delta in [(lam, mix)] + ([(Q(2), Q(0))] if diagonal <= 1 else []):
            margin = 0
            for v in vs:
                prob = {u: Q(1) if u in rows[v] else Q(0) if u in incoming[v]
                        else (1 + Q(multiplier - 1, multiplier) * d[v, u]) * Q(1, 2)
                        for u in vs if u != v}
                def right_left(i, j):
                    return (delta * prob[i] * (1 - prob[j]) +
                            (1 - delta) * max(0, prob[i] - prob[j]))
                for i, j in missing:
                    chance = 1 if v in (i, j) else right_left(i, j) + right_left(j, i)
                    margin += weights[v] * weights[i] * weights[j] * chance
                for i in vs:
                    for j in rows[i]:
                        if i != v and j != v:
                            margin -= multiplier * weights[v] * weights[i] * weights[j] * right_left(i, j)
            assert margin >= 0
        dp = [0]
        for mask in range(1, 1 << n):
            dp.append(min(dp[mask ^ (1 << i)] +
                          weights[i] * sum(weights[j] for j in rows[i] if (mask >> j) & 1)
                          for i in vs if (mask >> i) & 1))
        gamma = sum(weights[i] * weights[j] for i, j in missing)
        assert 15 * dp[-1] <= 11 * gamma
        if diagonal <= 1:
            assert 2 * dp[-1] <= gamma
        return dp[-1], gamma

    cycle = [{(i + 1) % 4} for i in range(4)]
    assert test_graph(cycle, [1] * 4, 1) == (1, 2)
    seven = [{(i + 1) % 7, (i + 2) % 7} for i in range(7)]
    assert test_graph(seven, [1] * 7, 2) == (3, 7)
    assert 2 * (14 - 3) > 3 * 7 and 1 + 3 * 2 == 7
    # Uniform load, stationary sign, and the nonedge-theta test.
    for rows in (cycle, seven):
        n = len(rows)
        assert all(1 + 3 * len(r) == n for r in rows)
        assert all(1 + 3 * sum(i in r for r in rows) == n for i in range(n))
        nonedges = {e for e in combinations(range(n), 2)
                    if e[1] not in rows[e[0]] and e[0] not in rows[e[1]]}
        assert all(sum(v in e for e in nonedges) == len(rows[v]) for v in range(n))
        if n == 4:
            assert nonedges == {(0, 2), (1, 3)} and Q(1, n) == Q(3-2, 2*2)
        else:
            assert all(i in rows[j] for j, i in combinations(range(3), 2))
            assert Q(3-3, 2*3) < Q(1, n)
    for n in (5, 6):
        assert test_graph([{(i+1) % n} for i in range(n)], [1]*n, 0) == (1, n*(n-3)//2)
    assert 23**2 < 22*5**2
    ten = [{(i + 1) % 10, (i + 2) % 10} for i in range(10)]
    ten[0].add(4)
    x = [14221, 13909, 5647, 22414, 8401, 16825, 13072, 14017, 14323, 13702]
    assert all(x[i] + 3 * sum(x[j] for j in ten[i]) == 98092 for i in range(10))
    assert sum(x) == 136531 and all(z > 0 for z in x)
    for size in range(2, 10):
        for subset in combinations(range(10), size):
            assert any(len({(j in ten[i], i in ten[j]) for i in subset}) > 1
                       for j in range(10) if j not in subset)
    assert 1 in ten[0] and 2 in ten[1] and 2 in ten[0]
    test_graph(ten, x, 1)
    print('Front 1 PASS | square charge, 1287 quintic coefficients, C4, I(7,2), 10-vertex prime digraph')

def check_exchanges():
    """Exhaust the local row configurations in the proof of 5 nu* <= 8 nu."""
    from itertools import combinations, product
    from fractions import Fraction

    def edge(a, b):
        return (a, b) if directed or a < b else (b, a)

    def row(a, b, c):
        return frozenset((edge(a, b), edge(b, c), edge(c, a)))

    def vertices(g):
        return {v for e in g for v in e}

    def legal(g):
        if directed:
            return all((v, u) not in g for u, v in g)
        # Test the two smallest vertices of any potential K4.
        for a, b in g:
            common = [c for u, c in g if u == b and (a, c) in g]
            if any(edge(c, d) in g for c, d in combinations(common, 2)):
                return False
        return True

    def extend(e, g):
        for v in range(max(vertices(g)) + 2):
            if v not in e:
                q = row(*e, v)
                if legal(g | q):
                    yield q

    def pages(anchor, owner, forbidden, g):
        return [p for p in extend(anchor, g)
                if p != owner and p & forbidden == {anchor}]

    def paths(t, j, k):
        for a in j - t:
            for r in extend(a, t | j | k):
                if r & (t | k) or r == j:
                    continue
                for b in k - t:
                    for s in extend(b, t | j | k | r):
                        if s & (t | j | r) or s == k:
                            continue
                        for c in r - j:
                            for i in extend(c, t | j | k | r | s):
                                if not i & (t | j | k | s):
                                    yield i, r, s

    for directed in (False, True):
        t = row(0, 1, 2)
        j, k = row(0, 1, 3), row(1, 2, 4)
        assert legal(t | j | k)
        assert not legal(t | j | row(1, 2, 3))
        # Rotating T and, if necessary, reversing the whole orientation
        # normalizes any ordered pair of contacts to 01 then 12.
        five = []
        for a, b in product(j - t, k - t):
            for p in extend(a, t | j | k):
                if p & (t | k) or p == j:
                    continue
                for q in extend(b, t | j | k | p):
                    if q & (t | j) or q == k or not q & p:
                        continue
                    five.append((a, b, p, q))
                    if not directed:
                        assert all(1 in e for e in (a, b, next(iter(p & q))))
        if directed:
            assert len(five) == 1 and vertices(five[0][2] | five[0][3]) <= set(range(5))
        else:
            assert len(five) == 1 and 5 in vertices(five[0][2] & five[0][3])
        # Two opposite completions in the same fork would have a common
        # outside slot on J, so both cannot exist.
        for a, b, p, q in five:
            for aa, bb, pp, qq in five:
                assert a == aa and b == bb

        mixed = double = 0
        exceptions = set()
        for i, r, s in paths(t, j, k):
            mixed += 1
            g = i | r | j | t | k | s
            for a in i - r:
                lost = [p for p in pages(a, i, i | j | k, g) if p & (s | t)]
                assert all(vertices(p) <= vertices(g) for p in lost)
                assert all(not legal(g | p | q) for p, q in combinations(lost, 2))
            for e in s - k:
                for l in extend(e, g):
                    if l & (i | r | j | t | k):
                        continue
                    double += 1
                    h = g | l
                    for a, b in product(i - r, l - s):
                        packed = i | j | k | l
                        left = pages(a, i, packed, h)
                        right = pages(b, l, packed, h)
                        lp = [p for p in left if p & (s | t)]
                        rp = [p for p in right if p & (r | t)]
                        for lost in (lp, rp):
                            assert all(vertices(p) <= vertices(h) for p in lost)
                            assert all(not legal(h | p | q) for p, q in combinations(lost, 2))
                        for p, q in product(lp, rp):
                            if not legal(h | p | q):
                                continue
                            for w, z in product(left, right):
                                if w & (s | t) or z & (r | t) or not w & z:
                                    continue
                                if not legal(h | p | q | w | z):
                                    continue
                                assert not directed
                                assert not vertices(r & j) & vertices(s)
                                assert not vertices(s & k) & vertices(r)
                                exceptions.add(tuple(''.join(map(str, sorted(vertices(x))))
                                                     for x in (i, r, s, l, p, w, q, z)))
        assert (mixed, double) == ((41, 180) if directed else (17, 61))
        expect = {('356','035','245','457','256','568','057','578'),
                  ('056','035','245','257','456','568','357','578')}
        assert exceptions == (set() if directed else expect)

    # Independent coefficient checks. The two sides of each displayed
    # linear identity agree on the entire standard basis.
    for idx in range(7):
        n, f, b, s, B, E, Z = (int(idx == i) for i in range(7))
        W = f - E - Z
        Y = Fraction(E + 3*n, 2)
        u = n - f - b - s
        h1 = b + Fraction(s, 2) + Z - E - f
        h2 = f + b + 2*s + 3*u + Z - Y
        h3 = B + Fraction(n - f - B, 4) + 3*W + Z - E - f
        h4 = f + 2*(b + s + u) - B + Z - Y
        assert 4*h1 + 2*h2 == 3*n - 13*E - 8*W - 2*Z
        assert 8*h3 + 6*h4 == 5*n - 27*E + 8*W - 2*Z
        assert 8*n - 40*E - 4*Z == 4*(32*n - 20*Y - Z)
    for x in (0, Fraction(1, 4), 1):
        assert 2*(1-x) <= 3*max(2*x, 1-2*x)
    print("EXCHANGE PASS | mixed 17+41, double 61+180, exceptions 2+0 | 20Y+Z <= 32nu")

def check_closures():
    from itertools import combinations
    for n in (7, 11):
        arcs = {(i, (i + 1) % n) for i in range(n)}
        planned = [frozenset(((i, j), (j, k), (k, i)))
                   for i, j in arcs for v, k in arcs if j == v]
        g = arcs.union(*planned)
        assert len(g) == 2*n and all((j, i) not in g for i, j in g)
        rows = {frozenset(((i, j), (j, k), (k, i)))
                for i, j in g for k in range(n) if (j, k) in g and (k, i) in g}
        assert rows == set(planned) and len(rows) == n
        assert all(sum(e in r for r in rows) == 1 for e in g-arcs)
        cut = max(sum((mask >> i & 1) and not (mask >> j & 1) for i, j in arcs)
                  for mask in range(1 << n))
        assert cut == n // 2
        assert all(len(r & arcs) == 2 for r in rows)
        assert min(t for t in range(n+1) if any(all(r.intersection(c) for r in rows)
                   for c in combinations(arcs, t))) == n-cut
    print("CLOSURE PASS | directed 7- and 11-cycle completions, private arcs and cuts")


def check_second_round():
    """Realize both exceptional subfamilies and a nonvacuous second-round exchange."""
    from itertools import combinations
    from collections import Counter

    def nu(rows):
        # Branch on the first row, either discarding it or packing it.
        if not rows:
            return 0
        a, *tail = rows
        return max(nu(tail), 1 + nu([b for b in tail if not a & b]))

    for words in ('356 035 013 012 124 245 457 256 568 057 578',
                  '056 035 013 012 124 245 257 456 568 357 578'):
        rows = [set(combinations(t, 2)) for t in words.split()]
        host = set.union(*rows)
        assert len(host) == 20
        assert not any(set(combinations(v, 2)) <= host for v in combinations('012345678', 4))
        full = [set(combinations(v, 2)) for v in combinations('012345678', 3)
                if set(combinations(v, 2)) <= host]
        assert len(full) == 12 and nu(rows) == 4
        assert len(set.union(*(rows[i] for i in (0, 2, 4, 6)))) == 12
        assert not any(len(set.union(rows[1], rows[3], rows[5], a, b)) == 15
                       for a in rows[7:9] for b in rows[9:])

    # A directed triangle tree. Names are local row indices, arcs are ordered.
    rows = [{(0, 1), (1, 2), (2, 0)}]
    def grow(x):
        a, b = x
        v = len(rows) + 2
        rows.append({x, (b, v), (v, a)})
        return len(rows) - 1, (b, v), (v, a)
    T, e, _ = grow((0, 1))
    A, anchor, _ = grow(e)
    parents = []
    for _ in range(2):
        rep, f, _ = grow(anchor)
        I, spine, _ = grow(f)
        parents.append(I)
        for _ in range(4):
            grow(spine)
    arcs = set.union(*rows)
    assert all((u, v) not in arcs for v, u in arcs)
    assert {frozenset(((u,v), (v,w), (w,u))) for u,v in arcs
            for w in range(len(rows)+2) if (v,w) in arcs and (w,u) in arcs} == set(map(frozenset, rows))
    M = [0, A] + parents
    assert nu(rows) == len(M) == 4 and len(set.union(*(rows[i] for i in M))) == 12
    contacts = [set(j for j in M if h & rows[j]) for h in rows]
    assert contacts[T] == {0, A} and all(contacts.count({j}) == 5 for j in parents)
    assert contacts.count({0}) == contacts.count({A}) == 1
    assert all(contacts.count({A, j}) == 1 for j in parents)
    assert max(Counter(e for h in rows for e in h).values()) == 5
    print("HOST PASS | two exact failed replacements, directed 15-row second round")


def check_price_bounds():
    from fractions import Fraction as Q
    # The expressions after replacing lambda by 1/(10r) are worst at r=2.
    for d in (2, 3, 4, 5, 6, 7, 20, 101):
        steps = (d + 1) // 2
        rho = Q(1, 10*d*d)
        eta = Q(rho, (1+18*d)**steps)
        assert (1+18*d)**steps * eta == rho
        assert 2*(1-eta) > 1+rho and 3*eta + 2*rho < 1
        r = d
        eps = eta
        for _ in range(steps):
            assert r >= 2 and eps <= Q(1, 10*r*r)
            lam = r*eps
            assert 3*r*lam < 2 and 1+eps < 2-7*lam
            assert 7*lam + eps <= 9*lam
            k = 1 if r % 2 else 2
            eps += k * 9 * lam
            r -= k
        assert r == 0 and eps <= rho
    print("PRICE PASS | fan bounds and residual recurrence through degree zero")


def check_small_hosts():
    """Check the exchange exclusions for *all* maximum packings at order six."""
    from itertools import combinations
    from functools import lru_cache
    pairs = list(combinations(range(6), 2))
    bit = {e: 1 << i for i, e in enumerate(pairs)}
    triangles = []
    for a, b, c in combinations(range(6), 3):
        forward = bit[a,b] | bit[b,c]
        backward = bit[a,c]
        triangles.append((forward | backward, forward, backward))
    k4 = [sum(bit[e] for e in combinations(v, 2)) for v in combinations(range(6), 4)]

    @lru_cache(None)
    def best(rows):
        if not rows:
            return ((),)
        i = rows[0]
        out = best(rows[1:])
        take = tuple((i,) + rest for rest in best(tuple(a for a in rows if not a & i)))
        if len(out[0]) == len(take[0]):
            return out + take
        return out if len(out[0]) > len(take[0]) else take

    def inspect(rows):
        for M in best(rows):
            contacts = {r: tuple(i for i in M if r & i) for r in rows if r not in M}
            assert all(contacts.values())
            P = {i: [r for r in contacts if contacts[r] == (i,)] for i in M}
            H = {i for i in M if len(P[i]) >= 2}
            def anchor(i, group):
                x = i
                for r in group:
                    x &= r
                assert x.bit_count() == 1
                return x
            removed = sum(anchor(i, P[i]) for i in H)
            G = {i: list(P[i]) for i in M if i not in H}
            good = {i: len(G[i]) for i in G}
            for r, C in contacts.items():
                if removed & r:
                    continue
                assert any(i in G for i in C)
                if len(C) == 2 and any(i in H for i in C):
                    i, h = sorted(C, key=lambda j: j in H)
                    G[i].append(r)
                    good[i] += int(len(P[h]) >= 4)
            removed |= sum(anchor(i, g) for i, g in G.items() if g)
            demand = {i: 0 for i in G if not G[i]}
            for r, C in contacts.items():
                if r & removed or len(C) != 2:
                    continue
                i, j = sorted(C, key=lambda x: len(G[x]))
                assert not G[i] or len(G[j]) <= 1
                if good[j] >= 2:
                    demand[i] |= i & r
            assert all(x.bit_count() <= 1 for x in demand.values())
        return len(best(rows))

    counts = []
    for directed in (False, True):
        families = {}
        for mask in range(1 << len(pairs)):
            if directed:
                rows = tuple(m for m, a, b in triangles if mask & m in (a, b))
            else:
                if any(mask & q == q for q in k4):
                    continue
                rows = tuple(m for m, _, _ in triangles if mask & m == m)
            families[rows] = families.get(rows, 0) + 1
        total = sum(mult * inspect(rows) for rows, mult in families.items())
        counts.append((sum(families.values()), len(families), total))
    assert counts == [(27626, 3388, 40499), (32768, 8563, 107600)]
    print("SIX VERTICES | hosts, row sets, maximum packings", counts)

# Sharp line-graph inequalities and finite Tuza witnesses.
from fractions import Fraction as _WF
from itertools import combinations as _wc, combinations_with_replacement as _wcr


def _w_edges(g):
    return [(i, j) for i, j in _wc(range(len(g)), 2) if g[i] >> j & 1]


def _w_isos(g, h, p=()):
    i = len(p)
    if i == len(g):
        yield p
        return
    for j in range(len(g)):
        if j not in p and g[i].bit_count() == h[j].bit_count() and all(
                (g[i] >> k & 1) == (h[j] >> q & 1) for k, q in enumerate(p)):
            yield from _w_isos(g, h, p + (j,))


def _w_psd(M):
    assert all(len(r) == len(M) for r in M) and M == [list(r) for r in zip(*M)]
    A = [list(map(_WF, r)) for r in M]
    pivots = []
    for k in range(len(M)):
        p = A[k][k]
        assert p >= 0
        pivots.append(p)
        if not p:
            assert not any(A[k][k:])
            continue
        for i in range(k + 1, len(M)):
            c = _WF(A[i][k], p)
            for j in range(k, len(M)):
                A[i][j] -= c * A[k][j]
    return pivots


def _w_dual(g, t, coeffs, special=None):
    E = _w_edges(g)
    aut = [[E.index(tuple(sorted((p[i], p[j])))) for i, j in E]
           for p in _w_isos(g, g)]
    W = {(i, j) for i, j in _wc(range(len(E)), 2) if set(E[i]) & set(E[j])}
    M = [[t * (i == j) - 1000 for i in range(len(E))] for j in range(len(E))]
    for c in coeffs:
        i, j = min(W)
        orbit = {tuple(sorted((p[i], p[j]))) for p in aut}
        assert orbit <= W
        W -= orbit
        for a, b in orbit:
            M[a][b] = M[b][a] = c - 1000
    assert not W
    if special:
        a, b, c = special
        assert c < 0 and not set(E[a]) & set(E[b])
        M[a][b] = M[b][a] = c - 1000
    assert all(_w_psd(M))
    assert 4 * t * t < 5 * (1000 * (len(g) // 2)) ** 2


def _w_maximal(n):
    # Label a pentagon 0..4, then sort the other vertices by pentagon neighborhood.
    choices = [x for x in range(32) if not x & (x >> 1) and x & 17 != 17]
    assert len(choices) == 11
    for extra in _wcr(choices, n - 5):
        base = [18, 5, 10, 20, 9] + list(extra)
        for j, mask in enumerate(extra, 5):
            for i in range(5):
                if mask >> i & 1:
                    base[i] |= 1 << j
        pairs = [(a, b) for a, b in _wc(range(5, n), 2) if not base[a] & base[b]]
        for bits in range(1 << len(pairs)):
            g = base.copy()
            for i, (a, b) in enumerate(pairs):
                if bits >> i & 1:
                    g[a] |= 1 << b
                    g[b] |= 1 << a
            if all(bool(g[a] >> b & 1) != bool(g[a] & g[b])
                   for a, b in _wc(range(n), 2)):
                yield g


def _w_star(g):
    # A signing whose monochromatic edges form a star exists iff H-v is bipartite.
    for v in range(len(g)):
        colors = {}
        valid = True
        for i in range(len(g)):
            if i == v or i in colors:
                continue
            colors[i] = 0
            queue = [i]
            for a in queue:
                for b in range(len(g)):
                    if b == v or not g[a] >> b & 1:
                        continue
                    if b not in colors:
                        colors[b] = 1 - colors[a]
                        queue.append(b)
                    elif colors[b] == colors[a]:
                        valid = False
        if valid:
            return True
    return False


def _w_minimal(g):
    pending = [g]
    seen = {tuple(g)}
    for a in pending:
        minimal = True
        for i, j in _w_edges(a):
            b = a.copy()
            b[i] ^= 1 << j
            b[j] ^= 1 << i
            if _w_star(b):
                continue
            minimal = False
            if tuple(b) not in seen:
                pending.append(b)
                seen.add(tuple(b))
        if minimal:
            yield a


def _w_orientable(g):
    E = _w_edges(g)

    def go(labels, k):
        if k == len(E):
            return True
        i, j = E[k]
        for a, b in ((i, j), (j, i)):
            x, y = labels[2*a + 1], labels[2*b]
            f = tuple(y if t == x else t for t in labels)
            cols = list(zip(f[::2], f[1::2]))
            for u, v in E[:k+1]:
                if f[2*u+1] != f[2*v]:
                    u, v = v, u
                assert f[2*u+1] == f[2*v]
                cols.append((f[2*v+1], f[2*u]))
            if all(r != s for r, s in cols) and len(
                    {tuple(sorted(c)) for c in cols}) == len(cols) and go(f, k + 1):
                return True
        return False
    return go(tuple(range(2*len(g))), 0)


def _w_lines():
    S = [18, 37, 74, 52, 73, 74, 52]
    A = [82, 133, 42, 212, 265, 324, 41, 266, 176]
    B = [50, 69, 298, 84, 393, 133, 394, 112, 84]
    count = 0
    for g in _w_maximal(7):
        count += 1
        assert any(all(not g[i] >> j & 1 for i, j in _wc(X, 2))
                   for X in _wc(range(7), 4)) or next(_w_isos(g, S), None)
    assert count == 15
    count = exceptional = 0
    for g in _w_maximal(9):
        count += 1
        if not _w_star(g):
            exceptional += 1
            assert next(_w_isos(g, A), None) or next(_w_isos(g, B), None)
    assert (count, exceptional) == (135, 65)
    _w_dual(S, 3350, [1681, 1846, 764, 2068, 1668])
    _w_dual(A, 4472, [2462, 2162, 2163, 2291, 2335, 2325], (0, 12, -1205))
    _w_dual(B, 4472, [2393, 2447, 2101, 2162, 1519, 2526, 2505, 1632,
                      2519, 2432, 2421, 2218, 2210, 2095, 2404], (1, 6, -1153))
    for g, q in ((A, 29), (B, 20)):
        minimal = list(_w_minimal(g))
        assert len(minimal) == q
        assert all(not _w_orientable(h) for h in minimal)
    assert _w_orientable([18, 5, 10, 20, 9])
    upper = [
        [4,0,0,0,0,1,3,1,1,1,3,3,-2,3], [6,0,4,2,2,0,0,3,1,0,3,3,3],
        [6,2,4,1,3,3,0,2,3,0,3,0], [6,0,0,0,2,1,3,0,3,3,3],
        [6,3,3,1,2,0,3,0,3,0], [4,0,0,0,0,2,3,1,1], [6,2,3,1,4,0,0,2],
        [4,0,0,0,1,1,3], [4,0,1,0,1,2], [4,3,2,1,0], [6,2,0,0],
        [6,0,4], [4,0], [6]]
    E = _w_edges(A)
    assert len(E) == 14 and all(not A[i] & A[j] for i, j in E)
    M = [[upper[min(i, j)][abs(i-j)] for j in range(14)] for i in range(14)]
    assert sum(bool(p) for p in _w_psd(M)) == 6
    assert all(M[i][j] == 0 for i, j in _wc(range(14), 2) if set(E[i]) & set(E[j]))
    assert sum(M[i][i] for i in range(14)) == 72 and sum(map(sum, M)) == 324
    assert len(set().union(*(E[i] for i in (0, 5, 10, 11)))) == 8
    assert all(set(e) & {0,1,3,5,8} for e in E)
    assert min(r for r in range(6) if any(all(set(c) & set(e) for e in E)
               for c in _wc(range(9), r))) == 5
    print("Line graphs: 15 + 135 maximal lists, 3 PSD duals, 29 + 20 exclusions, cone 9/8")


def _w_simple():
    rim = {tuple(sorted((i, (i+1) % 5))) for i in range(5)}
    wheel = rim | {(i, 5) for i in range(5)}
    wrows = [set(_wc(t, 2)) for t in _wc(range(6), 3) if set(_wc(t, 2)) <= wheel]
    arcs = {(i, (i+s) % 5) for i in range(5) for s in (1, 2)}
    irows = [{(i, j), (j, k), (k, i)} for i, j in arcs for k in range(5)
             if i < min(j, k) and (j, k) in arcs and (k, i) in arcs]
    for rows in (wrows, irows):
        assert len(rows) == 5
        assert all(sum(bool(r & s) for s in rows) == 3 for r in rows)
        assert all(sorted(sum(e in s for s in rows) for e in r) == [1, 2, 2]
                   for r in rows)
    # Cycle identity and primal/dual minimum eigenvalues in the basis 1, sqrt(5).
    for step in (1, 2):
        C = [[int((i-j) % 5 in (step, 5-step)) for j in range(5)] for i in range(5)]
        assert all(sum(x*y for x, y in zip(C[i], C[j])) == 1 + int(i == j) - C[i][j]
                   for i in range(5) for j in range(5))
    def q5(a, b):
        return a[0]*b[0] + 5*a[1]*b[1], a[0]*b[1] + a[1]*b[0]
    assert q5((-1, 1), (-1, -1)) == (-4, 0)
    assert q5((5, -1), (-1, -1)) == (0, -4)
    # K333 and the cyclic tripartite orientation.
    E = {(i, j) for i, j in _wc(range(9), 2) if i // 3 != j // 3}
    rows = [set(_wc(t, 2)) for t in _wc(range(9), 3) if set(_wc(t, 2)) <= E]
    P = [set(_wc((i, j+3, (i+j) % 3+6), 2)) for i in range(3) for j in range(3)]
    assert len(rows) == 27 and len(E) == 27 and set.union(*P) == E
    assert all(any(i < 3 <= j < 6 for i, j in r) for r in rows)
    # McGee link product, with neighbors in increasing order.
    F = sorted({tuple(sorted((i, (i+j) % 24))) for i in range(24)
                for j in (1, (12, 7, -7)[i % 3])})
    assert len(F) == 36
    L = set()
    G = set(F)
    for i in range(24):
        a, b, c = [j for j, e in enumerate(F) if i in e]
        for x, y in ((a, b), (b, c)):
            L.add((x, y))
            G.add(tuple(sorted(set(F[x]) ^ set(F[y]))))
    assert len(G) == 84 and not any(set(_wc(t, 2)) <= G for t in _wc(range(24), 4))
    rows = [set(_wc(t, 2)) for t in _wc(range(24), 3) if set(_wc(t, 2)) <= G]
    assert len(rows) == len(L) == 48
    assert {tuple(sorted(F.index(e) for e in r if e in F)) for r in rows} == L
    def partition(parts):
        assert sorted(j for part in parts for j in part) == list(range(36))
        for part in parts:
            assert all(tuple(sorted(e)) in L for e in zip(part, part[1:]+part[:1]))
    partition([(0,1), (2,29), (35,34), (12,11), (3,4), (5,6), (7,8), (9,10),
               (13,14), (15,16), (17,18), (19,33), (20,21), (22,23), (24,25),
               (26,27), (28,30), (31,32)])
    partition([(0,1,22,23,24,16,15,4,3), (5,6,31,30,28,27,26,8,7),
               (2,29), (14,13), (17,18), (19,33), (21,20), (10,9), (11,12),
               (25,32), (34,35)])
    C = {1,3,6,7,10,11,14,15,18,21,22,24,26,28,29,31,32,33,34}
    assert len(C) == 19 and all(C & set(e) for e in L)


def _w_paley():
    # Arc labels (start, step), triangle labels (center, repeated step) for QR11.
    for p in (7, 19, 31, 43):
        S = sorted({i*i % p for i in range(1, p)})
        r = next(a for a in S if (a*a + a + 1) % p == 0)
        starts = [a for a in S if a == min(a, a*r % p, a*r*r % p)]
        P = [{(x, a), ((x+a) % p, a*r % p), ((x+a+a*r) % p, a*r*r % p)}
             for a in starts for x in range(p)]
        assert 3 * len(P) == p * len(S)
        assert set.union(*P) == {(x, a) for x in range(p) for a in S}
        if p == 7:
            assert all(1 in (i, j, k) for i in S for j in S for k in S
                       if (i+j+k) % p == 0)
    S = [1, 3, 4, 5, 9]
    assert S == sorted({x*x % 11 for x in range(1, 11)})
    T = [(x, d) for x in range(11) for d in S]
    H = [{T.index(pair) for pair in (((x-d) % 11, d), (x, d), ((x+d) % 11, -2*d % 11))}
         for x, d in T]
    assert all(len({a, b, c}) == 2 for a in S for b in S for c in S if (a+b+c) % 11 == 0)
    assert len(set(map(frozenset, H))) == 55
    assert all(sum(a in h for h in H) == 3 for a in range(55))
    seed = [10,2,2,4,4, -5,-3,1,1,-5, 5,4,-2,3,1, -4,1,4,-1,0, 1,-1,-3,0,3,
            -2,-2,-1,-5,-1, -2,-2,-1,-5,-1, 1,-1,-3,0,3, -4,1,4,-1,0,
            5,4,-2,3,1, -5,-3,1,1,-5]
    P = [[seed[T.index(((y-x)*pow(d, -1, 11) % 11, e*pow(d, -1, 11) % 11))]
          for y, e in T] for x, d in T]
    assert min(seed) == -5 and len(seed) == 55
    assert all(sum(r) == 0 and min(r) == -5 for r in P)
    for i in range(55):
        assert P[i][i] == 10
        for j in range(55):
            assert P[i][j] == P[j][i]
            assert i == j or not H[i] & H[j] or P[i][j] == -5
            assert sum(x*y for x, y in zip(P[i], P[j])) == 55 * P[i][j]
    pack = [0,1,2,3,4,10,6,7,8,11,24,13,20,31,17,39,44]
    assert len(pack) == 17 and len(set.union(*(H[i] for i in pack))) == 51
    cover = {0,1,2,3,4,6,7,8,9,10,11,12,13,36,40,20,23,39,16,44}
    assert len(cover) == 20 and all(cover & h for h in H)
    by_arc = [sum(1 << i for i, h in enumerate(H) if j in h) for j in range(55)]
    def hits(mask, k):
        if not mask:
            return True
        if mask.bit_count() > 3*k:
            return False
        i = (mask & -mask).bit_length()-1
        return any(hits(mask & ~by_arc[j], k-1) for j in H[i])
    assert not hits((1 << 55)-1, 19)
    print("Host witnesses: W5, I(5,2), K333, McGee (18,19), Paley, QR11 (17,55/3,20)")


def _w_h10():
    H = [{0,7,10}, {0,1,11}, {4,6,9}, {2,9,10}, {2,8,11}, {0,5,6},
         {6,8,12}, {2,3,13}, {3,7,12}, {1,3,4}]
    outer = [0,3,2,9,1,4,6,8]
    for i, a in enumerate(outer):
        assert all(bool(H[a] & H[b]) == ((j-i) % 8 in (0,1,4,7))
                   for j, b in enumerate(outer))
        assert all(bool(H[a] & H[b]) == (i % 2 == j) for j, b in enumerate((5,7)))
    assert not H[5] & H[7]
    assert all(sum(j in H[i] for i in outer) <= 2 for j in range(14))
    assert all(h & {0,2,3,6} for h in H)
    assert len(H[0] | H[2] | H[4]) == 9

    def embeds(cols, remaining):
        if not remaining:
            return True
        i = max(remaining, key=lambda j: len(H[j] & cols.keys()))
        k = min(H[i] & cols.keys())
        u, v = tuple(cols[k])
        a, b = sorted(H[i] - {k})
        top = 1 + max(set.union(*cols.values()))
        for z in range(top+1):
            if z in (u, v):
                continue
            for x, y in ((u, v), (v, u)):
                ext = {a: {x, z}, b: {y, z}}
                if any(c in cols and cols[c] != e for c, e in ext.items()):
                    continue
                new = cols | ext
                if len(set(map(frozenset, new.values()))) == len(new):
                    if embeds(new, remaining - {i}):
                        return True
        return False
    assert not embeds({0:{0,1}, 7:{1,2}, 10:{0,2}}, set(range(1,10)))

    # Ring Q[t,l]/(2t^2-1, l^2-(3+2t)l+4t), basis 1,t,l,t*l.
    def add(*vectors):
        return tuple(map(sum, zip(*vectors)))
    def scale(k, v):
        return tuple(k*a for a in v)
    def prod(u, v):
        def pair(a, b):
            return (a[0]*b[0] + _WF(a[1]*b[1], 2), a[0]*b[1] + a[1]*b[0])
        z = pair(u[2:], v[2:])
        lo = add(pair(u[:2], v[:2]), pair((0,-4), z))
        hi = add(pair(u[:2], v[2:]), pair(u[2:], v[:2]), pair((3,2), z))
        return lo + hi
    one, t, lam = (1,0,0,0), (0,1,0,0), (0,0,1,0)
    r, s = (1,1,0,0), (1,-1,0,0)
    assert scale(2, prod(t, t)) == one
    assert prod((-1,0,1,0), (-2,-2,1,0)) == scale(2, s)
    for prime in (False, True):
        if not prime:
            x = scale(4, r)
            v = scale(2, prod(s, s))
            h = w = scale(2, prod(s, r))
            val = (3,1,0,0)
        else:
            x = (-1,0,1,0)
            v = w = (-2,-2,1,0)
            h = s
            val = lam
        a, b = prod(x, r), prod(x, s)
        assert scale(2, prod(h, h)) == prod(b, w)
        if not prime:
            assert prod(a, v) == prod(b, w)
        else:
            assert add(prod(a, v), scale(-1, prod(b, w))) == scale(4, prod(t, s))
        assert add(scale(2, a), v, scale(4, h)) == prod(
            val, add(x, scale(_WF(1, 2), add(v, w))))
    print("Abstract H10: nonembedding and distinct exact algebraic theta values")


def check_witness():
    _w_lines()
    _w_simple()
    _w_paley()
    _w_h10()

def check_bt():
    """Cycle routing, exact graph certificates, and Schrijver matrices."""
    from collections import Counter
    from fractions import Fraction
    from itertools import combinations

    def build(base, d, lengths):
        n = len(base)
        owner = list(range(n))
        depth = [0] * n
        rows = [set() for _ in base]
        fibers = []
        for v in range(n):
            layers = [[v]]
            for t in range(1, lengths[v]):
                layer = list(range(len(rows), len(rows) + d))
                for x in layers[-1]:
                    rows[x].update(layer)
                layers.append(layer)
                rows.extend(set() for _ in layer)
                owner.extend([v] * d)
                depth.extend([t] * d)
            for x in layers[-1]:
                rows[x].update(base[v])
            fibers.append(layers)
        assert len(rows) == n + d * sum(t - 1 for t in lengths)
        assert all(len(r) >= d for r in rows)
        for x, row in enumerate(rows):
            v = owner[x]
            assert x not in row
            if depth[x] == lengths[v] - 1:
                assert row == base[v] and v not in row
            else:
                assert row == set(fibers[v][depth[x] + 1])
        return rows, fibers, depth

    def acyclic(rows, keep):
        work = set(keep)
        while work:
            sinks = {v for v in work if not rows[v].intersection(work)}
            if not sinks:
                return False
            work -= sinks
        return True

    def girth(rows):
        best = len(rows) + 1
        for start in range(len(rows)):
            seen = {start}
            layer = {start}
            for t in range(1, best):
                layer = {w for v in layer for w in rows[v]}
                if start in layer:
                    best = t
                    break
                layer -= seen
                if not layer:
                    break
                seen |= layer
        return best

    def psd(matrix):
        a = [[Fraction(x) for x in row] for row in matrix]
        assert a == [list(row) for row in zip(*a)]
        while a:
            v = a[0]
            p = v[0]
            assert p >= 0
            if not p:
                assert not any(v)
                a = [row[1:] for row in a[1:]]
            else:
                a = [[row[j] - Fraction(row[0] * v[j], p)
                      for j in range(1, len(v))] for row in a[1:]]

    def cycles(rows):
        result = []
        for s in range(len(rows)):
            def search(path):
                for w in rows[path[-1]]:
                    if w == s:
                        result.append(path)
                    elif w > s and w not in path:
                        search(path + (w,))
            search((s,))
        return result

    # Exhaust all cycles and all conflicts of a nonuniform lift.
    base = [{1, 2}, {0, 2}, {0, 1}]
    lengths = [1, 2, 3]
    rows, _, _ = build(base, 2, lengths)
    lifted = cycles(rows)
    project = {c: tuple(x for x in c if x < 3) for c in lifted}
    assert Counter(project.values()) == {
        c: 2 ** sum(lengths[v] - 1 for v in c) for c in cycles(base)}
    assert all(len(c) == sum(lengths[v] for v in project[c]) for c in lifted)
    for c, e in combinations(lifted, 2):
        assert set(c).isdisjoint(e) == set(project[c]).isdisjoint(project[e])

    for n in (4, 5, 7):
        d = n - 1
        roots = set(range(n))
        base = [roots - {v} for v in range(n)]
        pairs = list(combinations(range(n), 2))
        m = len(pairs)
        scale = m * (n - 3)
        # Verify scaled PSD by exact Schur complements, independently of the spectrum.
        matrix = [[(n - 3 if e == f else int(set(e).isdisjoint(f)))
                   for f in pairs] for e in pairs]
        psd(matrix)
        assert sum(matrix[i][i] for i in range(m)) == scale
        assert Fraction(sum(map(sum, matrix)), scale) == Fraction(n, 2)
        for g in (3, 4, 5, 8):
            lengths = [g // 2] + [(g + 1) // 2] * d
            rows, fibers, depth = build(base, d, lengths)
            assert all(len(r) == d for r in rows)
            assert all(x not in rows[y] for x, r in enumerate(rows) for y in r)
            if g % 2 == 0:
                assert all((depth[x] - depth[y]) % 2 for x, r in enumerate(rows) for y in r)
            assert girth(rows) == g
            private = set(range(n, len(rows)))
            assert all(acyclic(rows, private | {v}) for v in roots)
            representatives = {}
            for e in pairs:
                path = [layer[0] for v in e for layer in fibers[v]]
                assert len(set(path)) == len(path)
                assert all(y in rows[x] for x, y in zip(path, path[1:] + path[:1]))
                representatives[e] = set(path)
            for e, f in combinations(pairs, 2):
                assert representatives[e].isdisjoint(representatives[f]) == set(e).isdisjoint(f)
            packing = [representatives[i, i + 1] for i in range(0, n - 1, 2)]
            assert len(packing) == n // 2
            assert all(a.isdisjoint(b) for a, b in combinations(packing, 2))
            loads = Counter(x for c in representatives.values() for x in c)
            assert max(loads.values()) == d and Fraction(m, d) == Fraction(n, 2)
            price = [int(x in roots) for x in range(len(rows))]
            assert sum(price) == n and all(sum(price[x] for x in c) == 2
                                            for c in representatives.values())
            assert sum(z * (1 - z) for z in price) == 0
            y = [Fraction(z * (4 + z), 5) for z in price]
            stop = [(1 - z) * (1 + Fraction(z, 2)) for z in price]
            assert sum(y) == n
            assert sum(a * b for a, b in zip(y, stop)) == 0
            assert sum(a * a * b for a, b in zip(y, stop)) == 0

    for parts in ((2, 2, 2, 3, 3), (1, 2, 2, 2, 2, 2)):
        assert sum(a * b for a, b in combinations(parts, 2)) == 7 * sum(parts) - 27
    assert 7 * 6 - 15 == 27 and 3 * (1 + 7 * 6) == 129
    assert 4 * 15 + 6 == 3 * 22
    print("BT PASS | routed K4,K5,K7 | girths 3,4,5,8 | exact cycle SDP, LP and prices")

def check_rigidity():
    """Recompute degree-equality cases on every small out-regular digraph."""
    from itertools import combinations, product

    def has_cycle(rows, mask):
        while mask:
            nxt = sum(1 << i for i, row in enumerate(rows)
                      if mask & (1 << i) and row & mask)
            if nxt == mask:
                return True
            mask = nxt
        return False

    def root_paths(rows, W):
        support = {v for v in range(len(rows)) if (1 << v) & W}
        paths = []
        for v in support:
            p = [v]
            while rows[p[-1]] & ~W:
                x = rows[p[-1]] & ~W
                x = (x & -x).bit_length() - 1
                assert x not in p
                p.append(x)
            assert rows[p[-1]] == W ^ (1 << v)
            paths.append(set(p))
        assert all(u.isdisjoint(v) for u, v in combinations(paths, 2))

    count = tight = 0
    for n in range(3, 6):
        for d in range(2, n):
            masks = range(1 << n)
            candidates = [z for z in product(range(4), repeat=n)
                          if sum(z) == 3 * (d + 1)]
            legal = []
            for mask in masks:
                legal.append(sum(1 << i for i, z in enumerate(candidates)
                                 if sum(z[v] for v in range(n) if mask & (1 << v)) >= 6))
            choices = [[mask for mask in masks if not mask & (1 << v)
                        and mask.bit_count() == d] for v in range(n)]
            for rows in product(*choices):
                count += 1
                possible = (1 << len(candidates)) - 1
                for mask in masks:
                    if mask.bit_count() >= 2 and has_cycle(rows, mask):
                        possible &= legal[mask]
                        if not possible:
                            break
                if possible:
                    tight += 1
                    assert possible.bit_count() == 1
                    z = candidates[possible.bit_length() - 1]
                    assert set(z) <= {0, 3}
                    W = sum(1 << i for i in range(n) if z[i])
                    root_paths(rows, W)
    assert (count, tight) == (8884, 1739)
    print("BT equality PASS | 8884 out-regular digraphs, 1739 feasible third-grid prices")


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    check_css()
    check_exchanges()
    check_second_round()
    check_small_hosts()
    check_witness()
    check_closures()
    check_bt()
    check_rigidity()
    check_price_bounds()


if __name__ == "__main__":
    main()
