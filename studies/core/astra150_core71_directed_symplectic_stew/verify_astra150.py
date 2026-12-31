#!/usr/bin/env python3
"""Astra 150. Exact finite replays and adversarial controls. No proof by sampling."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from math import gcd
from random import Random


SEED = 150071
RNG = Random(SEED)


def join(sets):
    return set().union(*sets)


def vertices(d):
    return set(range(len(d)))


def edges(d):
    return {(u, v) for u, row in enumerate(d) for v in row}


def induced_edges(d, s):
    return {(u, v) for u in s for v in d[u] & s}


def incoming(d):
    ans = [set() for _ in d]
    for u, v in edges(d):
        ans[v].add(u)
    return ans


def oriented(d):
    return all(u != v and u not in d[v] for u, v in edges(d))


def acyclic(d, s):
    s = set(s)
    while s:
        sinks = {x for x in s if not d[x] & s}
        if not sinks:
            return False
        s -= sinks
    return True


def reach(d, start, allowed):
    seen = {start}
    front = seen
    while front:
        front = (join(d[x] for x in front) & allowed) - seen
        seen |= front
    return seen


def strong(d, k):
    v = vertices(d)
    rev = incoming(d)
    for j in range(k):
        for cut in combinations(range(len(d)), j):
            rem = v - set(cut)
            if any(reach(h, min(rem), rem) != rem for h in (d, rev)):
                return False
    return True


def layers(d, v, q):
    seen = {v}
    front = seen
    out = []
    for _ in range(q):
        front = join(d[x] for x in front) - seen
        seen |= front
        out.append(front)
    return out


def girth(d):
    best = len(d) + 1
    for v in range(len(d)):
        seen = {v}
        front = seen
        for r in range(1, best):
            nxt = join(d[x] for x in front)
            if v in nxt:
                best = r
                break
            front = nxt - seen
            if not front:
                break
            seen |= front
    return best


def verify_packing(d, cycles):
    used = set()
    for c in cycles:
        assert len(c) >= 2 and len(set(c)) == len(c)
        assert not used.intersection(c)
        assert all(v in d[u] for u, v in zip(c, c[1:] + c[:1]))
        used.update(c)


def circ(n, steps):
    return [{(x + s) % n for s in steps} for x in range(n)]


def parents(d):
    rev = incoming(d)
    return {(x, y): rev[x] & rev[y] for x, y in edges(d)}


def high_data(d):
    assert oriented(d) and all(parents(d).values())
    f = {x for x in vertices(d) if len(d[x]) > 4}
    assert all(len(row) in (4, 5) for row in d)
    p = {e: ps for e, ps in parents(d).items() if ps <= f}
    counts = {}
    for s in subsets(f):
        counts[frozenset(s)] = sum(ps <= s for ps in p.values()) - 2 * len(s)
    return f, p, counts


def subsets(s):
    for k in range(len(s) + 1):
        for sub in combinations(sorted(s), k):
            yield set(sub)


def cascade(d, removed):
    p = parents(d)
    while True:
        nxt = removed | {(x, y) for (x, y), ps in p.items()
                         if all((z, x) in removed or (z, y) in removed for z in ps)}
        if nxt == removed:
            return removed
        removed = nxt


def prune_count(d):
    f = sorted(x for x in vertices(d) if len(d[x]) == 5)
    cnt = 0
    for lost in product(*(sorted(d[x]) for x in f)):
        sub = [row.copy() for row in d]
        for x, y in zip(f, lost):
            sub[x].remove(y)
        if all(parents(sub).values()):
            cnt += 1
    return cnt


def blocked():
    # The exceptional singleton is real and has the least possible order.
    codes = [110, 156, 432, 596, 225, 450, 900, 777, 523, 23]
    ten = [{i for i in range(10) if code >> i & 1} for code in codes]
    high, req, excess = high_data(ten)
    assert high == {0} and max(excess.values()) == 1
    assert req == {(2, 5): {0}, (5, 1): {0}, (3, 6): {0}}
    assert join(req) == ten[0] and prune_count(ten) == 0
    assert strong(ten, 3) and max(len(set.intersection(*r)) for r in combinations(ten, 3)) == 2
    verify_packing(ten, [(0, 1, 4), (2, 8, 9), (3, 6, 7)])
    print("Excess one: 10 points, one high, three private pairs, no pruning, 3 triangles")
    low = {0, 1, 2, 6, 7}
    d = circ(12, [2, 3, 4, 5, 11])
    for x in low:
        d[x].remove((x + 2) % 12)
    f, p, defects = high_data(d)
    assert vertices(d) - f == low and strong(d, 3)
    assert max(len(set.intersection(*r)) for r in combinations(d, 3)) == 2
    assert defects[frozenset({3})] == 2
    assert all(p[e] == {3} for e in [(2, 5), (2, 6), (2, 7), (5, 8)])
    assert p[4, 8] == p[8, 10] == {5} and p[8, 7] == {3, 4, 5}
    assert {(5, 8), (4, 8), (8, 10), (8, 7)} <= cascade(d, {(3, 8)})
    assert prune_count(d) == 0
    verify_packing(d, [(0, 11, 1), (2, 5, 9), (3, 6, 10)])
    print("Mixed obstruction: 3-strong, K33-free, 0 of 78125 prunings, 3 triangles")
    return d


def cayley():
    group = list(product(range(19), range(18)))
    num = {g: i for i, g in enumerate(group)}
    e = (0, 0)
    assert pow(11, 3, 19) == 1 and 11 % 19 != 1

    def mul(g, h):
        return ((g[0] + pow(11, g[1], 19) * h[0]) % 19, (g[1] + h[1]) % 18)

    s = [(17, 13), (2, 6), (1, 3), (2, 8), (0, 2), (0, 1), (14, 7)]
    label = {g: i for i, g in enumerate(s, 1)}
    table = {(label[a], label[b], label[mul(a, b)]) for a in s for b in s
             if mul(a, b) in label}
    assert table == {(1, 4, 3), (1, 7, 5), (2, 1, 6), (2, 5, 4),
                     (3, 3, 2), (6, 6, 5), (6, 7, 4), (7, 2, 1)}
    power = {e}
    for k, size in enumerate((7, 37, 123, 245, 326, 342), 1):
        power = {mul(g, h) for g in power for h in s}
        assert len(power) == size and (e in power) == (k == 6)
    d = [{num[mul(x, a)] for a in s} for x in group]
    assert oriented(d) and strong(d, 1) and girth(d) == 6
    inv = [next(x for x in group if mul(x, a) == e) for a in s]
    cycles = [tuple(num[mul(y, a)] for a in inv[:6]) for y in group]
    f = [num[mul(x, s[-1])] for x in group]
    p = parents(d)
    assert all(p.values())
    rev = incoming(d)
    for z, row in enumerate(d):
        assert len(row) == 7 and acyclic(d, row)
        assert not (row & rev[f[z]])
        assert p[z, f[z]] <= set(cycles[f[z]])
        assert len(p[z, f[z]]) == 2
        verify_packing(d, [cycles[z]])
        assert set(cycles[z]) <= rev[z]
        tree = {(x, y) for x, y in induced_edges(d, row) if f[x] != y}
        assert len(tree) == 6 and {y for _, y in tree} == row - {f[z]}
        for y in row - {f[z]}:
            c = cycles[y]
            assert p[z, y] == {c[c.index(z) - 1]}
            assert (c[(c.index(z) + 1) % len(c)], y) in tree
    verify_packing(d, [cycles[num[u, 0]] for u in range(19)])
    print("Semidirect Cayley: 342 vertices, all 342 selected trees, girth 6, 19-packing")
    return d


def masses(d, w, q):
    return [tuple(sum(w[x] for x in s) for s in layers(d, v, q)) for v in range(len(d))]


def blowup(d, sizes):
    parts = []
    off = 0
    for size in sizes:
        parts.append(set(range(off, off + size)))
        off += size
    return [join(parts[y] for y in d[x]) for x in range(len(d)) for _ in parts[x]]


def lane_test():
    count = 0
    for q, m in product(range(3, 10), range(3, 9)):
        t = q - 1
        d = [set() for _ in range(m * t)]
        w = [(m - 1) ** 2 if x % t != 1 else 1 for x in range(m * t)]
        for i in range(m):
            d[t*i] = {t*j + 1 for j in range(m) if j != i}
            for a in range(1, t):
                d[t*i+a] = {t*i + (a+1) % t}
        assert strong(d, 1) and girth(d) == 2*t
        rows = masses(d, w, q)
        assert max(Q(min(row[1:]), row[0]) for row in rows) == Q(1, m-1)
        assert all(any(row[j] >= row[0] for row in rows) for j in range(1, q))
        if (q, m) == (3, 3):
            assert rows[0] == (2, 8, 1) and rows[1] == (4, 2, 8)
            b = blowup(d, w)
            assert girth(b) == 4 and len(b) == 15
            assert set(masses(b, [1]*len(b), q)) == set(rows)
        count += 1
    print("Common-shell obstruction:", count, "weighted instances and a 15-point twin lift")


def ordered_test():
    triangle = circ(3, [1])
    reflexive = [row | {i} for i, row in enumerate(triangle)]
    for i in vertices(triangle):
        ends = {i}
        for _ in range(3):
            ends = join(reflexive[x] for x in ends)
        assert len(ends - {i}) == 2 < 3*len(triangle[i])
    for q in range(3, 16):
        n = q + 1
        colors = [{i, i+1} for i in range(q-1)] + [{q-2, q-1}, {0, 1}]
        rel = [[{i, (i+1) % n} if c in colors[i] else {i} for i in range(n)]
               for c in range(q)]
        w = [2**q - 1] + [2**(q-i) for i in range(1, n)]
        assert girth(circ(n, [1])) == n
        for i in range(n):
            ends = {i}
            for r in rel:
                ends = join(r[x] for x in ends)
            demand = sum(sum(w[x] for x in r[i] - {i}) for r in rel)
            assert ends - {i} == (set(range(i+1, n)) if i != q else set(range(q)))
            assert demand - sum(w[x] for x in ends - {i}) == 1
    print("Fixed-order products: q=3..15, every deficit exactly 1")


def strict_block():
    codes = [1580, 1585, 282, 354, 169, 960, 519, 1097, 1170, 1292, 116]
    d = [{i for i in range(11) if code >> i & 1} for code in codes]
    f, p, delta = high_data(d)
    assert f == {0, 1} and strong(d, 3)
    assert max(len(set.intersection(*r)) for r in combinations(d, 3)) == 2
    assert p == {(4, 0): {1}, (9, 3): {0}, (5, 9): f, (9, 10): f, (10, 5): f}
    assert sorted(delta.values()) == [-1, -1, 0, 1] and delta[frozenset(f)] == 1
    assert prune_count(d) == 3
    sub = [s.copy() for s in d]
    sub[0].remove(2)
    sub[1].remove(5)
    assert all(parents(sub).values()) and all(len(row) == 4 for row in sub)
    verify_packing(d, [(0, 2, 1), (3, 8, 4), (5, 9, 10)])
    pairs = list(map(frozenset, combinations(range(5), 2)))
    rigid = 0
    for c in pairs:
        for family in subsets(set(pairs) - {c}):
            if len(family) >= 3 and all(len(c | a | b) == 5 for a, b in combinations(family, 2)):
                assert family == set(map(frozenset, combinations(set(range(5)) - c, 2)))
                rigid += 1
    assert rigid == 10
    # Contracted top: all four possible retained subsets of {b,c}.
    # For each, the other two triangle edges can go one per row.
    a, b, c = 2, 3, 4
    tri = {(a, b), (a, c), (b, c)}
    for kept in subsets({b, c}):
        saved = {(a, i) for i in {b, c} - kept}
        if kept == {b, c}:
            saved.add((b, c))
        omitted = min(saved)
        targets = [{a, b, c, 5, 6}, {a, b, c, 7, 8}]
        for pairs in permutations(tri - {omitted}):
            for row, private, pair in zip(targets, [{5, 6}, {7, 8}], pairs):
                chosen = private | set(pair)
                assert chosen <= row and len(chosen) == 4
    print("Strict Hall block: defects -1,-1,+1; 3 valid trims; 10 rigid labeled patterns")
    return d


def rank(rows):
    basis = {}
    for v in rows:
        a = list(map(Q, v))
        for j, z in enumerate(a):
            if z == 0:
                continue
            if j not in basis:
                basis[j] = [Q(x, z) for x in a]
                break
            a = [x - z*y for x, y in zip(a, basis[j])]
    return len(basis)


def symplectic_check():
    # A matrix unit is a pair of indices. Form images first, then trace.
    f = [{(0, 1), (1, 2), (3, 1)}, {(2, 0), (0, 2), (2, 3), (3, 0)}]
    support = f[0] | f[1]
    rr = [(i, j) for i, j in product(range(4), repeat=2) if (j, i) not in support]
    assert set(rr) == {(i, i) for i in range(4)} | {(0, 1), (1, 2), (2, 3), (3, 0), (3, 1)}
    diag = {(i, i) for i in range(4)}
    blocks = {(i, i): (0, 1) for i in range(4)}
    blocks.update({(2, 0): (1, 0), (2, 3): (1, 1), (0, 2): (1, 1), (1, 2): (0, 0)})
    assert all(ij in f[p] | diag for ij, (p, _) in blocks.items())

    def measure(left, transpose):
        images = []
        for h, (a, b) in product(range(2), rr):
            units = [(2*h, a, b)]
            for (i, j), (p, k) in blocks.items():
                if k != h:
                    continue
                if transpose:
                    i, j = j, i
                if left and b == i:
                    units.append((2*p+1, a, j))
                if not left and j == a:
                    units.append((2*p+1, i, b))
            images.append(units)
        mat = [[sum(1-2*(c % 2) for c, i, j in x for d, k, l in y
                    if d == (c ^ 1) and i == l and j == k)
                for y in images] for x in images]
        assert all(mat[i][j] == -mat[j][i] for i, j in product(range(len(mat)), repeat=2))
        return rank(mat)

    assert (measure(True, False), measure(False, False)) == (16, 14)
    rr = [(j, i) for i, j in rr]
    assert (measure(True, True), measure(False, True)) == (14, 16)
    print("Trace pullbacks: exact ranks (16,14), transposed (14,16)")


def jet_test():
    for q, d in product(range(3, 9), range(1, 6)):
        r = q-1
        n = q*d+1
        graph = circ(n, range(1, d+1))
        assert girth(graph) == q+1 and set(masses(graph, [1]*n, q)) == {(d,)*q}
        w = [1 + int(i < 2) for i in range(n)]
        load = [w[i] + q*sum(w[j] for j in graph[i]) - sum(w) for i in range(n)]
        assert sum(load) == 0 and sum(x*y for x, y in zip(load, w)) == q-2
        shifts = [[None]*(2*r) for _ in range(r)]
        for a in range(r-1):
            shifts[a][2*(a+1)] = 0
        shifts[0][1] = d
        shifts[-1][0] = r*d
        shifts[-1][2] = shifts[-1][3] = 0
        for j in range(2, r):
            shifts[-1][2*j+1] = j*d

        def form(inputs, outputs):
            return [[(1-2*(c % 2))*int(shifts[a][c ^ 1] == j-k)
                     for a, j in outputs] for c, k in inputs]

        first = [(c, k) for c in range(2*r) if c % 2 or c <= 2
                 for k in range(1 + d*int(c != 2))]
        out = [(a, j) for a in range(r) for j in range(1+d*(a+2))]
        assert rank(form(first, out)) == len(first) == (r+1)*(d+1)+1
        cols = [(a, j) for a, j in out if j]
        var = [(c, k) for c in range(2*r)
               for k in range(1, 1+d*(1+(c//2 if c % 2 else 0)))]
        assert rank(form(var, cols)) == len(cols) == len(var)
    print("Interval systems: q=3..8, d=1..5, Phi bijective, first solution forced zero")


def hall_row(a, b, w, i):
    # Integer-weight Hall by augmenting paths.
    copies = [(j, k) for j in range(len(w)) for k in range(w[j])]
    neigh = []
    for left, right in [(a, b), (b, a)]:
        for x in sorted(left[i] - {i}):
            neigh.extend([[k for k, (v, _) in enumerate(copies) if v in right[x]]] * w[x])
    owner = {}

    def insert(u, seen):
        for k in neigh[u]:
            if k in seen:
                continue
            seen.add(k)
            if k not in owner or insert(owner[k], seen):
                owner[k] = u
                return True
        return False

    return all(insert(u, set()) for u in range(len(neigh)))


def controls(small, mixed, large):
    sharp = [set(range(5+5*i, 10+5*i)) for i in range(5)]
    for i in range(5, 30):
        sharp.append((set(range(5)) - {(i-5)//5}) | ({i+1} if i % 5 != 4 else set()))
    bases = set(range(5))
    assert oriented(sharp) and girth(sharp) == 4
    assert {i for i, row in enumerate(sharp) if len(row) == 4} == {9, 14, 19, 24, 29}
    assert all(acyclic(sharp, incoming(sharp)[v]) for v in range(9, 30, 5))
    assert all(acyclic(sharp, vertices(sharp) - (bases - {b})) for b in bases)
    verify_packing(sharp, [(0, 5, 1, 10), (2, 15, 3, 20)])
    fractional = [(i, 5+5*i, j, 5+5*j) for i, j in combinations(range(5), 2)]
    for cycle in fractional:
        verify_packing(sharp, [cycle])
    assert all(sum(Q(1, 4) for cycle in fractional if v in cycle) <= 1
               for v in vertices(sharp))
    assert Q(len(fractional), 4) == Q(len(bases), 2)
    k5 = [set(range(5)) - {i} for i in range(5)]
    assert all(not acyclic(k5, row) and not (row - k5[x]) for x, row in enumerate(incoming(k5)))
    verify_packing(k5, [(0, 1), (2, 3)])
    assert len(k5) < 3*girth(k5)
    assert all(sum(Q(1, 4) for pair in combinations(range(5), 2) if i in pair) == 1
               for i in range(5))
    assert Q(10, 4) == 5*Q(1, 2)
    qr7, qr11 = [circ(p, {i*i % p for i in range(1, p)}) for p in (7, 11)]
    for d, deg in [(qr7, 3), (qr11, 5)]:
        assert oriented(d) and all(parents(d).values())
        assert set(masses(d, [1]*len(d), 2)) == {(deg, deg)}
        assert all(not acyclic(d, row) for row in incoming(d))
        assert max(len(set.intersection(*r)) for r in combinations(d, 3)) < 3
    verify_packing(qr7, [(0, 1, 3), (2, 4, 5)])
    assert len(qr7) < 3*girth(qr7)
    assert all(len(v) == 2 for v in parents(qr11).values())
    c4 = circ(4, {1})
    skew = blowup(c4, [1, 2, 4, 8])
    flat = blowup(c4, [3]*4)
    assert girth(skew) == girth(flat) == 4
    assert all(row == (3, 3, 3) for row in masses(flat, [1]*12, 3))
    d = circ(7, {1, 2})
    assert all((join(d[x] for x in d[i]) & d[i]) == {(i+2) % 7} for i in range(7))
    assert all(not (incoming(d)[i] & join(d[x] for x in d[i])) for i in range(7))
    assert set(masses(d, [1]*7, 3)) == {(2, 2, 2)}
    assert max(len(row & large[0]) for row in large[1:]) == 2
    graphs = [small, mixed, large, sharp, qr7, qr11, c4, skew, flat, d,
              circ(15, {1, 2, 4, 8}), circ(95, {1, 2, 4, 8, 16, 32, 64})]
    assert girth(graphs[-1]) == 6 and not acyclic(graphs[-1], graphs[-1][0])
    checks = 0
    for graph in graphs:
        assert oriented(graph)
        rev = incoming(graph)
        for w in ([1]*len(graph), [RNG.randrange(1, 5) for _ in graph]):
            for b in range(1, min(4, girth(graph)-1)):
                balls = [layers(graph, i, b+1) for i in range(len(graph))]
                one = [row | {i} for i, row in enumerate(graph)]
                many = [join(bs[:b]) | {i} for i, bs in enumerate(balls)]
                assert any(hall_row(one, many, w, i) for i in range(len(graph)))
                wt = lambda s: sum(w[x] for x in s)
                assert any(wt(bs[b]) >= wt(bs[0]) for bs in balls)
                assert any(wt(bs[b]) >= wt(rev[i]) for i, bs in enumerate(balls))
                checks += 1
    print("Controls: K5 bidirected, sharpOriented30, QR7/11, fibers, circulants;",
          checks, "weighted Hall and forward/backward shell checks")


def has_three(sets):
    masks = sorted(set(sets))
    for i, x in enumerate(masks):
        rest = [y for y in masks[i+1:] if not x & y]
        if any(not y & z for y, z in combinations(rest, 2)):
            return True
    return False


def sixes(d, domain):
    found = set()

    def visit(start, x, used):
        if len(used) == 6:
            if start in d[x]:
                found.add(sum(1 << y for y in used))
            return
        for y in d[x] & domain - used:
            if y > start:
                visit(start, y, used | {y})

    for x in domain:
        visit(x, x, {x})
    return found


def three_shifts(n, *parts):
    bad = {(i-j) % n for p in parts for i in p for j in p}
    ok = set(range(n)) - bad
    return any((a-b) % n in ok for a, b in combinations(ok, 2))


def return_by(n, steps, k):
    r = {0}
    for _ in range(k):
        r = {(i+s) % n for i in r for s in steps}
        if 0 in r:
            return True
    return False


def internal_steps(n):
    return [s for s in range(2, n) if not return_by(n, (1, s), 5)]


def one_orbit():
    for n in range(6, 63):
        options = internal_steps(n)
        for first in combinations_with_replacement(options, 4):
            last = (-1-sum(first)) % n
            if last < first[-1] or last not in options:
                continue
            seq = first + (last,)
            sel = set(seq)
            steps = sel | {1}
            if return_by(n, steps, 5) or return_by(n, sel, 6):
                continue
            if any((1-s) % n in steps for s in steps):
                continue
            if any(sum((a+s) % n in steps for a in steps) > 1 for s in sel):
                continue
            win = {sum(seq[:k]) % n for k in range(6)}
            if three_shifts(n, win):
                continue
            windows = [sum(1 << ((start + sum(w[:k])) % n) for k in range(6))
                       for w in set(permutations(seq)) for start in range(n)]
            if not has_three(windows):
                yield n, seq


@lru_cache(None)
def single_ring(n):
    # One ring in a two-orbit system cannot itself have a disjoint pair.
    ok = []
    for s in internal_steps(n):
        if gcd(s, n) != 1 or 6*s % n == 0:
            continue
        for k in range(1, n):
            u = k*s % n
            if k+n-u > n//2:
                continue
            walk = {j*s % n for j in range(k)} | set(range(u, n))
            if len({(i-j) % n for i in walk for j in walk}) < n:
                break
        else:
            ok.append(s)
    return ok


def templates(h):
    possible = {s % h for a in range(1, 7) for s in single_ring(a*h)}
    for c in sorted(possible):
        if not three_shifts(h, [0, c, 2*c, 3*c], [0, 1]):
            yield c, None, (0,), ((-1-3*c) % h,)
        for d in sorted(possible):
            if not three_shifts(h, [0, c, 2*c], [0, d, d+1]):
                yield c, d, (0,), ((-1-2*c-d) % h,)
        for b, e in product(range(h), repeat=2):
            if not three_shifts(h, [0, c, c+b], [0, b+e, b+e+1]):
                yield c, None, (0, e), (b, (-1-c-b-e) % h)


def cross_return(h, c, d, xy, yx, selected):
    # A closed mixed word consists of internal steps and paired crossings.
    internal = {c}
    if d is not None:
        internal.add(d)
    if not selected:
        internal.add(1)
    pairs = {(i+j) % h for i in xy for j in yx}
    budget = 6 if selected else 5
    r = [{0}] + [set() for _ in range(budget)]
    for k in range(budget-1):
        if any((-u) % h in pairs for u in r[k]):
            return True
        r[k+1].update((u+s) % h for u in r[k] for s in internal)
        r[k+2].update((u+s) % h for u in r[k] for s in pairs)
    return False


def rings(h, c, d, xy, yx, m, n):
    out = []
    for i in range(m):
        out.append({(i+1) % m, (i+c) % m} |
                   {m+j for j in range(n) if (j-i) % h in xy})
    for j in range(n):
        near = {1} if d is None else {1, d}
        out.append({m+(j+s) % n for s in near} |
                   {i for i in range(m) if (i-j) % h in yx})
    return out


def two_orbits():
    for h in range(5, 31):
        for c, d, xy, yx in templates(h):
            if any(cross_return(h, c, d, xy, yx, sel) for sel in (False, True)):
                continue
            if c and d != 0:
                quotient = rings(h, c, d, xy, yx, h, h)
                mask = (1 << h)-1
                if has_three(z for z in sixes(quotient, vertices(quotient))
                             if z & mask and z & ~mask):
                    continue
            for a, b in product(range(1, 7), repeat=2):
                if gcd(a, b) != 1 or b*len(set(xy))+2 > 7 or a*len(set(yx))+1+int(d is not None) > 7:
                    continue
                m, n = a*h, b*h
                for u in single_ring(m):
                    if u % h != c:
                        continue
                    for v in ([None] if d is None else single_ring(n)):
                        if v is not None and v % h != d:
                            continue
                        g = rings(h, u, v, xy, yx, m, n)
                        p = parents(g)
                        if any(len(p[x, y]) > 1 for x in (0, m) for y in g[x] - {x+1}):
                            continue
                        if not has_three(sixes(g, vertices(g))):
                            yield h, u, v, xy, yx, m, n


def source_test(d, f, reps):
    # Allow every extra arc separately consistent with girth and no bypass.
    v = vertices(d)
    balls = [join(layers(d, x, 4)) for x in range(len(d))]
    allowed = [{y for y in v - {x} if x not in balls[y] and f[x] not in d[y]
                and all(y != f[z] for z in v if x in d[z])} for x in range(len(d))]
    assert all(row <= allowed[i] for i, row in enumerate(d))
    for w in reps:
        far = v - {w} - join(layers(d, w, 3))
        assert not sixes(allowed, far)


def rotation():
    out = list(one_orbit())
    assert out == [(11, (2,)*5), (12, (7,)*5), (16, (3,)*5), (17, (10,)*5),
                   (19, (2, 4, 4, 4, 4))]
    for n, seq in out:
        d = circ(n, set(seq) | {1})
        cyc = sixes(d, vertices(d))
        assert any(not a & b for a, b in combinations(cyc, 2)) == (n != 11)
        if n != 11:
            source_test(d, [(i+1) % n for i in range(n)], [0])
        else:
            for i in vertices(d):
                assert len(vertices(d) - {i} - join(layers(d, i, 3))) == 4
                assert not acyclic(d, vertices(d) - {i})
                for j in vertices(d) - {i}:
                    if (j-i) % n not in {1, n-1}:
                        assert not acyclic(d, vertices(d) - {i, j})
    candidates = list(two_orbits())
    assert sorted(candidates) == sorted([(11, 2, None, (0,), (4,), 11, 11),
                                         (11, 2, None, (0, 0), (4, 4), 11, 11),
                                         (13, 2, 7, (0,), (1,), 13, 13)])
    for rec in candidates:
        d = rings(*rec)
        m = rec[-1]
        f = [(i+1) % m + (i//m)*m for i in range(2*m)]
        if m == 13:
            assert m in d[0] and f[0] in d[m]
        else:
            source_test(d, f, [0, m])
    print("Rotation: five one-orbit and three two-orbit records; only C11(1,2) survives")


if __name__ == "__main__":
    print("SEED =", SEED)
    controls(strict_block(), blocked(), cayley())
    lane_test()
    ordered_test()
    symplectic_check()
    jet_test()
    rotation()
