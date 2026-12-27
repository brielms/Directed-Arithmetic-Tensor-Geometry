"""Astra 118. Exact replay using adjacency bit sets and rational arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def pack(items):
    out = 0
    for i in items:
        out |= 1 << i
    return out


def graph(n, edges):
    g = [0] * n
    for i, j in edges:
        g[i] |= 1 << j
    return tuple(g)


def cyclic(n, jumps):
    jumps = tuple(jumps)
    return graph(n, ((i, (i + a) % n) for i in range(n) for a in jumps))


def interval(q, d):
    return cyclic(q * d + 1, range(1, d + 1))


def rev(g):
    return graph(len(g), ((j, i) for i, row in enumerate(g) for j in bits(row)))


def full(g):
    return (1 << len(g)) - 1


def closed(g):
    return tuple(row | (1 << v) for v, row in enumerate(g))


def image(g, s):
    out = 0
    for i in bits(s):
        out |= g[i]
    return out


def balls(g, q):
    r = tuple(1 << i for i in range(len(g)))
    for _ in range(q):
        r = tuple(row | image(g, row) for row in r)
    return r


def free(g, q):
    return all(not (s & b) for s, b in zip(rev(g), balls(g, q - 1)))


def strong(g):
    for h in (g, rev(g)):
        s = 1
        while True:
            nxt = s | image(h, s)
            if s == nxt:
                break
            s = nxt
        if s != full(g):
            return False
    return True


def saturated(g, q):
    return free(g, q) and all((a | b) == full(g)
                             for a, b in zip(g, balls(rev(g), q - 1)))


def mass(w, s):
    return sum(w[i] for i in bits(s))


def layers(g, s, q):
    for _ in range(q):
        extra = image(g, s) & ~s
        yield extra
        s |= extra


def residual(g, h):
    ch = closed(h)
    rows = []
    for i, parents in enumerate(closed(rev(g))):
        row = full(g)
        for v in bits(parents):
            row &= ch[v]
        assert row & (1 << i)
        rows.append(row)
    return tuple(rows)


def step(g, h):
    return tuple((s | image(g, s)) ^ (1 << i) for i, s in enumerate(residual(g, h)))


def check_extension(g, h, q):
    assert free(g, q) and free(h, q)
    assert all(a & ~b == 0 for a, b in zip(g, h))
    h1 = step(g, h)
    assert free(h1, q) and all(a & ~b == 0 for a, b in zip(g, h1))
    return h1


def sizes(g, r, q, w):
    return [tuple(mass(w, s) for s in layers(g, row, q)) for row in r]


def groups(lengths):
    out = []
    start = 0
    for d in lengths:
        out.append(((1 << d) - 1) << start)
        start += d
    return tuple(out)


def substitute(g, fibres):
    parts = groups(map(len, fibres))
    rows = []
    for i, h in enumerate(fibres):
        outer = image(parts, g[i])
        offset = (parts[i] & -parts[i]).bit_length() - 1
        rows.extend(outer | (s << offset) for s in h)
    return tuple(rows)


def transitive(n):
    return tuple((1 << n) - (2 << i) for i in range(n))


def six():
    g = graph(6, [(0, 1), (1, 5), (2, 0), (2, 3), (3, 1), (4, 2), (5, 2), (5, 4)])
    h = graph(6, [(0, 1), (0, 3), (1, 5), (2, 0), (2, 3), (3, 1),
                  (4, 0), (4, 2), (4, 3), (5, 2), (5, 4)])
    return g, h


def twenty_five():
    edges = ([(0, i) for i in range(1, 5)] + [(1, 2), (1, 3), (2, 4), (3, 4)]
             + [(4, j) for j in range(5, 9)] + [(i, j) for i in (2, 3) for j in range(5, 8)]
             + [(1, 5), (1, 6), (5, 6), (5, 7), (6, 7), (7, 8), (8, 1)]
             + [(i, j) for i in range(5, 9) for j in range(9, 12)]
             + [(12 + i, 12 + (i + j) % 13) for i in range(13) for j in range(1, 5)]
             + [(i, j) for i in range(9, 12) for j in range(12, 16)] + [(12, 0)])
    return graph(25, edges)


def backgrounds():
    g, h = six()
    assert check_extension(g, h, 3) == h and saturated(h, 3) and strong(g)
    for k in (1, 2, 11, 1000):
        w = [k, k, 1, k, 1, 1]
        b = sizes(g, residual(g, h), 3, w)
        a = tuple(sum(w[i] * row[t] for i, row in enumerate(b)) for t in range(3))
        assert a == (2 * k * k + 5 * k + 2, 8 * k, 2 * k * k + 5 * k + 2)
        assert any(v + z >= 2 * u for u, v, z in b)
    d = twenty_five()
    assert free(d, 3) and strong(d) and min(map(int.bit_count, d)) == 4
    assert tuple(s.bit_count() for s in layers(d, 1, 3)) == (4, 4, 3)
    assert d[8] & 2
    for m in (4, 7, 12, 29):
        n = 2 * m + 1
        y = [max(0, m - i) for i in range(1, n)]
        assert sum(y) * 2 == m * (m - 1)
        assert sum(v > 0 for v in y) == m - 1
        for i, j in product(range(n), repeat=2):
            assert i + j >= (i + j) % n
    print("B1 witnesses, odd-cycle distance and strict support counts passed")


def residual_strike():
    counts = Counter()
    for q in range(3, 10):
        for d, t in ((1, 1), (1, 5), (2, 3), (3, 2), (5, 5)):
            n = q * (t * (d + 2) + d) + 1
            starts = [j * (d + 2) for j in range(t + 1)]
            s = {i + a for i in starts for a in range(d + 1)}
            g, h = cyclic(n, range(1, d + 1)), cyclic(n, s - {0})
            assert check_extension(g, h, q) == h and strong(g)
            assert not saturated(h, q)
            r = residual(g, h)
            assert r == cyclic(n, starts)
            expected = ((t + 1) * d, t + d) + (d,) * (q - 2)
            assert all(row == expected for row in sizes(g, r, q, [1] * n))
            assert sum(expected[1:]) < (q - 1) * expected[0]
            counts["sparse"] += 1
        n = 7 * (q - 1) + 2
        g = cyclic(n, [1])
        h0, h = cyclic(n, [1, 3, 4, 7]), cyclic(n, [1, 3, 4])
        sums = {0}
        for k in range(1, q):
            sums = {a + b for a in sums for b in (0, 3, 4, 6, 7)}
            if k >= 2:
                assert sums == set(range(7 * k + 1)) - {1, 2, 5}
        assert saturated(h0, q) and not saturated(h, q)
        assert check_extension(g, h0, q) == h == check_extension(g, h, q)
        assert residual(g, h0) == residual(g, h) == cyclic(n, [0, 3])
        for lens in ([1] * n, [4 + (i % 3 == 0) for i in range(n)]):
            a = substitute(g, [(0,) * j for j in lens])
            b, c = (substitute(base, [transitive(j) for j in lens]) for base in (h0, h))
            assert strong(a) and saturated(b, q) and not saturated(c, q)
            assert check_extension(a, b, q) == c == check_extension(a, c, q)
            r = residual(a, c)
            assert r == residual(a, b)
            blocks = groups(lens)
            for i, block in enumerate(blocks):
                for v in bits(block):
                    assert r[v] == (block & -(1 << v)) | blocks[(i + 3) % n]
                    expected = [blocks[(i + j) % n] | blocks[(i + j + 3) % n] for j in (1, 2)]
                    expected += [blocks[(i + j + 3) % n] for j in range(3, q + 1)]
                    assert list(layers(a, r[v], q)) == expected
                    assert sum(map(int.bit_count, expected[1:])) < (q - 1) * expected[0].bit_count()
            counts["maximal seed"] += 1
    print("Universal residual extraction refuted", dict(counts))


def check_guard(g, h, q, d):
    n = len(g)
    assert all(g[i] == pack((i + a) % n for a in range(1, d + 1)) for i in range(n))
    assert saturated(h, q) and step(g, h) == h
    if d != 1:
        assert h == cyclic(n, bits(h[0]))
    r = residual(g, h)
    a = closed(h)
    ends = [{v for v in bits(row) if not (row >> ((v + 1) % n)) & 1} for row in a]
    t = len(ends[0])
    for i in range(n):
        assert ends[i] == {(v + 1) % n for v in ends[i - 1]}
        assert a[i] == image(r, closed(g)[i])
        assert (full(g) ^ a[i]) == (balls(rev(h), q - 1)[i] & ~(1 << i))
        for e in ends[i]:
            assert all(not (a[i] >> ((e + k) % n)) & 1 for k in range(1, (q - 1) * d + 1))
    assert all(row == (t * d,) * q for row in sizes(g, r, q, [1] * n))
    w = [i * i + 2 for i in range(n)]
    b = sizes(g, r, q, w)
    assert len({sum(row[k] for row in b) for k in range(q)}) == 1


def guard_suite():
    checked = fixed = 0
    for n in range(4, 15):
        for q in range(3, min(n, 7)):
            for extra in range(1 << (n - 2)):
                s = 3 | (extra << 2)
                sums = 1
                for _ in range(q - 1):
                    sums = pack((a + b) % n for a in bits(sums) for b in bits(s))
                if pack(-a % n for a in bits(sums)) != ((1 << n) - s):
                    continue
                h = cyclic(n, bits(s & ~1))
                for d in range(1, n):
                    if not s & (1 << d):
                        break
                    g = cyclic(n, range(1, d + 1))
                    checked += 1
                    if step(g, h) == h:
                        fixed += 1
                        check_guard(g, h, q, d)
    # Also allow every noncirculant completion of the cycle at these orders.
    noncyclic = 0
    for n in (5, 6, 7):
        g = cyclic(n, (1,))
        pairs = [(i, j) for i, j in combinations(range(n), 2) if j - i not in (1, n - 1)]
        def visit(k, rows):
            if k == len(pairs):
                if step(g, rows) == rows and saturated(rows, 3):
                    check_guard(g, rows, 3, 1)
                    return int(rows != cyclic(n, bits(rows[0])))
                return 0
            i, j = pairs[k]
            out = visit(k + 1, rows)
            for x, y in ((i, j), (j, i)):
                if not image(rows, rows[y]) & (1 << x):
                    copy = list(rows)
                    copy[x] |= 1 << y
                    out += visit(k + 1, tuple(copy))
            return out
        noncyclic += visit(0, g)
    assert fixed
    print("Saturated cyclic pairs, fixed pairs, extra noncirculant fixed", checked, fixed, noncyclic)


def signed(g, q):
    return [[q * ((row >> j) & 1) + (i == j) - 1 for j in range(len(g))]
            for i, row in enumerate(g)]


def invert(a):
    # Fraction-free Gauss-Jordan with a common final denominator.
    n = len(a)
    z = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    denom, sign = 1, 1
    for i in range(n):
        k = next((j for j in range(i, n) if z[j][i]), None)
        if k is None:
            return 0, None
        if i != k:
            z[i], z[k] = z[k], z[i]
            sign = -sign
        p = z[i][i]
        for j in range(n):
            if j == i:
                continue
            c = z[j][i]
            u = [p * x - c * y for x, y in zip(z[j], z[i])]
            assert all(x % denom == 0 for x in u)
            z[j] = [x // denom for x in u]
        denom = p
    assert all(z[i][j] == denom * (i == j) for i in range(n) for j in range(n))
    adj = [[sign * x for x in row[n:]] for row in z]
    det = sign * denom
    for j, col in enumerate(zip(*adj)):
        for i, row in enumerate(a):
            assert sum(x * y for x, y in zip(row, col)) == det * (i == j)
    return det, adj


def classify(g, q, stats):
    n = len(g)
    a = signed(g, q)
    det, adj = invert(a)
    if not det:
        stats["singular"] += 1
        return False
    assert (det + n - 1) % q == 0
    assert all((adj[i][j] - 1 - (1 - n) * (i == j)) % q == 0
               for i in range(n) for j in range(n))
    if any(x * det < 0 for row in adj for x in row):
        stats["negative entry"] += 1
        return False
    stats["positive inverse cone"] += 1
    b = [[F(x, det) for x in row] for row in adj]
    assert all(b[i][j] > 0 for i in range(n) for j in range(n) if i != j)
    w = list(map(sum, b))
    p = list(map(sum, zip(*b)))
    assert min(w + p) > 0 and sum(w) == sum(p)
    for h, v in ((g, w), (rev(g), p)):
        assert all(v[i] + q * mass(v, row) == 1 + sum(v) for i, row in enumerate(h))
    trace = sum(b[i][i] for i in range(n))
    loads = [q * b[j][i] for i, row in enumerate(g) for j in bits(row)]
    assert sum(loads) == n + sum(w) - trace
    if min(loads) >= 1:
        assert sum(w) >= len(loads) - n + trace
        stats["arc critical"] += 1
    # At the exact threshold the updated matrix is singular. Below it check
    # the explicit strictly feasible witness, above it the separating row.
    for i, row in enumerate(g):
        for j in bits(row):
            price = q * b[j][i]
            if price < 1:
                scale = F(q * w[j], 1 - price)
                v = [x + scale * r[i] for x, r in zip(w, b)]
                assert all(v[k] + q * (mass(v, s) - (k == i) * v[j]) == sum(v) + 1
                           for k, s in enumerate(g))
                stats["deletable"] += 1
            else:
                assert all(sum(b[j][k] * a[k][l] for k in range(n))
                           - price * (l == j) <= 0 for l in range(n))
                stats["blocked"] += 1
    return True


def induced(g, s):
    vs = list(bits(s))
    return tuple(pack(j for j, y in enumerate(vs) if g[x] & (1 << y)) for x in vs)


def cone_suite():
    stats = Counter()
    for n in range(1, 5):
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j]
        for code in range(1 << len(arcs)):
            g = graph(n, (arcs[k] for k in bits(code)))
            candidate = classify(g, 3, stats)
            if free(g, 3):
                assert not candidate
    for q in range(3, 13):
        g = cyclic(q, (1,))
        assert not free(g, q) and classify(g, q, stats)
        assert not classify(g + (0,), q, stats)
        assert induced(g + (0,), full(g)) == g
        assert not classify(interval(q, 1), q, stats)
        # Exercise both sides of the real-valued rank-one threshold.
        det, adj = invert(signed(g, q))
        b = [[F(x, det) for x in row] for row in adj]
        w = list(map(sum, b))
        cutoff = F(1, b[1][0])
        for cost in (F(cutoff, 2), cutoff, 2 * cutoff):
            if cost < cutoff:
                scale = F(cost * w[1], 1 - cost * b[1][0])
                v = [x + scale * r[0] for x, r in zip(w, b)]
                assert all(v[k] + q * mass(v, row) - (k == 0) * cost * v[1] == sum(v) + 1
                           for k, row in enumerate(g))
                stats["partial loss passes"] += 1
            else:
                assert all(sum(b[1][k] * signed(g, q)[k][j] for k in range(q))
                           - cost * b[1][0] * (j == 1) <= 0 for j in range(q))
    assert stats["partial loss passes"] and stats["blocked"]
    # A saturated bilateral antichain with only positive reverse-arc entries.
    h = (18, 4, 8, 144, 32, 64, 130, 256, 1)
    assert saturated(h, 5) and strong(h)
    for a in (h, rev(h)):
        assert all(s & ~t for i, s in enumerate(a) for j, t in enumerate(a) if i != j)
    det, z = invert(signed(h, 5))
    assert det == -1122448 and F(z[0][0], det) == F(-231, 4526)
    assert {F(z[j][i], det) for i, s in enumerate(h) for j in bits(s)} == {
        F(691, 9052), F(443, 4526)}
    print("Inverse and deletion tests, including non-free controls", dict(stats))


def sign_screen():
    # Only on this restricted finite list do we test the two-direction heuristic.
    total = invertible = 0
    for q in range(3, 7):
        for n in range(q + 1, 26):
            for d in range(1, min(7, (n - 1) // q + 1)):
                for more in combinations(range(2, n - 1), d - 1):
                    s = (0, 1) + more
                    reach = {0}
                    for _ in range(1, q):
                        reach = {(a + b) % n for a in reach for b in s}
                        if any(n - x in reach for x in s[1:]):
                            break
                    else:
                        if len(reach) + d != n:
                            continue
                        g = cyclic(n, s[1:])
                        if len(set(g)) != n:
                            continue
                        assert saturated(g, q) and len(set(rev(g))) == n
                        total += 1
                        det, adj = invert(signed(g, q))
                        if det:
                            invertible += 1
                            assert any(min(adj[j][0] * det, adj[0][j] * det) < 0 for j in s)
    g = cyclic(12, (1, 3, 7))
    assert saturated(g, 3) and len(set(g)) == len(set(rev(g))) == 12
    det, adj = invert(signed(g, 3))
    assert det == 12544000
    assert adj[0] == [123200, -1064000, -728000, -2273600, -728000, 280000,
                      -1131200, -1064000, -728000, 1489600, -728000, 280000]
    assert all(adj[i][i] > 0 and all(adj[j][i] > 0 for j in bits(row))
               for i, row in enumerate(g))
    assert (total, invertible) == (470, 409)
    print("Restricted cyclic sign screen, eligible and invertible", total, invertible)


def seg(start, length, m):
    return frozenset((start + k) % m for k in range(length))


def short_intervals():
    # Exhaust all out-profiles at the minimum cardinality. A larger one
    # would only delete allowed predecessor indices.
    cases = exceptional = paths = 0
    for q, d in product(range(3, 9), range(1, 5)):
        m = q * d + 1
        whole = frozenset(range(m))
        arcs = [seg(i + 1, (q - 2) * d, m) for i in range(m)]
        for jset in combinations(range(m), d + 1):
            allowed = whole.difference(*(arcs[j] for j in jset))
            cases += 1
            assert len(allowed) <= d + 1
            if len(allowed) < d + 1:
                continue
            labels = [i for i in jset if seg(i, d + 1, m) == frozenset(jset)]
            if not labels:
                assert (q, d) == (3, 1) and allowed == frozenset(jset)
                exceptional += 1
                continue
            a, = labels
            assert allowed == seg(a - d, d + 1, m)
        for t in range(1, (q - 1) * d + 1):
            # A forbidden edge from class t to class zero.
            targets, parents = seg(0, d + 1, m), seg(t - d, d + 1, m)
            assert parents & seg(1, (q - 2) * d, m)
            assert any(1 <= (t - j) % m <= (q - 2) * d for j in targets)
            if q >= 4:
                assert any(1 <= (i - j) % m <= (q - 3) * d for i in parents for j in targets)
            elif t == 2 * d:
                assert targets & parents == {d}
            else:
                assert len(targets & parents) >= 2
            paths += 1
    assert exceptional == 2
    print("Exhaustive block profiles, antipodal cases, forbidden offsets", cases, exceptional, paths)


def cleanup(g, q, d, cores, w, p, stats):
    m = q * d + 1
    eta = F(1, 64 * q * m)
    h = F(15, 16 * q)
    assert F(31, 32) - eta - q * (m + 1) * eta >= q * h
    assert len(cores) == m and sum(w) == sum(p) == m and min(w + p) >= 0
    assert free(g, q)
    ig = rev(g)
    covered = 0
    for k in cores:
        assert not covered & k
        covered |= k
    assert not covered & ~full(g)
    for law in (w, p):
        if (mass(law, full(g) ^ covered) > eta or
                any(abs(mass(law, k) - 1) > eta for k in cores)):
            stats["mass fails"] += 1
            return None
    if q == 3 and any(sum(max(0, w[x] - p[x]) for x in bits(k)) > F(1, 16) for k in cores):
        stats["discrepancy fails"] += 1
        return None
    for a, law in ((g, w), (ig, p)):
        if any(law[i] + q * mass(law, row) < m - F(1, 32) for i, row in enumerate(a)):
            stats["load fails"] += 1
            return None
    owner = {}
    for i, k in enumerate(cores):
        for x in bits(k):
            owner[x] = i
        for j in seg(i + 1, d, m):
            for a, source, target in ((g, k, cores[j]), (ig, cores[j], k)):
                for x in bits(source):
                    if any(mass(law, target & ~a[x]) > eta for law in (w, p)):
                        stats["join fails"] += 1
                        return None
    labels, lights = [], set()
    for x in range(len(g)):
        if max(w[x], p[x]) > eta:
            labels.append(owner[x])
            continue
        lights.add(x)
        u, v = ([mass(law, a[x] & k) for k in cores] for a, law in ((g, w), (ig, p)))
        js, ins = (frozenset(i for i in range(m) if z[i] > eta) for z in (u, v))
        assert min(len(js), len(ins)) >= d + 1
        assert all(not 1 <= (i - j) % m <= (q - 2) * d for j in js for i in ins)
        assert len(js) == len(ins) == d + 1
        assert min(u[j] for j in js) >= h and min(v[i] for i in ins) >= h
        a, = [b for b in js if js == seg(b, d + 1, m)]
        assert ins == seg(a - d, d + 1, m)
        assert x not in owner or owner[x] == a
        labels.append(a)
        if q == 3:
            assert 4 * h > 1 + eta + F(3, 16)
            assert u[a] + v[a] <= 1 + eta + F(1, 16)
            assert all(u[j] >= 2 * h - F(1, 16) for j in js - {a})
            assert all(v[i] >= 2 * h - F(1, 16) for i in ins - {a})
    for x, row in enumerate(g):
        for y in bits(row):
            assert (labels[y] - labels[x]) % m <= d
            stats["edge LL" if x in lights and y in lights else
                  "edge HH" if x not in lights and y not in lights else "edge mixed"] += 1
    assert len(set(labels)) == m
    parts = [pack(x for x, a in enumerate(labels) if a == i) for i in range(m)]
    # Verify the quotient summation and the one-sided restriction on each actual input.
    cap = []
    for i, part in enumerate(parts):
        internal = min(w[x] + q * mass(w, g[x] & part) for x in bits(part))
        assert internal <= mass(w, part)
        upper = mass(w, part) + q * sum(mass(w, parts[j]) for j in seg(i + 1, d, m))
        assert min(w[x] + q * mass(w, g[x]) for x in bits(part)) <= upper
        cap.append(upper)
    assert sum(cap) == m * m and min(cap) <= m
    stats["passes"] += 1
    stats["reassigned"] += len(g) - len(owner)
    return tuple(labels)


def trim_links(g, q, d, blocks, w, p):
    m = len(blocks)
    eta = F(1, 64 * q * m)
    nu = [x + y for x, y in zip(w, p)]
    assert all(abs(mass(law, b) - 1) <= F(eta, 2) for b in blocks for law in (w, p))
    missing = 0
    drop = 0
    rg = rev(g)
    for i, b in enumerate(blocks):
        for j in seg(i + 1, d, m):
            left = sum(nu[x] * mass(nu, blocks[j] & ~g[x]) for x in bits(b))
            right = sum(nu[y] * mass(nu, b & ~rg[y]) for y in bits(blocks[j]))
            assert left == right
            missing += left
            drop |= pack(x for x in bits(b) if mass(nu, blocks[j] & ~g[x]) > eta)
            drop |= pack(y for y in bits(blocks[j]) if mass(nu, b & ~rg[y]) > eta)
    assert 8 * missing <= eta * eta and 4 * mass(nu, drop) <= eta
    return [b & ~drop for b in blocks]


def cleanup_suite():
    stats = Counter()
    rng = Random(118)
    for q, d in product(range(3, 9), range(1, 5)):
        base = interval(q, d)
        m = len(base)
        # Unequal tight fibre sizes, with both heavy and light vertices tested below.
        fibres = [interval(q, 1 + (i % 2)) for i in range(m)]
        g = substitute(base, fibres)
        k = groups(map(len, fibres))
        w = [F(1, len(f)) for f in fibres for _ in f]
        want = tuple(i for i, f in enumerate(fibres) for _ in f)
        assert cleanup(g, q, d, k, w, w, stats) == want
        # Add light independent twins to internally tight classes. Two adjacent
        # classes carry all the exceptions. Some joins are then thinned.
        tiny = F(1, 4096 * q * m * m)
        inner = interval(q, (40 + q - 1) // q)
        twin = substitute(inner, [(0, 0, 0)] + [(0,)] * (len(inner) - 1))
        fibres = [twin, twin] + [(0,)] * (m - 2)
        parts = groups(map(len, fibres))
        g = list(substitute(base, fibres))
        k, w, p, want = [], [], [], []
        for i, block in enumerate(parts):
            vs = list(bits(block))
            want.extend([i] * len(vs))
            if i >= 2:
                k.append(block)
                w.append(F(1))
                p.append(F(1))
                continue
            k.append(block ^ (1 << vs[0]))
            for law in (w, p):
                unit = F(1, len(inner))
                small = [tiny * rng.randrange(1, 3) for _ in range(2)]
                law.extend(small + [unit - sum(small)] + [unit] * (len(inner) - 1))
        g[0] &= ~(1 << len(twin))
        g[1] &= ~(1 << (len(twin) + 1))
        assert strong(g)
        assert cleanup(tuple(g), q, d, k, w, p, stats) == tuple(want)
        # Move a tiny clone to the wrong provisional class. The aggregate
        # missing-link rule must detect it and the exact partition must recover it.
        tau = F(1, 64 * q * m)
        for law in (w, p):
            atom = F(tau * tau, 256 * m)
            law[2] += law[0] - atom
            law[0] = atom
        wrong = list(parts)
        wrong[0] ^= 1
        wrong[2] |= 1
        trimmed = trim_links(tuple(g), q, d, wrong, w, p)
        assert all(not (s & 1) for s in trimmed)
        assert cleanup(tuple(g), q, d, trimmed, w, p, stats) == tuple(want)
        # Reverse the proposed order, then test the empty graph for low loads.
        assert cleanup(base, q, d, tuple(reversed(groups([1] * m))), [1] * m, [1] * m, stats) is None
        assert cleanup((0,) * m, q, d, groups([1] * m), [1] * m, [1] * m, stats) is None
    # Dropping discrepancy genuinely breaks cleanup. B_i=2i, A_i=2i+1.
    base = interval(3, 1)
    k = groups([2] * 4)
    r = list(substitute(base, [transitive(2)] * 4))
    r[0] |= 1 << 8
    r[4] |= 1 << 8
    g = tuple(r + [pack([1, 5])])
    assert strong(g) and free(g, 3)
    for tiny in (F(0), F(1, 1024), F(1, 10 ** 9)):
        large = 1 - F(5 * tiny, 4)
        w = [tiny, large] * 4 + [tiny]
        p = [large, tiny] * 4 + [tiny]
        for a, law in ((g, w), (rev(g), p)):
            assert min(law[i] + 3 * mass(law, row) for i, row in enumerate(a)) == 4 - 2 * tiny
            assert all(abs(mass(law, b) - 1) <= F(1, 768) for b in k)
            assert [i for i, b in enumerate(k) if mass(law, a[8] & b) > F(1, 768)] == [0, 2]
        assert all(k[(i + 1) % 4] & ~g[x] == 0 for i in range(4) for x in bits(k[i]))
        assert not any({0, 2} <= seg(i, 2, 4) for i in range(4))
        assert cleanup(g, 3, 1, k, w, p, stats) is None
    for key in ("edge LL", "edge mixed", "edge HH", "reassigned", "passes", "discrepancy fails"):
        assert stats[key] > 0
    print("Interval cleanup and failure controls", dict(stats))


def complete(g, q, rng):
    a = list(g)
    pairs = [(i, j) for i in range(len(a)) for j in range(len(a))
             if i != j and not (a[i] >> j) & 1]
    rng.shuffle(pairs)
    for i, j in pairs:
        s = 1 << j
        for _ in range(q - 1):
            s |= image(a, s)
        if not s & (1 << i):
            a[i] |= 1 << j
    assert saturated(a, q)
    return tuple(a)


def dominance(h, q, stats):
    # Transfer a dominated column, or check the saturated antichain case.
    assert saturated(h, q)
    n = len(h)
    r = residual(h, h)
    back = rev(h)
    w = [i * i + 1 for i in range(n)]
    found = False
    for i in range(n):
        for j in range(n):
            if i == j or back[i] & ~back[j]:
                continue
            found = True
            z = w[:]
            z[j] += z[i]
            z[i] = 0
            assert sum(z) == sum(w)
            assert all(z[k] + q * mass(z, row) >= w[k] + q * mass(w, row)
                       for k, row in enumerate(h) if k != i)
            stats["transfers"] += 1
    if found:
        return
    stats["antichains"] += 1
    assert r == tuple(1 << i for i in range(n))
    assert all(row == full(h) for row in balls(h, q))
    b = sizes(h, r, q, w)
    for i, row in enumerate(b):
        assert sum(row[1:]) - (q - 1) * row[0] == sum(w) - w[i] - q * mass(w, h[i])
    near = balls(h, q - 1)
    for i, row in enumerate(h):
        for j in bits(row):
            assert back[i] & ~back[j]
            assert not near[j] & (1 << i)


def stress():
    rng = Random(118118)
    named = [(3, x) for x in (*six(), twenty_five())]
    c = interval(3, 1)
    tower = c
    for k in range(1, 4):
        tower = substitute(c, [tower] * 4) if k > 1 else c
        named.append((3, tower))
    named += [(3, substitute(c, [transitive(k)] * 4)) for k in (2, 4, 7)]
    named += [(q, interval(q, d)) for q in range(3, 9) for d in (1, 2, 4)]
    trials = []
    for q in range(3, 8):
        for _ in range(36):
            n = rng.randrange(q + 3, q + 12)
            h = complete(cyclic(n, (1,)), q, rng)
            g = tuple((1 << ((v + 1) % n)) | (row & rng.getrandbits(n))
                      for v, row in enumerate(h))
            trials.append((q, g, h))
    stats, cone, cl = Counter(), Counter(), Counter()
    for q, g, h in [(q, x, complete(x, q, rng)) for q, x in named] + trials:
        n = len(g)
        assert strong(g) and free(g, q) and saturated(h, q)
        dominance(h, q, stats)
        assert 1 + q * min(map(int.bit_count, g)) <= n
        stats["irregular"] += len(set(map(int.bit_count, g))) > 1
        for a in (g, h):
            assert not classify(a, q, cone)
            if a == h:
                assert step(a, a) == a
            k = groups([n // (q + 1) + (i < n % (q + 1)) for i in range(q + 1)])
            uniform = [F(q + 1, n)] * n
            cleanup(a, q, 1, k, uniform, uniform, cl)
            for _ in range(2):
                s = rng.randrange(1, 1 << n)
                assert not classify(induced(a, s), q, cone)
        w = [rng.randrange(1, 9) ** 3 for _ in g]
        assert min(w[i] + q * mass(w, row) for i, row in enumerate(g)) <= sum(w)
        if q == 3:
            for a in (g, h):
                m = signed(a, q)
                for i, row in enumerate(a):
                    missing = full(a) ^ (row | rev(a)[i] | (1 << i))
                    assert sum((2 * m[i][j] + m[j][i]) * w[j] for j in range(n)) == (
                        3 * (mass(w, row) - mass(w, missing)))
                assert min(mass(w, row) - mass(w, image(a, row) & ~row)
                           for row in a) <= 0
        seen = set()
        while h not in seen:
            seen.add(h)
            nxt = check_extension(g, h, q)
            if nxt == h:
                stats["fixed"] += 1
                b = sizes(g, residual(g, h), q, w)
                stats["bad fixed"] += all(sum(row[1:]) < (q - 1) * row[0] for row in b)
                break
            h = nxt
        else:
            stats["periodic"] += 1
    print("Named and seeded strongly connected pairs", len(named), len(trials), dict(stats))
    print("Support tests", dict(cone), "cleanup screens", dict(cl))


def count_closed(g, k):
    total = 0
    for i in range(len(g)):
        row = [int(i == j) for j in range(len(g))]
        for _ in range(k):
            row = [mass(row, r) for r in g]
        total += row[i]
    return total


def exact_controls():
    from math import comb
    for q in range(3, 10):
        for d in range(1, 7):
            n = q * d + 1
            g = interval(q, d)
            assert count_closed(g, q + 1) == n * comb(d + q - 1, q)
            assert count_closed(g, q) == 0
            assert count_closed(cyclic(n - 1, range(1, d + 1)), q) == n - 1
            for t in range(1, 6):
                assert (q * ((q * t + 1) * d + t) + 1
                        == (q * t + 1) * (q * d + 1))
    base = interval(3, 2)
    power = substitute(base, [base] * len(base))
    assert count_closed(power, 4) == 7 * 28 + 28 * 7 ** 4
    assert F(1, 162) < F(2, 171) < F(1, 64)
    # Nonuniform blow-up realizing a strict weighted violation on non-free controls.
    for q in range(3, 6):
        g = cyclic(q, [1])
        w = [q + (v % 2) for v in range(q)]
        assert min(w[i] + q * mass(w, row) for i, row in enumerate(g)) > sum(w)
        scale = len(g)
        parts = [interval(q, scale * x) for x in w]
        a = substitute(g, parts)
        assert 1 + q * min(map(int.bit_count, a)) > len(a)
        assert not free(a, q)
    print("Trace, edit-distance and amplification controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    backgrounds()
    exact_controls()
    residual_strike()
    guard_suite()
    cone_suite()
    sign_screen()
    short_intervals()
    cleanup_suite()
    stress()
    print("All exact checks passed")
