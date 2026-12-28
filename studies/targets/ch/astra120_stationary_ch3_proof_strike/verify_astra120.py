"""Astra 120. Independent exact replay. Run with assertions and -B -W error."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import gcd
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve(a, rhs):
    """Integer elimination, reduced common denominator. None for singular matrices."""
    n = len(a)
    rows = [list(r) + [c] for r, c in zip(a, rhs)]
    for k in range(n):
        i = next((j for j in range(k, n) if rows[j][k]), None)
        if i is None:
            return None
        rows[k], rows[i] = rows[i], rows[k]
        u = rows[k]
        for j in range(k + 1, n):
            v = rows[j]
            if v[k]:
                g = gcd(u[k], v[k])
                b, c = u[k] // g, v[k] // g
                for h in range(k, n + 1):
                    v[h] = b * v[h] - c * u[h]
    x, d = [], 1
    for i in reversed(range(n)):
        r = rows[i]
        val = d * r[-1] - dot(r[i + 1:n], x)
        g = gcd(val, r[i])
        k = r[i] // g
        x = [val // g] + [k * z for z in x]
        d *= k
    if d < 0:
        x, d = [-u for u in x], -d
    assert all(dot(r, x) == d * b for r, b in zip(a, rhs))
    return x, d


def graph(*rows):
    return [set(r) for r in rows]


def reverse(g):
    h = [set() for _ in g]
    for i, row in enumerate(g):
        for j in row:
            h[j].add(i)
    return h


def circle(n, jumps=(1,)):
    return [{(i + j) % n for j in jumps} for i in range(n)]


def lex(g, fibers):
    cells, off = [], 0
    for h in fibers:
        cells.append(set(range(off, off + len(h))))
        off += len(h)
    return [set.union(set(), *(cells[j] for j in g[i])) | {min(cells[i]) + j for j in row}
            for i, h in enumerate(fibers) for row in h]


def shells(g):
    op = reverse(g)
    v = set(range(len(g)))
    two, remote = [], []
    for i, row in enumerate(g):
        assert row and row <= v and i not in row and row.isdisjoint(op[i])
        t = set.union(set(), *(g[j] for j in row)) - row
        r = v - row - op[i] - {i}
        assert t <= r
        two.append(t)
        remote.append(r)
    return op, two, remote


def strong(g):
    for h in (g, reverse(g)):
        u, stack = {0}, [0]
        while stack:
            for j in h[stack.pop()] - u:
                u.add(j)
                stack.append(j)
        if len(u) != len(g):
            return False
    return True


def bilateral(g):
    return all(not a <= b for h in (g, reverse(g))
               for i, a in enumerate(h) for j, b in enumerate(h) if i != j)


def law(g):
    n = len(g)
    return solve([[int(i == j) + 3 * int(j in row) for j in range(n)]
                  for i, row in enumerate(g)], [1] * n)


def masses(g, x):
    return [sum(x[j] for j in row) for row in g]


def moments(x, s, t, h, d, logs):
    """Formal derivatives tested under rational substitutions for the logarithms."""
    def jet(v):
        a = [p * q for p, q in zip(x, v)]
        return (sum(a), dot(a, logs), dot(a, [l * l for l in logs]))

    b = jet(s)

    def quotient(a):
        v = Q(a[0], b[0])
        w = Q(a[1] - v * b[1], b[0])
        return (v, w, Q(a[2] - 2 * w * b[1] - v * b[2], b[0]))

    delta = sum(x) - d
    g = [u - v for u, v in zip(t, s)]
    j = quotient(jet(g))
    c = quotient(jet([delta - u for u in g]))
    inv = quotient(jet([1] * len(x)))
    assert all(c[i] == delta * inv[i] - j[i] for i in range(3))
    assert j[0] == 0 and c[0] == Q(delta * sum(x), b[0])
    for f, values in ((g, j), ([delta - u for u in g], c)):
        a = [u * (v - values[0] * w) for u, v, w in zip(x, f, s)]
        mu = Q(b[1], b[0])
        assert Q(dot(a, logs), b[0]) == values[1]
        assert Q(dot(a, [(l - mu) ** 2 for l in logs]), b[0]) == values[2]
    if logs == h:
        assert (j[1] > 0) == (len(set(h)) > 1)


def assess(g, solution=None, full=True):
    n = len(g)
    x, d = solution or law(g)
    assert min(x) > 0 and d > 0
    op, two, remote = shells(g)
    s, t, r = (masses(k, x) for k in (g, op, remote))
    assert all(0 < 3 * u < d and u + 3 * v == d for u, v in zip(x, s))
    a = [[s[i] * int(i == j) - x[i] * int(j in op[i]) for j in range(n)]
         for i in range(n)]
    w, _ = solve(a[:-1] + [[0] * (n - 1) + [1]], [0] * (n - 1) + [1])
    assert min(w) > 0 and all(dot(row, w) == 0 for row in a)
    h = [u + 3 * v for u, v in zip(w, masses(op, w))]
    assert all(hi * xi == d * wi for hi, xi, wi in zip(h, x, w))
    den, total, gap = dot(w, s), sum(w), sum(x) - d
    j = dot(w, t) - den
    score, second = dot(w, r) - den, dot(w, masses(two, x)) - den
    assert score == gap * total - j and j >= 0
    assert dot(x, r) - dot(x, s) == sum(x) * gap
    c = dot(w, h)
    beta2 = sum(wi * hi * (ri - si) for wi, hi, ri, si in zip(w, h, r, s))
    energy = sum(x[i] * x[k] * (h[i] - h[k]) ** 2
                 for i, row in enumerate(remote) for k in row if i < k)
    assert d * beta2 == d * d * (total ** 2 - c) + energy
    assert score * total >= d * (total * total - c)
    assert 4 * dot(w, w) <= total ** 2
    assert (4 * dot(w, w) == total ** 2) == (n == 4)
    assert (two != remote) == (score > second)
    if full:
        assert strong(g)
        # The lazy chain, the exact correction in (16), and its sign.
        assert c == dot(w, w) + 3 * dot(w, masses(g, w))
        assert all(hi <= 3 * total for hi in h)
        lazy = [(i, j, Q(w[i] * x[j] * (1 if i == j else 3), d * total))
                for i, row in enumerate(g) for j in row | {i}]
        assert all(sum(b for _, j, b in lazy if j == k) == Q(w[k], total) for k in range(n))
        correction = sum(b * (Q(total, h[i]) - 1) * Q(3 * total - 2 * h[i] - h[j], 3 * total)
                         for i, j, b in lazy)
        assert correction >= 0 and Q(score, total * d) == 1 - Q(c, total ** 2) + correction
        assert sum(x[i] * x[k] * (h[i] - h[k]) ** 2
                   for i, row in enumerate(g) for k in row) == sum(
                       xi * hi ** 2 * (ti - si) for xi, hi, ti, si in zip(x, h, t, s))
        assert sum(w[i] * x[k] * Q(h[k], h[i])
                   for i, row in enumerate(g) for k in row) == j + den
        for cutoff in set(h):
            u = [int(hi >= cutoff) * xi for hi, xi in zip(h, x)]
            assert (dot(u, t) > dot(u, s)) == (cutoff > min(h))
        for logs in (h, [i * i - 2 for i in range(n)]):
            moments(x, s, t, h, d, logs)
        for i, row in enumerate(g):
            assert 6 * s[i] * r[i] >= 2 * d * s[i] - 3 * s[i] ** 2 + sum(x[k] ** 2 for k in row)
        joint = [(Q(w[i] * x[k] * x[l], den * s[k]), i, l)
                 for i, row in enumerate(g) for k in row for l in g[k]]
        assert sum(a for a, _, _ in joint) == 1
        assert sum(a * Q(h[l], h[i]) for a, i, l in joint) >= 1
    return (Q(sum(x), d), Q(score, den), Q(second, den), Q(j, gap * total) if gap else Q(0),
            Q(beta2, sum(wi * hi * si for wi, hi, si in zip(w, h, s))),
            Q(c, total ** 2))


@lru_cache(None)
def choices(allowed, fixed, cells):
    # Any subset of earlier targets and any allowed prefix in each unassigned cell.
    mask, rows = allowed & fixed, [0]
    while mask:
        bit = mask & -mask
        mask ^= bit
        rows += [r | bit for r in rows]
    for cell in cells:
        opts = [0]
        while cell:
            bit = cell & -cell
            if not bit & allowed:
                break
            cell ^= bit
            opts.append(opts[-1] | bit)
        rows = [r | p for r in rows for p in opts]
    return rows


def enumerate_rows(n, action):
    v = (1 << n) - 1
    bits = [1 << i for i in range(n)]
    members = [[i for i, b in enumerate(bits) if b & r] for r in range(v + 1)]
    deg = [len(r) for r in members]
    out = [0] * n

    def visit(i, seen, cells, caps):
        if i == n:
            if seen != v:
                return
            for graph_rows in (inp, out):
                reach = 1
                while True:
                    nxt = reach
                    for j in members[reach]:
                        nxt |= graph_rows[j]
                    if reach == nxt:
                        break
                    reach = nxt
                if reach != v:
                    return
            action([set(members[row]) for row in out])
            return
        bit = bits[i]
        assert cells[0] & bit
        rem, cap = cells[0] ^ bit, caps[0]
        cells = ([rem] if rem else []) + cells[1:]
        caps = ([cap] if rem else []) + caps[1:]
        allowed = v ^ bit
        for j in members[inp[i]]:
            allowed &= ~bits[j] & ~inp[j]
        forced = int(bool(bit & incoming))
        if forced and not allowed & 1:
            return
        allowed &= ~1
        if bit & outgoing:
            allowed &= ~incoming
        for row in choices(allowed, (bit << 1) - 1, tuple(cells)):
            row |= forced
            if not row or deg[row] > cap:
                continue
            if any(not row & ~out[j] for j in members[inp[i]]):
                continue
            if any(j < i and not out[j] & ~row for j in members[row]):
                continue
            out[i] = row
            for j in members[row]:
                inp[j] |= bit
            nxt, bounds = [], []
            for cell, limit in zip(cells, caps):
                if cell == rem:
                    limit = deg[row]
                for sub in (cell & row, cell & ~row):
                    if sub:
                        nxt.append(sub)
                        bounds.append(limit)
            visit(i + 1, seen | row, nxt, bounds)
            for j in members[row]:
                inp[j] ^= bit

    for d in range(1, n - 2):
        outgoing = (2 << d) - 2
        for a in range(1, n - d - 1):
            incoming = ((1 << a) - 1) << (n - a)
            other = v ^ outgoing ^ incoming ^ 1
            out[0] = outgoing
            inp = [int(bool(b & outgoing)) for b in bits]
            visit(1, outgoing, [outgoing, other, incoming], [d] * 3)
    choices.cache_clear()


def exhaustive():
    expected = [(1, 1, 1), (2, 2, 1), (44, 29, 1), (1706, 651, 4), (103860, 24624, 5)]
    for n in range(4, 9):
        counts, high = [0, 0, 0], Q(0)

        def check(g):
            nonlocal high
            counts[0] += 1
            sol = law(g)
            if min(sol[0]) <= 0:
                return
            counts[1] += 1
            sig, sc, second, rho, b2, c = assess(g, sol, False)
            assert sig >= 1 and sc >= second >= 0 and b2 >= 0 and c <= 1 and 2 * rho <= 1
            counts[2] += int(second == 0)
            high = max(high, rho)

        enumerate_rows(n, check)
        assert tuple(counts) == expected[n - 4]
        print("DFS", n, counts, "largest rho (0 if empty)", high)


def two_block():
    p, q, a = Q(9, 25), Q(12, 25), Q(1, 5)
    x, y = Q(175, 572), Q(100, 143)
    assert (1 - a) * x + 3 * p * y == (1 - a) * y + 3 * q * x == 1
    assert (x + y - 1) * (q * x + p * y) - (p - q) ** 2 * x * y == Q(-81, 81796)
    u, v = 2 * p + q - 1, p + 2 * q - 1
    assert u * v - a * a == Q(3, 125)
    assert 4 * a < 5 * u and 5 * a < 4 * v
    assert (Q(8, 30), Q(18, 50), Q(24, 50)) == (Q(1 - a, 3), p, q)
    off_load = shifts(4, [], [1, 2], [1], [3])
    assert strong(off_load)
    op, _, remote = shells(off_load)
    x0 = [Q(1, 4)] * 4 + [Q(1)] * 4
    w0 = [Q(1, 16)] * 4 + [Q(1, 2)] * 4
    s0 = masses(off_load, x0)
    assert [a * b for a, b in zip(w0, s0)] == [a * b for a, b in zip(x0, masses(op, w0))]
    assert dot(w0, masses(remote, x0)) - dot(w0, s0) == Q(-1, 16)
    for n in (3, 5, 10, 100, 1000):
        p0, q0 = Q(n - 1, n), Q(1, n)
        tau = Q(3 * n - 1, n * (3 * n - 4))
        gap = 1 - Q(1, n * n) - (3 * p0 - 1) * tau
        assert gap == (1 - Q(1, n)) * tau + 1 - 3 * q0
        assert 2 * (p0 - q0) ** 2 * tau <= gap * (q0 + p0 * tau)
    # Polarization of the homogeneous cubic in barycentric coordinates.
    A, B = (Q(5, 9), Q(2, 9)), (Q(5, 9), Q(1, 3))
    C, D, E = (Q(2, 3), Q(1, 3)), (Q(1), Q(0)), (Q(2, 3), Q(0))

    def hom(*points):
        p, q = (sum(c) for c in zip(*points))
        n = len(points)
        return ((2 * p - n) * ((n - 3 * q) * (3 * p + Q(q, 2) - n) - 2 * (p - q) ** 2)
                + 2 * (3 * p + Q(3 * q, 2) - 2 * n) * q * (p - q))

    def polar(a, b, c):
        return Q(hom(a, b, c) - hom(a, b) - hom(b, c) - hom(c, a)
                 + hom(a) + hom(b) + hom(c), 6)

    for triangle in ((A, B, C), (A, C, D), (A, D, E)):
        coeff = [polar(*t) for t in combinations_with_replacement(triangle, 3)]
        assert min(coeff) >= 0
        print("Two-block Bernstein coefficients", " ".join(map(str, coeff)))
    for p, q in ((A[0], Q(0)), A, E):
        assert (1 - 3 * q) * (2 * p - Q(1, 3)) >= 2 * (p - q) ** 2
    # Check polynomial expansions on a tensor grid beyond the individual degrees.
    for p, q, t in product(range(1, 7), repeat=3):
        h, k, z = q + p * t, q * q + p * p * t, (p - q) ** 2 * t
        assert (1 + t) * k == h * h + z
        assert 2 * z + (3 * h - 1 - t) * h - h * h == (1 + t) * (2 * k - h)
        assert z + (3 * h - 1 - t) * k - 2 * k * k == -(h - k) * (h - 2 * k)
        for w in range(4):
            left = (w + (3 * p - 1) * t) * (w + 3 * q - 1) - t * (2 * p + q - 1) * (p + 2 * q - 1)
            assert left == w * w + (3 * h - 1 - t) * w - 2 * z
    for r, t in product(range(6), repeat=2):
        assert (r * (1 + t) * (2 * r - t) + t * (1 - r) * (2 * t - r)
                == 2 * r ** 2 + (3 * r ** 2 - 2 * r) * t + (2 - 3 * r) * t ** 2)
    print("Neon tuple excluded, determinant and interpolation expansions checked")


def obstruction():
    e = [[12, 1, -3], [68, 12, -66], [-59, 16, 16]]
    k = [[2 * e[i][j] - e[j][i] for j in range(3)] for i in range(3)]
    adj = [[14696, 6250, 9132], [14860, 6287, 8931], [14610, 6414, 9054]]
    assert all(sum(r) == -1 for r in k)
    assert all(dot(r, c) == -30078 * int(i == j)
               for i, r in enumerate(k) for j, c in enumerate(zip(*adj)))
    assert min(map(min, adj)) > 0
    assert [dot(c, [5, 0, 1]) for c in zip(*e)] == [1, 21, 1]
    assert all(r[1] > 0 for r in e)
    for mask in range(1, 8):
        ix = [i for i in range(3) if mask >> i & 1]
        for mat in [e, list(zip(*e))]:
            assert any(all(sum(mat[i][j] * w for j, w in zip(ix, weights)) > 0 for i in ix)
                       for weights in product(range(21), repeat=len(ix)))
    load = [[256 - a for a in row] for row in k]
    assert all(0 < load[i][i] <= 256 for i in range(3))
    assert all(0 < load[i][j] + load[j][i] <= 768 and load[i][j] > 0
               for i in range(3) for j in range(3) if i != j)
    assert solve(load, [256] * 3) == ([256] * 3, 769)
    y, d = solve(list(zip(*load)), [256] * 3)
    assert min(y) > 0 and Q(sum(y), d) == Q(768, 769)
    print("Abstract three-block obstruction only, sigma =", Q(sum(y), d))


def minimum_second():
    c4, one = circle(4), [set()]
    h = lex(c4, [one * 2, one * 2, one, one])
    g = lex(c4, [h, one, one, one])
    assert law(g) == ([410, 410, 470, 470, 920, 770, 3527, 3428, 3461], 13811)
    result = assess(g)
    assert assess(reverse(g)) == result
    x, _ = law(g)
    _, two, remote = shells(g)
    diffs = [[u - z for u, z in zip(masses(rows, x), masses(g, x))] for rows in (two, remote)]
    assert diffs == [[-119, -119, -249, -249, -49, 21, 33, -11, 77],
                     [291, 291, 221, 221, -49, 21, 33, -11, 77]]
    assert result[1] == Q(67008561202280398547379, 4597251620870825586104000)
    assert result[2] == Q(-145322279668422748621, 4597251620870825586104000)
    assert assess(lex(c4, [h] * 4))[2] == Q(-687200, 1026674447)
    print("Minimum stationary second failure", result)
    g = graph([1, 2], [2, 3], [3], [4], [0])
    assert law(g) == ([11, 20, -10, 17, 8], 41)
    op, _, non = shells(g)
    w, pi = [2, 1, 1, 2, 2], [6, 3, 4, 6, 6]
    s = masses(g, w)
    nu = [Q(a, b) for a, b in zip(pi, s)]
    assert all(wi * b == a for wi, b, a in zip(w, masses(op, nu), pi))
    assert dot(nu, masses(non, w)) - sum(pi) == -1


def three_layers(v, r, m, h, expected):
    """Build every arc, then solve by the three biregular classes."""
    assert v > 3 * r
    n = v * (1 + m + m * h)
    g = [set() for _ in range(n)]
    X = set(range(v))
    Y = set(range(v, v * (1 + m)))
    Z = set(range(v * (1 + m), n))
    for i in X:
        g[i] = {(i + j) % v for j in range(1, r + 1)}
        allowed = X - {(i - j) % v for j in range(r + 1)}
        for j in range(m):
            y = v + i * m + j
            g[i].add(y)
            links = {v * (1 + m) + (i * m + j) * h + k for k in range(h)}
            g[y] = allowed | links
            for z in links:
                g[z] = X - {i}
    assert strong(g)
    op = reverse(g)
    parts = [X, Y, Z]
    sizes = list(map(len, parts))
    out = [[r, m, 0], [v - 1 - r, 0, h], [v - 1, 0, 0]]
    inc = [[r, m * (v - 1 - r), m * h * (v - 1)], [1, 0, 0], [0, 1, 0]]
    for a, cell in enumerate(parts):
        for i in cell:
            assert i not in g[i] and g[i].isdisjoint(op[i])
            assert all(g[j].isdisjoint(op[i]) for j in g[i])
            for b, group in enumerate(parts):
                assert sum(j in group for j in g[i]) == out[a][b]
                assert sum(j in group for j in op[i]) == inc[a][b]
    load = [[int(i == j) + 3 * u for j, u in enumerate(row)] for i, row in enumerate(out)]
    x, d = solve(load, [1] * 3)
    assert min(x) > 0
    dual = [[int(i == j) + 3 * u for j, u in enumerate(row)] for i, row in enumerate(inc)]
    y, yd = solve(dual, [1] * 3)
    assert Q(y[-1], yd) == {9010: Q(-883, 42260), 6040: Q(-7091, 119380)}[n]
    s, t = ([dot(row, x) for row in mat] for mat in (out, inc))
    w = [Q(1), Q(3 * m * x[1], d - x[1])]
    w.append(w[1] * Q(3 * h * x[2], d - x[2]))
    assert all(s[i] * w[i] == x[i] * dot(w, col) for i, col in enumerate(zip(*out)))
    gap = dot(sizes, x) - d
    j = dot(w, t) - dot(w, s)
    rho = Q(j, gap * sum(w))
    assert rho == expected and Q(1, 2) < rho < 1
    c = Q(d * sum(Q(a * a, b * z) for a, b, z in zip(w, sizes, x)), sum(w) ** 2)
    assert c < 1
    print("Three layers", n, "x numerator", x, "denominator", d, "rho", rho,
          "S", Q(gap * sum(w) - j, dot(w, s)), "C", c)


def crown(a, b):
    g = [set() for _ in range(a + b)]
    for i, j in product(range(a), range(b)):
        if i % b == j:
            g[a + j].add(i)
        else:
            g[i].add(a + j)
    return g


def shifts(n, aa, ab, ba, bb, small=None):
    m = small or n
    g = [set() for _ in range(n + m)]
    for i in range(n):
        for step in aa:
            g[i].add((i + step) % n)
        for step in ab:
            g[i].add(n + (i + step) % m)
        for step in ba:
            g[n + i % m].add((i + step) % n)
        for step in bb:
            g[n + i % m].add(n + (i + step) % m)
    return g


def neon():
    c4, i7, one = circle(4), circle(7, (1, 2)), [set()]
    c12 = circle(12, (1, 3, 7))
    g7 = graph([3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5])
    g8 = graph([3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4])
    diff = graph([2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4])
    g9 = graph([2, 8], [6, 7], [1, 3, 4, 7], [4, 6], [1, 5, 6], [0, 8],
               [0, 5], [3, 5, 6], [1, 2, 3])
    g11 = graph([4, 7, 9, 10], [7, 8, 9, 10], [6, 9, 10], [6, 7, 10], [1, 7, 9],
                [4, 6, 7, 8, 9], [0, 1, 4, 8], [2], [0, 7, 9], [3], [5])
    g12 = graph([2, 3, 10], [0, 2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8],
                [7, 8, 11], [0, 8, 10, 11], [0, 1, 9, 10, 11], [1, 2, 3, 4],
                [2, 3, 9], [0, 1, 2, 9, 10])
    ledger = [g7, g8, diff, g9, g11, g12, lex(c4, [g8] + [one] * 3),
              lex(i7, [g8] + [one] * 6), lex(i7, [g12] + [one] * 6)]
    for g in ledger:
        assert bilateral(g)
        for h in (g, reverse(g)):
            sig, sc, sec, rho, b2, c = assess(h)
            assert sc == sec > 0 and sig > 1 and 0 < 2 * rho < 1 and b2 > 0 and c < 1
    g10 = graph([1, 5, 6], [2, 6, 8], [3], [0, 4, 5], [5, 6, 9],
                [7], [2, 7], [2, 8], [2, 4, 9], [0, 2, 5, 6])
    bilin = graph([1, 2, 3, 4, 5], [2, 3, 4, 5, 7], [5, 6, 8], [2, 4, 5, 6],
                  [2, 5, 6, 7], [6, 7, 8], [7, 9], [8, 10], [9, 11], [0, 1, 10],
                  [0, 2, 3, 11], [0, 1, 3, 4, 6])
    extra = [g10, bilin, crown(30, 10), shifts(6, [5], [0, 1], [2, 3, 4], [5]),
             shifts(7, [5, 6], [1, 3], [3], [2, 4]), shifts(5, [1], [0, 1], [1, 2], [1]),
             shifts(4, [], [1, 2], [1], [3]), shifts(8, [], [1, 2, 5, 6], [1, 5], [3, 7], 4),
             lex(c4, [c4] * 4), lex(c4, [c12, i7, c4, one]), lex(c4, [c12] + [one] * 3),
             lex(crown(3, 3), [i7, c4, one] * 2), lex(i7, [c12] + [one] * 6),
             shifts(13, [1], [0, 1, 2], [3, 4], [1]), shifts(15, [1], [0, 1, 2], [3, 4], [1])]
    extra += [lex(circle(q + 1), [circle(q + 1)] + [one] * q) for q in range(3, 7)]
    extra += [crown(k, k) for k in (3, 4, 5, 10)]
    count = 0
    for g in extra:
        for h in (g, reverse(g)):
            sol = law(h)
            if min(sol[0]) > 0:
                sig, sc, sec, rho, b2, c = assess(h, sol)
                assert sc >= sec >= 0 and 2 * rho <= 1 and c <= 1 and b2 >= 0
                count += 1
    assert assess(crown(10, 10))[4] == Q(12, 13)
    for k, beta, score in ((3, 5, Q(-1, 10)), (10, 3, Q(-84, 533))):
        ratio = (k - 1) ** (beta - 1)
        assert Q((k - 2) * (Q(3, 2) - Q(ratio, 3 * k - 4)), 1 + ratio) == score
    print("Neon 46 ledger in both directions, 18 checks. Other eligible orientations", count)


def greedy(n, orbits, rng, start_cycle=False):
    g, op = [set() for _ in range(n)], [set() for _ in range(n)]
    if start_cycle:
        g = circle(n)
        op = reverse(g)
    rng.shuffle(orbits)
    for orbit in orbits:
        added = []
        for i, j in orbit:
            if i == j or i in g[j] or g[j] & op[i]:
                for u, v in added:
                    g[u].remove(v)
                    op[v].remove(u)
                break
            g[i].add(j)
            op[j].add(i)
            added.append((i, j))
    return g


def digraphon(g, k, a):
    # k blocks, each split into b equal circles. All cross-circle relations
    # are complete or empty. On each circle forward length is a_i times one third.
    n = len(g)
    b = n // k
    assert n == k * b and min(a) > 0 and max(a) <= 12
    op, two, _ = shells(g)

    def counts(rows):
        profiles = [[sum(j // b == c for j in row) for c in range(k)] for row in rows]
        assert all(row == profiles[i // b * b] for i, row in enumerate(profiles))
        return profiles[::b]

    out, inc, dist2 = map(counts, (g, op, two))
    load = [[36 * v + a[i] * int(i == j) for j, v in enumerate(row)] for i, row in enumerate(out)]
    sol = solve(load, [12] * k)
    if not sol or min(sol[0]) <= 0:
        return None
    x, d = sol
    assert all(out[i][j] == inc[j][i] for i, j in product(range(k), repeat=2))
    ext = [dot(row, x) for row in out]
    assert min(ext) > 0
    mat = [[int(i == j) * ext[i] - x[i] * inc[i][j] for j in range(k)] for i in range(k)]
    w, _ = solve(mat[:-1] + [[1] * k], [0] * (k - 1) + [1])
    assert min(w) > 0 and all(dot(r, w) == 0 for r in mat)
    gap = b * sum(x) - d
    gvec = [dot(inc[i], x) - ext[i] for i in range(k)]
    j = dot(w, gvec)
    assert j >= 0 and gap * sum(w) >= j
    # Internal second and first lengths cancel exactly.
    second = sum(w[i] * (dot(dist2[i], x) - ext[i]) for i in range(k))
    assert second <= gap * sum(w) - j
    beta2 = sum(Q(wi * wi, xi) * (gap - gi) for xi, wi, gi in zip(x, w, gvec))
    c = Q(d * sum(Q(wi * wi, xi) for xi, wi in zip(x, w)), b * sum(w) ** 2)
    assert beta2 >= 0 and c <= 1
    assert gap or j == 0
    return Q(j, gap * sum(w)) if gap else Q(0), second, gap * sum(w) - j


def stress():
    rng = Random(120)
    group = list(permutations(range(3)))
    mul = [[group.index(tuple(p[z] for z in q)) for q in group] for p in group]
    assert any(mul[i][j] != mul[j][i] for i, j in product(range(6), repeat=2))
    for k in (3, 4):
        n = 6 * k
        orbits = [[(6 * i + u, 6 * j + mul[u][v]) for u in range(6)]
                  for i, j, v in product(range(k), range(k), range(6)) if i != j or v]
        count = finite = asym = misses = 0
        high = Q(0)
        for trial in range(1200):
            g = greedy(n, orbits, rng)
            if trial % 2:
                for i, j in rng.choice(orbits):
                    g[i].discard(j)
            if not strong(g):
                continue
            for shape in ([12] * k, [rng.randint(1, 12) for _ in range(k)]):
                res = digraphon(g, k, shape)
                if res is None:
                    continue
                rho, second, score = res
                assert second >= 0
                count += 1
                high = max(high, rho)
                asym += int(rho > 0)
                if shape == [12] * k:
                    finite += 1
                    sig, sc, sec, f_rho, _, _ = assess(g, full=False)
                    assert rho == f_rho and sec >= 0 and (sec == 0) == (second == 0)
                    assert (second < score) == (sec < sc)
                    misses += int(sec < sc)
        assert count > 0 and asym > 0 and high <= Q(1, 2)
        print("S3 blocks", k, "graphon hits, positive rho, finite, nonsaturated, max rho",
              count, asym, finite, misses, high)
    base, one = circle(4), [set()]
    fibers = [one, one * 2, one * 3, circle(4), circle(7, (1, 2)), crown(3, 3)]
    bad = 0
    for selection in product(fibers, repeat=4):
        g = lex(base, selection)
        sig, sc, sec, rho, b2, c = assess(g, full=False)
        assert sig >= 1 and sc >= 0 and b2 >= 0 and c <= 1 and 2 * rho <= 1
        bad += int(sec < 0)
    print("C4 ordered fiber tuples", len(fibers) ** 4, "negative stationary second", bad)
    # Irregular maximal completions. Keep positive bilateral laws.
    hits = 0
    for n in range(7, 13):
        arcs = [[(i, j)] for i, j in product(range(n), repeat=2) if i != j]
        for _ in range(1500):
            g = greedy(n, arcs, rng, True)
            if not strong(g) or not bilateral(g) or len(set(map(len, g))) < 2:
                continue
            if min(law(g)[0]) <= 0 or min(law(reverse(g))[0]) <= 0:
                continue
            for h in (g, reverse(g)):
                _, sc, sec, rho, b2, c = assess(h, full=False)
                assert sc == sec >= 0 and rho <= Q(1, 2) and b2 >= 0 and c <= 1
            hits += 1
    assert hits
    print("Irregular SBA trials with two positive laws", hits, "both orientations checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    two_block()
    obstruction()
    minimum_second()
    three_layers(34, 11, 22, 11, Q(37888, 75735))
    three_layers(40, 13, 30, 4, Q(424790207447861, 849474432162642))
    neon()
    stress()
    exhaustive()
    print("All Astra 120 checks passed")
