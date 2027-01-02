"""Astra 164. Exact replays for report.md, zero-based labels throughout.

Channel arrays consist of r blocks of n sparse rows. Each key in a row is
(channel, parity, target), with 0 for the odd coordinate and 1 for the even.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random

PRIME = 1000003
RNG = Random(164)


def mm(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def reduce_rows(rows, p, width=None):
    """Sparse elimination over Q (p = 0) or F_p. Optional augmented columns."""
    basis = {}
    for row in rows:
        v = {j: x % p if p else Fraction(x) for j, x in row.items() if x}
        v = {j: x for j, x in v.items() if x}
        while v:
            i = min(v)
            if width is not None and i >= width:
                break
            if i not in basis:
                c = pow(v[i], -1, p) if p else Fraction(1, v[i])
                basis[i] = {j: (x*c) % p if p else x*c for j, x in v.items()}
                break
            f = v[i]
            for j, x in basis[i].items():
                z = v.get(j, 0) - f*x
                if p:
                    z %= p
                if z:
                    v[j] = z
                else:
                    v.pop(j, None)
    return basis


def dense_rows(a):
    return ({k: x for k, x in enumerate(row) if x} for row in a)


def rank(a, p=PRIME):
    return len(reduce_rows(dense_rows(a), p))


def inverse(a, p):
    n = len(a)
    aug = [row + unit for row, unit in zip(a, eye(n))]
    b = reduce_rows(dense_rows(aug), p, n)
    assert len(b) == n
    out = [[0]*n for _ in a]
    for i in reversed(range(n)):
        for j, x in b[i].items():
            if j >= n:
                out[i][j-n] += x
            elif i != j:
                out[i] = [u - x*v for u, v in zip(out[i], out[j])]
        if p:
            out[i] = [x % p for x in out[i]]
    return out


def kernel(rows, n, p):
    b = reduce_rows(rows, p)
    for j in range(n):
        if j not in b:
            v = {j: 1}
            for i in sorted(b, reverse=True):
                x = -sum(c*v.get(k, 0) for k, c in b[i].items() if k != i)
                if p:
                    x %= p
                if x:
                    v[i] = x
            yield v


def cir(n, steps):
    return [{(i+k) % n for k in steps} for i in range(n)]


def reverse(g):
    return [{j for j, row in enumerate(g) if i in row} for i in range(len(g))]


def union(family):
    return set().union(*family)


def image(g, s):
    return union(g[j] for j in s)


def balls(g, q):
    a = [[set() for _ in g]]
    for _ in range(q):
        a.append([g[i] | image(g, row) for i, row in enumerate(a[-1])])
        assert all(i not in row for i, row in enumerate(a[-1]))
    return a


def clone(g, sizes):
    fibres = []
    start = 0
    for count in sizes:
        fibres.append(set(range(start, start + count)))
        start += count
    return [image(fibres, row) for row, f in zip(g, fibres) for _ in sorted(f)], fibres


def subsets(s):
    s = sorted(s)
    for k in range(len(s)+1):
        for t in combinations(s, k):
            yield set(t)


def empty(r, n):
    return [[{} for _ in range(n)] for _ in range(r)]


def add(t, a, j, parity, i, k, value=1):
    t[a][i][j, parity, k] = t[a][i].get((j, parity, k), 0) + value


def transpose(t):
    result = empty(len(t), len(t[0]))
    for a, block in enumerate(t):
        for i, row in enumerate(block):
            for (j, v, k), c in row.items():
                add(result, a, j, v, k, i, c)
    return result


def supported(t, b):
    for a, block in enumerate(t):
        for i, row in enumerate(block):
            for j, v, k in row:
                radius = a+1 if v else a+1-j
                assert radius >= 0 and (i == k or k in b[radius][i])


def stack(t):
    n = len(t[0])
    return [[row.get((j, 0, k), 0) for j in range(len(t)) for k in range(n)]
            for block in t for row in block]


def pivot(t, p):
    for i in range(len(t[0])):
        assert rank([[row[i].get((j, 0, i), 0) for j in range(len(t))]
                     for row in t], p) == len(t)
    return inverse(stack(t), p)


def action(e):
    table = defaultdict(dict)
    for a, block in enumerate(e):
        for k, row in enumerate(block):
            for (j, v, h), c in row.items():
                table[j, 1-v, k][a, h] = c if v else -c
    return table


def cross(left, table):
    for block in left:
        for row in block:
            z = defaultdict(int)
            for u, x in row.items():
                for y, c in table[u].items():
                    z[y] += c*x
            assert not any(z.values())


def coordinates(b, i):
    return [(j, v, k) for j in range(len(b)-2) for v in range(2)
            for k in sorted(b[j+1 if v else 1][i])]


def equations(table, inputs):
    rows = defaultdict(dict)
    for k, u in enumerate(inputs):
        for y, c in table[u].items():
            rows[y][k] = c
    return rows


def local(b, i, table, inv, p, save=False):
    n, r = len(b[0]), len(b)-2
    dom = coordinates(b, i)
    eq = equations(table, dom)
    assert all(k in b[a+2][i] for a, k in eq)
    m = sum(len(level[i]) for level in b[2:])
    assert len(dom) - m == (r+1)*len(b[1][i]) - len(b[-1][i])
    null = list(kernel(eq.values(), len(dom), p))
    projections = []
    for x in null:
        y = [sum(c*inv[j*n+k][h] for l, c in x.items()
                 for j, v, k in (dom[l],) if not v)
             for h in range((r-1)*n, r*n)]
        projections.append(y)
    s = len(dom) - len(null)
    info = (len(dom), m, s, s + rank(projections, p))
    if save:
        return info, [{dom[k]: c for k, c in x.items()} for x in null]
    return info


def gram_rank(vectors, p):
    """Compute the alternating trace Gram matrix in sparse coordinates."""
    index = defaultdict(list)
    for u, x in enumerate(vectors):
        for key, c in x.items():
            index[key].append((u, c))

    def gram():
        for x in vectors:
            row = defaultdict(int)
            for (j, v, i, k), c in x.items():
                for h, d in index[j, 1-v, k, i]:
                    row[h] += (-c if v else c)*d
            yield row

    return len(reduce_rows(gram(), p))


def left_units(t, b):
    # L(e_ik) has row i equal to tuple-row k. R_a excludes A_(a+2)(k,i).
    return [{(j, v, i, h): c for (j, v, h), c in row.items()}
            for a, block in enumerate(t) for k, row in enumerate(block)
            for i in range(len(block)) if i not in b[a+2][k]]


def trace_ranks(left, e, b, p):
    # Transpose preserves the traced form and changes sides.
    rev = [reverse(x) for x in b]
    return gram_rank(left_units(left, b), p), gram_rank(left_units(transpose(e), rev), p)


def perpendicular_rank(t, b, p):
    """Solve for W-perp independently of the dimension identity."""
    r, n = len(t), len(b[0])
    coords = [(j, v, i, k) for j in range(r) for v in range(2)
              for i in range(n) for k in range(n)]
    ids = {u: k for k, u in enumerate(coords)}
    w = left_units(t, b) + [{(j, v, i, k): 1} for i in range(n)
                            for j, v, k in coordinates(b, i)]
    eqs = ({ids[j, 1-v, k, i]: c if not v else -c
            for (j, v, i, k), c in x.items()} for x in w)
    perp = [{coords[z]: c for z, c in x.items()} for x in kernel(eqs, len(coords), p)]
    return gram_rank(perp, p)


def audit_pair(g, q, left, e, p, check_ranks=True):
    b = balls(g, q)
    supported(left, b)
    supported(e, b)
    table = action(e)
    cross(left, table)
    inv = pivot(left, p)
    assert rank(stack(transpose(e)), p) == len(g)*(q-1)
    info = [local(b, i, table, inv, p) for i in range(len(g))]
    dual = action(transpose(left))
    rev = [reverse(x) for x in b]
    defect = sum(m-s for _, m, s, _ in
                 (local(rev, i, dual, inv, p) for i in range(len(g))))
    ranks = trace_ranks(left, e, b, p) if check_ranks else None
    return info, defect, ranks


def diagonal(g, q, jump):
    t = empty(q-1, len(g))
    for a in range(q-1):
        for i in range(len(g)):
            add(t, a, a, 0, i, i)
            add(t, a, a, 1, i, jump(i, a+1))
    return t


def separated(q, d):
    n, r = q*d+1, q-1
    left, e = empty(r, n), empty(r, n)
    for i in range(n):
        for j in range(r):
            k = (i + (j+1)*d) % n
            add(left, j, j, 0, i, i)
            add(left, j, 0, 1, i, k)
            add(e, (j-1) % r, j, 0, i, i)
            add(e, r-1, j, 1, i, k)
        add(left, 0, 0, 0, i, (i+d) % n, 2)
        add(left, 0, 1, 0, i, i, -2)
    return left, e


def doubled(t, u):
    n = len(t[0])
    z = empty(len(t), n+len(u[0]))
    for side, arr in enumerate((t, u)):
        for a, block in enumerate(arr):
            for i, row in enumerate(block):
                for (j, v, k), c in row.items():
                    add(z, a, j, v, i+n*side, k+n*side, c)
    return z


def tight_tests():
    for q in (3, 4, 5):
        for d in range(1, 5):
            n = q*d+1
            g = cir(n, range(1, d+1))
            p = 0 if n <= 7 else PRIME
            t = diagonal(g, q, lambda i, j: (i+j*d) % n)
            info, dual, (l0, t0) = audit_pair(g, q, t, t, p)
            assert not dual and l0 == t0 and all(x == m == s == h for x, m, s, h in info)
            left, e = separated(q, d)
            info, dual, (l, right) = audit_pair(g, q, left, e, p)
            assert all(x == m == s == h for x, m, s, h in info)
            assert right == 0 and 2*n*((q-3)*d+1) <= l <= 2*dual
            if n <= 7:
                assert perpendicular_rank(left, balls(g, q), p) == l
            print("tight", q, d, "row", info[0], "self", l0, t0,
                  "paired", l, right, "dual loss", dual)
            if d == 1:
                g2 = g + [{n+k for k in row} for row in reverse(g)]
                a, z = doubled(left, transpose(e)), doubled(e, transpose(left))
                info2, loss2, (u, v) = audit_pair(g2, q, a, z, p)
                assert u == v and dual == loss2 == sum(m-s for _, m, s, _ in info2)


def positive_family(q, d, m, count):
    r = q-1
    n = m*r*d
    g = []
    for h in range(count):
        for i in range(n):
            row = {h*n+(i+k) % n for k in range(1, d+1)}
            row.update(u*n+(i+a*r*d+k) % n for u in range(h+1, count)
                       for a in range(m) for k in range(1, d+1))
            g.append(row)
    t = diagonal(g, q, lambda i, j: i - i % n + (i+j*d) % n)
    info, defect, (left, right) = audit_pair(g, q, t, t, PRIME)
    assert not defect and left == right
    updated = [[row.copy() for row in block] for block in t]
    for i, (x, z, s, h) in enumerate(info):
        assert s == z and h == x and x-z == m*d*(count-1-i//n)
        for k in sorted(g[i]):
            if k//n > i//n:
                c = RNG.randrange(1, 17)
                add(updated, r-1, r-1, 0, i, k, c)
                add(updated, r-1, r-1, 1, i, k-k % n+(k+r*d) % n, c)
    updated_info, dual, (l, rt) = audit_pair(g, q, updated, t, PRIME)
    assert info == updated_info and l == rt == left and not dual
    # A nonzero kernel need not remove the coupled rank separation. Include
    # the off-component input matrices when computing both Gram matrices.
    bad_left, bad_e = separated(q, d)
    extra = cir(q*d+1, range(1, d+1))
    joined = g + [{len(g)+k for k in row} for row in extra]
    ll, rr = trace_ranks(bad_left, bad_e, balls(extra, q), PRIME)
    for first in (t, updated):
        data, _, (jl, jr) = audit_pair(joined, q, doubled(first, bad_left),
                                       doubled(t, bad_e), PRIME)
        assert jl-jr == ll-rr > 0 and data[:len(g)] == info
        assert all(x == h and z == s for x, z, s, h in data)
    print("positive", (q, d, m, count), "first and last", info[0], info[-1], "rank", l)


def random_e(b, anchored=False):
    r, n = len(b)-2, len(b[0])
    t = empty(r, n)
    for a in range(r):
        for i in range(n):
            if anchored and a < r-1:
                add(t, a, a+1, 0, i, i)
                continue
            for j in range(r):
                for v in range(2):
                    radius = a+1 if v else a+1-j
                    if radius < 0 or (anchored and not v and j):
                        continue
                    for k in sorted(b[radius][i] | {i}):
                        add(t, a, j, v, i, k, RNG.randrange(1, PRIME))
    return t


def first_nullity(b, i, table):
    inputs = [(j, v, k) for j in range(len(b)-2) for v in range(2)
              for k in sorted(b[1][i] | {i}) if v or not j or (j == 1 and i == k)]
    return len(inputs) - len(reduce_rows(equations(table, inputs).values(), PRIME))


def companion(b, coupled):
    """Independent shift pivots or the signed two-copy construction."""
    n, r = len(b[0]), len(b)-2
    left, e = empty(r, n), empty(r, n)
    for i in range(n):
        for a in range(r-1):
            add(left, a, a+1, 0, i, i)
            add(e, a, a+1, 0, i, i)
            if coupled:
                for k in sorted(b[a+1][i]):
                    c = RNG.randrange(1, PRIME)
                    add(left, a, 0, 0, i, k, RNG.randrange(1, PRIME))
                    add(left, a, 0, 1, i, k, c)
                    add(e, r-1, a+1, 1, i, k, c)
            else:
                for k in sorted(b[1][i]):
                    add(left, a, a, 0, i, k, RNG.randrange(1, PRIME))
        add(left, r-1, 0, 0, i, i)
        add(e, r-1, 0, 0, i, i)
    return left, e


def signed_tests():
    for q in (3, 4, 5):
        r = q-1
        # A control for the inverse algebra only. C_q fails the girth condition.
        d = [[int((j-i) % q == 1) for j in range(q)] for i in range(q)]
        load = [[q*d[i][j] - int(i != j) for j in range(q)] for i in range(q)]
        inv = inverse(load, 0)
        assert mm(load, inv) == eye(q) and min(map(min, inv)) >= 0
        assert all(sum(row) == 1 and row[(i-1) % q] >= Fraction(1, r)
                   for i, row in enumerate(inv))
        for deg in (1, 2, 3, 4):
            n = q*deg+1
            g = cir(n, range(1, deg+1))
            b = balls(g, q)
            left, e = companion(b, True)
            info, _, _ = audit_pair(g, q, left, e, PRIME, False)
            assert all(h == x and s < m for x, m, s, h in info)
            # Two copies of external endpoints, with all t up to q-1.
            for t in range(1, q):
                for group in subsets(g[0]):
                    if not group:
                        continue
                    c = len(image(b[t], group) - g[0])
                    assert c >= Fraction(r*((t-1)*deg + len(group)), r+t)
                    assert 2*c >= (t-1)*deg + len(group)
        # Realizable local strict test. Two private lanes end at a shared fibre.
        g = [set() for _ in range(2*r+2)]
        for start in (1, 1+r):
            g[0].add(start)
            for k in range(r):
                g[start+k].add(start+k+1 if k < r-1 else len(g)-1)
        blown, fibres = clone(g, [1] + [2*r]*(2*r) + [3*r])
        b = balls(blown, q)
        assert q*len(blown[0]) - len(b[q][0]) == r
        for h in g[0]:
            assert len(image(b[r], fibres[h]) | fibres[h]) >= q*len(fibres[h])
        left, _ = companion(b, False)
        inv = pivot(left, PRIME)
        for anchored in (True, False):
            e = random_e(b, anchored)
            supported(e, b)
            table = action(e)
            x, z, s, h = local(b, 0, table, inv, PRIME)
            assert x-z == r and z == s and h == x and first_nullity(b, 0, table) == 0
            if anchored:
                inputs = [(j, 0, k) for j in range(r) for k in sorted(blown[0])]
                inputs += [(0, 1, k) for k in sorted(blown[0])]
                for k in sorted(blown[0]):
                    kept = [u for u in inputs if u[1] or u[2] != k]
                    rows = equations(table, kept)
                    assert len(reduce_rows(rows.values(), PRIME)) == len(kept)
        print("signed controls, local strict row", q, (x, z, s, h), "first nullity 0")


def relation_tests():
    for q in (3, 4, 5):
        g = cir(q+1, (1,))
        powers = [cir(q+1, (k,)) for k in range(q+1)]
        for j in range(1, q):
            for i in range(q+1):
                assert image(g, powers[j][i]) == image(powers[j], g[i]) == powers[j+1][i]
                assert len(powers[q][i]) < q*len(g[i])
        n = 4*q+1
        base = cir(n, (1,))
        ext = cir(n, (1, 3, 4))
        b = balls(base, q)
        balls(ext, q)
        for i in range(n):
            closed = ext[i] | {i}
            residual = {j for j in range(n) if base[j] | {j} <= closed}
            assert residual == {i, (i+3) % n}
            assert residual | image(base, residual) == closed
            assert len(closed - residual) == 2
            assert len(image(b[q], residual) - closed) == q
            assert 1 + q*len(ext[i]) < n
    g = [{1}, {2}, {3}, set()]
    a = balls(g, 3)
    universe = {(i, j) for i in range(4) for j in range(4) if i != j}
    for extra in subsets(universe - {(i, j) for i, row in enumerate(a[2]) for j in row}):
        second = [row | {v for u, v in extra if u == i} for i, row in enumerate(a[2])]
        third = [row | image(g, row) | image(second, g[i]) for i, row in enumerate(second)]
        assert all(a[3][i] <= row for i, row in enumerate(third))
    print("Exact powers, nested closure, and residual fixed points passed.")


def greedy_orientation(n):
    g = [set() for _ in range(n)]
    pairs = list(combinations(range(n), 2))
    RNG.shuffle(pairs)
    for i, j in pairs:
        if RNG.randrange(2):
            i, j = j, i
        if RNG.randrange(3) and i not in image(g, g[j]):
            g[i].add(j)
    balls(g, 3)
    return g


def benchmarks():
    cycle = cir(4, (1,))
    reg = clone(cycle, [2]*4)[0]
    rich = [("C4", cycle), ("I7", cir(7, (1, 2))), ("I10", cir(10, (1, 2, 3))),
            ("balanced", reg), ("irregular", clone(cycle, [1, 2, 4, 8])[0]),
            ("C13", cir(13, (1,))), ("residual-H", cir(13, (1, 3, 4))),
            ("C15", cir(15, (1, 2, 9))),
            ("C4xC3", [{((i//3+1) % 4)*3+(i+a) % 3 for a in (0, 1)}
                        for i in range(12)])]
    # An internal transitive arc. All rows are tight except its tail.
    extra = [row.copy() for row in reg]
    extra[0].add(1)
    assert extra[1] <= extra[0]
    rich.append(("internal", extra))
    for j in range(6):
        rich.append(("orientation"+str(j), greedy_orientation(9+j)))
    for name, g in rich:
        b = balls(g, 3)
        left, _ = companion(b, False)
        inv = pivot(left, PRIME)
        table = action(random_e(b))
        summary = [local(b, i, table, inv, PRIME) for i in range(len(g))]
        destroyed = sum(first_nullity(b, i, table) == 0 for i in range(len(g)))
        hall = all(len(s) <= 2*len(image(g, s) - row)
                   for row in g for s in subsets(row))
        coupled, e = companion(b, True)
        data, _, _ = audit_pair(g, 3, coupled, e, PRIME, False)
        assert hall == all(x == h for x, _, _, h in data)
        if name in ("C4", "I7", "I10", "balanced", "C13"):
            assert all(x == z == s == h for x, z, s, h in summary)
        if name in ("irregular", "internal"):
            assert not hall
        print(name, "sample rows", sorted(set(summary)), "first killed", destroyed,
              "coupled prefix Hall", hall)


def cut_profile(b, t, kernels, actual):
    """Rado min formula versus the rank in a specific update."""
    n = len(b[0])
    values = []
    r = len(t)
    for i in range(n):
        fixed = [row for a, block in enumerate(t[:-1]) for j, row in enumerate(block)
                 if i not in b[a+2][j]]
        allowed = {j for j in range(n) if i not in b[-1][j]}

        def loss(s):
            base = fixed + [t[-1][j] for j in s]
            extra = [z for j in s | {i} for z in kernels[j]]
            return len(reduce_rows(base + extra, PRIME)) - len(base)

        exact = min(map(loss, subsets(allowed)))
        rows = fixed + [actual[-1][j] for j in allowed]
        actual_loss = len(reduce_rows(rows + kernels[i], PRIME)) - len(rows)
        assert exact == actual_loss
        values.append(exact)
    return values


def cut_tests():
    for q in (3, 4, 5):
        n = q+2
        g = cir(n, (1,))
        b = balls(g, q)
        for zero in (True, False):
            if zero:
                t = empty(q-1, n)
                for a in range(q-1):
                    for i in range(n):
                        add(t, a, a, 0, i, i)
                e = t
            else:
                t, e = companion(b, True)
            inv = pivot(t, PRIME)
            table = action(e)
            cross(t, table)
            pairs = [local(b, i, table, inv, PRIME, True) for i in range(n)]
            kernels = [ks for _, ks in pairs]
            codim = sum(m-s for (_, m, s, _), _ in pairs)
            actual = [[row.copy() for row in block] for block in t]
            for i, ks in enumerate(kernels):
                for z in ks:
                    c = RNG.randrange(1, PRIME)
                    for (j, v, k), x in z.items():
                        add(actual, q-2, j, v, i, k, c*x)
            pivot(actual, PRIME)
            # The kernel basis here can have residues rather than integral lifts.
            for block in actual:
                for row in block:
                    z = defaultdict(int)
                    for coord, x in row.items():
                        for y, c in table[coord].items():
                            z[y] += c*x
                    assert all(c % PRIME == 0 for c in z.values())
            gaps = cut_profile(b, t, kernels, actual)
            l, right = trace_ranks(actual, e, b, PRIME)
            perp = perpendicular_rank(actual, b, PRIME)
            assert 2*sum(gaps) == 2*codim + l - perp and right <= perp
            if zero:
                assert gaps == [1]*n and l == right == 0
                assert perpendicular_rank(t, b, PRIME) == 2*codim
            print("Rado cuts", q, "odd only" if zero else "two-copy",
                  gaps, "L, T, perp", l, right, perp)


def saturation_and_stationarity():
    # The residual example has both a uniform stationary law and a signed separator.
    for q in (3, 4, 5):
        n = 4*q+1
        g = cir(n, (1, 3, 4))
        prob = [Fraction(1, n)]*n
        transition = [[Fraction(int(j in row), len(row)) for j in range(n)] for row in g]
        assert mm([prob], transition) == [prob]
        signed = [[int(i == j)+q*int(j in row)-1 for j in range(n)]
                  for i, row in enumerate(g)]
        assert mm([prob], signed) == [[Fraction(-q, n)]*n]
        # Two incidences of one middle vertex are counted once per ordered endpoint.
        count = [[len(row & col) for col in reverse(g)] for row in g]
        assert count == mm([[int(j in row) for j in range(n)] for row in g],
                           [[int(j in row) for j in range(n)] for row in g])
        assert all(not count[j][i] for i, row in enumerate(g) for j in row)
        assert any(count[i][j] for i, row in enumerate(g) for j in row)
    print("Stationary separators and directed two-step incidences passed.")


def _graded_phi(q, d, source):
    """Build one complete graded evaluation matrix in positive-distance coordinates."""
    m = q - 1
    n = 2 * m * d if source else q * d + 1
    balls = [sorted({(start + h) % n for start in (0, m*d) for h in range(k*d)})
             if source else list(range(1, k*d + 1)) for k in range(q + 1)]
    inputs = [(k, v, i) for k in range(m) for v in (0, 1)
              for i in balls[k + 1 if v else 1]]
    outputs = [(h, j) for h in range(m) for j in balls[h + 2]]
    row = {item: [0] * len(inputs) for item in outputs}
    for col, (k, v, i) in enumerate(inputs):
        for h in range(k, m):
            # UD - VC. Coefficients are polynomials in shift H^d.
            z = h - k
            if not z:
                terms = [(0, -1), (1, -2)] if v else [(0, 1)]
            elif source:
                continue
            else:
                terms = [(z + 1, -1)] if v else [(z, z + 1)]
            for shift, value in terms:
                row[h, (i + shift*d) % n][col] += value
    mat = list(row.values())
    p = 0 if d == 1 else 1000003
    assert rank(mat, p) == len(outputs)
    assert len(inputs) - len(outputs) == (2*d if source else 0)
    if source:
        # Every kernel direction vanishes modulo t, although the kernel is nonzero.
        first = [[int(u == i) for u in inputs] for i in inputs if i[0] == 0]
        assert rank(mat + first, p) == len(outputs)


def _graded_zero_divisors(split):
    """Regular representations of alternating ideals on a directed 4-cycle."""
    from itertools import permutations
    a = [[1, 0], [0, 0]] if split else [[0, 0], [1, 0]]
    b = [[0, 0], [0, 1]] if split else a
    basis = []
    for edge in range(4):
        m = [[0] * 8 for _ in range(8)]
        for i in range(2):
            for j in range(2):
                m[2*edge + i][2*((edge + 1) % 4) + j] = (a, b)[edge % 2][i][j]
        basis.append(m)
    assert rank([sum(m, []) for m in basis], 0) == 4
    assert all(mm(x, y) == [[0] * 8 for _ in range(8)] for x in basis for y in basis)
    # Independent row variables. The Leibniz expansion has no nonidentity term.
    perms = [s for s in permutations(range(8))
             if all(i == j or any(m[i][j] for m in basis) for i, j in enumerate(s))]
    assert perms == [tuple(range(8))]


def _graded_matrix_radii():
    from itertools import product
    # Tight products in the 2 by 2 matrix-unit basis. Solve for h from both orders.
    pairs = list(product(range(2), repeat=2))
    for a in product((1, 2, 3), repeat=4):
        for b in product((1, 2, 3), repeat=4):
            h = [max(r[2*i+j] + s[2*j+k] for j in range(2)
                     for r, s in ((a, b), (b, a))) for i, k in pairs]
            assert sum(h) >= sum(a) + sum(b)
            if sum(h) == sum(a) + sum(b):
                delta = [v - a[0] for v in a]
                assert delta == [0, -delta[2], delta[2], 0]
                assert list(b) == [b[0] + v for v in delta]
                assert h == [a[0] + b[0] + v for v in delta]
                assert (a + b).count(min(a + b)) <= 2 * h.count(max(h))


def graded_tests():
    _graded_matrix_radii()
    for m in (2, 3, 4, 5):
        basis = [(v, k, i, j) for v in (0, 1) for k in range(m)
                 for i in range(2) for j in range(2)]
        form = [[(w - v) * int(k + h == m - 1 and i == y and j == x)
                 for w, h, x, y in basis] for v, k, i, j in basis]
        assert all(form[i][j] == -form[j][i] for i in range(len(form))
                   for j in range(len(form)))
        assert rank(form, 0) == rank(form, 2) == len(basis)
        # Truncated convolution respects every tail ideal. Wrapping does not.
        for wrap in (False, True):
            product = [[(i+j) % m if wrap or i+j < m else None
                        for j in range(m)] for i in range(m)]
            for s in range(1, m):
                ideal = all(product[i][j] is None or product[i][j] >= s
                            for i in range(s, m) for j in range(m))
                assert ideal != wrap
    for q in (3, 4, 5):
        for d in (1, 2, 3, 4):
            for source in (False, True):
                _graded_phi(q, d, source)
    for split in (False, True):
        _graded_zero_divisors(split)
    print("Graded residue, triangular maps, invisible source kernels and zero divisors passed.")

def _graded_zero_slots():
    """Exhaust all matrix-unit tables of size two up to radius 3, allowing empty slots."""
    from itertools import product
    pairs = list(product(range(2), repeat=2))
    good = []
    for a in product(range(3), repeat=4):
        for b in product(range(3), repeat=4):
            h = [max(r[2*i+j] + s[2*j+k] for j in range(2)
                     for r, s in ((a, b), (b, a))) for i, k in pairs]
            if max(h) > 3 or sum(h) != sum(a) + sum(b):
                continue
            if [(a+b).count(z)-h.count(z) for z in (1, 2, 3)] == [3, 0, -1]:
                assert a == b and h == [v+1 for v in a]
                good.append(a)
    assert good == [(1, 0, 2, 1), (1, 2, 0, 1)]
    for a in good:
        k = 2 * (a[1] != 0)
        for d in (1, 2, 3, 4):
            # Tight row, |A_j| = j d. The first internal row cannot cover its output.
            dim_in = 2*d*sum(a[k:k+2])
            dim_out = d*sum(v+1 for v in a[k:k+2])
            assert dim_out - dim_in == d


def rado_at_fixed_e(b, e):
    """Test the global, vertex, and prefix families on all subsets."""
    table = action(e)
    n, r = len(b[0]), len(e)
    spaces = {}
    for a in range(r):
        for i in range(n):
            dom = [(j, v, k) for j in range(r) for v in range(2)
                   for h in [a+1 if v else a+1-j] if h >= 0
                   for k in sorted(b[h][i] | {i})]
            eq = equations(table, dom)
            spaces[a, i] = [{dom[j]: c for j, c in vec.items()}
                            for vec in kernel(eq.values(), len(dom), 0)]

    def check(labels, include):
        for s in subsets(labels):
            rows = ({k: c for k, c in row.items() if include(k)}
                    for label in s for row in spaces[label])
            if len(reduce_rows(rows, 0)) < len(s):
                return False
        return True

    whole = check(spaces, lambda k: not k[1])
    diag = all(check([(a, i) for a in range(r)], lambda k: not k[1] and k[2] == i)
               for i in range(n))
    first = [key for key in spaces if key[0] < r-1]
    prefix = all(check(first, lambda k: k not in set(coordinates(b, i)))
                 for i in range(n))
    return whole, diag, prefix


def small_rado_tests():
    g = cir(4, (1,))
    b = balls(g, 3)
    a = diagonal(g, 3, lambda i, j: (i+j) % 4)
    _, e = separated(3, 1)
    for good in (a, e):
        assert all(rado_at_fixed_e(b, good))
    generic = random_e(b)
    assert not any(rado_at_fixed_e(b, generic))
    # Exhaust subsets of the available diagonal shifts over F_2.
    n = 5
    g = cir(n, (1,))
    b = balls(g, 3)
    for mask in range(1 << (2*n)):
        t = empty(2, n)
        for j in range(2):
            for i in range(n):
                add(t, j, j, 0, i, i)
                if mask & (1 << (j*n+i)):
                    add(t, j, j, 1, i, (i+j+1) % n)
        table = action(t)
        pairs = [local(b, i, table, eye(2*n), 2, True) for i in range(n)]
        ks = [rows for _, rows in pairs]
        adj = [{k for row in rows for (j, v, k), c in row.items()
                if j == 1 and not v and c % 2} for rows in ks]
        for i in range(n):
            allowed = {k for k in range(n) if i not in b[-1][k]}
            fixed = [t[0][k] for k in range(n) if i not in b[2][k]]
            loss = min(len(reduce_rows(fixed + [t[-1][k] for k in s] +
                                       [row for k in s | {i} for row in ks[k]], 2))
                       - len(fixed) - len(s) for s in subsets(allowed))
            reach = set(adj[i])
            for _ in range(n):
                reach |= image(adj, reach)
            if i in reach:
                assert loss >= 1
            bad = any(i in b[j+2][k] for x in reach | {i} for row in ks[x]
                      for (j, v, k), c in row.items() if not v and c % 2)
            assert (loss > 0) == bad
    print("Fixed-E Rado tests and 1024 binary cut profiles passed.")


def weighted_matching_tests():
    """Unequal weights, exact loads and full rectangular row tests."""
    for q in (3, 4, 5):
        h = q+1
        g, _ = clone(cir(h, (1,)), [h] + [1]*q)
        for i in range(h):
            g[i].add((i+1) % h)
        b = balls(g, q)
        w = [1]*h + [h]*q

        def mass(s):
            return sum(w[k] for k in s)

        for i, row in enumerate(g):
            d = mass(row)
            assert w[i]+q*d == sum(w)
            for s in subsets(row):
                if not s:
                    continue
                for t in range(1, q):
                    outside = mass(image(b[t], s) - row)
                    alpha = Fraction(q-1, q)**t
                    assert outside >= (1-alpha)*sum(w)-d+alpha*mass(s)
                    assert 2*outside > (t-1)*d+mass(s)
                    if row == s:
                        assert outside*q > (q-1)*(1-alpha)*sum(w)
        a, _ = clone(g, w)
        left, e = companion(balls(a, q), True)
        data, _, _ = audit_pair(a, q, left, e, PRIME, False)
        assert all(x == t for x, _, _, t in data)
    print("Nonuniform exact loads, external cuts and rectangular couplings passed.")


def coefficient_tests():
    """Order-two matrices in non-coordinate bases. Check both product orders."""
    from itertools import product

    def nonzero(products):
        return any(any(row) for row in products)

    units = [[[int(2*i+j == h) for j in range(2)] for i in range(2)] for h in range(4)]
    # With full input spans, every unit must have an orientation. Mixed
    # multiplication into incomparable pairs must vanish in both orders.
    assignments = []
    for signs in product((0, 1), repeat=8):
        if all(signs[i] == signs[4+j] or
               not (nonzero(mm(x, y)) or nonzero(mm(y, x)))
               for i, x in enumerate(units) for j, y in enumerate(units)):
            assignments.append(signs)
    assert assignments == [(0,)*8, (1,)*8]
    # D is the maximal weight of a monomial of det(sum z_i e_i).
    def det2(x):
        return x[0]*x[3]-x[1]*x[2]

    for _ in range(12):
        basis = [[RNG.randrange(-3, 4) for _ in range(4)] for _ in range(4)]
        if rank(basis, 0) < 4:
            continue
        pairs = {(i, i) for i in range(4) if det2(basis[i])}
        for i, j in combinations(range(4), 2):
            if det2([x+y for x, y in zip(basis[i], basis[j])]) != det2(basis[i])+det2(basis[j]):
                pairs.add((i, j))
        for a in product(range(1, 5), repeat=4):
            assert 2*max(a[i]+a[j] for i, j in pairs) >= sum(a)
    print("Non-coordinate determinant inequality and mixed directions passed.")


def main():
    relation_tests()
    tight_tests()
    for args in [(3, 1, 2, 2), (3, 2, 2, 3), (4, 1, 3, 2), (5, 1, 2, 2)]:
        positive_family(*args)
    signed_tests()
    benchmarks()
    cut_tests()
    saturation_and_stationarity()
    graded_tests()
    _graded_zero_slots()
    small_rado_tests()
    weighted_matching_tests()
    coefficient_tests()
    print("Astra 164 exact checks passed.")


if __name__ == "__main__":
    main()
