#!/usr/bin/env python3
"""Astra 130. Independent exact-arithmetic replay. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import combinations, product, combinations_with_replacement
from math import gcd, factorial


def exact_solve(rows):
    n = len(rows)
    a = [r.copy() for r in rows]
    for i in range(n):
        h = next(j for j in range(i, n) if a[j][i])
        a[i], a[h] = a[h], a[i]
        for j in range(i + 1, n):
            if a[j][i]:
                d = gcd(a[i][i], a[j][i])
                u, v = a[i][i] // d, a[j][i] // d
                a[j] = [u * s - v * t for s, t in zip(a[j], a[i])]
    w, den = [0] * n, 1
    for i in reversed(range(n)):
        z = den * a[i][-1] - sum(s * t for s, t in zip(a[i], w))
        d = gcd(z, a[i][i])
        f = a[i][i] // d
        den *= f
        w = [t * f for t in w]
        w[i] = z // d
    if den < 0:
        den, w = -den, [-t for t in w]
    assert all(sum(s * t for s, t in zip(r, w)) == den * r[-1] for r in rows)
    return w, den

def transpose(g):
    h = [set() for _ in g]
    for i, row in enumerate(g):
        for j in row:
            h[j].add(i)
    return h

def eligible(g):
    h = transpose(g)
    for i, row in enumerate(g):
        if i in row or row & h[i] or any(g[j] & h[i] for j in row):
            return False
    for z in (g, h):
        seen, queue = {0}, [0]
        while queue:
            d = z[queue.pop()] - seen
            queue.extend(d)
            seen.update(d)
        if len(seen) != len(g):
            return False
    return True

def assess(g, laws=False):
    assert eligible(g)
    n, h = len(g), transpose(g)
    V = range(n)
    x, a = exact_solve([[int(i == j) + 3 * int(j in g[i]) for j in V] + [1] for i in V])
    if min(x) <= 0:
        return None
    s, t = ([sum(x[j] for j in row) for row in z] for z in (g, h))
    system = [[s[i] * int(i == j) - x[i] * int(j in h[i]) for j in V] + [0] for i in V]
    m, b = exact_solve(system[:-1] + [[1] * (n + 1)])
    assert min(m) > 0 and sum(m) == b
    k = [m[i] + 3 * sum(m[j] for j in h[i]) for i in V]
    assert all(k[i] * x[i] == a * m[i] for i in V)
    c = F(sum(u * v for u, v in zip(m, k)), b * b)
    w = [sum(x) - x[i] - 2 * s[i] - t[i] for i in V]
    u = F(sum(m[i] * w[i] for i in V), a * b)
    v = F(sum(m[i] * k[i] * w[i] for i in V), a * b * b)
    e = sum(x[i] * x[j] * (k[i] - k[j]) ** 2 for i, j in combinations(V, 2) if j not in g[i] | h[i])
    assert v == 1 - c + F(e, a * a * b * b)
    gap1 = sum(m[i]*(t[i]-s[i]) for i in V)
    gap2 = sum(m[i]*k[i]*(t[i]-s[i]) for i in V)
    edges = sum(x[i]*x[j]*(k[i]-k[j])**2 for i in V for j in g[i])
    assert gap1 >= 0 and gap2*a == edges
    assert u == F(sum(x)-a, a)-F(gap1, a*b)
    assert v == F(sum(x)-a, a)*c-F(gap2, a*b*b)
    assert b*b*c == sum(i*i for i in m)+3*sum(m[i]*m[j] for i in V for j in g[i])
    assert F(sum(x), a) * c >= 1 and 1 >= c and min(u, v) >= 1 - c
    if laws:
        return [F(y,a) for y in x], [F(y,b) for y in m]
    return F(sum(x), a), c, u, v

def cyc(n, d=1):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]

def anchored(n):
    for l in range(4, n + 1):
        codes = [s for s in product(range(3), repeat=l)
                 if all((s[i], s[(i+1) % l]) != (1, 2) for i in range(l))]
        edges = list(combinations(range(l, n), 2))
        for rows in combinations_with_replacement(codes, n - l):
            if not all(rows <= tuple(sorted(s[i:] + s[:i] for s in rows)) for i in range(1, l)):
                continue
            g = cyc(l) + [set() for _ in rows]
            for i, row in enumerate(rows, l):
                for j, a in enumerate(row):
                    if a == 1:
                        g[i].add(j)
                    if a == 2:
                        g[j].add(i)
            for tags in product(range(3), repeat=len(edges)):
                w = [r.copy() for r in g]
                for (i, j), t in zip(edges, tags):
                    if t == 1:
                        w[i].add(j)
                    if t == 2:
                        w[j].add(i)
                if eligible(w) and all(w[j] - w[i] for i, r in enumerate(w) for j in r):
                    yield w

def audit_family(graphs):
    l = [0] * 7
    for g in graphs:
        l[0] += 1
        a = assess(g)
        if a is not None:
            sigma, c, u, v = a
            l[1] += 1
            l[2] += int(c == 1)
            l[3] += int(u < v)
            l[4] += int(u > v)
            l[5] += int(u == 0)
            l[6] += int(v == 0)
    return l

def g25():
    x = [{1, 2, 3, 4}, {2, 3, 5, 6}, {4, 5, 6, 7}, {4, 5, 6, 7}, {5, 6, 7, 8},
         {6, 7}, {7}, {8}, {1}, set(), set(), set()]
    for i in range(5,9):
        x[i].update((9, 10, 11))
    for i in range(9,12):
        x[i].update(range(12,16))
    x += [{12 + j for j in r} for r in cyc(13, 4)]
    x[12].add(0)
    return x

def flips(g):
    yield g
    for i in range(len(g)):
        for j in range(len(g)):
            if i != j:
                z = [r.copy() for r in g]
                z[i] ^= {j}
                if eligible(z):
                    yield z

def cycle_blowups():
    for n in (4, 5, 7):
        for sizes in product((1, 2, 3), repeat=n):
            if all(sizes <= sizes[j:] + sizes[:j] for j in range(1,n)):
                blocks = [set(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(n)]
                yield [blocks[(i+1) % n] for i, size in enumerate(sizes) for _ in range(size)]

def split_subdivide():
    for n in (4, 5, 7, 10, 13):
        x = cyc(n, (n - 1) // 3)
        for i in sorted(x[0]):
            for mode in range(3):
                z = [r.copy() for r in x] + [set()]
                z[0].remove(i)
                z[0].add(n)
                z[n].add(i)
                if mode == 1:
                    z[n].update(x[0] - {i})
                if mode == 2:
                    for j in transpose(x)[i] - {0}:
                        z[j].add(n)
                if eligible(z):
                    yield z
        for j in sorted(x[0]):
            z = [r.copy() for r in x] + [x[0] - {j}]
            if z[n]:
                for i in transpose(x)[0]:
                    z[i].add(n)
                yield z

def multipartite(k):
    n = 5 * k
    for bits in product((0,1), repeat=7):
        if not any(bits):
            continue
        g = cyc(n, 2)
        for i, bit in enumerate(bits):
            if bit:
                g[i].remove(i + 2)
                g[i].add(i + k + 1)
        for mode in range(2):
            w = [row.copy() for row in g]
            if mode:
                w[7].add(7 + (5 if k == 3 else 3))
            assert all((i-j) % k for i, row in enumerate(w) for j in row)
            yield w

def ear(d, length):
    n = 3 * d + 1
    g = cyc(n, d)
    g[0].remove(1)
    g[0].add(n)
    for j in range(length):
        g.append(set(range(1, d)) | {n+j+1 if j+1<length else d})
    return g

def obstruction_replay():
    f = [{1}, {2}, {3}, {0, 4}, {1}]
    g = [r | {5} for r in f] + [{6}, {7}, set(range(5))]
    x, p = assess(f, True)
    y, m = assess(g, True)
    alpha = F(644, 2657)
    assert y[:5] == [alpha * a for a in x]
    mu = [F(a, sum(m[:5])) for a in m[:5]]
    def var(w):
        return sum(F(a*a*sum(x), b) for a, b in zip(w, x)) - 1
    assert var(mu) == F(18123284159404736, 44224744809364175075)
    assert var(p) == F(103302645, 20173373089)
    assert alpha * alpha * var(p) < var(mu) < alpha * var(p)
    for d in (2, 3, 5, 8):
        n = 3*d + 1
        g = ear(d, n)
        sigma, c, _, _ = assess(g)
        x, m = assess(g, True)
        assert all(a == F(1,n) for a in x)
        assert all(m[n+j] * d ** (j+1) == m[0] for j in range(n))
        assert sigma == 2 and c >= (1-F(1, d*(d-1))) ** 2
    assert assess(g25()) is None
    g = g25()
    g[5].remove(6)
    sigma, c, _, _ = assess(g)
    assert sigma == F(36649106351, 19661840450) and c > F(99, 100)

def finite_replay():
    families = [(str(n), anchored(n)) for n in range(4, 8)]
    families += [
        ('blowups', cycle_blowups()), ('splits', split_subdivide()),
        ('G25', flips(g25())),
        ('circulants', (z for d in range(2, 7) for z in flips(cyc(3*d+1, d)))),
        ('three-part', multipartite(3)), ('four-part', multipartite(4))]
    counts = [(1, 1, 1), (2, 2, 0), (31, 19, 0), (1269, 425, 3),
              (390, 390, 1), (42, 16, 0), (379, 18, 0), (295, 89, 5),
              (254, 131, 0), (254, 127, 0)]
    assert tuple(map(sum, zip(*counts))) == (2917, 1218, 10)
    assert len(families) == len(counts)
    for (name, gs), (trials, positive, tight) in zip(families, counts):
        assert audit_family(gs) == [trials, positive, tight, 0, positive-tight, tight, tight]
        print(name, trials, positive, tight)
    obstruction_replay()


def score_order_replay():
    # Both strict orderings occur. Compare ears of consecutive lengths.
    assert assess(cyc(5)) == (F(5, 4), F(4, 5), F(1, 4), F(1, 5))
    for n, lo, hi in [(99, -2, -1), (100, 23, 24)]:
        g = cyc(34, 11)
        g[0].remove(11)
        g[0].add(34)
        for i in range(34, n):
            out = set(range(1, 11)) if i < 37 else {11, 20, 21, 22, 29, 30, 31, 32, 33, 34}
            g.append(out | {i+1 if i+1 < n else 1})
        assert all(len(r) == 11 for r in g)
        sigma, c, u, v = assess(g)
        assert sigma == F(n, 34) and F(994, 1000) < c < F(995, 1000)
        assert lo < 10**6 * (v - u) < hi and min(u, v) > 1


def vector_solve(mat, rhs):
    """Solve a rational system independently of the integer elimination."""
    n = len(rhs)
    aug = [[F(z) for z in row]+[F(y)] for row, y in zip(mat, rhs)]
    for i in range(n):
        j = next(k for k in range(i, n) if aug[k][i])
        aug[i], aug[j] = aug[j], aug[i]
        pivot = aug[i][i]
        aug[i] = [z * pivot**-1 for z in aug[i]]
        for j in range(n):
            if i != j:
                a = aug[j][i]
                aug[j] = [u - a*v for u, v in zip(aug[j], aug[i])]
    result = [row[-1] for row in aug]
    assert [sum(z*y for z, y in zip(row, result)) for row in mat] == rhs
    return result


def stationary_identities():
    assert 2*F(5, 4)**2 < F(15, 4)
    assert F(1, 6) < F(5, 12)**2 and 2*F(7, 8)*F(17, 12)**2 < F(15, 4)
    assert F(4, 9) + F(5, 9) == 1 and F(5, 9)*F(4, 15) == F(4, 27)
    # A1 polarization in a single coordinate. A8 recurrence and derivative.
    for i, j, h in product(range(6), repeat=3):
        a, x, y = F(i, 6), F(j-2, 3), F(h-2, 3)
        assert a*(x-a*y)**2 - a*a*(x-y)**2 == a*(1-a)*(x*x-a*y*y)
        q, d, t = 3+i, F(j-3, 4), F(h, 5)
        b = F(q+1+d, q)
        c = F(1-t, q*b)
        z = F(q, 1-c) - (q+1)
        assert z * (q+d+t) == -((q+1)*t+d)
        assert (q+1)*(q+d+t) - ((q+1)*t+d) == q*(q+1+d)
        assert (q+1)*(q+d+t) - 3*((q+1)*t+d) == (q-2)*(q+1+d)+2*(q+1)*(1-t)
        assert z*z <= d*d*F(1, 4) + t

    def action(r, a):
        return [sum(i*j for i, j in zip(r, col)) for col in zip(*a)]

    def dot(r, s, p):
        return sum(F(i*j, z) for i, j, z in zip(r, s, p))

    def sub(r, s):
        return [i-j for i, j in zip(r, s)]

    fiber = [{1}, {2}, {3}, {0, 4}, {1}]
    g = [r | {5} for r in fiber] + [{6}, {7}, set(range(5))]
    x, m = assess(g, True)
    y, psi = assess(fiber, True)
    p = [F(v, sum(y)) for v in y]
    A = [[(int(i==j) + 3*int(j in row))*y[j] for j in range(5)]
         for i, row in enumerate(fiber)]
    alpha = F(x[0], y[0])
    mu = [F(v, sum(m[:5])) for v in m[:5]]
    assert action(psi, A) == psi
    assert [(1-alpha)*u+alpha*v for u, v in zip(p, action(mu, A))] == mu
    u = sub(psi, p)
    w = vector_solve([[int(i==j) - alpha*A[j][i] for j in range(5)] for i in range(5)], u)
    b = action(w, A)
    v = sub(mu, p)
    assert sum(w) == 0 and v == [alpha*z for z in sub(w, b)]
    X = sum(x[:5])
    lam = F(alpha, X)
    lam_actual = sum(mu[i]*mu[j]*(int(i == j)+3*int(j in fiber[i]))
                     for i in range(5) for j in range(5))
    assert lam_actual == lam+F(dot(v,v,p), X)
    assert 1-lam_actual > (1-alpha)**2*F(4,15)*(1-lam)
    z = [sum(m[:5])] + m[5:]
    assert 4*(lam_actual*z[0]**2 + sum(i*i for i in z[1:])) < 1
    assert assess(g)[1] == (lam_actual*z[0]**2 + sum(i*i for i in z[1:])
                            + 3*sum(a*b0 for a,b0 in zip(z,z[1:]+z[:1])))
    assert 2*dot(b, b, p) <= 3*sum(y)*dot(w, w, p)
    assert alpha*dot(u, u, p)-dot(v, v, p) == alpha*(1-alpha)*(dot(w, w, p)-alpha*dot(b, b, p))

    # Arbitrary-cut formula, excursion reward and pinned Kac-Poisson leveling.
    for graph in (g, cyc(5), ear(2, 3)):
        x, m = assess(graph, True)
        n = len(graph)
        V = range(n)
        M = [[int(i==j)+3*int(j in graph[i]) for j in V] for i in V]
        L = [[M[i][j]*x[j] for j in V] for i in V]
        h = action(m, M)
        reward = [1-v for v in h]
        C = sum(a*b for a, b in zip(m, h))
        assert action(m, L) == m and all(sum(row)==1 for row in L)
        for mask in range(1, (1<<n)-1):
            T = [i for i in V if (mask>>i)&1]
            S = [i for i in V if i not in T]
            X, z = sum(x[i] for i in T), sum(m[i] for i in T)
            p = [F(x[i], X) for i in T]
            mu = [F(m[i], z) for i in T]
            Q = [[L[i][j] for j in T] for i in T]
            arrival = [F(sum(m[i]*L[i][j] for i in S), z) for j in T]
            tau = sum(arrival)
            assert tau > 0 and sub(mu, action(mu, Q)) == arrival
            r = [F(i, tau) for i in arrival]
            d, e = sub(mu, p), sub(r, p)
            quad = sum(mu[i]*M[a][b]*mu[j] for i, a in enumerate(T) for j, b in enumerate(T))
            assert X*quad == 1-tau + dot(d, d, p) - tau*dot(e, d, p)
            H = [[int(i==j)-L[i][j] for j in T] for i in T]
            def compress(f):
                u = vector_solve(H, [f[j] for j in T])
                return [f[i]+sum(L[i][j]*v for j, v in zip(T, u)) for i in S]
            c = F(1-C, 1-z)
            rhs = compress(reward)
            tr = list(zip(*(compress([L[i][j] if i in T else 0 for i in V]) for j in S)))
            tr = [[entry+L[i][j] for j, entry in zip(S, row)] for i, row in zip(S, tr)]
            assert all(sum(row)==1 for row in tr)
            assert action([m[i] for i in S], tr) == [m[i] for i in S]
            mat = [[int(i==j)-tr[i][j] for j in range(1,len(S))] for i in range(1,len(S))]
            phi = [F(0)] + vector_solve(mat, [c-z0 for z0 in rhs[1:]])
            assert all(g0+phi[i]-sum(a*b for a, b in zip(row, phi))==c
                       for i, (g0, row) in enumerate(zip(rhs, tr)))
    print("A1-A5  reset, all cuts on three graphs, Poisson rewards and score obstructions passed")


def global_bounds():
    """G2. Generate the rational witnesses by bisection; replay via integer powers."""
    bounds = [0, 1000]
    methods = [0, 0, 0]

    def rule(q, c):
        if c == 1000:
            return 0
        a = F(c - 1000, c)
        if a ** (q // 2) + a ** (q - q // 2) <= 1:
            return 0
        if q >= 3 and a ** (q // 3) * ((1 + a) * F(1, 2) if q % 3 == 2 else 1) <= F(131, 200):
            return -1
        power = c
        for t in range(1, q - 1):
            power *= a
            if power <= bounds[q - t - 1]:
                return t
        return None

    for q in range(2, 127):
        lo, hi = 1000, 1000 * q + 1
        while hi > lo + 1:
            mid = (hi + lo) // 2
            if rule(q, mid) is not None:
                lo = mid
            else:
                hi = mid
        c, u = lo, lo - 1000
        v = rule(q, c)
        assert v is not None and (hi > 1000 * q or rule(q, hi) is None)
        if v == 0:
            r, s = q // 2, q - q // 2
            assert u**r * c**(s-r) + u**s <= c**s
            methods[0] += 1
        elif v == -1:
            r = q // 3
            f, g = (c+u, 2*c) if q % 3 == 2 else (1, 1)
            assert r and 200 * u**r * f <= 131 * c**r * g
            methods[1] += 1
        else:
            assert 1 <= v <= q-2 and u**v <= bounds[q-v-1] * c**(v-1)
            methods[2] += 1
        bounds.append(c)
    vals = [(F(1000*q, bounds[q]), q) for q in range(2, 127)]
    assert max(vals) == (F(10000, 7879), 10) and max(vals)[0] < F(127, 100)
    assert methods == [4, 14, 107]
    assert bounds[116] == 96677
    assert [max(q for ratio, q in vals if ratio > cap) for cap in (F(5, 4), F(6, 5))] == [26, 115]
    assert 45 * F(6, 5)**2 == F(324, 5) < 65 and 127 - 11 == 116
    for q in range(116, 134):
        assert (F(q, 6) + 10)**2 <= 8*q
    assert (134 - 117)**2 >= 2*134
    # Clearing denominators leaves polynomials of degree at most 6.
    for k in range(16, 26):
        d = k*k - 4*k + 20
        assert 0 < d < k**3
        for t in (k-1, k):
            p = F(2*(t+1), k) + F((t+1)**2, k**3) - 1 - F(t*(t-1), d)
            assert p == (F(14*k+20, k*d) if t+1 == k else
                         F(10*k**3+53*k*k+36*k+20, k**3*d))
    for length in (2, 3):
        for labels in product(range(2), repeat=length):
            assert sum(i != j for i, j in zip(labels, labels[1:] + labels[:1])) <= 2
    print("G1-G3  125 integer certificates, rules", methods, "peak 10000/7879 at q=10; both tails passed")


def record_arithmetic():
    # R1-R7. Test the extremal values used in all monotone comparisons.
    Q = 10**7
    assert (1 << 23) < Q < (1 << 24)
    assert 3000**2 <= Q and F(499, 500) > F(100, 127)
    assert 4 + 1 >= 3 + 2 and 14-4 == 10
    assert 5 * (1-3*F(1,1000)) - 4 * (1+F(1,1000)) == 1-F(19,1000)
    assert 800 * (24+4) * 400 <= Q and 800 * (25+4) * 400 <= (1 << 24)
    assert 800**800 > 2 * 799**800
    f, e = F(1, 1000), F(1, Q)
    assert 2*(1+f) + (1+f) < 4 and 3*(1+f)+F(1, 100) < 4
    assert 4*(1+f)-1 < 4 and 1+f+F(1, 100) < 2
    assert F(66, 100)+3*(F(3, 100)+e)+F(2, 400)+F(4, 200) < F(100, 127)
    assert F(100, 127)*Q >= 100*(1+f)
    assert F(3, 100) - max(2*f, F(1, 100)) >= F(1, 200)
    assert 3*(f+F(1, 100)) < 1 and 7*f < 1
    assert 2*(3*f+e) < 1 and F(13, 20)+e <= F(66, 100) < 1-3*f
    assert F(7, 20) > max(3*f + e, f+e, F(1, 3))
    assert 14*f <= F(1, 70)
    assert 5*(1-3*f) > 4*(1+f)+4*e
    assert F(3, 20)-2*e >= 10*(F(1, 70)+e)
    assert F(512, 210) > 2*(1+f)*(1+e) and 6*f < F(1, 2)
    # All dyadic block changes and every integer window for representative m.
    for m in (1, 2, 17, 101):
        width = (1000*m+69)//70
        assert 14*m <= width and 4*m+1 >= 3*m+2
        for i in range(14*m, 11*width):
            # Monotonicity gives the minimum at the left end.
            assert 2*(1 << ((i-14*m)//width)) >= 1 << (i//width)
    assert 2**9 == 512
    for q, m, n, t, count in product(range(10, 14), range(1, 5), range(8, 12), (0, 1), range(1, 5)):
        d = q+m
        size = d-t
        charge = 2*n-2*size-(q+2)*d+2+count-1
        assert size*(q-2)-charge == q*size + (q+2)*d - 2*n-count-1
        assert q*size - (q-2)*d - count-1 >= 2*d - q - count-1 >= 0
    print("R1-R7  repair, shell, eligibility and dyadic averaging inequalities passed")


def b1_balls(rows, source):
    seen = 1 << source
    layer = seen
    balls = [seen]
    while layer:
        nxt = 0
        while layer:
            bit = layer & -layer
            nxt |= rows[bit.bit_length() - 1]
            layer ^= bit
        layer = nxt & ~seen
        if layer:
            seen |= layer
            balls.append(seen)
    return balls


def b1_mask(vertices):
    return sum(1 << v for v in vertices)


def b1_check_graph(arcs, q, d):
    rows = [b1_mask(row) for row in arcs]
    n = len(rows)
    full = (1 << n) - 1
    incoming = [0] * n
    for v, row in enumerate(arcs):
        assert len(row) == d and v not in row
        for z in row:
            incoming[z] |= 1 << v
    for v in range(n):
        balls = b1_balls(rows, v)
        assert balls[-1] == full
        assert not (balls[min(q - 1, len(balls) - 1)] & incoming[v])
    return rows


def b1_model(q, m, mode):
    # A directed interval core keeps every row at the same degree.
    # mode 0 uses one trap, 1 uses two linked traps, 2 shortens one route.
    d = q + 1 + m
    count = 1 if mode == 0 else 2
    size = q * d + (1 if mode == 0 else 3 * d + 1)
    arcs = [{(v + step) % size for step in range(1, d + 1)}
            for v in range(size)]
    padding = set(range(d - 1))

    def fresh(number):
        start = len(arcs)
        arcs.extend(set() for _ in range(number))
        return list(range(start, start + number))

    roots = fresh(count)
    cycles = [fresh(q + 1) for _ in roots]
    trees = [fresh(m) for _ in roots]
    exits = [list(range(d - 1))] if mode == 0 else [fresh(d - 1) for _ in roots]
    for i, root in enumerate(roots):
        u, x, e = cycles[i], trees[i], exits[i]
        portal = q * d + i
        arcs[portal].remove((portal + 1) % size)
        arcs[portal].add(root)
        arcs[root].update(u + x)
        for j, v in enumerate(u):
            arcs[v].update(e + [u[(j + 1) % (q + 1)]])
        for v in x:
            arcs[v].update(u + e[:m])

    k = q // 2
    if mode:
        assert m > 0 and k >= 2
        for i, h in enumerate((k, q - k)):
            e = exits[i]
            gate = e[0] if i == 1 and mode == 2 else e[-1]
            for v in e:
                if v != gate:
                    arcs[v].update(range(d))
            chain = [gate] + fresh(h - 2) + [trees[1 - i][0]]
            for v, z in zip(chain, chain[1:]):
                arcs[v].update(padding | {z})

    rows = b1_check_graph(arcs, q, d)
    for root, u, x, e in zip(roots, cycles, trees, exits):
        trap = b1_mask(u + x)
        b = b1_balls(rows, root)
        assert b[1] ^ b[0] == trap
        assert b[2] ^ b[1] == b1_mask(e)
        assert b[2].bit_count() - 1 == 2 * d - 1
        assert all(rows[z] & trap and not rows[z] & ~(trap | b1_mask(e))
                   for z in u + x)
        assert all((rows[z] & trap).bit_count() == 1 for z in u)
        assert all(rows[z] & trap == b1_mask(u) for z in x)
        if mode == 0:
            for z in u + x:
                b = b1_balls(rows, z)
                for r in range(1, (q + 1) // 2 + 1):
                    expected = r * d + (r - 1 if z in u else 0)
                    assert b[r].bit_count() - 1 == expected
    if mode:
        for i, h in enumerate((k, q - k)):
            target = 1 << trees[1 - i][0]
            other = b1_mask(cycles[1 - i])
            for z in cycles[i]:
                b = b1_balls(rows, z)
                assert target & (b[h] ^ b[h - 1])
                assert not other & b[h]
                # Early access to an exit of the opposite trap prevents activation.
                assert b[h + 1] & b1_mask(exits[1 - i])
            short = i == 1 and mode == 2
            dxy = h if short else h + 1
            b = b1_balls(rows, trees[i][0])
            assert target & (b[dxy] ^ b[dxy - 1])
    return len(rows)


def b1_witnesses():
    cases = [(7, 0, 0), (11, 1, 0), (17, 3, 0), (23, 5, 0),
             (9, 1, 1), (10, 2, 1), (11, 2, 2), (12, 1, 2)]
    sizes = [b1_model(*case) for case in cases]
    assert sizes == [66, 158, 380, 698, 182, 228, 260, 275]
    print("B1 finite witnesses", len(cases), "orders", sizes)


def verify_variable_prices():
    """P1 through P4. All polynomial identities have degree at most four per variable."""
    R = F
    mu = R(4, 5)
    one = R(1)
    half = R(1, 2)
    threshold = R(7, 10)
    grid = [R(i, 8) for i in range(9)]

    def price(z):
        return z * (4 + z) * R(1, 5)

    def stop(z):
        return (1 - z) * (1 + half * z)

    def taylor(y, n):
        return sum(y**j * R(1, factorial(j)) for j in range(n + 1))

    # P2 and P5, with c, b, e independent symbols for the exponentials.
    # The middle branch integrates to e-c. The last adds f(e-cb) to cb-c.
    for f in grid:
        for c in range(1, 5):
            for b in range(1, 5):
                for e in range(1, 5):
                    last = c * (b - 1) + f * (e - c * b)
                    assert last == e * (f + (1 - R(1, b) - f) * R(c * b, e))
                    assert last - (e - 1) * f == f + c * ((1 - f) * b - 1)
                    assert e - c - (e - 1) * f == f + c * ((1 - f) * R(e, c) - 1)
    assert taylor(mu, 2) > 2
    exp_upper = taylor(mu, 3) + mu**4 * R(1, 24) * R(1 - mu * R(1, 5))**-1
    assert R(223, 100) - exp_upper == R(137, 31500)
    y = R(16, 15) - R(1, 23400)
    assert taylor(y, 4) > R(26, 9)
    assert 1 - 2 * threshold**2 > 0
    assert 4*F(1,5) == mu and F(4,5) == 2**2*F(1,5)
    assert price(threshold) == R(329, 500) > R(1967, 3000) == R(7, 15) * (1 + stop(threshold))
    assert 1 + stop(R(2, 3)) == R(13, 9)
    # Nine distinct rational arguments certify the coefficient identities.
    for a in grid:
        k = stop(a)
        e = 1 + k
        f = price(a)
        assert f == a - R(1, 5) * a * (1 - a)
        assert 1 - f == R(1, 5) * (1 - a) * (5 + a)
        assert (4 + a) * (1 + half * a) - (5 + a) * (mu + R(43, 100) * a) == a * R(1, 20) + R(7, 100) * a**2
        assert R(9, 13) * e - 1 - mu * (1 - a) == -R(4, 15) + R(1, 23400) - R(9, 26) * (a - R(59, 90))**2
        assert half * e - 1 - mu * (1 - a) == -mu + R(11, 20) * a - a**2 * R(1, 4)
        assert f * k - R(11, 20) * a + R(1, 4) * a**2 == a * (R(1, 4) + R(1, 20) * a) * (1 - 2 * a**2)
        assert k * (2 + k) * half - mu * R(2, 3) * k * e == R(7, 15) * k - k**2 * R(1, 30)
        assert (2 + 2 * a) * (1 + a) - a * (2 + a) - 2 * (1 + a) == a**2
        for b in grid:
            assert k + stop(b) - e * stop(b) == k * (1 - stop(b))
            assert a * (1 - a + b) - b == (1 - a) * (a - b)
    # The grouping of the two ordered contributions per unordered pair (P4).
    for zs in product((R(0), R(1,3), R(4,5), R(1)), repeat=3):
        fs = [(i+1)*price(a) for i, a in enumerate(zs)]
        ks = [stop(a) for a in zs]
        pair_sum = sum(fs[i]*fs[j]*(ks[i]+ks[j]) for i, j in combinations(range(3), 2))
        assert pair_sum == sum(fs)*sum(f*k for f,k in zip(fs,ks))-sum(f*f*k for f,k in zip(fs,ks))
    x0 = R(21, 2)
    assert 1 - (1 - 4 * x0**-1) * (R(8, 5) + R(4, 5) * x0**-2) == R(233, 46305)
    assert x0**2 - R(5, 4) * x0 - 3 > 16
    assert 7 * x0 - 32 - 416 * x0**-1 - 96 * x0**-2 == R(99, 98)
    for offset in grid:
        x = x0 + offset
        d = R(5, 4) * x
        denom = x**2 - 4 * x - 1
        assert 4 * (8 * x**2 + 4) - 8 * (x - 4) == 32 * x**2 - 8 * x + 48
        surplus = d - half * d**2 * denom**-1 - (d + R(3, 2)) * (1 - 2 * x**-1)
        assert 32 * x * denom * surplus == 7 * x**3 - 32 * x**2 - 416 * x - 96

    # P3. Construct all arcs, certify every shortest return, and check a packing.
    examples = 0
    for r in range(1, 7):
        for length in range(2, 8):
            high = range(r + 1)
            layers = []
            n = r + 1
            for i in high:
                chain = []
                for j in range(length - 1):
                    chain.append(tuple(range(n, n + r)))
                    n += r
                layers.append(chain)
            out = [set() for _ in range(n)]
            for i in high:
                chain = [(i,)] + layers[i] + [tuple(v for v in high if v != i)]
                for src, dst in zip(chain, chain[1:]):
                    for u in src:
                        out[u].update(dst)
            assert all(len(row) == r and v not in row for v, row in enumerate(out))
            assert sum(price(int(v in high)) for v in range(n)) == r+1
            assert sum(len(row) for row in out) == n * r
            for start in range(n):
                queue = [start]
                distances = {start: 0}
                for u in queue:
                    for v in out[u]:
                        if v not in distances:
                            distances[v] = distances[u] + 1
                            queue.append(v)
                assert len(queue) == n
                assert min(distances[u] + 1 for u in range(n) if start in out[u]) == 2 * length
            usage = [R(0)] * n
            packed = R(0)
            for i in high:
                for j in range(i + 1, r + 1):
                    cycle = [i] + [layer[0] for layer in layers[i]] + [j] + [layer[0] for layer in layers[j]]
                    assert len(set(cycle)) == len(cycle) == 2 * length
                    assert sum(v in high for v in cycle) == 2
                    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
                        assert v in out[u]
                        usage[u] += R(1, r)
                    packed += R(1, r)
            assert packed == R(r + 1, 2) and max(usage) == one
            assert all(usage[i] == one for i in high)
            examples += 1
    assert examples == 36
    print("P1-P4  exact price identities, scalar bounds and 36 girth/packing witnesses passed")


if __name__ == "__main__":
    print("Family, trials, positive loads, C=1")
    finite_replay()
    score_order_replay()
    stationary_identities()
    global_bounds()
    record_arithmetic()
    b1_witnesses()
    verify_variable_prices()
