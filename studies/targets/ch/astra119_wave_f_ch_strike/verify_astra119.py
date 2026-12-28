"""Deterministic exact replay for Astra 119. Run with assertions enabled."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
from random import Random


def graph(n, arcs):
    g = [set() for _ in range(n)]
    for i, j in arcs:
        assert i != j
        g[i].add(j)
    return g


def edges(g):
    return [(i, j) for i, row in enumerate(g) for j in sorted(row)]


def rev(g):
    return graph(len(g), ((j, i) for i, j in edges(g)))


def circ(n, jumps=(1,)):
    return graph(n, ((i, (i+j) % n) for i in range(n) for j in jumps))


def induced(g, s):
    ix = {a: i for i, a in enumerate(s)}
    return [{ix[b] for b in g[a] if b in ix} for a in s]


def dist(g):
    n = len(g)
    ans = []
    for i in range(n):
        r = [10*n+100]*n
        r[i] = 0
        todo = deque([i])
        while todo:
            u = todo.popleft()
            for j in g[u]:
                if r[j] > r[u]+1:
                    r[j] = r[u]+1
                    todo.append(j)
        ans.append(r)
    return ans


def girth(g):
    d = dist(g)
    return min((1+d[j][i] for i, j in edges(g)), default=10*len(g)+100)


def saturated(g, q):
    d = dist(g)
    return girth(g) > q and all(i == j or j in g[i] or d[j][i] < q
                                for i, j in product(range(len(g)), repeat=2))


def anti(g):
    return all(not a <= b for h in (g, rev(g)) for i, a in enumerate(h)
               for j, b in enumerate(h) if i != j)


def mass(x, s):
    return sum(x[i] for i in s)


def loads(g, q, x):
    return [x[i]+q*mass(x, row) for i, row in enumerate(g)]


def eye(n, d=1):
    return [[d*int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(x) for x in zip(*a)]


def mv(a, x):
    return [sum(t*u for t, u in zip(row, x)) for row in a]


def mm(a, b):
    ans = []
    for r in a:
        row = [0]*len(b[0])
        for t, v in zip(r, b):
            if t:
                row = [u+t*w for u, w in zip(row, v)]
        ans.append(row)
    return ans


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def mat(g, q, shift=0):
    return [[int(i == j)+q*int(j in row)-shift for j in range(len(g))]
            for i, row in enumerate(g)]


def adj(a):
    """Fraction-free Gauss-Jordan. Return det and adjugate when nonsingular."""
    n = len(a)
    b = [r+t for r, t in zip(a, eye(n))]
    d = sign = 1
    for k in range(n):
        if not b[k][k]:
            h = next((i for i in range(k+1, n) if b[i][k]), None)
            if h is None:
                return 0, None
            b[k], b[h] = b[h], b[k]
            sign = -sign
        v = b[k]
        p = v[k]
        for i, row in enumerate(b):
            if i != k:
                t = row[k]
                b[i] = [(p*s-t*r)//d for s, r in zip(row, v)]
        d = p
    c = [[sign*v for v in row[n:]] for row in b]
    assert mm(a, c) == eye(n, sign*d)
    return sign*d, c


def solve(a, b):
    d, c = adj(a)
    assert d
    return [Q(x, d) for x in mv(c, b)]


def minus(a, b, scale=1):
    return [[scale*x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def schur(a, f, k):
    d, c = adj(sub(a, f, f))
    if d == 0:
        return 0, None
    return d, minus(sub(a, k, k), mm(mm(sub(a, k, f), c), sub(a, f, k)), d)


def verify_block(m, nmat, dm, gnum, dn, bnum, f, tally):
    n = len(m)
    k = sorted(set(range(n))-set(f))
    assert f and k
    df, cf = adj(sub(m, f, f))
    l, r = sub(m, k, f), sub(m, f, k)
    h = minus(sub(m, k, k), mm(mm(l, cf), r), df)
    alpha = [df-sum(row) for row in mm(l, cf)]
    beta = [df-sum(row) for row in tr(mm(cf, r))]
    d = df-sum(map(sum, cf))
    e, actual = schur(nmat, f, k)
    assert e == d
    q = max(map(max, m))
    assert df % q == 1 and (d-1+len(f)) % q == 0
    assert all(a % q == 1 for a in alpha+beta)
    # For an independent pivot the correction counts precisely the two-step paths.
    if sub(m, f, f) == eye(len(f)):
        for i, j in product(range(len(k)), repeat=2):
            assert h[i][j] == m[k[i]][k[j]]-q*q*sum(
                m[k[i]][t] == m[t][k[j]] == q for t in f)
    for i, vertex in enumerate(k):
        if set(f) == {j for j in range(n) if m[vertex][j] == q}:
            assert beta[i] == df and alpha[i] == df-q*(df-d)
            assert not d or Q(actual[i][i], d) == Q((q-1)*(df-d), d)
        if set(f) == {j for j in range(n) if m[j][vertex] == q}:
            assert alpha[i] == df and beta[i] == df-q*(df-d)
            assert not d or Q(actual[i][i], d) == Q((q-1)*(df-d), d)
    assert mm(h, sub(gnum, k, k)) == eye(len(k), dm*df)
    if not dn:
        tally['singular full'] += 1
        return
    b = sub(bnum, k, k)
    uk = [sum(bnum[i]) for i in k]
    vk = [sum(row[i] for row in bnum) for i in k]
    bd = [row+[-t] for row, t in zip(h, alpha)]+[[-v for v in beta]+[d]]
    bi = [row+[t] for row, t in zip(b, uk)]+[vk+[dn+sum(map(sum, bnum))]]
    assert mm(bd, bi) == eye(len(k)+1, df*dn)
    if len(k) in (2, 3) and d:
        ds, nums = adj(actual)
        assert ds and all(Q(d*nums[i][j], ds) == Q(b[i][j], dn)
                          for i, j in product(range(len(k)), repeat=2))
    # B_K alpha = d_F u_K and its transpose, also when d_F vanishes.
    assert mv(b, alpha) == [d*sum(bnum[i]) for i in k]
    assert mv(tr(b), beta) == [d*sum(row[i] for row in bnum) for i in k]
    if d:
        s = minus(h, [[x*y for y in beta] for x in alpha], d)
        assert s == [[df*z for z in row] for row in actual]
        assert mm(actual, b) == eye(len(k), dn*d)
        if all(x*dn >= 0 for row in bnum for x in row):
            assert all(x*dn > 0 for i, row in enumerate(b) for j, x in enumerate(row) if i != j)
            assert 0 <= Q(sum(map(sum, b)), dn) <= Q(sum(map(sum, bnum)), dn)
        tally['regular pivots'] += 1
    else:
        if all(x*dn >= 0 for row in bnum for x in row):
            if len(k) >= 2:
                assert min(alpha) < 0 < max(alpha) and min(beta) < 0 < max(beta)
            else:
                assert alpha[0]*df < 0 and beta[0]*df < 0
        assert all(alpha) and all(beta)
        # The bordered product checks corank one. Check an actual minor for small K.
        if len(k) <= 10:
            assert adj(b)[0] == 0
            i = next(i for i, x in enumerate(alpha) if x)
            j = next(j for j, x in enumerate(beta) if x)
            assert adj(sub(b, [u for u in range(len(k)) if u != j],
                           [u for u in range(len(k)) if u != i]))[0]
        tally['singular pivots'] += 1


def special_sets(g):
    n = len(g)
    v = set(range(n))
    d = dist(g)
    z, u = min(((d[j][i], (i, j)) for i, j in edges(g)))
    i, j = u
    cycle = [i]
    while j != i:
        cycle.append(j)
        j = min(y for y in g[j] if d[y][i] == d[j][i]-1)
    assert len(cycle) == z+1
    independent = set()
    op = rev(g)
    for x in range(n):
        if not (g[x] | op[x]) & independent:
            independent.add(x)
    assert all(x in independent or (g[x] | op[x]) & independent for x in v)
    return [sorted(s) for s in ({0}, g[0], op[0], independent, set(cycle),
                                 set(cycle[:-1]), v-{0, 1}, v-{0, 1, 2}) if 0 < len(s) < n]


def neon():
    yield 5, [{j for j in range(9) if (r >> j) & 1}
              for r in (18, 4, 8, 144, 32, 64, 130, 256, 1)]
    yield 3, circ(12, [1, 3, 7])
    for q, n, mult in [(3, 29, 7), (5, 63, 52), (3, 79, 8), (3, 139, 6)]:
        h = {pow(mult, i, n) for i in range(n)}
        yield q, circ(n, h)


def irregular():
    rng = Random(119)
    for q in range(3, 9):
        for offset in range(4):
            n = 2*q+5+2*offset
            g = circ(n)
            pairs = list(product(range(n), repeat=2))
            rng.shuffle(pairs)
            for i, j in pairs:
                if i != j and j not in g[i] and dist(g)[j][i] >= q:
                    g[i].add(j)
            assert saturated(g, q)
            if len(set(map(len, g))) > 1:
                yield q, g


def matrix_checks(q, g, tally, named=False):
    n = len(g)
    m, a = mat(g, q), mat(g, q, 1)
    dm, c = adj(m)
    dn, b = adj(a)
    assert dm % q == 1 and dn == dm-sum(map(sum, c))
    assert dn % q == (1-n) % q
    x, y = list(map(sum, c)), list(map(sum, tr(c)))
    assert all((u-1) % q == 0 and u != 0 for u in x+y)
    if girth(g) > q:
        assert all((c[i][i]-dm) % (q**(q+1)) == 0 for i in range(n))
        d = dist(g)
        assert all(c[i][j] % (q**d[i][j]) == 0
                   for i, j in product(range(n), repeat=2) if d[i][j] < n)
        if n <= 15:
            for length in range(1, n):
                for i, j in product(range(n), repeat=2):
                    if d[i][j] == length:
                        p = [int(t == i) for t in range(n)]
                        for _ in range(length):
                            p = [mass(p, row) for row in rev(g)]
                        assert (c[i][j]-dm*(-q)**length*p[j]) % q**(length+1) == 0
        if q >= 3:
            op = rev(g)
            assert all(not g[j] & op[i] for i, j in edges(g))
    for f in special_sets(g):
        verify_block(m, a, dm, c, dn, b, f, tally)
    if not dn:
        assert n % q == 1
        return
    es = edges(g)
    holes = [(i, j) for i in range(n) for j in range(n)
             if i != j and i not in g[j] and j not in g[i]]
    for i, j in product(range(n), repeat=2):
        assert dm*b[i][j] == dn*c[i][j]+x[i]*y[j]
        if i != j:
            assert (b[i][j]-1) % q == 0
    total = sum(map(sum, b))
    off = total-sum(b[i][i] for i in range(n))
    forward = sum(b[i][j] for i, j in es)
    missing = sum(b[i][j] for i, j in holes)
    assert q*sum(b[j][i] for i, j in es) == n*dn+off
    assert q*(forward+missing) == (q-1)*off-n*dn
    assert (Q(missing, dn) < -Q(n, q)) == (Q((q-1)*off-q*forward, dn) < 0)
    if q == 3:
        for i in range(n):
            for j in range(n):
                if i != j:
                    assert 2*a[i][j]+a[j][i] == 3*(1 if j in g[i] else 0 if i in g[j] else -1)
    if named:
        assert saturated(g, q) and anti(g)
        vals = [[Q(b[i][j], dn) for i, j in s] for s in
                ([(i, i) for i in range(n)], es, [(j, i) for i, j in es], holes)]
        assert [min(v) > 0 for v in vals] == [n not in (9, 29), n >= 29, True, False]
        assert n < 63 or Q(missing, dn) < -Q(n, q)
        assert n < 63 or sum(z < 0 for z in vals[3]) == n*{63: 26, 79: 39, 139: 69}[n]
        print("Neon", n, "local minima", *(str(min(v)) for v in vals[:3]),
              "negative ordered nonedges", sum(z < 0 for z in vals[3]))


def schur_suite():
    counts = Counter()
    for q, g in neon():
        matrix_checks(q, g, counts, True)
    irr = list(irregular())
    assert len(irr) >= 18
    for q, g in irr:
        matrix_checks(q, g, counts)
    # Positive inverse controls violate the walk prohibition. Tight and singular controls.
    for q in range(3, 10):
        matrix_checks(q, circ(q), counts)
        matrix_checks(q, circ(q+1), counts)
        for f in range(2, q+1):
            h = graph(f, [(i, i+1) for i in range(f-1)])
            a = mat(h, q)
            d, c = adj(a)
            assert d == 1 and all(c[i][j] == ((-q)**(j-i) if i <= j else 0)
                                  for i, j in product(range(f), repeat=2))
            assert adj(mat(h, q, 1))[0] == 1-sum((f-j)*(-q)**j for j in range(f))
            assert adj(mat(circ(f), q, 1))[0] == (1-(-q)**f)*(q+1-f)//(q+1)
            assert adj(mat(graph(f, []), q, 1))[0] == 1-f
        # Quotient identity and positive-inverse controls.
        a = mat(circ(q), q, 1)
        de, s = schur(a, [0, 1], list(range(2, q)))
        assert de and all(sum(row)*de > 0 for row in s)
        if q >= 5:
            dt, t = schur(s, [0], list(range(1, q-2)))
            du, uu = schur(a, [0, 1, 2], list(range(3, q)))
            assert dt*du and minus(t, [[dt*de*z for z in row] for row in uu], du) == eye(q-3, 0)
    print("Schur", len(irr), "irregular saturated cases", dict(counts))


def packing(a, obj):
    """Primal simplex for max obj*x subject to a*x <= 1, x >= 0, Bland pivots."""
    m, n = len(a), len(obj)
    tab = [[Q(z) for z in r+u+[1]] for r, u in zip(a, eye(m))]
    tab.append([Q(-x) for x in obj]+[Q(0)]*(m+1))
    basis = list(range(n, n+m))
    while any(x < 0 for x in tab[-1][:-1]):
        col = next(j for j, x in enumerate(tab[-1][:-1]) if x < 0)
        _, _, i = min((Q(r[-1], r[col]), basis[i], i)
                      for i, r in enumerate(tab[:-1]) if r[col] > 0)
        v = tab[i]
        v = [Q(t, v[col]) for t in v]
        tab[i] = v
        for j, row in enumerate(tab):
            if j != i and row[col]:
                tab[j] = [u-row[col]*t for u, t in zip(row, v)]
        basis[i] = col
    x = [Q(0)]*(n+m)
    for i, j in enumerate(basis):
        x[j] = tab[i][-1]
    y = tab[-1][n:-1]
    assert min(x+y) >= 0 and max(mv(a, x[:n])) <= 1
    assert all(u >= t for u, t in zip(mv(tr(a), y), obj))
    assert sum(y) == tab[-1][-1] == sum(t*u for t, u in zip(obj, x))
    return sum(y)


def ch(g, q):
    if not all(g):
        return True
    return packing(tr(mat(g, q)), [1]*len(g)) >= 1


def two_cost(q, cols, r, s):
    lines = [(*c, 1) for c in cols]+[(1, 0, 0), (0, 1, 0)]
    scores = []
    for (a, b, u), (c, d, v) in combinations(lines, 2):
        det = a*d-b*c
        if det:
            x, y = Q(u*d-b*v, det), Q(a*v-u*c, det)
            if min(x, y) >= 0 and all(i*x+j*y <= 1 for i, j in cols):
                scores.append(q*(r*x+s*y))
    return max(scores)


def terminal_test():
    counts = Counter()
    for q in range(3, 9):
        for ab, f, h in product(range(3), range(1, 4), range(1, 4)):
            # f and h indicate terminal incidence in each of two interior columns.
            cols = [(1, q*int(ab == 2)), (q*int(ab == 1), 1)]
            cols.extend((q*(v & 1), q*(v >> 1)) for v in (f, h))
            for masses in product(range(2), repeat=4):
                z, a, b, common = masses
                r, s = a+common, b+common
                val = two_cost(q, cols, r, s)
                assert val == packing([list(c) for c in cols], [q*r, q*s])
                if 3 in (f, h):
                    assert val == max(r, s)
                elif not ab and {f, h} == {1, 2}:
                    assert val == r+s
                counts['reducible' if val <= sum(masses) else 'escape'] += 1
        # Test every structural terminal pattern in both directions, including empty supports.
        for pair, a, b, c, d in product(range(3), range(4), range(4), range(4), range(4)):
            r = [set() for _ in range(2)]
            if pair:
                r[pair-1].add(2-pair)
            for j, mask in enumerate([a, b, c, d], 2):
                for i in range(2):
                    if (mask >> i) & 1:
                        r[i].add(j)
            if not all(r):
                continue
            l, h = {2, 3}, {4, 5}
            if not all((r[0] | r[1]) & s for s in (l, h)):
                continue

            def easy(s):
                return bool(r[0] & r[1] & s or
                            (r[0] & (s | {1}) and r[1] & (s | {0})
                             and not r[0] & r[1] & (l | h)))
            if not easy(l) and not easy(h):
                assert not pair and ((r[0] <= l and r[1] <= h) or (r[0] <= h and r[1] <= l))
                counts['serial'] += 1
    print("Two-terminal dual and support masks", dict(counts))


def path_price(q, k, h, a, b, top=False):
    r = []
    for _ in range(k):
        r.append(max(0, Q(h-(r[-1] if r else a), q)))
    return sum(r)+Q(max(0, h-q*b-r[-1]), q if top else 1)


def path_test():
    total = 0
    for q in range(3, 10):
        for k, a, b, top in product(range(1, q), (0, 1, 3), (0, 1, 3), (False, True)):
            h = q+1
            cols = [[q*int(i == j)+int(i == j+1) for i in range(k+1)] for j in range(k)]
            if top:
                cols.append([0]*k+[q])
            rhs = [h-a]+[h]*(k-1)+[h-q*b]
            assert packing(cols, rhs) == path_price(q, k, h, a, b, top)
            total += 1
        # Complete splitting on a shortest directed cycle preserves connectivity, loses girth.
        g = circ(q+1)
        assert girth(g) == q+1 and girth(circ(q)) == q
        assert min(loads(g, q, [1]*(q+1))) == q+1
        weighted = [1]*(q+1)
        weighted[0] = 3
        assert loads(g, q, weighted)[-1]-loads(circ(q), q, weighted[1:])[-1] == 2*q

        # A tight jump-two interval. A preexisting direct arc collides for one pairing.
        g = circ(2*q+1, [1, 2])
        assert girth(g) == q+1
        assert 1 in g[-1] and 2 not in g[-2]
        for a, b in product(range(1, q+2), repeat=2):
            assert girth(circ(a+b)) == a+b
            assert (girth(circ(a+b)) > q) == (a+b >= q+1)
    for q in range(3, 11):
        # Side A on 0..q, terminals q+1, q+2, path B from b back to a.
        for alt in ([False, True] if q % 2 and q >= 5 else [False]):
            a, b = q+1, q+2
            t = set(range(0, q+1, 2)) if alt else set(range(q+1))-{1}
            r = set(range(q+1))-t
            n = max(2*q, q+4)
            g = graph(n, edges(circ(q+1))+[(a, j) for j in t]+[(j, b) for j in r]
                      +[(i, i+1) for i in range(b, n-1)]+[(n-1, a)])
            assert girth(g) == q+1
            if alt:
                assert saturated(g, q) and anti(g)
            x = [Q(1)]*n
            x[b], x[b+1] = Q(1, 2*q), Q(2)
            h = min(loads(g, q, x))
            assert h == q+1 and mass(x, r)+q*x[b] < h
            assert path_price(q, 2, h, 1, x[b]) == h+Q(1, 2)
            assert path_price(q, 2, h, 1, x[b], True) <= h
            assert ch(g, q)
    print("Path optima vs simplex", total, "fixed-port counterfamily q=3..10")


def orientations(n, pairs):
    for digits in product(range(3), repeat=len(pairs)):
        yield graph(n, (p if k == 1 else p[::-1] for k, p in zip(digits, pairs) if k))


def small_supports():
    counts = Counter()
    for n, pairs, qs in [
        (5, list(combinations(range(5), 2)), [3, 4]),
        (6, [(0, 1)]+[(i, j) for i in range(2, 6) for j in (i-2, i-1)], [3, 4, 5]),
        (6, [(0, 1)]+[(i, j) for i in range(2, 6) for j in (0, 1)], [3, 4, 5]),
        (6, [p for p in combinations(range(6), 2) if not (p[0] in (2, 3) and p[1] in (4, 5))], [3])
    ]:
        # On the last, much larger, cut family use all fully oriented edges except the separator.
        gs = orientations(n, pairs)
        if len(pairs) == 11:
            gs = (graph(n, [p if k else p[::-1] for p, k in zip(pairs[1:], v)]
                        +[[], [(0, 1)], [(1, 0)]][t])
                  for v in product(range(2), repeat=10) for t in range(3))
        for g in gs:
            if not all(g):
                continue
            d = girth(g)
            for q in qs:
                if d > q:
                    assert ch(g, q)
                    counts[n, q] += 1
                    if anti(g):
                        h = rev(g)
                        assert all((len(g[i]) == 1) == (len(h[j]) == 1) for i, j in edges(g))
                        counts['paired'] += 1
    for q in range(3, 12):
        # Long degree-two paths paired with a direct reverse edge.
        for extra in (1, 3, q):
            g = circ(q+1)
            g.extend(set() for _ in range(extra))
            g[q].add(q+1)
            for i in range(q+1, q+extra):
                g[i].add(i+1)
            g[-1].add(0)
            assert girth(g) == q+1 and ch(g, q)
            w = list(range(1, len(g)+1))
            h = min(loads(g, q, w))
            assert (q+1)*h <= (q+1)*sum(w)-w[q]-q*sum(w[q+1:])
    print("Sink-free orientation checks", dict(counts))


def mixed_graph():
    k = [{0, 1}, {2}, {3, 4}, {5, 6}]
    g = [{1, 2, 7, 9}, {2}, {3, 4, 8}, {4, 5, 6, 8, 9}, {5, 6},
         {0, 1, 6, 7}, {0, 1}, {1, 2, 8, 9}, {4, 6}, {1, 4, 8}]
    return g, k


def profiles(g, k, w, p, x, eta):
    return tuple({i for i, c in enumerate(k) if mass(a, c & row) > eta}
                 for a, row in ((w, g[x]), (p, rev(g)[x])))


def mixed_law(e, tau, reverse):
    co = (63, 21, 27, 9) if reverse else (27, 21, 63, 9)
    law = []
    for i, c in enumerate(co):
        t = 1-e*Q(c, 40)
        law.extend([t] if i == 1 else ([t-tau, tau] if reverse else [tau, t-tau]))
    return law+[e]*3


def mixed_test():
    g, k = mixed_graph()
    assert saturated(g, 3) and not anti(g) and ch(g, 3)
    det, b = adj(mat(g, 3, 1))
    u = [Q(sum(r), det) for r in b]
    v = [Q(sum(r), det) for r in tr(b)]
    assert det == -6354 and sum(u) == sum(v) == Q(13144, 3177) > 2
    assert sum(abs(s-t) for s, t in zip(u, v)) == Q(6206, 1059) > 2
    assert min(u) < 0 and min(v) < 0 and len(g) % 3 == 1
    assert loads(g, 3, u) == loads(rev(g), 3, v) == [1+sum(u)]*10
    eta = Q(1, 768)
    for den in (2304, 4096, 65536, 10**9):
        for r in (1, 11, 1024):
            e, tau = Q(1, den), Q(1, den*r)
            w, p = (mixed_law(e, tau, side) for side in (False, True))
            goal = 4-Q(9, 4)*e
            for h, x, sinks in ((g, w, [1, 2, 4, 6]), (rev(g), p, [0, 2, 3, 5])):
                assert min(x) > 0 and sum(x) == 4 and sum(x[7:]) <= eta
                assert all(abs(mass(x, c)-1) <= eta for c in k)
                ll = loads(h, 3, x)
                assert min(ll) == goal-tau and sum(ll[i] for i in sinks) == 4*goal-3*tau
                assert max(sum(j in h[i] for i in sinks) for j in range(7, 10)) <= 1
            for i, c in enumerate(k):
                assert all(k[(i+1) % 4] <= g[z] for z in c)
            assert profiles(g, k, w, p, 7, eta) == ({0, 1}, {3, 0})
            assert profiles(g, k, w, p, 8, eta) == ({2, 3}, {1, 2})
            assert profiles(g, k, w, p, 9, eta) == ({0, 2}, {0, 2})
    # Upper bounds with arbitrary weights at every vertex, checked on the coordinate basis.
    for x in eye(10):
        for h, rows, j, tails in ((g, [1, 2, 4, 6], 8, [0, 3, 5]),
                                   (rev(g), [0, 2, 3, 5], 7, [1, 4, 6])):
            assert mass(loads(h, 3, x), rows) == 4*sum(x[:7])+3*x[j]-mass(x, tails)
    # Optimize the size lower bound over regular illegal offsets and antipodal parity.
    sizes = []
    for i, t, parity in product(range(4), (1, 2), range(2)):
        j = (i-t) % 4
        shared = {i, (i-1) % 4} & {j, (j+1) % 4}
        split = {i, j, parity, parity+2} | shared
        sizes.append(4+len(split)+3)
    assert min(sizes) == 10
    # Pure antipode G9, sharp equal uncovered mass e in the symmetric family.
    clusters = [{2*i, 2*i+1} for i in range(4)]
    old = graph(9, [(a, b) for i, c in enumerate(clusters) for a in c
                    for b in clusters[(i+1) % 4]]+[(2*i, 2*i+1) for i in range(4)]
                +[(0, 8), (4, 8), (8, 1), (8, 5)])
    assert girth(old) == 4 and ch(old, 3)
    assert solve(mat(old, 3), [4]*9) == [Q(z, 77) for z in (68, 62, 164, -82, 68, 62, 164, -82, -64)]
    for e in (Q(1, 1024), Q(1, 8192)):
        for tau in (e, Q(e, 5)):
            w = [tau, 1-Q(e, 4)-tau]*4+[e]
            assert min(loads(old, 3, w)) == 4-e-tau
    print("G9 and minimal saturated mixed G10, exact inverse guards and suprema passed")


def lex(base, inner):
    off = [0]
    for g in inner:
        off.append(off[-1]+len(g))
    cells = [set(range(a, b)) for a, b in zip(off, off[1:])]
    arcs = [(off[i]+x, off[i]+y) for i, g in enumerate(inner) for x, y in edges(g)]
    arcs += [(a, b) for i, j in edges(base) for a in cells[i] for b in cells[j]]
    return graph(off[-1], arcs), cells


def cleanup_test():
    total = 0
    for q in range(3, 10):
        for d in range(1, 5):
            m = q*d+1
            eta = Q(1, 64*q*m)
            assert Q(31, 32)-eta > q*(m+1)*eta
            assert Q(Q(31, 32)-eta, q)-(m+1)*eta >= Q(15, 16*q)
            assert 1-Q(1, 32)-(q*d+2*q)*eta > 1+eta-Q(15, 16*q)
            g = circ(m, range(1, d+1))
            assert girth(g) == q+1
            for t in range(1, (q-1)*d+1):
                p = {(t-i) % m for i in range(d+1)}
                j = set(range(d+1))
                if q >= 4:
                    assert any(1 <= (i-k) % m <= (q-3)*d for i in p for k in j)
                else:
                    assert len(p & j) == min(t, 2*d-t)+1
            if m <= 17:
                l = (q-2)*d
                good = []
                for js in combinations(range(m), d+1):
                    bad = {(i+k) % m for i in js for k in range(1, l+1)}
                    if m-len(bad) >= d+1:
                        ps = set(range(m))-bad
                        assert len(ps) == d+1
                        good.append(js)
                        assert (any(set(js) == {(a+t) % m for t in range(d+1)}
                                    and ps == {(a-t) % m for t in range(d+1)} for a in js)
                                or (m == 4 and ps == set(js)))
                assert len(good) == m+(2 if m == 4 else 0)
                total += len(good)
            # Density budget and cleanup with one exceptional label corrected after extraction.
            h, cells = lex(g, [circ(q+1) for _ in range(m)])
            assert girth(h) == q+1 and min(loads(h, q, [1]*len(h))) == len(h)
            assert all(len(h[i]) == len(revrow) for i, revrow in enumerate(rev(h)))
            assert all(cells[j] <= h[x] for i, j in edges(g) for x in cells[i])
            # Symbolic block sizes: one vertex shuffled out of part 0 into part 1.
            size = 64*m*(64*q*m)**2
            assert Q(1, size) <= Q(eta, 2)
            assert Q(d*size, (m*size)**2) <= Q(eta**2, 32*m*m)
            # Weighted arithmetic lift and Shen's deficit check on actual inflated graphs.
            weights = [1+(i*d+q) % 3 for i in range(m)]
            big, cells = lex(g, [graph(w, []) for w in weights])
            assert girth(big) == q+1
            for r in range(1, (q+2)//2+1):
                assert q*r+1 <= len(big)+sum(max(0, r-len(row)) for row in big)
                if sum(weights) == q*r:
                    assert min(loads(g, q, weights)) <= sum(weights)
    print("Interval profiles", total, "cleanups, density budgets and Shen lifts passed")


def ball_test():
    def good(g, q, w):
        a = dist(g)
        ans = []
        for t in range(1, q//2+1):
            f = [sum(w[j] for j, d in enumerate(row) if 1 <= d <= t) for row in a]
            b = [sum(w[j] for j, d in enumerate(row) if t < d <= 2*t) for row in a]
            s = {i for i in range(len(g)) if f[i] <= b[i]}
            assert s
            ans.append(s)
        return ans
    g = circ(5)
    failed = good(g, 4, [1, 3, 2, 1, 4])
    assert not set.intersection(*failed)
    for n in range(1, 5):
        for h in orientations(n, list(combinations(range(n), 2))):
            if girth(h) > 4:
                assert not all(h)
    rng = Random(78)
    for q in range(3, 13):
        for d in range(1, 4):
            g = circ(q*d+1, range(1, d+1))
            assert all(len(s) == len(g) for s in good(g, q, [1]*len(g)))
            for _ in range(8):
                good(g, q, [rng.randrange(1, 51) for _ in g])
    print("Ball doubling: smallest incompatible root sets", failed)


def no_shortcut(g, q):
    for row in g:
        s = row
        for _ in range(2, q):
            s = {j for i in s for j in g[i]}
            if s & row:
                return False
    return True


def stationary(g, w):
    # Solve z_i s_i = sum_{j -> i} z_j w_j, then pi_i = z_i w_i s_i.
    n = len(g)
    s = [mass(w, row) for row in g]
    a = [[int(i == j)*s[i]-int(i in g[j])*w[j] for j in range(n)] for i in range(n)]
    a[-1] = [w[i]*s[i] for i in range(n)]
    z = solve(a, [0]*(n-1)+[1])
    pi = [u*v*t for u, v, t in zip(z, w, s)]
    assert min(pi) > 0 and sum(pi) == 1
    flow = {(i, j): pi[i]*Q(w[j], s[i]) for i, j in edges(g)}
    assert [sum(flow[j, i] for j in row) for i, row in enumerate(rev(g))] == pi
    return pi, flow, z


def walk_check(g, q, w):
    assert girth(g) > q
    clean = no_shortcut(g, q)
    n, total = len(g), sum(w)
    pi, flow, z = stationary(g, w)
    op = rev(g)
    s = [mass(w, row) for row in g]
    t = [mass(w, row) for row in op]
    jt = sum(p*Q(b, a) for p, a, b in zip(pi, s, t))
    assert jt == sum(f*Q(z[j], z[i]) for (i, j), f in flow.items()) >= 1
    margins = sum(p*Q(x+q*a-total, a) for p, x, a in zip(pi, w, s))
    moments = [0]*(q-2)
    lhs = 0
    for start in range(n):
        paths = [([start], pi[start])]
        for _ in range(q-2):
            paths = [(p+[j], f*Q(w[j], s[p[-1]])) for p, f in paths for j in g[p[-1]]]
        for p, f in paths:
            heads = set().union(*(g[i] for i in p))
            assert not heads & (op[start] | {start})
            repeat = sum(s[i] for i in p)-mass(w, heads)
            missed = total-t[start]-w[start]-mass(w, heads)
            assert min(missed, repeat) >= 0 and (not clean or repeat == 0)
            lhs += f*Q(repeat-missed, s[start])
            for j, i in enumerate(p[1:]):
                moments[j] += f*Q(s[i], s[start])
    assert all(u >= 1 for u in moments)
    assert lhs == margins+(jt-1)+sum(a-1 for a in moments)
    if clean:
        assert lhs <= 0 and min(loads(g, q, w)) <= total
        if min(loads(g, q, w)) == total and q >= 3:
            assert n == q+1 and len(set(w)) == 1 and all(len(row) == 1 for row in g)
    return clean


def walk_suite():
    nclean = count = 0
    for q in range(2, 10):
        for g in [circ(q+1), circ(q+2), circ(q+3), circ(q*2+1, [1, 2]),
                  lex(circ(q+1), [graph(1+i % 2, []) for i in range(q+1)])[0]]:
            for w in ([1]*len(g), [1+(7*i+3) % 11 for i in range(len(g))]):
                nclean += walk_check(g, q, w)
                count += 1
    for q, g in neon():
        # Use the exact stationary identity on all six, without a large rational solve.
        if len(g) == 9:
            nclean += walk_check(g, q, list(range(1, 10)))
        else:
            n, r = len(g), len(g[0])
            assert all(len(row) == r for row in g+rev(g))
            paths = [[0]]
            for _ in range(q-2):
                paths = [p+[j] for p in paths for j in g[p[-1]]]
            for p in paths:
                heads = set().union(*(g[i] for i in p))
                assert not heads & (rev(g)[0] | {0})
                repeat = (q-1)*r-len(heads)
                missed = n-1-r-len(heads)
                assert repeat-missed == 1+q*r-n
                assert not no_shortcut(g, q) or not repeat
            nclean += no_shortcut(g, q)
        count += 1
    for q, g in irregular():
        nclean += walk_check(g, q, [2+(3*i) % 5 for i in range(len(g))])
        count += 1
    # Exhaust every sink-free strongly connected orientation through five vertices at q=3.
    for n in (4, 5):
        for g in orientations(n, list(combinations(range(n), 2))):
            if not all(g) or not all(rev(g)) or girth(g) <= 3:
                continue
            if max(map(max, dist(g))) >= n:
                continue
            nclean += walk_check(g, 3, list(range(1, n+1)))
            count += 1
    # Minimum obstruction to pointwise disjointness: a directed path plus its shortcut.
    small = graph(3, [(0, 1), (1, 2), (0, 2)])
    assert girth(small) > 3 and not no_shortcut(small, 3)
    assert all(no_shortcut(g, 3) for g in orientations(2, [(0, 1)]))
    print("Stationary identities", count, "shortcut-free", nclean)


def splitting_test():
    for q in range(3, 11):
        g = circ(q)
        a = mat(g, q, 1)
        d, b = adj(a)
        u = [Q(sum(row), d) for row in b]
        v = [Q(sum(row), d) for row in tr(b)]
        total = sum(u)
        c = min(Q(b[i][j], d*u[i]*v[j]) for i, j in product(range(q), repeat=2))
        threshold = Q(c, 1-total*c)
        assert 0 < threshold < 1
        last = -1
        for t in (0, Q(threshold, 2), threshold, Q(1+threshold, 2), 1):
            t = Q(t)
            h = t.denominator
            p = [[h*aa+t.numerator for aa in row] for row in a]
            dp, cp = adj(p)
            vals = [[Q(h*z, dp) for z in row] for row in cp]
            assert (min(map(min, vals)) >= 0) == (t <= threshold)
            assert (min(map(min, vals)) == 0) == (t == threshold)
            gamma = Q(t, 1+t*total)
            assert all(vals[i][j] == Q(b[i][j], d)-gamma*u[i]*v[j]
                       for i, j in product(range(q), repeat=2))
            assert last < t*sum(map(sum, vals)) == gamma*total < 1
            last = gamma*total
    print("Sharp regular splitting threshold controls passed")


def stationary_guard():
    def score(g, w):
        pi, _, _ = stationary(g, w)
        op = rev(g)
        return sum(p*Q(sum(w)-w[i]-2*mass(w, g[i])-mass(w, op[i]), mass(w, g[i]))
                   for i, p in enumerate(pi))
    g = [{1, 2}, {2, 3}, {3}, {4}, {0}]
    w = [2, 1, 1, 2, 2]
    assert saturated(g, 3) and not anti(g) and score(g, w) == -Q(1, 25)
    assert solve(mat(g, 3), [1]*5) == [Q(x, 41) for x in (11, 20, -10, 17, 8)]
    assert min(loads(g, 3, w)) < sum(w)
    for x in product((1, 2, 3), repeat=4):
        assert score(circ(4), x) >= 0
    tested = 0
    for q, g in neon():
        if q == 3:
            assert all(len(g)-1-2*len(row)-len(inrow) > 0 for row, inrow in zip(g, rev(g)))
    for d in range(1, 7):
        g = circ(3*d+1, range(1, d+1))
        assert score(g, [1]*len(g)) == 0
        for td in (1, 2):
            inner = [circ(3*td+1, range(1, td+1))]+[graph(1, []) for _ in g[1:]]
            h, _ = lex(g, inner)
            x = solve(mat(h, 3), [1]*len(h))
            y = solve(mat(rev(h), 3), [1]*len(h))
            assert x == y and min(x) > 0 and sum(x) == 1
            # Clear the denominators before feeding the integer stationary solver.
            assert score(h, [int(t*(3*td+1)*len(g)) for t in x]) == 0
            tested += 1
    print("Stationary SNC obstruction -1/25 and", tested, "nonuniform equality controls")


def structural_tests():
    cases = 0
    for q in range(3, 10):
        for s in range(2, q):
            for t in (q+1-s, q+2-s):
                base = circ(s+t)
                inner = [graph(1 if i in (0, s) else 2+i % 2, []) for i in range(s+t)]
                g, c = lex(base, inner)
                a, b = min(c[0]), min(c[s])
                assert girth(g) == s+t
                f = sorted(set(range(len(g)))-{a, b})
                m, nn = mat(g, q), mat(g, q, 1)
                dm, gc = adj(m)
                dn, bc = adj(nn)
                verify_block(m, nn, dm, gc, dn, bc, f, Counter())
                x = [1+i % 7 for i in range(len(g))]
                h = min(loads(g, q, x))
                w = [mass(x, cell) for cell in c]
                assert min(loads(base, q, w)) >= h
                assert path_price(q, s-1, h, x[a], x[b]) <= sum(w[1:s])
                assert ch(g, q)
                if s+t > q+1:
                    g[a].update(g[min(c[1])])
                    assert girth(g) > q and not anti(g)
                cases += 1
        for k in range(1, (q+2)//2+1):
            # Exact q*k points and q*k+1 controls with nontrivial internal jumps.
            for n in (q*k, q*k+1):
                a = [1]*(q-1)+[n-q+1]
                base = graph(q, [(i, i+1) for i in range(q-1)])
                h, c = lex(base, [circ(t, range(1, (t-1)//q+1)) for t in a])
                assert girth(h) > q
                assert all(len(h[min(cell)]) == (v-1)//q
                           for v, cell in zip(loads(base, q, a), c))
                assert min(map(len, h)) < k or n > q*k
        for u, v in ((1, 1), (2, 3)):
            g = circ(q+1)
            h, _ = lex(g, [circ(q*u+1, range(1, u+1))]+[graph(v, []) for _ in g[1:]])
            assert ch(h, q)
    print("Serial cut, quotient and lifted-degree checks", cases)


def asymmetric_search():
    """Shift-invariant completions. Different seeds can yield the same graph."""
    rng = Random(119)
    eligible = differing = 0
    low = None
    for n in range(3, 12):
        for b in (2, 3, 4):
            for _ in range(250):
                types = [(i, j, z) for i in range(b) for j in range(b)
                         for z in range(n) if i != j or z]
                rng.shuffle(types)
                r = [[set() for _ in range(b)] for _ in range(b)]

                def blocked(i, j, z):
                    return ((-z) % n in r[j][i] or
                            any((-z-x) % n in r[k][i] for k in range(b) for x in r[j][k]))

                for i, j, z in types:
                    if not blocked(i, j, z):
                        r[i][j].add(z)
                        if blocked(i, j, z):
                            r[i][j].remove(z)
                if not all(z in r[i][j] or blocked(i, j, z) for i, j, z in types):
                    continue
                a = [[int(i == j)+3*len(r[i][j]) for j in range(b)] for i in range(b)]
                x, y = solve(a, [1]*b), solve(tr(a), [1]*b)
                if min(x+y) <= 0 or x == y:
                    continue
                g = graph(b*n, ((n*i+z, n*j+(z+t) % n) for i in range(b) for j in range(b)
                                for z in range(n) for t in r[i][j]))
                if not anti(g) or no_shortcut(g, 3):
                    continue
                assert saturated(g, 3)
                scores = []
                for h, law in ((g, x), (rev(g), y)):
                    den = lcm(*(v.denominator for v in law))
                    w = [int(v*den) for v in law for _ in range(n)]
                    assert loads(h, 3, w) == [den]*len(h)
                    pi, _, _ = stationary(h, w)
                    s = [mass(w, row) for row in h]
                    t = [mass(w, row) for row in rev(h)]
                    score = sum(p*Q(sum(w)-v-2*i-j, i) for p, v, i, j in zip(pi, w, s, t))
                    jt = sum(p*Q(j, i) for p, i, j in zip(pi, s, t))-1
                    assert jt >= 0 and score == (sum(w)-den)*sum(Q(p, i) for p, i in zip(pi, s))-jt
                    scores.append(score)
                eligible += 1
                differing += int(scores[0] != scores[1])
                assert max(scores) >= 0
                low = min(scores) if low is None else min(low, *scores)
    assert eligible and differing
    print("Saturated asymmetric two-law hits", eligible, "unequal scores", differing, "minimum", low)


def split_core_family():
    for d in range(1, 9):
        m = 3*d+1
        base = circ(m, range(1, d+1))
        eta = Q(1, 192*m)
        assert 1-Q(1, 32) > (6*d+7)*eta
        assert Q(1, 32)+(3*d+4)*eta < Q(5, 16)
        # Core i is a directed edge. Insert one vertex per core between its endpoints.
        # Joins to adjacent cores are complete, except between the inserted vertices.
        h, cells = lex(base, [graph(2, [(0, 1)]) for _ in base])
        arcs = edges(h)
        for i in range(m):
            z = 2*m+i
            arcs += [(2*i, z), (z, 2*i+1)]
            arcs += [(z, j) for k in base[i] for j in cells[k]]
            arcs += [(j, z) for k in rev(base)[i] for j in cells[k]]
        g = graph(3*m, arcs)
        assert girth(g) == 4
        for graph_side, parity, template in ((g, 1, base), (rev(g), 0, rev(base))):
            a = mat(template, 3)
            det, num = adj(a)
            row_norm = max(Q(sum(map(abs, row)), abs(det)) for row in num)
            u = [Q((i+1)*eta, 8*m*m*max(1, row_norm)) for i in range(m)]
            c = sum(u)
            endpoints = [2*i+parity for i in range(m)]
            e = [3*sum(u[j] for j in range(m) if 2*m+j in graph_side[i]) for i in endpoints]
            beta = -c+Q(sum(e), m)
            assert beta == -Q(c, m)
            w = [1+Q(t, det) for t in mv(num, [beta-v for v in e])]
            assert sum(w) == m-c and all(abs(t-1) <= eta for t in w)
            for tau in (0, Q(c, 10*m)):
                weights = [tau]*(2*m)+u
                for j, val in zip(endpoints, w):
                    weights[j] = val-tau
                assert sum(weights) == m and min(loads(graph_side, 3, weights)) == m+beta-tau
                assert all(sum(j in graph_side[i] for i in endpoints) == d for j in range(2*m, 3*m))
    print("Split-core threshold verified in both directions through d=8")


def transfer_suite():
    rng = Random(464)
    tests = 0
    for q in range(3, 9):
        for d in (1, 2, 3):
            m = q*d+1
            base = circ(m, range(1, d+1))
            for _ in range(5):
                sizes = [rng.randint(1, 4) for _ in base]
                inner = [graph(h, [(i, j) for i in range(h) for j in range(i+1, h)])
                         for h in sizes]
                g, cells = lex(base, inner)
                n = len(g)
                for i, j in edges(base):
                    if rng.randrange(2):
                        g[min(cells[i])].discard(min(cells[j]))
                eps = lambda h: 1+q*min(map(len, h))-len(h)
                assert eps(g) <= max(eps(h) for h in inner) <= 0
                deficits = [mass(sizes, row) for row in base]
                threshold = max(Q(r*(n-q*t), q*n*n) for r, t in zip(sizes, deficits))
                assert threshold >= Q(min(sizes)**2, q*n*n)
                # Force a failure by filling arbitrary rows up to the forbidden degree.
                k = (n+q-1)//q
                for i, row in enumerate(g):
                    row.update(sorted(set(range(n))-row-{i})[:max(0, k-len(row))])
                assert eps(g) > 0
                assert max(Q(sum(len(g[i])-deficits[j] for i in c), n*n)
                           for j, c in enumerate(cells)) >= threshold
                tests += 1
        for size in range(1, q*((q+2)//2)+1):
            assert 2*((size+q-1)//q)-2 <= q
        # GCD lift with unequal, positive masses, sometimes with internal arcs.
        for n in range(q+1, 2*q+2):
            g = circ(n)
            x = [1]*n
            x[0] += (q-n) % q
            for weights in (x, x[:-1]+[2]):
                scale = q//gcd(sum(weights), q)
                b = [scale*a for a in weights]
                h, cells = lex(g, [circ(a, range(1, (a-1)//q+1)) for a in b])
                assert len(h) % q == 0 and girth(h) > q
                deg = [(t-1)//q for t in loads(g, q, b)]
                assert all(len(h[i]) == deg[j] for j, c in enumerate(cells) for i in c)
                for r in range(1, (q+2)//2+1):
                    assert q*r+1 <= sum(a*(1+max(0, r-d)) for a, d in zip(b, deg))
                if 2*(len(h)//q)-2 <= q:
                    assert min(loads(g, q, weights)) <= sum(weights)
    print("Excess descent and cut lower bounds", tests, "and arithmetic lifts passed")


def separator_extras():
    rng = Random(31)
    counts = Counter()
    # All oriented two-cuts with two singleton interiors, including a terminal edge.
    for g in orientations(4, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]):
        sides = [induced(g, [0, 1, i]) for i in (2, 3)]
        through = lambda h, i, j: 2 if 2 in h[i] and j in h[2] else 200
        cross = min(through(sides[0], i, 1-i)+through(sides[1], 1-i, i) for i in (0, 1))
        actual = girth(g)
        predicted = min(cross, *(girth(h) for h in sides))
        assert min(5, actual) == min(5, predicted)
        counts['cross' if cross == 4 else 'no cross'] += 1
        for q in (3, 5):
            for keep, drop in ((2, 3), (3, 2)):
                col = tr(sub(mat(g, q), [0, 1], [0, 1, keep]))
                r, s = (int(drop in g[i]) for i in (0, 1))
                assert two_cost(q, col, r, s) == packing(col, [q*r, q*s])
    for q in range(3, 10):
        # A three-terminal cut: each terminal sends through a choice of two paths.
        length = (q+3)//3
        n = 3+6*(length-1)
        arcs = []
        for k in range(6):
            t = 3+k*(length-1)
            p = [k % 3]+list(range(t, t+length-1))+[(k+1) % 3]
            arcs += list(zip(p, p[1:]))
        g = graph(n, arcs)
        assert girth(g) == 3*length > q
        m, a = mat(g, q), mat(g, q, 1)
        dm, c = adj(m)
        dn, b = adj(a)
        verify_block(m, a, dm, c, dn, b, list(range(3, n)), counts)
        # Projection off a feedback vertex and distance-layer charges.
        for _ in range(10):
            n = 2*q+3
            g = circ(n)
            for i in range(1, n-1):
                for j in range(i+2, n):
                    if rng.randrange(3) == 0 and dist(g)[j][i] >= q:
                        g[i].add(j)
            assert girth(g) > q
            s = dist(g)
            cells = [{i for i in range(n) if min(q, s[i][0]) == j} for j in range(q+1)]
            x = [rng.randrange(1, 25) for _ in g]
            w = [mass(x, cell) for cell in cells]
            assert min(w) > 0
            h = min(loads(g, q, x))
            assert all(h <= w[i]+q*w[i-1] for i in range(q+1))
            assert h <= sum(w)
        # Full interval attachment bound via all minimum forbidden child sets on small templates.
        for d in (1, 2):
            n = q*d+1
            for js in combinations(range(n), d+1):
                forbidden = {(j+k) % n for j in js for k in range((q-2)*d+1)}
                assert n-len(forbidden) <= d
    print("Girth formulas, three-terminal compressions, feedback layers and attachments", dict(counts))



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verifier requires assertions")
    schur_suite()
    terminal_test()
    separator_extras()
    path_test()
    small_supports()
    mixed_test()
    cleanup_test()
    ball_test()
    structural_tests()
    splitting_test()
    walk_suite()
    stationary_guard()
    split_core_family()
    transfer_suite()
    asymmetric_search()
    print("All exact checks passed.")
