"""Exact certificates for the companion report, independent of prior scripts."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def maskof(vertices):
    return sum(1 << i for i in vertices)


def full(n):
    return (1 << n)-1


def union(a, s):
    answer = 0
    for i in bits(s):
        answer |= a[i]
    return answer


def graph(n, arcs):
    a = [0] * n
    for i, j in arcs:
        a[i] |= 1 << j
    return tuple(a)


def reverse(a):
    return graph(len(a), ((j, i) for i, r in enumerate(a) for j in bits(r)))


def circulant(n, steps):
    return graph(n, ((i, (i+d) % n) for d in steps for i in range(n)))


def sums(w):
    z = [0] * (1 << len(w))
    for i, x in enumerate(w):
        b = 1 << i
        for j in range(b):
            z[j+b] = z[j]+x
    return z


def second(a):
    return tuple(union(a, r) & ~r & ~(1 << i) for i, r in enumerate(a))


def dag(a, s):
    while s:
        t = s & union(a, s)
        if t == s:
            return False
        s = t
    return True


def tournament(n, beats):
    return graph(n, ((i, j) if beats(i, j) else (j, i)
                     for i, j in combinations(range(n), 2)))


def substitute(base, fibers):
    offset = [0]
    for a in fibers:
        offset.append(offset[-1]+len(a))
    blocks = [full(len(a)) << o for o, a in zip(offset, fibers)]
    return tuple((r << offset[i]) | union(blocks, base[i])
                 for i, a in enumerate(fibers) for r in a)


def six(q):
    a = tuple(map(maskof, ((1, 2, 3), (2, 4), (3, 4, 5),
                           (1, 4, 5), (0, 5), (0, 1))))
    return substitute(a, [(0,)]*5 + [circulant(q, range(1, (q+1)//2))])


def thirteen(q):
    # Explicit stress model. The earlier report does not publish its K13 rows.
    def beats(i, j):
        for start, size in ((0, 5), (5, 3), (8, 5), (13, q)):
            if start <= i < j < start+size:
                return 2*(j-i) < size
        if j >= 13:
            return i < 5 or i >= 11
        if i < 5 and j >= 8:
            return j == i+8
        return True
    return tournament(13+q, beats)


def rectangles(a):
    n, back = len(a), reverse(a)
    assert all(not r & s and (r | s) == full(n) ^ (1 << i)
               for i, (r, s) in enumerate(zip(a, back)))
    for h in range(1, full(n)+1):
        nh = union(a, h)
        for u in subsets(full(n) & ~(h | nh)):
            if u:
                yield u, h, nh & union(back, u)


def solve_rows(n, rows):
    """Maximize sum p <= 1 subject to p >= 0 and p(H) <= p(L).
    Rational dictionary simplex, slack start, Bland pivots.
    """
    basis = list(range(n, n+len(rows)+1))
    free = list(range(n))
    t = [[F((h >> j & 1)-(l >> j & 1)) for j in free]+[F(0)] for h, l in rows]
    t += [[F(1)]*(n+1), [F(-1)]*n+[F(0)]]
    while True:
        cols = [j for j in range(n) if t[-1][j] < 0]
        if not cols:
            break
        j = min(cols, key=free.__getitem__)
        _, _, i = min((F(t[k][-1], t[k][j]), b, k) for k, b in enumerate(basis)
                      if t[k][j] > 0)
        p = t[i][j]
        t[i][j] = F(1)
        t[i] = [F(x, p) for x in t[i]]
        for k, row in enumerate(t):
            if k != i and row[j]:
                z, row[j] = row[j], F(0)
                t[k] = [x-z*y for x, y in zip(row, t[i])]
        basis[i], free[j] = free[j], basis[i]
    assert t[-1][-1] == 1
    x = [F(0)] * n
    for k, b in enumerate(basis):
        if b < n:
            x[b] = t[k][-1]
    den = lcm(*(y.denominator for y in x))
    return tuple(int(y*den) for y in x)


def adaptive(a, w, raw=False, suggested=None):
    n, b = len(a), reverse(a)
    z = sums(w)
    constraints = set()
    count = 0
    for u, h, link in rectangles(a):
        count += 1
        assert not (u | h) & link
        if z[u] <= z[link]:
            continue
        constraints.add((h, link))
        i = full(n) & ~(h | union(a, h))
        o = (h | union(a, h)) & ~link
        assert u & ~i == h & ~o == 0
        assert z[i] > z[union(a, o) & ~o]
        assert h & union(b, i) == 0
        assert union(b, i) & ~(i | o | link) == 0
    assert count <= (n-2)*(1 << (n-1))+1
    keep = []
    p = suggested or (1,)*n
    while True:
        v = sums(p)
        broken = max(((v[h]-v[l], h, l) for h, l in constraints), default=(0, 0, 0))
        if broken[0] <= 0:
            break
        assert suggested is None and broken[1:] not in keep
        keep.append(broken[1:])
        p = solve_rows(n, keep)
    assert sum(p) > 0 and min(p) >= 0
    if min(w) > 0:
        assert all(not p[i] or second(a)[i] == b[i] for i in range(n))
    if raw:
        for i in range(1 << n):
            for o in subsets(full(n) ^ i):
                if z[i] > z[union(a, o) & ~o]:
                    assert v[o] <= v[union(b, i) & ~i]
    return p, len(constraints), count


def strict_loss(a, w, p, i, o):
    z, v = sums(w), sums(p)
    return z[i] > z[union(a, o) & ~o] and v[o] > v[union(reverse(a), i) & ~i]


def check_split():
    for q in (1, 3):
        a = six(q)
        w = (1,)*5+(3,)*q
        p = (3, 1, 1, 1, 3)+(0,)*q
        v = sums(p)
        assert all(v[r] <= v[s] for r, s in zip(a, reverse(a)))
        i, o = full(5+q) ^ 15, 3
        assert union(a, o) & ~o == 28 and union(reverse(a), i) & ~i == 14
        assert strict_loss(a, w, p, i, o)
        if q == 3:
            assert strict_loss(a, (1,)*8, p, i, o)
            adaptive(a, (1,)*8, True, (0, 0, 0, 1, 0, 0, 0, 0))
        print("Fisher exception", len(a), "adaptive", adaptive(a, w, True))
    for q in (3, 5):
        a = thirteen(q)
        p = (1,)*13+(0,)*q
        v = sums(p)
        assert all(v[r] <= 6 for r in a)
        w = (1,)*len(a)
        assert strict_loss(a, w, p, 31 | (full(q) << 13), 63 << 5)
        print("K13 stress model", len(a), adaptive(a, w, suggested=(1,)+(0,)*(len(a)-1)))
    a = tuple(maskof(map(int, row)) for row in ("45", "03", "01", "025", "123", "124"))
    w = (14, 9, 4, 3, 11, 4)
    p = (1, 0, 1, 0, 0, 1)
    adaptive(a, w, True, p)
    cuts = [(h, l) for u, h, l in rectangles(a) if sums(w)[u] > sums(w)[l]]
    assert len(cuts) == 8
    for s in range(1, 64):
        if s.bit_count() <= 2:
            assert any(h & s and not l & s for h, l in cuts)
    a2 = substitute(a, [a]*6)
    w2 = tuple(x*y for x in w for y in w)
    p2 = tuple(x*y for x in p for y in p)
    assert sum(p2) == 9
    back = reverse(a2)

    def blocks(z):
        return sum(63 << (6*i) for i in bits(z))

    for u, h, link in rectangles(a):
        for uu, hh, ll in [(blocks(u), blocks(h), blocks(link))] + [
                (u << (6*i), h << (6*i), link << (6*i)) for i in range(6)]:
            assert union(a2, hh) & union(back, uu) == ll
            assert sum(w2[i] for i in bits(uu)) <= sum(w2[i] for i in bits(ll)) or (
                sum(p2[i] for i in bits(hh)) <= sum(p2[i] for i in bits(ll)))
    rng = Random(132)
    trials = 0
    for n in range(1, 5):
        for signs in product((0, 1), repeat=n*(n-1)//2):
            it = iter(signs)
            t = tournament(n, lambda i, j: next(it))
            for weights in product((1, 3), repeat=n):
                adaptive(t, weights, True)
                trials += 1
    for rep in range(160):
        n = 5+rep % 6
        t = tournament(n, lambda i, j: rng.randrange(2))
        weights = tuple(rng.choice((1, 2, 7, 31, 97)) for _ in t)
        p, _, _ = adaptive(t, weights, rep < 15)
        arcs = [(i, j) for i, row in enumerate(t) for j in bits(row)]
        xw = []
        for k in range(3*n):
            xw.append(rng.choice((0, 1, 7, 1009)))
            for i in range(n):
                side = rng.randrange(3)
                if side:
                    arcs.append((i, n+k) if side == 1 else (n+k, i))
        d = graph(4*n, arcs)
        wv = weights+tuple(xw)
        margins = [sum(wv[j] for j in bits(r))-sum(wv[j] for j in bits(s))
                   for r, s in zip(second(d), reverse(d))]
        assert max(margins) >= 0
        if max(margins[n:]) < 0:
            assert sum(x*y for x, y in zip(p, margins)) >= 0
    # Overlapping projected shores and zero weights, with the distribution
    # chosen on a positive perturbation preserving every strict cut.
    for rep in range(36):
        base = tournament(3, lambda i, j: rng.randrange(2))
        fs = [tournament(2+rng.randrange(2), lambda i, j: rng.randrange(2)) for _ in base]
        weights = [tuple(rng.choice((0, 1, 4, 9)) for _ in t) for t in fs]
        ww = tuple(v for block in weights for v in block)
        perturbed = [tuple((len(ww)+1)*v+1 for v in block) for block in weights]
        bp, _, _ = adaptive(base, tuple(map(sum, perturbed)))
        local = [adaptive(t, w)[0] for t, w in zip(fs, perturbed)]
        sc = lcm(*(sum(q) for q in local))
        prod = tuple(bi*v*(sc//sum(q)) for bi, q in zip(bp, local) for v in q)
        host = substitute(base, fs)
        adaptive(host, ww, True, prod)
        assert all(not prod[i] or second(host)[i] == reverse(host)[i] for i in range(len(ww)))
    print("Adaptive rectangles:", trials, "small weighted cases, 160 split hosts, 36 substitutions")


A = F(317, 105)
EPS = F(2, 105)
KAPPA = (1, F(2, 3), F(52, 105), F(8, 21))
STATS = Counter()


def independent(a, s):
    return not s & union(a, s)


def kp_table(a):
    b = reverse(a)
    ok = [True]
    for s in range(1, 1 << len(a)):
        ok.append(all(ok[s ^ (1 << i)] for i in bits(s)) and
                  any(independent(a, r) and not s & ~(r | union(b, r))
                      for r in subsets(s)))
    return ok


def all_cycles(a, s):
    # Used only for subgraphs with at most one asymmetric incoming arc.
    b = reverse(a)
    assert all((b[i] & s).bit_count() <= 1 for i in bits(s))
    ans = []
    while s:
        q = s & -s
        seen = 0
        while q and not seen & q:
            seen |= q
            q = b[q.bit_length()-1] & s
        if q:
            t = 0
            while not t & q:
                t |= q
                q = b[q.bit_length()-1] & s
            ans.append(t)
        s &= ~seen
    return ans


def compress(a, roots, keep, d):
    b = reverse(a)
    assert dag(a, keep) and not roots & keep
    assert all((b[i] & (roots | keep)).bit_count() <= 1 for i in bits(keep))
    c = [0]*len(a)
    loops = extended = used = 0
    for i in bits(roots):
        out = a[i] & keep
        while union(a, out) & keep & ~out:
            out |= union(a, out) & keep
        assert not out & used
        used |= out
        extra = union(a, out) & roots
        c[i] = (a[i] & roots) | extra
        if extra:
            extended |= 1 << i
        if c[i] >> i & 1:
            loops |= 1 << i
            assert out.bit_count() >= 2
    assert all(t.bit_count() <= d for t in reverse(c))
    bound = F((roots ^ loops).bit_count(), d+1)
    if d == 2:
        ordinary = roots & ~extended
        assert all(not c[i] & reverse(c)[i] & ordinary for i in bits(ordinary))
        bound = F(4*ordinary.bit_count()+(extended ^ loops).bit_count(), 9)
    largest = 0
    for v in subsets(roots):
        assert dag(c, v) == dag(a, v | keep)
        if dag(c, v):
            largest = max(largest, v.bit_count())
    assert largest >= bound
    STATS["compressed loops"] += loops.bit_count()
    return keep.bit_count()+bound, loops.bit_count()


def prices():
    gamma, b, theta = A-1, F(8, 105), F(8, 317)
    assert A-3 == EPS and A*theta == b == 4*EPS
    for f in range(7):
        assert (f*KAPPA[6-f] if f >= 3 else 0) >= f-gamma
    lo, hi, flux, base = F(11, 12), F(23, 12), F(4, 3), 2*KAPPA[2]
    assert base+lo >= flux == 2*KAPPA[1] and base >= b
    assert 3*hi > A+F(5, 2)
    assert min(3*(flux-b), 2*(hi-b), hi+flux-2*b) > A
    cases = [F(4, 9)*A+lo+base, F(A, 9)+lo+base+flux-b,
             F(A, 9)+lo+flux+(hi-flux), lo+flux+hi,
             lo+base+flux-b+(hi-flux)]
    assert min(cases) > A+b
    assert F(1, 12)-EPS*F(13, 3) == F(1, 1260)
    # All possible cyclic positions: missed, selected, or open hit.
    for n in range(3, 13):
        a = circulant(n, (1,))
        for r in subsets(full(n) ^ 1):
            if not independent(a, r) or r & 2:
                continue
            tau = n-1-r.bit_count()
            for sig in range(r.bit_count(), tau+1):
                assert tau >= 1 and (tau != 1 or (n, sig) == (3, 1))
                assert gamma*tau+sig+3*(n-1)+1 >= 3*A
                extra = 3+base if tau == 1 else (n-sig)*base
                assert gamma*tau+sig+extra >= 2*A


def asymmetric(a):
    return tuple(x & ~y for x, y in zip(a, reverse(a)))


def optimizers(a, w, nset):
    t = asymmetric(a)
    b = reverse(t)
    high = maskof(i for i in bits(nset) if w[i] >= 3)
    low = maskof(i for i in bits(high) if (b[i] & nset).bit_count() <= 1)
    if not dag(t, low):
        return []
    best = (-1,)
    ans = []
    for k in subsets(nset):
        value = k.bit_count(), (high & k).bit_count(), (low & k).bit_count()
        if value >= best and dag(t, k):
            if value > best:
                best = value
                ans = []
            ans.append(k)
    assert all(not low & ~k for k in ans)
    return ans


def check_state(a, w, nset, k, r, e, extra_in=0, sample_extra=0, exhaustive=False):
    # Local heavy projection. Open hits in e cost one external successor each.
    b, t = reverse(a), asymmetric(a)
    tb = reverse(t)
    inn = union(b, r) & nset
    assert not r & inn and not e & (r | inn)
    m = nset & ~(r | inn | e)
    assert not k & m and dag(t, k)
    assert not m & ~union(t, r) & ~extra_in
    m3 = maskof(i for i in bits(m) if w[i] == 3)
    assert all(w[i] in (2, 3) for i in bits(m))
    assert all((tb[i] & nset).bit_count() == 2 and tb[i] & r for i in bits(m3))
    m2 = m ^ m3
    y = m2 & union(b, m3)
    x = m2 ^ y
    roots = maskof(i for i in bits(m) if (tb[i] & m).bit_count() == 2)
    assert not roots & ~m2
    low = m ^ roots
    cycles = all_cycles(t, low)
    hc = all_cycles(t, m3)
    c = len(hc)
    keep = low ^ sum(z & -z for z in cycles)
    hs = m3 ^ sum(z & -z for z in hc)
    ds, _ = compress(t, roots, keep, 2)
    dw, lam = compress(t, e, hs, 3)
    count = (inn | e).bit_count()
    nr = r.bit_count()
    assert max(ds, dw) <= count and lam <= nr and 3*c <= nr
    assert inn.bit_count() <= 3*nr
    parents = 0
    for i in bits(m):
        par = tb[i] & k
        assert par
        if par.bit_count() == 1:
            assert not parents & par
            parents |= par
            assert w[i] < 3 or w[par.bit_length()-1] >= 3
    floor = sum(KAPPA[(b[i] & (x | sample_extra)).bit_count()] for i in bits(x))
    ell = lambda z: sum(w[i]-1 for i in bits(z))
    val = ell(r)+2*floor-F(5*c, 2)-A*m.bit_count()
    assert val+A*ds >= F(8*m2.bit_count(), 105)+F(nr, 12)
    assert val+A*count >= EPS*m3.bit_count()
    STATS["states"] += 1
    STATS["mixed"] += bool(m2 and m3)
    STATS["missed cycles"] += c
    if exhaustive:
        # Allow every outside direct hit that is needed, and reserve ALL E_e.
        for xx in subsets(x):
            u = hs | xx
            for q in subsets(nset):
                if not independent(a, q):
                    continue
                op = (union(b, q) & nset) | ((r | u) & ~q)
                score = ell((q | op) & ~e)+op.bit_count()
                assert score >= ell(r)+3*hs.bit_count()+2*xx.bit_count()+F(c, 2)
                STATS["independent global tests"] += 1


def local_census():
    prices()
    a = reverse((6, 72, 34, 80, 6, 65, 144, 12))
    ks = optimizers(a, (3,)*8, 255)
    assert len(ks) == 17 and all(dag(a, 255 ^ k) and k.bit_count() == 5 for k in ks)
    for t, expected in [(a, 5), (circulant(11, (1, 3)), 8)]:
        table = kp_table(t)
        assert max(i.bit_count() for i, ok in enumerate(table) if ok) == expected
    assert 6*10+5*3+2-80 == -3 and F(19, 2)+A*10+(A-1)*3+2-16*A == F(-39, 70)
    assert 13-3*A > 0

    def old_margin(k):
        result = []
        for r in subsets(255):
            if independent(a, r):
                inn = union(reverse(a), r)
                ext = (k | (255 ^ union(a, r))) & ~(inn | r)
                result.append(12*(inn | r | ext).bit_count()+5*(inn | ext).bit_count()
                              +inn.bit_count()-80)
        return min(result)

    assert old_margin(151) == -3 and old_margin(maskof((2, 3, 4, 5, 7))) == 27
    check_state(a, (3,)*8, 255, 151, 17, 128, exhaustive=True)
    rng = Random(3132)
    fixtures = [(a, (3,)*8), (circulant(11, (1, 3)), (3,)*11),
                (circulant(6, (1, 4)), (3,)*6)]
    # Include an induced three-cycle of misses with disjoint private parents.
    fixtures.append((graph(9, [(i, (i+1) % 3) for i in range(3)]+
                           [(i, (i+6) % 9) for i in range(9)]), (3,)*9))
    for z in range(600):
        n = rng.randrange(4, 11)
        w = tuple(rng.choice((2, 2, 3, 3, 4)) for _ in range(n))
        t = graph(n, ((i, j) for j in range(n)
                      for i in rng.sample(list(bits(full(n) ^ (1 << j))), 5-w[j])))
        fixtures.append((t, w))
    for index, (t, w) in enumerate(fixtures):
        nset = full(len(t))
        opts = optimizers(t, w, nset)
        if not opts:
            continue
        back = reverse(t)
        for k in opts if index < 4 else [rng.choice(opts)]:
            for r in subsets(nset):
                if not independent(t, r):
                    continue
                unknown = nset & ~(r | union(back, r))
                eligible = unknown & ~k & union(t, r)
                if not eligible:
                    continue
                for m in (subsets(eligible) if index < 4 else (eligible,)):
                    if m:
                        check_state(t, w, nset, k, r, unknown ^ m,
                                    exhaustive=index in (0, 2, 3))
    # One outside selected predecessor and one candidate in the sampling
    # universe. Fill the remaining slots only after computing the local DAG.
    for _ in range(180):
        n = 8
        nset = full(n)
        w = tuple(rng.choice((2, 2, 3)) for _ in range(n))
        arcs = [(i, j) for j in range(n) for i in rng.sample(
            list(bits(nset ^ (1 << j))), rng.randrange(1, 6-w[j]))]
        t = graph(n, arcs)
        back = reverse(t)
        opts = optimizers(t, w, nset)
        if not opts:
            continue
        k = rng.choice(opts)
        for r in subsets(nset):
            if not independent(t, r):
                continue
            unknown = nset & ~(r | union(back, r))
            spare = maskof(i for i in bits(unknown) if back[i].bit_count() < 5-w[i])
            external = spare & ~k & ~union(t, r)
            m = (unknown & ~k & union(t, r)) | external
            if not external:
                continue
            sample = (spare & m) & ~external
            aa = graph(n+2, arcs+[(n, i) for i in bits(external)]+
                       [(n+1, i) for i in bits(sample)])
            check_state(aa, w, nset, k, r, unknown ^ m, external,
                        1 << (n+1), exhaustive=True)
            STATS["external predecessor"] += 1
            break
    assert STATS["mixed"] and STATS["missed cycles"] and STATS["external predecessor"]
    print("Acyclic exchange:", dict(STATS))



def qk_tests():
    counts = Counter()

    def test(a):
        b = reverse(a)
        n = len(a)
        universe = full(n)
        assert all(a) and max(x.bit_count() for x in b) <= 6

        def ball(r):
            return r | union(b, r)

        def qks(s):
            for r in subsets(s):
                if independent(a, r) and not s & ~ball(ball(r) & s):
                    yield r

        qs = list(qks(universe))
        opt = min(q.bit_count() for q in qs)
        assert 2*opt <= n
        counts["hosts"] += 1
        for q in qs:
            if q.bit_count() != opt:
                continue
            aa = union(b, q)
            f = universe ^ (q | aa)
            assert not f & ~union(b, aa)
            for p in subsets(q):
                if union(b, p) != aa or any(union(b, p ^ (1 << i)) == aa for i in bits(p)):
                    continue
                x = q ^ p
                assert not union(a, x) & ~f
                for choice in product(*(list(bits(a[i])) for i in bits(x))):
                    w = Counter(choice)
                    t = maskof(w)
                    z = f ^ t
                    y = z.bit_count()+aa.bit_count()-p.bit_count()
                    ell = lambda s: sum(w[i]-1 for i in bits(s & t))
                    assert n-2*opt == y-ell(t)
                    for i in w:
                        if w[i] >= 2:
                            counts["heavy"] += 1
                            assert b[i] & p and (b[i] & ~q).bit_count() <= 5-w[i]
                    for u in qs:
                        assert y >= ell(ball(u))+(union(b, u) & t).bit_count()+(z & ~u).bit_count()
                    for r in qks(f):
                        counts["comparisons"] += 1
                        dis = aa & ~union(b, p & ~union(b, r))
                        bad = dis & union(b, r)
                        score = ell(ball(r))+(t & union(b, r)).bit_count()
                        assert score+dis.bit_count()+(z & ~r).bit_count() <= y
                        wit = t & union(b, r) & ~union(b, t & r)
                        endpoints = 0
                        for i in bits(wit):
                            cand = a[i] & z & r
                            assert cand
                            endpoints |= cand & -cand
                        ws = z & r & ~endpoints & union(b, dis ^ bad)
                        assert score <= (endpoints | (z & ~r) | bad | ws).bit_count()
    for n in range(2, 5):
        for rows in product(*(list(subsets(full(n) ^ (1 << i)))[:-1] for i in range(n))):
            test(rows)
    rng = Random(146)
    for rep in range(180):
        n = 5+rep % 4
        t = graph(n, ((i, j) for i in range(n) for j in rng.sample(
            list(bits(full(n) ^ (1 << i))), rng.choice((1, 1, 2, 3)))))
        if max(r.bit_count() for r in reverse(t)) <= 6:
            test(t)
    for j in range(2, 6):
        # p=0, redundant vertices 1..j, common exit v, j+1 private arms.
        v = j+1
        arms = list(range(v+1, 2*v+1))
        test(graph(3*v+1, [(i, v) for i in range(v)]+[(v, arms[0])]+
                   [(u, 0) for u in arms]+[(u+v, u) for u in arms]))
    assert counts["heavy"] >= 4
    print("Absorption and both replacements:", dict(counts))



def feedback(a, w):
    @lru_cache(None)
    def cost(s):
        return min((cost(s ^ (1 << i))+w[i]*sum(w[j] for j in bits(a[i] & s))
                    for i in bits(s)), default=0)
    return cost(full(len(a)))


def incidences(a, w, strong=True):
    n = len(a)
    b = reverse(a)
    assert tuple(a) == asymmetric(a)
    assert all(not union(a, a[i]) & b[i] for i in range(n))
    miss = tuple(full(n) & ~(a[i] | b[i] | (1 << i)) for i in range(n))
    mass = lambda s: sum(w[i] for i in bits(s))
    gamma = sum(w[i]*mass(r) for i, r in enumerate(miss))//2
    middles = {(i, j): a[i] & b[j] for i, s in enumerate(miss) for j in bits(s)}
    diag = {(i, j) for (i, j), m in middles.items() if m and middles[j, i]}
    par = {(u, v) for ij in diag for u, v in permutations(bits(middles[ij]), 2)}
    assert all(miss[u] >> v & 1 for u, v in par)
    if len({r.bit_count() for r in a}) == 1:
        r = a[0].bit_count()
        g = sum(m.bit_count() for m in middles.values())
        surplus = sum((miss[u] & row).bit_count() for row in a for u in bits(row))//2
        assert g == n*r*(r+1)//2+surplus
        mom = sum(middles[p].bit_count()**2 for p in diag)
        assert mom <= g+2*r*surplus and 3*r+1 <= n
        assert 2*r*(g-r*sum(s.bit_count() for s in miss)//2) <= mom
    if not strong:
        return
    assert all(not middles[p] for p in par)
    bias, rho = {}, {}
    path = endpoint = debit = 0
    triples = Counter()
    for (i, j), m in middles.items():
        k, l = mass(m), mass(middles[j, i])
        d = F(k-l, k+l) if k+l else F(0)
        bias[i, j] = F(d, 2)
        rho[i, j] = 1-d*d
        path += w[i]*w[j]*(1-d*d)*F(k+l, 2)
        assert k*(1-F(d, 2))+l*(1+F(d, 2)) == F(k+l, 2)*(2-d*d)
        endpoint += w[i]**2*w[j]
        if (i, j) in diag:
            extra = 0
            for x, y in product(bits(m), bits(middles[j, i])):
                assert (x, y) in diag
                extra |= middles[x, y] | middles[y, x]
            assert extra & ((1 << i) | (1 << j)) == (1 << i) | (1 << j)
            debit += w[i]*w[j]*(1-d*d)*F(mass(extra), 2)
            for u in bits(extra & ~(1 << i) & ~(1 << j)):
                triples[tuple(sorted((i, j, u)))] += F(1-d*d, 2)
    assert path <= debit
    # Compute the actual joint probabilities by conditioning on the fair sign.
    def right(v, u, sign):
        if (v, u) in par:
            return int(sign < 0)
        z = bias[v, u]
        if (v, u) in diag:
            return (1+min(z, 0)) if sign > 0 else max(z, 0)
        return F(1+z, 2)

    def sep(v, x, y):
        ans = 0
        for sign in (1, -1):
            p, q = right(v, x, sign), right(v, y, sign)
            ans += F(p*(1-q)+q*(1-p), 2)
        return ans

    credit = 0
    for triple, need in triples.items():
        ((i, r),) = [(x, y) for x, y in combinations(triple, 2) if (x, y) in par]
        j, = set(triple)-{i, r}
        assert (i, j) in diag and (j, r) in diag
        s, t = bias[j, i], bias[j, r]
        got = sep(i, j, r)+sep(j, i, r)+sep(r, i, j)
        assert got == 2-max(s*t, 0)
        assert got >= rho[i, j]+rho[j, r] >= need
        credit += got*w[i]*w[j]*w[r]
    assert endpoint+credit >= debit
    for v, row in enumerate(miss):
        for x in bits(row):
            assert sum(right(v, x, z) for z in (1, -1)) == 1+bias[v, x]
            for y in bits(row & a[x]):
                twice = sum(right(v, x, z)*(1-right(v, y, z)) for z in (1, -1))
                assert 1+F(bias[v, x]-bias[v, y], 2)-twice == 1-sep(v, x, y) >= 0
    return gamma, par


def square_tests():
    for trim in (False, True):
        a = list(circulant(15, (1, 2, 9)))
        if trim:
            a[0] ^= 2
        w = tuple(1+(i*i+3*i) % 11 for i in range(15))
        gam, par = incidences(a, w)
        assert par == {(i, (i+j) % 15) for i in range(15) for j in (7, -7)}
        assert gcd(7, 15) == 1 and 2*feedback(a, w) <= gam
        for i in range(15):
            assert a[i] & reverse(a)[(i+11) % 15] == maskof(((i+2) % 15, (i+9) % 15))
            assert a[(i+11) % 15] & reverse(a)[i]
    rng = Random(13249)
    for n in range(4, 11):
        for _ in range(12):
            sizes = [1]*4
            for _ in range(n-4):
                sizes[rng.randrange(4)] += 1
            t = substitute(circulant(4, (1,)), [(0,)*z for z in sizes])
            t = graph(n, ((i, j) for i, row in enumerate(t) for j in bits(row)
                          if rng.randrange(6)))
            w = tuple(rng.randrange(1, 17) for _ in t)
            gam, _ = incidences(t, w)
            assert 2*feedback(t, w) <= gam
    t = circulant(7, (1, 2))
    beta = feedback(t, (1,)*7)
    gamma = 21-14
    assert beta == 3 and 2*gamma-beta-(14-beta) == 0
    assert F(3*gamma, 2)-(14-beta) == F(-1, 2)
    assert all(1+3*r.bit_count() == 7 for r in t+reverse(t))
    print("Square moments and correlated pivots: two order-15 witnesses, 84 blowup tests, I(7,2)")



def paley():
    # Integer certificate data in Astra 131, "Private columns" and QR11.
    ds = sorted({i*i % 11 for i in range(1, 11)})
    arcs = list(product(range(11), ds))
    lookup = {p: i for i, p in enumerate(arcs)}
    rows = [frozenset(lookup[p] for p in (((x-d) % 11, d), (x, d),
            ((x+d) % 11, -2*d % 11))) for x, d in arcs]
    host = circulant(11, ds)
    all_rows = {frozenset(lookup[u, (v-u) % 11] for u, v in ((i, j), (j, k), (k, i)))
                for i, j, k in permutations(range(11), 3)
                if host[i] >> j & host[j] >> k & host[k] >> i & 1}
    assert set(rows) == all_rows and len(all_rows) == 55
    columns = [maskof(i for i, r in enumerate(rows) if j in r) for j in range(55)]
    assert all(v.bit_count() == 3 for v in columns)
    seed = (10, 2, 2, 4, 4, -5, -3, 1, 1, -5, 5, 4, -2, 3, 1, -4, 1, 4, -1, 0,
            1, -1, -3, 0, 3, -2, -2, -1, -5, -1, -2, -2, -1, -5, -1, 1, -1, -3, 0, 3,
            -4, 1, 4, -1, 0, 5, 4, -2, 3, 1, -5, -3, 1, 1, -5)
    mat = [[seed[lookup[(y-x)*inv % 11, e*inv % 11]] for y, e in arcs]
           for x, d in arcs for inv in (pow(d, -1, 11),)]
    for i, r in enumerate(mat):
        assert r[i] == 10 and min(r) == -5 and sum(r) == 0
        for j, s in enumerate(mat):
            assert r[j] == s[i] and sum(u*v for u, v in zip(r, s)) == 55*r[j]
            assert i == j or not rows[i] & rows[j] or r[j] == -5
    assert F(15*55, 825) == 1 and F(5*55**2, 825) == F(55, 3)
    pack = (0, 1, 2, 3, 4, 10, 6, 7, 8, 11, 24, 13, 20, 31, 17, 39, 44)
    assert len(set().union(*(rows[i] for i in pack))) == 3*len(pack) == 51
    assert all(r.bit_count() == 5 for r in host+reverse(host)) and 55-18*3 == 1
    cover = {0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 36, 40, 20, 23, 39, 16, 44}
    assert len(cover) == 20 and all(cover & r for r in rows)

    def possible(left, budget):
        if not left:
            return True
        if left.bit_count() > 3*budget:
            return False
        return any(possible(left & ~columns[j], budget-1) for j in rows[next(bits(left))])

    assert not possible(full(55), 19)
    print("QR11 packing, both theta values, fractional packing, cover: 17, 55/3, 55/3, 55/3, 20")


def routed():
    layers = [tuple(range(7+6*x, 13+6*x)) for x in range(7)]
    a = graph(49, [(i, u) for i in range(7) for u in layers[i]]+
              [(u, j) for i in range(7) for u in layers[i] for j in range(7) if i != j])
    assert a == asymmetric(a) and all(s.bit_count() == 6 for s in a)
    assert dag(a, full(49) ^ 127)
    assert all(dag(a, (full(49) ^ 127) | (1 << i)) for i in range(7))
    lifts = []
    for i, j in combinations(range(7), 2):
        walk = (i, layers[i][0], j, layers[j][0])
        assert all(a[x] >> y & 1 for x, y in zip(walk, walk[1:]+walk[:1]))
        lifts.append(maskof(walk))
    assert max(len(q) for k in range(4) for q in combinations(lifts, k)
               if sum(q) == maskof(set(i for r in q for i in bits(r)))) == 3
    assert all(sum(F(1, 6) for s in lifts if s >> i & 1) <= 1 for i in range(49))
    z = [1]*7+[0]*42
    assert 2*F(len(lifts), 6) == sum(z) and sum(x*(1-x) for x in z) == 0
    print("Routed seven roots: integer 3, fractional 7/2, binary variance 0")


def planar():
    base = [(0, 1), (0, 2), (3, 0), (4, 0), (0, 5), (6, 0), (1, 2), (2, 3),
            (4, 3), (5, 4), (5, 6), (1, 6), (2, 7), (7, 3), (7, 4), (5, 7)]
    outer = [[(2, 6)], [(2, 8), (8, 9), (9, 6), (1, 8), (7, 8), (5, 9), (9, 1), (5, 8)]]
    rotations = [("123456", "062", "01673", "0274", "0375", "0476", "0521", "5432"),
                 ("123456", "06982", "01873", "0274", "0375", "047896", "0591",
                  "54328", "19572", "1658")]
    for ext, rows in zip(outer, rotations):
        rot = [list(map(int, row)) for row in rows]
        n = len(rows)
        a = graph(n, base+ext)
        b = reverse(a)
        assert a == asymmetric(a) and all(maskof(row) == a[i] | b[i] for i, row in enumerate(rot))
        darts = {(i, j) for i, row in enumerate(rot) for j in row}
        faces = []
        while darts:
            u, v = start = min(darts)
            size = 0
            while True:
                darts.remove((u, v))
                size += 1
                u, v = v, rot[v][rot[v].index(u)-1]
                if (u, v) == start:
                    break
            faces.append(size)
        assert n-len(base+ext)+len(faces) == 2
        adj = tuple(x | y for x, y in zip(a, b))
        if n == 10:
            assert set(faces) == {3}
            for cut in combinations(range(n), 3):
                left = full(n) ^ maskof(cut)
                reached = left & -left
                for _ in range(n):
                    reached |= left & union(adj, reached)
                assert reached == left
        colors = (0, 1, 2, 3, 2, 3, 4, 1, 4, 2)[:n]
        assert all(colors[i] != colors[j] for i, j in base+ext)
        for i, j in combinations(range(5), 2):
            s = maskof(k for k, v in enumerate(colors) if v in (i, j))
            if i:
                assert not dag(a, s | 1)
            while s:
                leaf = next(k for k in bits(s) if (adj[k] & s).bit_count() <= 1)
                s ^= 1 << leaf
    faces = []
    for j in range(5):
        x, y = j+1, (j+1) % 5+1
        faces.extend(((0, x, y), (x, x+5, y), (y, x+5, y+5), (11, y+5, x+5)))
    for scale in (2, 3):
        adj = {}
        for face in faces:
            vs = [tuple(sum(t for k, t in zip(face, xyz) if k == i) for i in range(12))
                  for xyz in product(range(scale+1), repeat=3) if sum(xyz) == scale]
            for x, y in combinations(vs, 2):
                if sum(abs(s-t) for s, t in zip(x, y)) == 2:
                    adj.setdefault(x, set()).add(y)
                    adj.setdefault(y, set()).add(x)
        five = {x for x in adj if len(adj[x]) == 5}
        assert len(adj) == 10*scale**2+2 and len(five) == 12
        assert all(len(adj[x]) == 6 for x in adj if x not in five)
        for v in five:
            ball = {v}
            for _ in range(scale-1):
                ball |= set().union(*(adj[x] for x in ball))
                assert ball & five == {v}
            assert len(set().union(*(adj[x] for x in ball)) & five) > 1
    assert 1-F(2, 5)*F(9, 4) == F(1, 10)
    for bsize in range(1, 16):
        for outer in range(bsize, 3*bsize):
            for inner in range(outer, 3*bsize):
                d = inner-outer
                assert min(d, outer-bsize)+max(0, d-bsize) < bsize
    print("Planar checks: two rotations, 12 blocked pairs, two Goldberg subdivisions and list wall")


if __name__ == "__main__":
    check_split()
    local_census()
    qk_tests()
    square_tests()
    paley()
    routed()
    planar()
    print("All exact checks passed")

