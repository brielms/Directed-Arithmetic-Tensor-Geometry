"""Astra 129. All vertex sets are integer masks. All LPs are rational."""
from collections import Counter
from fractions import Fraction as Rat
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t - 1) & s


def mask(vertices):
    r = 0
    for v in vertices:
        r |= 1 << v
    return r


def union(rows, s):
    r = 0
    for i in bits(s):
        r |= rows[i]
    return r


def graph(n, arcs):
    out = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= 1 << v
    return tuple(out)


def rev(g):
    return graph(len(g), ((v, u) for u, row in enumerate(g) for v in bits(row)))


def asym(g):
    return tuple(a & ~b for a, b in zip(g, rev(g)))


def full(g):
    return (1 << len(g)) - 1


def delta(g):
    return max(map(int.bit_count, rev(g)), default=0)


def indep(g, s):
    return not (s & union(g, s))


def dag(g, s):
    while s:
        new = s & union(g, s)
        if new == s:
            return False
        s = new
    return True


def closed(pred, s):
    return s | union(pred, s)


def qks(g, domain):
    p = rev(g)
    for s in subsets(domain):
        if indep(g, s) and not domain & ~closed(p, domain & closed(p, s)):
            yield s


def qk(g, s):
    p = rev(g)
    return indep(g, s) and closed(p, closed(p, s)) == full(g)


def min_qk(g):
    """Exact independent hitting set on two-balls. Branch on an uncovered vertex."""
    p, n = rev(g), len(g)
    hit = [closed(p, closed(p, 1 << v)) for v in range(n)]
    choices = [closed(g, closed(g, 1 << v)) for v in range(n)]
    adj = [g[v] | p[v] | (1 << v) for v in range(n)]
    best = None

    def visit(q, free, rem):
        nonlocal best
        if best is not None and q.bit_count() >= best.bit_count():
            return
        if not rem:
            best = q
            return
        rows = sorted((choices[v] & free for v in bits(rem)), key=int.bit_count)
        if not rows[0]:
            return
        used = need = 0
        for row in rows:
            if not row & used:
                used |= row
                need += 1
        if best is not None and q.bit_count() + need >= best.bit_count():
            return
        for v in sorted(bits(rows[0]), key=lambda i: -(rem & hit[i]).bit_count()):
            visit(q | (1 << v), free & ~adj[v], rem & ~hit[v])
            free &= ~(1 << v)

    visit(0, full(g), full(g))
    assert best is not None and qk(g, best)
    return best


def kp_table(g):
    """A kernel k works on exactly the intervals k <= s <= B(k)."""
    p = rev(g)
    ok = bytearray(1 << len(g))
    for k in range(len(ok)):
        if indep(g, k):
            for b in subsets(union(p, k)):
                ok[k | b] = 1
    for s in range(1, len(ok)):
        if ok[s]:
            ok[s] = all(ok[s ^ (1 << v)] for v in bits(s))
    return ok


def maximal_sets(ok):
    universe = len(ok) - 1
    return tuple(s for s in range(1, len(ok)) if ok[s] and
                 not any(ok[s | (1 << v)] for v in bits(universe ^ s)))


def game(n, rows):
    """Bland simplex for max sum(y), each row price at most one, y nonnegative."""
    rows = tuple(sorted(set(rows) - {0}))
    assert mask(v for s in rows for v in bits(s)) == (1 << n) - 1
    tab = [[Rat((s >> j) & 1) for j in range(n)] + [Rat(1)] for s in rows]
    tab.append([Rat(-1)] * n + [Rat(0)])
    basic, free = list(range(n, n + len(rows))), list(range(n))
    while any(x < 0 for x in tab[-1][:-1]):
        c = min((j for j in range(n) if tab[-1][j] < 0), key=free.__getitem__)
        _, _, r = min((Rat(row[-1], row[c]), basic[i], i)
                      for i, row in enumerate(tab[:-1]) if row[c] > 0)
        pivot = tab[r]
        inv = Rat(1, pivot[c])
        pivot[c] = Rat(1)
        scaled = [x * inv for x in pivot]
        for i, row in enumerate(tab):
            if i != r and row[c]:
                m = row[c]
                row[c] = Rat(0)
                tab[i] = [a - m * b for a, b in zip(row, scaled)]
        tab[r] = scaled
        basic[r], free[c] = free[c], basic[r]
    value = Rat(1, tab[-1][-1])
    y = [Rat(0)] * n
    law = {}
    for i, v in enumerate(basic):
        if v < n:
            y[v] = tab[i][-1] * value
    for j, v in enumerate(free):
        if v >= n and tab[-1][j]:
            law[rows[v-n]] = tab[-1][j] * value
    assert min(y) >= 0 and min(law.values()) >= 0
    assert sum(law.values()) == sum(y) == 1
    assert max(sum(y[i] for i in bits(s)) for s in rows) == value
    assert min(sum(w for s, w in law.items() if (s >> i) & 1)
               for i in range(n)) == value
    return value, tuple(y), law


def gamma(g):
    return game(len(g), maximal_sets(kp_table(g)))


def circ(n, steps):
    return graph(n, ((i, (i + j) % n) for i in range(n) for j in steps))


TB = graph(7, [(1, 0), (2, 0), (3, 0), (0, 4), (0, 5), (1, 2), (3, 1),
               (4, 1), (1, 5), (3, 2), (4, 2), (2, 5), (4, 3), (5, 3),
               (5, 4), (3, 6), (4, 6), (5, 6), (6, 1)])
QR = circ(7, (1, 2, 4))
G8 = tuple(map(mask, [[2, 5], [0, 6, 7], [3, 4], [0, 1, 5, 6], [0, 1, 3, 7],
                      [1, 2, 4, 6], [2, 4, 7], [3, 5]]))


def six_color(g):
    a = [u | v for u, v in zip(rev(g), g)]
    col = [-1] * len(g)

    def extend(left, used):
        if not left:
            return True
        v = max(bits(left), key=lambda x: (a[x] & ~left).bit_count())
        avoid = {col[u] for u in bits(a[v])}
        for j in range(min(used + 1, 6)):
            if j not in avoid:
                col[v] = j
                if extend(left ^ (1 << v), max(used, j + 1)):
                    return True
                col[v] = -1
        return False

    return tuple(col) if extend(full(g), 0) else None


def check_palettes(g, col):
    ok, p = kp_table(g), rev(g)
    assert delta(g) <= 3
    pal = [{col[i]} | {col[j] for j in bits(p[i])} for i in range(len(g))]
    first, second = [0] * len(g), [0] * len(g)
    for rank in permutations(range(6)):
        blocks = [rank[c] // 2 for c in col]
        tb = 0
        for b in range(3):
            tb |= mask(i for i in range(len(g)) if blocks[i] == b and not tb & p[i])
        level = [sorted(rank[c] for c in s)[1] if len(s) > 1 else 6 for s in pal]
        cand = mask(i for i, c in enumerate(col) if rank[c] <= level[i])
        sel = mask(i for i in bits(cand) if not any(
            level[j] < level[i] for j in bits(p[i] & cand)))
        assert ok[tb] and ok[sel]
        for i in bits(tb):
            first[i] += 1
        for i in bits(sel):
            second[i] += 1
    for v, row in enumerate(p):
        assert 2 * first[v] + second[v] >= (2160, 1344, 960, 840)[row.bit_count()]
    return first, second


def kp_suite():
    path = graph(3, [(2, 0), (0, 1)])
    assert check_palettes(path, (0, 1, 2))[1][1] == 480
    counts = Counter()
    pairs = list(combinations(range(6), 2))
    # All labels are visited. Cache only identical families of maximal KP sets.
    solve = lru_cache(None)(lambda rows: game(6, rows)[0])
    for m in range(1 << len(pairs)):
        g = graph(6, ((v, u) if m & (1 << j) else (u, v)
                      for j, (u, v) in enumerate(pairs)))
        if delta(g) <= 3:
            val = solve(maximal_sets(kp_table(g)))
            counts[val] += 1
            assert val >= Rat(3, 7)
    assert sum(counts.values()) == 5184
    print("K6 exact KP histogram", {str(k): v for k, v in sorted(counts.items())})
    for name, g in [("H7tb", TB), ("QR7", QR), ("G8", G8)]:
        val, y, law = gamma(g)
        print(name, "KP", val, "dual", *map(str, y), "law",
              [(list(bits(s)), str(x)) for s, x in law.items()])
        assert val >= Rat(3, 7)
    assert gamma(QR)[0] == Rat(3, 7)
    assert gamma(TB)[0] == Rat(3, 5) and gamma(G8)[0] == Rat(10, 19)
    f, s = check_palettes(TB, (0, 1, 2, 3, 4, 5, 0))
    assert f[6] == 264
    print("H7tb vertex 6 counts", f[6], s[6])
    rng, sample = Random(129), [G8, TB]
    sample.append(graph(13, [(i, 0) for i in range(1, 4)] +
                        [(a, b) for j in range(9) for a, b in
                         [(0, 4+j), (4+j, 1+j//3)]]))
    cross = [(u + k, v + k) for k in (0, 7) for u in range(7) for v in bits(QR[u])]
    cross.remove((0, 1))
    cross.remove((7, 8))
    sample.append(graph(14, cross + [(0, 8), (7, 1)]))
    for n in range(6, 12):
        sample.extend(circ(n, steps) for steps in combinations(range(1, n), 3))
        for _ in range(12):
            sample.append(graph(n, ((u, v) for v in range(n)
                                    for u in rng.sample(list(bits(((1 << n)-1) ^ (1 << v))), 3))))
    vals, digons, laws = [], 0, 0
    for i, g in enumerate(sample):
        assert delta(g) <= 3
        val = gamma(g)[0]
        assert val >= Rat(7, 18)
        if val < Rat(3, 7):
            print("Three-sevenths witness", g, val)
        vals.append(val)
        digons += g != asym(g)
        if i < 4 or i % 9 == 0:
            col = six_color(g)
            if col is not None:
                check_palettes(g, col)
                laws += 1
    print("Adversarial KP", len(vals), "with digons", digons, "minimum", min(vals),
          "full palette tests", laws)


def carbon():
    arcs = [(36+i, 36+(i+1) % 3) for i in range(3)]
    arcs += [(x, 36+x % 3) for x in range(12, 24)]
    for i in range(3):
        arcs += [(24+i, i), (36+i, 24+i)] + [(24+i, 12+4*i+j) for j in range(4)]
    for j in range(9):
        arcs += [(27+j, 27+3*(j//3)+(j+1) % 3), (27+j, 3+j), (j % 3, 27+j)]
    arcs += [(39+j, 27+(j+k) % 9) for j in range(8) for k in range(2)]
    arcs += [(i, 39+i % 8) for i in range(12)]
    return graph(47, arcs)


def armor(length, digon):
    copies, h, w = {3: (2, 3, 4), 5: (3, 5, 3)}[length]
    t = copies * length
    b = (t + 5) // 6
    # Consecutive blocks T, X, p, extra P, disabled A, extra A, Z.
    p = t * (w + 1)
    a = p + 1 + b
    z = a + h + b
    arcs = []
    for i in range(t):
        arcs += [(i, (i // length)*length+(i+j) % length)
                 for j in range(1, length//2+1)]
        arcs += [(t+i*w+j, i) for j in range(w)] + [(p, i), (i, a+h+i//6)]
    arcs += [(a+h+j, p+1+j) for j in range(b)]
    for j in range(h):
        src = p+1+j if j < b else a+j-1
        if digon and j == h-1:
            src = p
        arcs += [(src, a+j), (a+j, p)]
        arcs += [(z+5*j+k, a+j) for k in range(5)]
    g = graph(z+5*h, arcs)
    q, pp, zz = mask(range(t, a)), mask(range(p, a)), mask(range(z, len(g)))
    assert qk(g, q) and all(g) and delta(g) == 6 and (g != asym(g)) == digon
    assert q.bit_count()*2 == len(g)+1 and union(rev(g), pp) == mask(range(a, z))
    assert not indep(g, mask(range(a, z)))
    for picks in product(range(length), repeat=copies):
        r = zz | mask(i*length+j for i, j in enumerate(picks))
        p_in = rev(g)
        u = pp & union(p_in, r)
        assert u == 1 << p
        dis = mask(i for i in range(a, z) if not g[i] & (pp ^ u))
        assert dis == mask(range(a, a+h))
        assert all((p_in[i] & ~zz).bit_count() == 1 and not g[i] & r for i in bits(dis))
        assert (union(p_in, dis) & zz) == zz
        tau = (union(p_in, r) & mask(range(t))).bit_count()
        e = (tau+copies)*(w-1)
        assert e+tau+1 == zz.bit_count() == 5*h
        assert 6*e+6*tau+1 == 5*(5*h+h-1)
        repl = r | (pp ^ u) | (q & ~pp & ~closed(p_in, closed(p_in, r)))
        assert qk(g, repl) and repl.bit_count() == q.bit_count()
    return g


def armor_suite():
    g = carbon()
    assert delta(g) == 5 and g == asym(g) and qk(g, (1 << 24)-1)
    assert not any(g[i] & mask(range(36, 39)) for i in range(12))
    for name, d in [("Carbon", g)] + [
            (str((n, dig)), armor(n, dig)) for n in (3, 5) for dig in (False, True)]:
        opt = min_qk(d)
        assert opt.bit_count() == {47: 7, 51: 2, 97: 4}[len(d)]
        assert qk(d, {47: mask([7, 25, 28, 30, 33, 36, 43]),
                      51: mask([30, 35]), 97: mask([60, 69, 70, 71])}[len(d)])
        print(name, len(d), "q2", opt.bit_count(), list(bits(opt)))


PARAM = {6: Rat(1, 10), 7: Rat(2, 9)}
ASYM_PARAM = {6: Rat(1, 9), 7: Rat(8, 35)}


def price(d, w, asymmetric=False):
    return 1 + Rat(w-1, d-1+asymmetric) + (ASYM_PARAM if asymmetric else PARAM)[d]*w


def marginal(i, o):
    return Rat(1, i+1) + Rat(1, o+1) - Rat(1, i+o+1)


def arithmetic():
    for d, asymmetric in product((6, 7), (False, True)):
        lam = (ASYM_PARAM if asymmetric else PARAM)[d]
        assert 2*price(d, 2, asymmetric) > price(d, d-1, asymmetric)
        for w in range(2, d-1):
            a = price(d, w, asymmetric)
            for i in range(d-w-1):
                costs = [a*marginal(i, o) + (a-1)*(i == d-w-2)
                         + Rat(o-i, 6) - (w-1-lam*w) for o in range(64)]
                assert min(costs) >= 0
                assert Rat(64-i, 6) >= w-1
    for f in range(7):
        term = [0, 0, 0, Rat(7, 6), Rat(16, 9), Rat(28, 9), 6][f]
        assert 3*term >= 4*f-11
    for k in range(4):
        assert 2*(264+8*k*(k-1)//2) + 360-32*k >= 840
    for length in range(3, 101):
        bonus = Rat(10, 3) if length == 3 else Rat(8*length, 9)
        assert 3*(bonus+10*length-5) >= 28*length
        assert 12*(length-1)+6 >= 10*length
    for m in (1, 2):
        for tau in range(m, 2*m+2):
            j = 0 if tau == m else tau
            assert 3*(6+m+5*(6+tau))-4*j >= 14*(8+m)
    for r in range(101):
        assert 8*r*(Rat(7, 18)+Rat(1, 3)) >= Rat(14*r, 3)
    for size in (2, 3, 4):
        for extra in range(1, min(6-size, 3)+1):
            # Fix u,v as colors 0,1. Test the exclusion bound in (11).
            for internal in subsets((1 << size)-1):
                if not internal & 1 or internal.bit_count()+extra > 4:
                    continue
                s_u = list(bits(internal)) + list(range(size, size+extra))
                loss = 0
                for rank in permutations(range(6)):
                    t_u = sorted(rank[c] for c in s_u)[1]
                    t_v = sorted(rank[:size])[1]
                    loss += rank[0] <= t_u < t_v and rank[1] <= t_v
                s, h = size, extra
                bound = Rat(1, s*(s-1)) - Rat(1, (s+h)*(s+h-1)) - Rat(
                    h*(h-1), (s+h)*(s+h-1)*s*(s-1))
                assert Rat(loss, 720) <= bound <= {2: Rat(1, 3), 3: Rat(1, 10), 4: Rat(2, 45)}[s]
    for d in (6, 7):
        for w in range(2, d-1):
            for i in range(d-w-1):
                for o in range(7):
                    if i+o > 6:
                        continue
                    good = sum(all(perm[0] < j for j in perm[1:i+1]) or
                               all(perm[0] < j for j in perm[i+1:])
                               for perm in permutations(range(i+o+1)))
                    total = 1
                    for j in range(2, i+o+2):
                        total *= j
                    assert Rat(good, total) == marginal(i, o)


def check_heavy(g, w, d, h, asymmetric=False):
    """Check all maximal QKs hitting one maximum price DAG in the heavy set h."""
    a, p, ap = asym(g), rev(g), rev(asym(g))
    lam = (ASYM_PARAM if asymmetric else PARAM)[d]
    kappa = d-1+asymmetric
    assert all(ap[v].bit_count() <= d-w[v]-1 for v in bits(h))
    def cost(s):
        return sum(price(d, w[v], asymmetric) for v in bits(s))
    k = max((s for s in subsets(h) if dag(a, s)), key=cost)
    seen = 0
    for r in qks(g, full(g)):
        c = union(p, r)
        if k & ~(c | r) or (r | c | union(g, r)) != full(g):
            continue
        seen += 1
        m = h & ~(c | r)
        reserved = 0
        expected = 0
        for v in bits(m):
            i, o = (ap[v] & m).bit_count(), (a[v] & m).bit_count()
            assert i <= d-w[v]-2
            expected += price(d, w[v], asymmetric)*marginal(i, o)
            if i == d-w[v]-2:
                parent = ap[v] & k
                assert parent.bit_count() == 1 and parent & r and not reserved & parent
                assert cost(parent) >= price(d, w[v], asymmetric)
                reserved |= parent
        assert cost(k & c) >= expected
        assert Rat(kappa+1, kappa)*sum(w[v]-1 for v in bits(h & (c | r))) + (h & c).bit_count() >= sum(
            w[v]-1-lam*w[v] for v in bits(h))
    assert seen
    return seen


def heavy_suite():
    arithmetic()
    rng, total, extra = Random(407), 0, 0
    for g, w in [(QR, [2]*7), (G8, [2]*8), (circ(3, (1,)), [4]*3),
                 (circ(5, (1, 2)), [3]*5)]:
        total += check_heavy(g, w, 6, full(g))
    for d in (6, 7):
        for _ in range(160):
            n = rng.randrange(6, 11)
            w = list(range(2, d)) + [rng.choice([0, 1, 2, 3]) for _ in range(n-d+2)]
            g = graph(n, ((u, v) for v in range(n) for u in rng.sample(
                [j for j in range(n) if j != v], min(n-1, d-w[v]-1))))
            h = mask(v for v in range(n) if w[v] >= 2)
            total += check_heavy(g, w, d, h)
            # Add digons across a large clique, erasing any asymmetric arcs there.
            aug = tuple(row | ((1 << (n-1))-1) & ~(1 << v) if v < n-1 else row
                        for v, row in enumerate(g))
            extra += check_heavy(aug, w, d, h, True)
            # Realize all weights, plus a distinct extra predecessor per target.
            start = n
            arcs = [(i, j) for i in range(n) for j in bits(g[i])]
            for i in range(n):
                x = start+w[i]
                arcs += [(j, i) for j in range(start, x+1)] + [(i, x+1), (x+1, x)]
                start = x+2
            big = graph(start, arcs)
            assert all(big) and delta(big) <= d
            assert min_qk(big).bit_count()*2 <= len(big)
    print("Heavy maximal traces", total, "asymmetric-only traces", extra,
          "mixed full realizations", 320)


def trace(g):
    n, v, p = len(g), full(g), rev(g)
    qs = list(qks(g, v))
    m = min(s.bit_count() for s in qs)
    assert min_qk(g).bit_count() == m and 2*m <= n
    if delta(g) <= 4:
        assert game(n, (v ^ s for s in qs))[0] >= Rat(7, 18)
    count = 0
    for q in qs:
        if q.bit_count() != m:
            continue
        a = union(p, q)
        f = v & ~(a | q)
        for base in subsets(q):
            if union(p, base) != a or any(union(p, base ^ (1 << u)) == a for u in bits(base)):
                continue
            x = q ^ base
            assert not union(g, x) & ~f
            for exits in product(*(bits(g[u]) for u in bits(x))):
                w = Counter(exits)
                t = mask(w)
                z = f ^ t
                y = z.bit_count() + a.bit_count() - base.bit_count()
                assert y - len(exits) + len(w) == n-2*m
                for i in w:
                    if w[i] >= 2:
                        assert base & p[i]
                for other in qs:
                    gain = sum(w[i]-1 for i in bits(t & closed(p, other)))
                    direct = (t & union(p, other)).bit_count()
                    assert y >= gain + direct + (z & ~other).bit_count()
                for r in qks(g, f):
                    count += 1
                    e = sum(w[i]-1 for i in bits(t & closed(p, r)))
                    tau = (t & union(p, r)).bit_count()
                    sig = (t & union(p, r & t)).bit_count()
                    u = base & union(p, r)
                    dis = a & ~union(p, base ^ u)
                    bad = dis & union(p, r)
                    good = dis ^ bad
                    j = mask(next(bits(g[i] & r & z)) for i in
                             bits(t & union(p, r) & ~union(p, r & t)))
                    witness = r & z & union(p, good) & ~j
                    misses = (z & ~r).bit_count()
                    assert e+tau+u.bit_count()+misses <= z.bit_count()
                    assert j.bit_count() <= tau-sig
                    assert e+tau <= j.bit_count()+misses+bad.bit_count()+witness.bit_count()
                    assert e+sig <= misses+bad.bit_count()+witness.bit_count()
                    assert witness.bit_count() <= delta(asym(g))*good.bit_count()
                    keep = (r & t) | j | witness
                    for v0 in bits(z & ~r):
                        ends = g[v0] & r
                        if not ends:
                            ends = union(g, g[v0] & f) & r
                        keep |= ends & -ends
                    for v0 in bits(bad):
                        ends = g[v0] & r
                        keep |= ends & -ends
                    replacement = keep | (base & ~union(p, keep)) | (x & ~closed(p, closed(p, keep)))
                    assert qk(g, replacement) and replacement.bit_count() >= m
                    for k in [max(1, delta(asym(g))), max(1, delta(g)-1)]:
                        assert (k+1)*e+k*tau+sig <= k*y
    return count


def small_suite():
    count = num = 0
    for n in range(1, 5):
        for g in product(*(list(subsets(((1 << n)-1) ^ (1 << i)))[:-1] for i in range(n))):
            count += trace(g)
            num += 1
    assert num == 2429
    rng = Random(2901)
    for n in range(5, 10):
        for _ in range(36):
            g = graph(n, [(u, (u+1) % n) for u in range(n)] +
                      [(u, v) for v in range(n) for u in rng.sample(
                          list(bits(((1 << n)-1) ^ (1 << v))), rng.randrange(min(n, 7)))])
            count += trace(g)
    # Dense digons and unbounded total degree in the asymmetric theorem.
    for n in (8, 10, 12):
        g = graph(n, [(u, v) for u in range(n) for v in range(n)
                      if (v-u) % n not in (0, 1, 2)])
        assert delta(g) == n-3 and delta(asym(g)) == 2
        count += trace(g)
    for w in range(2, 6):
        t = w+1
        g = graph(3*t+1, [(i, t) for i in range(t)] + [(t, t+1)] +
                  [(a, 0) for a in range(t+1, 2*t+1)] +
                  [(a+t, a) for a in range(t+1, 2*t+1)])
        assert qk(g, (1 << t)-1) and min_qk(g).bit_count() == t
        count += trace(g)
    print("Minimum-QK graphs", num+187, "traces", count)


def mixed_suite():
    # One B, one C, a weight-three triangle, and lower-degree roots.
    rng = Random(1295)
    w = [4]*3 + [3]*5 + [3]*3 + [2, 2, 4, 1, 0]
    n = len(w)
    targets = mask([0, 1, 3, 4, 5, 8, 9, 11, 12, 13])
    tests = 0
    for opposite in (False, True):
        for _ in range(12):
            arcs = []
            for k, g in [(0, circ(3, (1,))), (3, circ(5, (1, 2))), (8, circ(3, (1,)))]:
                arcs.extend((k+i, k+j) for i in range(len(g)) for j in bits(g[i]))
            arcs.extend([(rng.randrange(8), 11), (11, 12), (12, 14), (14, 15)])
            if opposite:
                arcs.extend([(12, 11), (15, 14)])
            g = graph(n, arcs)
            assert dag(asym(g), targets)
            p = rev(g)
            for r in qks(g, full(g)):
                if targets & ~closed(p, r):
                    continue
                tests += 1
                for group, m in [(7, 1), (248, 2), (1792, 1)]:
                    tau = (group & union(p, r)).bit_count()
                    sig = (group & union(p, r & ((1 << 15)-1))).bit_count()
                    assert tau >= m and (tau > m or sig >= m)
            start = n
            for i, weight in enumerate(w):
                a = start+weight+1
                arcs.extend([(j, i) for j in range(start, a)] + [(i, a), (a, a-1)])
                start = a+1
            big = graph(start, arcs)
            assert delta(big) == 6 and (asym(big) != big) == opposite
            assert 2*min_qk(big).bit_count() <= start
    assert tests
    print("Mixed B and C full realizations", 24, "targeted traces", tests)


def seven_ring():
    # Units of one eighth. A bonus single must have two high flanks.
    cases = 0
    for ring in product((5, 6, 7), repeat=7):
        if any(sum(ring[i] == 5 for i in trio) >= 2 and max(ring[i] for i in trio) <= 6
               for trio in combinations(range(7), 3)
               if all((i-j) % 7 not in (1, 6) for i, j in combinations(trio, 2))):
            continue
        if any(ring[i] == ring[i-1] == 5 and min(ring[i-2], ring[(i+1) % 7]) <= 6
               for i in range(7)):
            continue
        cost = ring.count(6) + 2*ring.count(5) + 2*sum(
            ring[i] == 5 and ring[i-1] == ring[(i+1) % 7] == 7 for i in range(7))
        assert cost <= 8, ring
        cases += 1
    print("Admissible degree-seven ring words", cases)


def stacked(n, rng):
    edges = set(combinations(range(4), 2))
    faces = list(combinations(range(4), 3))
    for v in range(4, n):
        tri = faces.pop(rng.randrange(len(faces)))
        edges.update((u, v) for u in tri)
        faces.extend((u, w, v) for u, w in combinations(tri, 2))
    return sorted(edges)


def icosahedron():
    edges = []
    for i in range(5):
        j = (i+1) % 5
        edges.extend([(10, i), (11, 5+i), (i, j), (5+i, 5+j), (i, 5+i), (j, 5+i)])
    return edges


def planar_suite():
    rng, samples = Random(913), []
    for n in range(4, 13):
        samples.extend((n, stacked(n, rng)) for _ in range(3))
    samples.extend((12, icosahedron()) for _ in range(7))
    samples.append((6, [(i, j) for i, j in combinations(range(6), 2) if i//2 != j//2]))
    results = []
    for n, edges in samples:
        assert len(set(tuple(sorted(e)) for e in edges)) == 3*n-6
        for mode in range(3):
            while True:
                arcs = [(i, j) if rng.getrandbits(1) else (j, i) for i, j in edges]
                arcs += [(j, i) for i, j in arcs if mode == 2 or (mode == 1 and rng.randrange(3) == 0)]
                g = graph(n, arcs)
                if all(g) and (mode == 0 or g != asym(g)):
                    break
            assert (g == asym(g)) == (mode == 0)
            p = rev(g)
            qs = tuple(qks(g, full(g)))
            m = min(map(int.bit_count, qs))
            val = 1-game(n, (full(g) ^ s for s in qs))[0]
            cov = game(n, (closed(p, s) for s in qs))[0]
            kp = gamma(g)[0]
            assert Rat(m, n) <= val <= Rat(7, 12)
            assert cov >= kp >= Rat(5, 12)
            results.append((val, cov, kp))
    pairs = list(combinations(range(9), 2))
    assert all(sum(bool(set(p) & set(q)) for q in pairs) == 15 for p in pairs)
    # Local list extension, up to renaming of colors outside the center list.
    leaves = list(combinations(range(5), 3))
    for triple in product(leaves, repeat=3):
        assert any(all(len(set(pair) & set(leaf)) <= 1 for leaf in triple)
                   for pair in combinations(range(5), 2))
    print("Plane triangulations", len(results), "max load, min cov, min KP",
          max(x for x, _, _ in results), min(y for _, y, _ in results),
          min(z for _, _, z in results))


if __name__ == "__main__":
    heavy_suite()
    armor_suite()
    small_suite()
    mixed_suite()
    kp_suite()
    seven_ring()
    planar_suite()

