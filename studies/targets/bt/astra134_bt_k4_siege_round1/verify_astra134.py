#!/usr/bin/env python3
"""Exact finite certificates and adversarial tests for the BT4 study."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

SEED = 134_004
rng = Random(SEED)


def bits(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s ^= bit


def mask(xs):
    return sum(1 << x for x in xs)


def whole(d):
    return (1 << len(d)) - 1


def converse(d):
    a = [0] * len(d)
    for i, row in enumerate(d):
        for j in bits(row):
            a[j] |= 1 << i
    return tuple(a)


def image(d, s):
    out = 0
    for x in bits(s):
        out |= d[x]
    return out


def reach(d, s, allowed):
    while True:
        new = s | (image(d, s) & allowed)
        if new == s:
            return s
        s = new


def host(d):
    inc = converse(d)
    v = whole(d)
    return (all(o.bit_count() == 7 and not (o & (inc[i] | (1 << i)))
                and all(inc[i] & inc[j] for j in bits(o)) for i, o in enumerate(d))
            and reach(d, 1, v) == reach(inc, 1, v) == v)


def triangle_list(d):
    inc = converse(d)
    return [(1 << x) | (1 << y) | (1 << z)
            for x, o in enumerate(d) for y in bits(o >> (x+1) << (x+1))
            for z in bits((d[y] & inc[x]) >> (x+1) << (x+1))]


def triangle_certificate():
    """Label a maximum-degree vertex 0 and sort each side of its cut."""
    pairs = list(combinations(range(1, 7), 2))
    cuts = [tuple(bits(s)) for s in range(128)]
    maxima = [0] * 4
    count = 0
    for code in range(1 << 15):
        base = [0]*7
        for b, (i, j) in enumerate(pairs):
            if (code >> b) & 1:
                i, j = j, i
            base[i] |= 1 << j
        for k in range(3, 7):
            d = [((1 << k)-1)*2] + [base[i] | int(i > k) for i in range(1, 7)]
            sizes = [o.bit_count() for o in d]
            if max(sizes) > k or any(sizes[i] > sizes[i+1] for i in range(1, 6) if i != k):
                continue
            count += 1
            triples = triangle_list(d)
            a = sum(not (u & v) for u in triples for v in triples)
            w = [[sum(not (t & ((1 << i) | (1 << j))) for t in triples)
                  if d[i] >> j & 1 else 0 for j in range(7)] for i in range(7)]
            by_size = [0]*8
            for s, part in enumerate(cuts):
                score = sum(w[i][j] for i in part for j in cuts[s ^ 127])
                by_size[len(part)] = max(by_size[len(part)], score)
            b = max(by_size)
            vals = [3*a + 2*l*b for l in (7, 8, 9)]
            vals.append(3*a + 6*b + 6*max(2*z-32*j for j, z in enumerate(by_size)))
            maxima = list(map(max, zip(maxima, vals)))
    assert (count, maxima) == (3616, [552, 624, 696, 300])
    assert 3*140*(140-3*28) > 15*maxima[0]
    assert 3*4032 > 16*maxima[1]
    for t in range(112, comb(16, 3)+1):
        assert 121*t*t-112*(193*t-36*336) >= 112*4032
    print("T7 completions:", count, maxima)


def local17():
    maxima = [-10**9]*7
    count = 0
    for h in range(7):
        j = comb(h, 2)
        for f in range(min(5*h, 34-2*h)+1):
            hh = (f*f+h-1)//h if h else 0
            for q in range(min(j, f//2)+1):
                for w in range(min(8*h-j+q-f, h*(9-h))+1):
                    for e in range(18):
                        u = 28-8*h+j+f-q+w+e
                        a = u-28+7*h-e
                        if not (0 <= u <= min(45, 7*(9-h))) or a < 0:
                            continue
                        count += 1
                        left = (3*(8-h)*u*u+8-h)//(9-h) + min(696, 696-64*h+32*a)
                        cost = (195*(3*j-3-q+w+e)+8*(2*(13-3*h)*q-3*(h-1)*w)
                                +100*(f-h*(h-1))-1108*(h-2)+5*(hh-h*(h-1)**2))
                        maxima[h] = max(maxima[h], left-cost)
    assert count == 95168 and maxima == [1156, 1217, 1179, 1225, 1226, 1211, 1180]
    for t in range(comb(17, 3)+1):
        assert 3*(t*t-t)-17*1226-585*(t-85) == 3*(t-98)**2+71 > 0
    print("Order-17 integer certificate:", count, maxima)


def triangle_audit(d, triples):
    """Direct identity checks including rows that fail the no-four hypothesis."""
    n = len(d)
    inc = converse(d)
    mis = [whole(d) ^ (d[i] | inc[i] | (1 << i)) for i in range(n)]
    h = [m.bit_count() for m in mis]
    t = len(triples)
    counts = Counter(x for c in triples for x in bits(c))
    codeg = Counter(p for c in triples for p in combinations(bits(c), 2))
    pairs = [s | u for i, s in enumerate(triples) for u in triples[i+1:] if not s & u]
    p = 2*len(pairs)
    assert p == t*t-sum(i*i for i in counts.values())+sum(i*i for i in codeg.values())-t
    weight = sum_e = sum_l = tri_term = score17 = 0
    for y, o in enumerate(d):
        m = mis[y]
        e = sum((mis[x] & o).bit_count() for x in bits(o))//2
        ell = sum((d[x] & m).bit_count() for x in bits(o))
        u = counts[y]
        assert u == 28+e-ell
        sum_e += e
        sum_l += ell
        a = 7*h[y]-ell
        assert a >= sum((d[x] & o).bit_count() for x in bits(m))
        val = 2*sum((0, 0, 0, 0, 0, 1, 3)[(o & union).bit_count()] for union in pairs)
        if n <= 17:
            assert val <= 552+72*(n-15)
        weight += val
        if n == 17:
            f = sum(h[z]-1 for z in bits(m))
            q = sum((mis[z] & m).bit_count() for z in bits(m))//2
            w = sum((inc[z] & inc[y]).bit_count() for z in bits(m))
            assert ell == 8*h[y]-f-comb(h[y], 2)+q-w
            assert val <= min(696, 696-64*h[y]+32*a)
            tri_term += 2*(13-3*h[y])*q-3*(h[y]-1)*w
            score17 += 3*comb(h[y], 2)-q+w+e-3
    assert sum_l <= 7*n*(n-15)
    if n == 16:
        assert 3*t >= 336+sum_e and p >= 4032
    if n == 17:
        assert tri_term <= 0 and score17 == 3*t-255
    if n <= 17:
        assert 3*p > weight
    return len(pairs)


def shortest(d, s):
    """Bit-frontier BFS. A shortest return is induced."""
    best = ()
    for x in bits(s):
        first = 1 << x
        layers = [first]
        seen = first
        while not best or len(layers) < len(best):
            nxt = image(d, layers[-1]) & s
            if nxt & first:
                path = [x]
                for layer in reversed(layers[1:]):
                    path.append(next(i for i in bits(layer) if d[i] >> path[-1] & 1))
                best = tuple(reversed(path))
                if len(best) == 2:
                    return best
                break
            nxt &= ~seen
            if not nxt:
                break
            layers.append(nxt)
            seen |= nxt
    return best


def through(d, s, x):
    """Generate every chordless return at x, including digons."""
    def visit(path, used, banned):
        tail = path[-1]
        if d[tail] >> x & 1:
            yield path
            return
        for y in bits(d[tail] & s & ~used & ~banned):
            if not (d[y] & (used ^ (1 << x))):
                yield from visit(path+(y,), used | (1 << y), banned | d[tail])
    yield from visit((x,), 1 << x, 0)


def pack(d, k, s=None):
    if s is None:
        s = whole(d)
    floor = 2 if any(v & u for v, u in zip(d, converse(d))) else 3
    bad = set()

    def solve(r, left):
        if not left:
            return ()
        if r.bit_count() < floor*left or (r, left) in bad:
            return None
        c = shortest(d, r)
        if not c or len(c)*left > r.bit_count():
            return None
        rest = solve(r ^ mask(c), left-1)
        if rest is not None:
            return (c,)+rest
        x = c[0]
        for p in through(d, r, x):
            if mask(p) == mask(c):
                continue
            rest = solve(r ^ mask(p), left-1)
            if rest is not None:
                return (p,)+rest
        rest = solve(r ^ (1 << x), left)
        if rest is None:
            bad.add((r, left))
        return rest

    result = solve(s, k)
    if result is not None:
        assert len(result) == k
        for p in result:
            assert len(p) >= 2 and len(set(p)) == len(p) and not mask(p) & ~s
            assert all(d[i] >> j & 1 for i, j in zip(p, p[1:]+p[:1]))
            s ^= mask(p)
    return result


def split_rows(d):
    """Orient all rows of degree at least four, preserving deficits (degrees <=5)."""
    a = list(d)
    for i, o in enumerate(d):
        if o.bit_count() < 4:
            continue
        start = len(a)
        a[i] = 31 << start
        for j in range(5):
            a.append(o | ((1 << (start+j+1)) if o.bit_count() == 4 and j < 4 else 0))
    return tuple(a)


def circ(n, steps):
    return tuple(mask((i+j) % n for j in steps) for i in range(n))


def deficit(d, r=5):
    return sum(max(0, r-o.bit_count()) for o in d)


def no_digon(d):
    return not any(x & y for x, y in zip(d, converse(d)))


def lower_search():
    base = circ(5, range(1, 5))
    oriented = split_rows(base)
    for d in (base, oriented):
        assert deficit(d) == 5 and pack(d, 2) and not pack(d, 3)
        assert all(4 <= o.bit_count() <= 5 for o in d)
    assert no_digon(oriented)
    k2bad = (2, 28, 11, 19, 7)
    assert deficit(k2bad, 3) == 2 and not pack(k2bad, 2)
    # Exhaust labeled 6-vertex graphs with pruned degrees 4 or 5 and <=4 low rows.
    exact = Counter()
    v = 63
    for e in range(5):
        for lows in combinations(range(6), e):
            for miss in product(*(list(bits(v ^ (1 << i))) for i in lows)):
                d = [v ^ (1 << i) for i in range(6)]
                for i, j in zip(lows, miss):
                    d[i] ^= 1 << j
                assert pack(d, 3), d
                exact[e] += 1
    assert list(exact.values()) == [comb(6, e)*5**e for e in range(5)]
    print("Sharpness witnesses: K5 and oriented lift", len(oriented), "vertices. Labeled n=6:", dict(exact))
    # Move among explicitly deficit-bounded sequences, including single deep losses.
    shapes = [(1,), (1, 1), (1, 1, 1), (1, 1, 1, 1), (2,), (3,), (4,),
              (2, 2), (2, 1), (2, 1, 1), (3, 1)]
    tests = lifts = 0
    for n in range(7, 17):
        for shape in shapes:
            for rep in range(14):
                pool = list(range(n))
                rng.shuffle(pool)
                d = []
                for i in range(n):
                    deg = 5-(shape[i] if i < len(shape) else 0)
                    other = [x for x in pool if x != i]
                    if rep % 2:
                        rng.shuffle(other)
                    else:
                        j = rng.randrange(deg, n)
                        rng.shuffle(tmp := other[:j])
                        other[:j] = tmp
                    d.append(mask(other[:deg]))
                assert deficit(d) == sum(shape)
                assert pack(d, 3), ("deficit counterexample", d)
                tests += 1
                if rep == 0:
                    lifted = split_rows(d)
                    if no_digon(lifted):
                        assert deficit(lifted) == sum(shape) and pack(lifted, 3)
                        lifts += 1
    print("Deficit trials:", tests, "oriented transfers:", lifts)


def topo(d, r):
    incoming = converse(d)
    seq = []
    while r:
        i = next((j for j in bits(r) if not incoming[j] & r), None)
        if i is None:
            return None
        seq.append(i)
        r ^= 1 << i
    return seq


def check_target_family(d, h, targets):
    """H has no two disjoint cycles. Each target has its full in-row in H."""
    inc = converse(d)
    assert not pack(d, 2, h)
    cs = {t: mask(shortest(d, inc[t])) for t in bits(targets)}
    assert all(cs[t] and not inc[t] & ~h for t in cs)
    mt = topo(d, targets)
    assert mt is not None
    for x in bits(h):
        hits = [t for t in mt if cs[t] >> x & 1]
        if hits:
            assert len(hits) <= 6
            assert cs[hits[0]] & d[x] & ~mask(hits)
    f = next(mask(p) for k in range(4) for p in combinations(bits(h), k)
             if topo(d, h ^ mask(p)) is not None)
    r = topo(d, h ^ f)
    assert len(cs) <= 16 and all(f & c for c in cs.values())
    if targets & ~f:
        y = next(x for x in r if x in cs)
        counts = Counter()
        for t, c in cs.items():
            if t == y:
                z = next(bits(c & f))
            elif c & cs[y] & f:
                z = next(bits(c & cs[y] & f))
            else:
                q = next(bits(c & cs[y]))
                while not (1 << q) & f:
                    q = next(bits(inc[q] & c))
                z = q
                assert not (d[z] & c & targets)
            counts[z] += 1
        assert max(counts.values()) <= 6
        assert sum(k == 6 for k in counts.values()) <= 1
    return len(cs)


def graph_lemmas(d, sample):
    """Check hypotheses locally, even on hosts with a four-packing elsewhere."""
    inc = converse(d)
    v = whole(d)
    g = len(shortest(d, v))
    chosen = [mask(shortest(d, nb)) for nb in inc]
    assert all(c and c.bit_count() >= g for c in chosen)
    assert sum(c.bit_count() for c in chosen) <= 7*len(d)
    for x, c in enumerate(chosen):
        assert image(d, c).bit_count() <= 6*c.bit_count()+1
        b = image(inc, c) & ~c
        assert shortest(d, b)
        assert all(inc[i] & inc[x] for i in bits(inc[x]))
        if g >= 5:
            assert not (b | c) & (d[x] | image(d, d[x]))
    if not sample:
        return
    # Test feedback inequalities on complements of greedily grown DAGs.
    for rep in range(5):
        order = list(range(len(d)))
        rng.shuffle(order)
        r = 0
        for i in order:
            if topo(d, r | (1 << i)) is not None:
                r |= 1 << i
        w = v ^ r
        assert image(d, w) == v
        seen = 0
        for y in topo(d, r):
            par = w & inc[y]
            fresh = par & ~seen
            seen |= par
            if par == fresh:
                assert chosen[y] & ~w == 0
            assert g*(par.bit_count()-1) >= (g-1)*fresh.bit_count()
        assert g*len(d) <= (6*g+1)*w.bit_count()


def check_intercyclic():
    # Internal ring with added targets. Also try the full cyclic T5 and random trims.
    hist = Counter()
    for n in range(3, 10):
        for rep in range(25):
            core = list(circ(n, [1]))
            if n == 5 and rep % 2:
                core = list(circ(n, [1, 2]))
            for _ in range(rep % 7):
                x, y = rng.sample(range(n), 2)
                if not (core[y] >> x & 1):
                    old = core[x]
                    core[x] |= 1 << y
                    if pack(core, 2):
                        core[x] = old
            d = list(core)
            for _ in range(17):
                s = mask(x for x in range(n) if d[x].bit_count() < 7)
                c = shortest(d, s)
                if not c:
                    break
                for x in c:
                    d[x] |= 1 << len(d)
                d.append(0)
            m = mask(range(n, len(d)))
            for y, nb in enumerate(converse(d)):
                if shortest(d, nb) and all(converse(d)[x] & nb for x in bits(nb)):
                    m |= 1 << y
            hist[check_target_family(d, whole(d), m)] += 1
    print("Intercyclic target trials:", dict(sorted(hist.items())))


def profile(n, a, w):
    if n <= w+16:
        return True
    # w upper bounds initial image. Compress the layers to favor feasibility.
    for b in range(a, 1+(7*n-w*a)//(n-w)):
        m = max(0, n-w-6*b-1)
        if m > 16:
            continue
        if not m:
            return True
        c = (7*n-a*w-b*(n-w-m))//m
        if c >= b and 2*n <= w+(6*b+1)+(6*c+1)+48:
            return True
    return False


def order_box():
    table = []
    for g in range(3, 7):
        row = []
        for a in range(g, 8):
            row.append(max(n for n in range(18, 130) if profile(n, a, min(7*g, 6*a+1))))
        table.append(row)
    assert table == [[82, 83, 80, 80, 77], [87, 87, 85, 81], [90, 90, 84], [92, 88]]
    assert max(63-l-(2*(9-l//6)+2)//3 for l in range(3, 28)) == 54
    print("Pair and triple order bounds:", table)


def cyclic_blocks(k):
    return tuple(mask([5*(i//5)+(i+j)%5 for j in (1, 2)] +
                      [5*((i//5+1)%k)+j for j in range(5)]) for i in range(5*k))


def dominated_steps(n):
    # Seeded sampling of sum-closed witnesses for domination, not an exhaustive list.
    for _ in range(100000):
        a = rng.sample(range(1, (n+1)//2), 7)
        s = {x if rng.randrange(2) else n-x for x in a}
        if all(any((x+y)%n in s for y in s) for x in s):
            d = circ(n, sorted(s))
            if host(d):
                return d
    raise AssertionError(n)


def greedy(d, rotation):
    """Try a tie-broken packing. A miss is only a local-search score."""
    r = whole(d)
    result = []
    for _ in range(4):
        tri = triangle_list(d)
        c = next((tri[(j+rotation) % len(tri)] for j in range(len(tri))
                  if not tri[(j+rotation) % len(tri)] & ~r), 0)
        if not c:
            c = mask(shortest(d, r))
        if not c:
            break
        result.append(c)
        r ^= c
    return result


def objective(d):
    # Prefer greedy failures, then fewer triangles and more irregularity.
    ts = triangle_list(d)
    wins = sum(len(greedy(d, r)) == 4 for r in (0, len(ts)//2, max(0, len(ts)-1)))
    return wins, len(ts), -sum(abs(7-row.bit_count()) for row in converse(d))


def mutate(d):
    a = list(d)
    if rng.randrange(4) == 0:
        t = triangle_list(d)
        if not t:
            return None
        c = rng.choice(t)
        for x in bits(c):
            a[x] ^= c ^ (1 << x)
    else:
        x = rng.randrange(len(d))
        avail = whole(d) & ~(a[x] | converse(d)[x] | (1 << x))
        if not avail:
            return None
        a[x] ^= (1 << rng.choice(list(bits(a[x])))) | (1 << rng.choice(list(bits(avail))))
    return tuple(a) if host(a) else None


def search():
    stats = Counter()
    orders = Counter()
    seen = set()

    def visit(d, label):
        if d in seen:
            return
        assert host(d)
        seen.add(d)
        n = len(d)
        orders[n] += 1
        stats[label] += 1
        stats["irregular"] += int(len(set(x.bit_count() for x in converse(d))) > 1)
        stats["triangle_free"] += int(not triangle_list(d))
        result = pack(d, 4)
        assert result, ("BT4 FAILURE", d)
        graph_lemmas(d, orders[n] <= 2)
        if orders[n] <= 2 or n <= 17:
            triangle_audit(d, triangle_list(d))

    for k in range(3, 10):
        visit(cyclic_blocks(k), "blocks")
    qr = sorted({i*i % 19 for i in range(1, 19)})
    for s in combinations(qr, 7):
        visit(circ(19, s), "QR")
    for n in range(15, 46):
        d = dominated_steps(n)
        visit(d, "seed")
        taboo = {d}
        start = objective(d)
        for _ in range(10):
            options = set()
            for _ in range(50):
                h = mutate(d)
                if h and h not in taboo:
                    options.add(h)
                    if len(options) == 4:
                        break
            if not options:
                break
            d = min(options, key=lambda z: (objective(z), z))
            taboo.add(d)
            visit(d, "tabu")
        stats["improved"] += int(objective(d) < start)
    for n, s in [(63, (1, 2, 3, 4, 8, 16, 32)), (127, (1, 2, 4, 8, 16, 32, 64))]:
        visit(circ(n, s), "high_girth")
    assert all(orders[n] for n in range(15, 46))
    print("Checked four-packings:", len(seen), dict(stats))
    print("Orders:", dict(sorted(orders.items())))


def explicit_tests():
    # Exhaust the full 4-vertex loopless space against the independent matching test.
    arcs = [(x, y) for x in range(4) for y in range(4) if x != y]
    for code in range(1 << len(arcs)):
        d = [0]*4
        for i in bits(code):
            x, y = arcs[i]
            d[x] |= 1 << y
        pairs = [((1 << x) | (1 << y)) for x in range(4) for y in range(x)
                 if d[x] >> y & 1 and d[y] >> x & 1]
        assert bool(pack(d, 2)) == any(not a & b for a in pairs for b in pairs)

    d = cyclic_blocks(3)
    v = whole(d)
    ts = triangle_list(d)
    assert len(ts) == 140
    assert Counter((v ^ (c | image(converse(d), c))).bit_count() for c in ts) == {0: 125, 5: 15}
    assert greedy(d, 0) == [mask(p) for p in ((0, 1, 3), (2, 5, 10), (4, 6, 11))]
    inc = converse(d)
    samples = swaps = 0
    # Test every maximal triangle triple, including replacements by 4-cycles.
    for i, a in enumerate(ts):
        for j in range(i+1, len(ts)):
            b = ts[j]
            if a & b:
                continue
            for c in ts[j+1:]:
                if (a | b) & c:
                    continue
                x = a | b | c
                r = v ^ x
                if topo(d, r) is None:
                    continue
                samples += 1
                assert image(d, x) == v
                for z in bits(r):
                    if d[z] & r:
                        continue
                    just_z = False
                    for u in bits(x & inc[z]):
                        tri = next(t for t in (a, b, c) if t >> u & 1)
                        pred = inc[u] & tri
                        if pred & d[z]:
                            omit = d[u] & tri
                            assert image(d, x ^ omit | (1 << z)) == v
                            assert not (r & ~(1 << z) & ~image(d, x ^ omit))
                            just_z = True
                            swaps += 1
                    if not just_z:
                        assert (x & inc[z]).bit_count() == 1
                        u = next(bits(x & inc[z]))
                        tri = next(t for t in (a, b, c) if t >> u & 1)
                        assert (x & ~d[z]) == (1 << u) | (inc[u] & tri)
                        w = next(bits(inc[u] & inc[z] & r))
                        y = next(bits(inc[w] & x))
                        if d[u] & tri & (1 << y):
                            omit = inc[u] & tri
                            new = x ^ omit | (1 << w)
                        else:
                            t = next(t for t in (a, b, c) if t >> y & 1)
                            omit = d[y] & t
                            assert inc[y] & t & d[z]
                            new = x ^ omit | (1 << w) | (1 << z)
                        assert image(d, new) == v
    assert samples > 0
    print("C3[T5] maximal triples and one-vertex sink swaps:", samples, swaps)
    for n, g in [(45, 4), (63, 5), (95, 6), (127, 7)]:
        d = circ(n, (1, 2, 3, 4, 8, 16, 32) if n <= 63 else (1, 2, 4, 8, 16, 32, 64))
        assert host(d) and pack(d, 4)
        graph_lemmas(d, False)
        cycle = shortest(d, whole(d))
        assert len(cycle) == g
        assert [i for i, o in enumerate(d) if (o & mask(cycle)).bit_count() >= 3] == [42 if n == 45 else n-1]
        print("Single heavy row:", n, cycle, [i for i, o in enumerate(d) if (o & mask(cycle)).bit_count() >= 3])
    # Exhaust all possible forward hit sets allowed by a two-step approach.
    for g in range(4, 7):
        for a in range(g):
            good = []
            for s in range(1 << g):
                if s.bit_count() >= 3 and all(3+(a-i)%g >= g for i in bits(s)):
                    good.append(s)
            assert good == [mask((a+j)%g for j in (1, 2, 3))]
    # Pencil test at the last order profile.
    assert 2*37+16 < 92 and 92-37-43 == 12
    assert 2*92 > 37+43+55+48 and 12*(10-7) == 36
    assert 6*5+1 < 36 and 7//2*(7-2) < 36-7


def intersecting_triangles():
    """Complete witness tree for intersecting oriented cyclic triples."""
    stats = Counter()

    @lru_cache(None)
    def refute(d):
        n = len(d)
        ts = triangle_list(d)
        stats[n] += 1
        if any(not a & b for a, b in combinations(ts, 2)):
            return
        best = None
        for i, j in combinations(range(n), 2):
            ban = (1 << i) | (1 << j)
            if not all(ban & c for c in ts):
                continue
            branches = []
            for x, y, z in combinations(bits(((1 << (n+2))-1) ^ ban), 3):
                if z == n+1 and y != n:
                    continue
                c = mask([x, y, z])
                if not all(c & u for u in ts):
                    continue
                for order in ((x, y, z), (x, z, y)):
                    a = list(d)+[0]*max(0, z+1-n)
                    arcs = list(zip(order, order[1:]+order[:1]))
                    if any(a[v] >> u & 1 for u, v in arcs):
                        continue
                    for u, v in arcs:
                        a[u] |= 1 << v
                    branches.append(tuple(a))
            if not branches:
                return
            if best is None or len(branches) < len(best):
                best = branches
        assert best, ("intersecting family lacking a pair cover", d)
        for nxt in best:
            refute(nxt)

    refute((2, 4, 1))
    assert stats == {3: 1, 5: 4, 6: 130, 7: 241}
    d = (34, 12, 9, 48, 5, 18)
    t = triangle_list(d)
    assert no_digon(d) and len(t) == 4 and all(a & b for a, b in combinations(t, 2))
    assert all(any(not (mask(p) & u) for u in t) for c in t for p in combinations(bits(c), 2))
    assert all(mask([0, 3]) & c for c in t)
    print("Intersecting triangle tree:", dict(sorted(stats.items())))


def extra_checks():
    for g in (5, 6, 7):
        for l in range(g, 8):
            assert (7-l)*(l-g+2) < l
        assert 2*g+1+7+6 >= 24
    assert 2*6+1+14+5 == 32
    for g in range(3, 8):
        for k in range(1, 25):
            for f in range(k+1):
                if f < k or k >= g:
                    assert g*(k-1) >= (g-1)*f
    for d in (5, 7):
        assert 3*(d-2)+1 == (10 if d == 5 else 16)
    for n in range(5, 11):
        assert n*(n-1) < 10*n-8
    for d in (circ(5, range(1, 5)), split_rows(circ(5, range(1, 5)))):
        # Every cycle uses two of the first five vertices.
        root = 31
        sinks = set()
        for x in range(5):
            allowed = (whole(d) ^ root) | (1 << x)
            region = reach(d, 1 << x, allowed)
            assert topo(d, region) is not None
            v = next(v for v in bits(region) if not (d[v] & region))
            assert not d[v] & ~root and not d[v] >> x & 1
            sinks.add(v)
        assert sum(5-d[x].bit_count() for x in sinks) >= 5


def main():
    triangle_certificate()
    local17()
    order_box()
    intersecting_triangles()
    extra_checks()
    explicit_tests()
    lower_search()
    check_intercyclic()
    search()


if __name__ == "__main__":
    main()
