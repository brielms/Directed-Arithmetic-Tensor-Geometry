#!/usr/bin/env python3
"""Astra 136. Finite proofs and separate falsification tests, using integer masks.
Graph routines and the intersecting-family certificate are adapted from Astra 135.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

SEED = 136_003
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


def circ(n, steps):
    return tuple(mask((i+j) % n for j in steps) for i in range(n))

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



def extend(d, arcs):
    rows = list(d)
    for i, j in arcs:
        rows.extend([0] * max(0, max(i, j) + 1 - len(rows)))
        if i == j or rows[j] >> i & 1:
            return None
        rows[i] |= 1 << j
        if rows[i].bit_count() > 5:
            return None
    return tuple(rows)


def intersecting(marked):
    """A missing witness gives an empty disjunction. No order cutoff."""
    stats = Counter()

    @lru_cache(None)
    def visit(d):
        n = len(d)
        if marked and d[3].bit_count() > 4:
            return
        ts = triangle_list(d)
        stats[n] += 1
        if any(not a & b for a, b in combinations(ts, 2)):
            return
        opts = []
        for a in bits(7):
            if all(t >> a & 1 for t in ts):
                branches = set()
                for i, j, k in combinations((v for v in range(n+2) if v != a), 3):
                    if k == n+1 and j != n:
                        continue
                    if any(not mask((i, j, k)) & t for t in ts):
                        continue
                    for p, q in [(i, j), (j, i)]:
                        e = extend(d, [(p, q), (q, k), (k, p)])
                        if e:
                            branches.add(e)
                opts.append(branches)
        for t in ts:
            ds = {i for i, o in enumerate(d) if o & t == t}
            if marked and 3 in ds:
                continue
            need = 2
            if marked and (t & 8 or (d[3] & ~t).bit_count() > 2):
                need = 3
            if len(ds) >= need:
                continue
            branches = set()
            for z in range(n+1):
                if z in ds or t >> z & 1:
                    continue
                e = extend(d, [(z, u) for u in bits(t)])
                if e:
                    for u in bits(t):
                        for w in range(len(e)+1):
                            f = extend(e, [(u, w), (w, z)])
                            if f:
                                branches.add(f)
            opts.append(branches)
        assert opts, ("open leaf", d, ts)
        for e in sorted(min(opts, key=len)):
            visit(e)

    visit((18, 4, 1, 7, 8) if marked else (2, 4, 1))
    assert sum(stats.values()) == (6885 if marked else 364)
    print("Triangle witness tree, marked =", marked, sum(stats.values()), sorted(stats.items()))


def lift(d, threshold):
    a = list(d)
    for i, o in enumerate(d):
        start = len(a)
        a[i] = mask(range(start, start+threshold))
        for j in range(threshold):
            a.append(o | ((1 << (start+j+1)) if o.bit_count() < threshold and j+1 < threshold else 0))
    return tuple(a)


def contract(d, u, v):
    # Leave u isolated. Count degrees on the remaining indices only.
    return tuple(0 if i == u else (o ^ (1 << u)) | (1 << v) if o >> u & 1 else o
                 for i, o in enumerate(d))


def center_extend(g, tail, minimum, old):
    """Add cycles through the one changed tail. Old cycles remain witnesses."""
    new = []
    for path in through(g, whole(g), tail):
        seen = mask(path)
        if len(path) < 4:
            return None
        if (seen & 31).bit_count() <= 1 and (seen >> 5).bit_count() < minimum:
            return None
        for other in old:
            if not other & seen:
                pair = other | seen
                if not pair & 31:
                    return None
                if pair | 31 | image(g, pair & 31) != whole(g):
                    return None
        new.append(seen)
    return old + tuple(new)


def centers(m, marked=False):
    """A label is in 0..4. Rows from 5 on belong to the dominators Z."""
    states = Counter()
    g = [0]*5+[0]*m
    colors = [-1]*5+list(range(m))
    for i in range(m):
        g[i] = 1 << (5+i)
        g[5+i] = 1 << ((i+1) % m)
        if i+1 < m:
            g[5+i] |= 1 << (6+i)

    if marked:
        g, colors = [32, 64, 0, 0, 0, 66, 0], [-1]*5 + [0, 1]

    def visit(d, c, cycles):
        n = len(d)
        states[n] += 1
        def lacking(v):
            if marked and d[5] >> v & 1:
                return False
            need = 2 + int(marked and (v == 5 or (d[5].bit_count() == 3 and c[v] != 1)))
            return sum(r >> v & 1 for r in d[5:]) < need
        v = next((v for v in reversed(range(5, n)) if lacking(v)), None)
        assert v is not None, ('open center', m, d, c, marked)
        target = (1 << v) | (1 << c[v])
        for u in range(5, n):
            if u == v or d[u] >> v & 1 or d[v] >> u & 1:
                continue
            row = d[u] | target
            if row.bit_count() > 4 - int(marked and u == 5):
                continue
            child = d.copy()
            child[u] = row
            extra = center_extend(child, u, m, cycles)
            if extra is not None:
                visit(child, c, extra)
        for k in range(min(5, max(c)+2)):
            if k == c[v] or d[v] >> k & 1 or d[k].bit_count() >= 5:
                continue
            if any(not (a & b or (a | b) >> k & 1)
                   for i, a in enumerate(cycles) for b in cycles[:i]):
                continue
            child = d+[target]
            child[k] |= 1 << n
            extra = center_extend(child, n, m, cycles)
            if extra is not None:
                visit(child, c+[k], extra)
    visit(g, colors, () if marked else (whole(g) ^ 31 | 1,))
    assert sum(states.values()) == (42046 if marked else {3: 4872, 4: 3136, 5: 363}[m])
    print('Center', m, marked, sum(states.values()), sorted(states.items()), flush=True)


def seven():
    """All triangle-free orientations of minimum outdegree two on seven points."""
    d = [0]*7
    count = 0

    def search(i):
        nonlocal count
        if i == 7:
            count += 1
            assert not triangle_list(d)
            assert all(o.bit_count() == 2 for o in converse(d))
            for j, k in product(range(7), repeat=2):
                if j != k and not (d[j] >> k & 1 or d[k] >> j & 1):
                    assert image(d, d[k]) >> j & 1
            return
        exits = [j for j in range(7) if j != i and not d[j] >> i & 1]
        for pair in ([(1, 2)] if not i else combinations(exits, 2)):
            d[i] = mask(pair)
            if not image(d, image(d, d[i])) >> i & 1:
                search(i+1)
        d[i] = 0

    search(0)
    assert count == 48
    print("Seven-point pruned orientations", count)


def eight():
    # Only arcs from completed rows are present. A new short cycle uses row i.
    d = [0]*8
    nodes = [0]*9

    def go(i):
        nodes[i] += 1
        assert i < 8
        bad = b = 1 << i
        for _ in range(3):
            b = mask(j for j, o in enumerate(d) if b & o)
            bad |= b
        for pair in ([(1, 2)] if not i else combinations(bits(255 ^ bad), 2)):
            d[i] = mask(pair)
            go(i+1)
        d[i] = 0

    go(0)
    assert nodes == [1, 1, 15, 200, 2700, 25542, 121067, 12828, 0]
    for g in (5, 6):
        for dmax in range(7, 130):
            bound = 1 if dmax <= 8 else 2 if dmax <= 10 else (dmax-2)//2
            assert dmax+max(0, (7 if dmax == 7 else g)-bound) >= g+7
    print("Eight-point search by depth", nodes)


def swaps():
    # Positions 012 and 345 are directed cycles. P is the mask of fixed slots.
    # Check the incidence exclusions independently of graph order or period.
    def prev(i):
        return 3*(i//3)+(i+2) % 3

    def targets(i):
        return 63 ^ (1 << prev(i))

    counts = Counter()
    for fixed in range(63):
        mobile = 63 ^ fixed
        if not mobile & 7 or not mobile & 56:
            counts["one side"] += 1
            continue
        marked = [i for i in bits(mobile) if fixed >> prev(i) & 1]
        for i in marked:
            assert all(targets(j) >> prev(i) & 1 for j in bits(mobile) if i != j)
        if not fixed:
            counts["all"] += 1
        elif len(marked) == 2:
            if mobile.bit_count() == 2:
                assert any(all(targets(i) >> p & 1 for i in bits(mobile)) for p in bits(fixed))
            else:
                assert mobile.bit_count() >= 3
            counts["both"] += 1
        else:
            assert len(marked) == 1
            if fixed.bit_count() == 2:
                assert any(all(targets(i) >> p & 1 for i in bits(mobile)) for p in bits(fixed))
            else:
                assert fixed.bit_count() == 1
                forbidden = fixed | (1 << marked[0])
                assert all((targets(i) & ~forbidden).bit_count() >= 3
                           for i in bits(63 ^ forbidden))
            counts["one"] += 1
    assert sum(counts.values()) == 63
    print("Swap recurrence slot patterns", sorted(counts.items()))


def root_checks():
    """Local necessities used in the disjoint branch."""
    def pred(i):
        return 3*(i//3)+(i+2) % 3

    def succ(i):
        return pred(pred(i))

    roots = tuple(1 << succ(i) for i in range(6))
    double = 0
    for signs in product((-1, 0, 1), repeat=3):
        d = list(roots)
        d[0] |= 56
        d[1] |= 56
        for i, s in enumerate(signs, 3):
            if s:
                a, b = (2, i) if s > 0 else (i, 2)
                d[a] |= 1 << b
        for incoming in range(1, 64):
            if incoming & 2:
                continue
            if incoming & d[1]:
                for r in bits(incoming & d[1]):
                    possible = [z for z in bits(incoming) if d[z] & (2 | 1 << r) == 2 | 1 << r]
                    assert set(possible) <= {0} and d[0].bit_count()+1 == 5
            else:
                assert incoming == 1 and d[0].bit_count() == 4
            double += 1
    # Mixed triangle p→0→3→p, p=6. The two root dominators are forced.
    mixed = Counter()
    free = [(a, b) for a in range(3) for b in range(3, 6)
            if (a, b) not in ((0, 3), (2, 3), (0, 5))]
    for signs in product((-1, 0, 1), repeat=8):
        arcs = [(i, succ(i)) for i in range(6)]+[(6, 0), (0, 3), (3, 6),
                (2, 6), (2, 3), (5, 0), (5, 6)]
        for (a, b), s in zip(free+[(1, 6), (4, 6)], signs):
            if s:
                arcs.append((a, b) if s > 0 else (b, a))
        d = extend((), arcs)
        if not d:
            continue
        ts = triangle_list(d)
        if any(sum(d[i] & t == t for i in bits(u)) >= 2
               for t in ts for u in ts if not t & u):
            continue
        if any(t & 64 and sum(d[i] & t == t for i in range(6)) < 2 for t in ts):
            continue
        assert d[6] == 1
        mixed[converse(d)[6]] += 1
    assert mixed == {44: 561, 60: 373}, mixed
    # Test a high sink at every rank relative to q=6,r=7.
    old = 1 | 56
    for forbidden in (0, 64, 192):
        for five in combinations(bits((old | 192) & ~forbidden), 5):
            seen = mask(five)
            if not forbidden:
                assert (seen & old).bit_count() >= 3
            else:
                assert forbidden == 64 and seen == old | 128
    for i in range(6):
        others = 63 ^ (1 << i)
        assert others >> pred(i) & 1 and others >> succ(i) & 1
    masks = [m for m in range(64) if m.bit_count() == 4]
    for m in masks:
        for side in (7, 56):
            for a in bits(m & side):
                if not m & (side ^ (1 << a)):
                    assert m == ((63 ^ side) | (1 << a)) and not m >> pred(a) & 1
        for i in bits(63 ^ m):
            if (m & (7 if i < 3 else 56)).bit_count() == 2:
                assert m >> pred(i) & 1 and m >> succ(i) & 1
    two = [m for m in masks if (m & 7).bit_count() == 2]
    overlaps = Counter()
    for i, j in product(two, repeat=2):
        if i == j:
            continue
        overlaps[(i & j).bit_count()] += 1
        for a in range(6):
            other = (1 << succ(a)) | (1 << pred(a))
            assert i & other and j & other
        for triple in combinations(range(9), 3):
            t = mask(triple)
            if t >> 6 and (i & t).bit_count() == (j & t).bit_count() == 2:
                assert (t & i & j).bit_count() == 2
    assert overlaps == {2: 36, 3: 36}
    feasible = [(p, b, u) for p in range(1, 5) for b in range(1, 4) for u in range(2)
                if p+1+u >= 3 and 2+b+p+2*u <= 5]
    assert feasible == [(2, 1, 0)]
    print('Root patterns', double, dict(mixed), feasible, dict(overlaps))


def pure_checks():
    checked = 0
    for c in range(32):
        for d in range(32):
            if min(c.bit_count(), d.bit_count()) < 4:
                continue
            size = c.bit_count()+d.bit_count()
            for p in range(32):
                for hit in (0, 1):
                    for q in range(5-hit-p.bit_count()):
                        loss = (p & c).bit_count()+(p & d).bit_count()+q if hit else q
                        assert 3*size-loss > 2*size
                        checked += 1
    for n in range(4, 26):
        for j in range(3, n-2):
            assert j+1 < n and n-j >= 3
    print('Pure-pair loss tuples', checked)


def small_layers():
    """Shortest cycle normalization on a seven-vertex out-neighborhood."""
    counts = Counter()
    for j in (5, 6, 7):
        free = [(p, q) for p in range(7) for q in range(p+1, 7) if q >= j]
        for signs in product((-1, 0, 1), repeat=len(free)):
            d = [1 << ((i+1) % j) if i < j else 0 for i in range(7)]
            for (p, q), s in zip(free, signs):
                if s > 0:
                    d[p] |= 1 << q
                elif s < 0:
                    d[q] |= 1 << p
            if not all(d) or len(shortest(d, 127)) < j:
                continue
            counts[j] += 1
            ones = mask(i for i, o in enumerate(d) if o.bit_count() == 1)
            for i, o in enumerate(d):
                assert ((1 << i) | o | image(d, o)) & ones
    assert counts == {5: 6865, 6: 87, 7: 1}, counts
    for s in range(6, 13):
        if 12-s >= 5:
            assert s in (6, 7)
    print('Seven-row distances to a one-exit row', dict(counts))


def cover_checks():
    for n6 in range(17):
        for n7 in range(17-n6):
            e = n6+2*n7
            if e >= 13:
                assert 5*16+e > (16-n6-n7)*6+5*(n6+n7)
    def loss(t, j, e):
        return 6*t+j-t*(5+e)+comb(t, 2)
    for t in (2, 3):
        for j in range(t+1):
            for e in (0, 1):
                best = 100
                pairs = list(combinations(range(t), 2))
                for signs in product((-1, 0, 1), repeat=len(pairs)):
                    ins = [0]*t
                    for (i, k), s in zip(pairs, signs):
                        if s:
                            ins[i if s > 0 else k] += 1
                    for outs in product(range(7-t+e), repeat=t):
                        best = min(best, 6*t+j-sum(ins)-sum(outs))
                assert best == loss(t, j, e)
    assert [loss(*x) for x in ((2, 2, 0), (3, 0, 0), (2, 2, 1), (3, 2, 1))] == [5, 6, 3, 5]
    for b in range(10, 13):
        s = 2*b-19
        assert 0 <= s < 7
        if s >= loss(2, 2, 0):
            assert b == 12 and 19-b == 7 and s == loss(2, 2, 0)
        assert loss(3, 0, 0) > s
        if s >= loss(2, 2, 1):
            assert 7 > s-loss(2, 2, 1)
            for j in (2, 3):
                if s >= loss(3, j, 1):
                    assert (b, j, s) == (12, 2, 5) and 7-(3-j)+1 > 6
    print('Triangle cover arithmetic OK')


def ten():
    for m, expected in [(6, [4096, 48009, 237234, 162999, 0]),
                        (7, [2187, 9355, 3745, 0]), (8, [256, 68, 0]), (9, [1, 0])]:
        depth = [0]*(11-m)
        def rec(i):
            depth[i-m] += 1
            assert i < 10
            bad = 1 << i
            for _ in range(m-2):
                bad |= mask(j for j in range(i) if d[j] & bad)
            for a, b in combinations(bits((1023 ^ bad) & (((1 << m)-1) | (1024-(1 << (i+1))))), 2):
                d[i] = (1 << a) | (1 << b)
                rec(i+1)
            d[i] = 0
        for extras in product(range(m, 10), repeat=m):
            d = [(1 << ((i+1) % m)) | (1 << x) for i, x in enumerate(extras)]+[0]*(10-m)
            rec(m)
        assert depth == expected, depth
        print('Ten-point search', m, depth)
    # Shortest cycle in an eight-point in-neighborhood, with at most two extras.
    for j in (6, 7, 8):
        assert sum(1+i for i in range(1, 9-j)) < j
        for r in (1, 2):
            for start in range(j):
                assert sum((start+r+1-i) % j == 0 or
                           (start-i) % j+r+1 >= j for i in range(j)) == r+1
    for d in range(8, 14):
        if d in (9, 10):
            assert 6-(13-d) >= 2
        if d >= 11:
            assert 3*(d-7)+1 > d


def profiles():
    # Upper estimates with a root cycle of length g and image bound W.
    def survives(n, g, a):
        w = min(7*g, 6*a+1)
        if n <= w+16:
            return True
        f = (2*n-99-w)//6
        for b in range(a, n+1):
            spare = (7-a)*n-(b-a)*(n-w)
            if spare < 0:
                break
            m = max(0, n-w-6*b-1)
            if m > 16:
                continue
            for c in range(b, n+1 if m else b+1):
                if m and 2*n > w+6*(b+c)+50:
                    continue
                need = (n-w-m)*int(b <= f)+m*int(c <= f)-g*(a-1)
                if spare-(c-b)*m >= max(0, need):
                    return True
        return False
    for g, expected in [(4, [85, 85, 84, 81]), (5, [88, 88, 84])]:
        upper = [max(n for n in range(18, 130) if survives(n, g, a)) for a in range(g, 8)]
        assert upper == expected
        print('Order profile', g, upper)
    for n in range(81, 130):
        assert 21+43+16 < n
        if 8*n-4*21+3 <= 7*n:
            assert n == 81 and 21+42+16 < n
        for h in range(1, 15):
            for y in range(3, n+1):
                if 3*h <= 7*y:
                    assert 84-4*3+h-y <= 80
                if h <= y:
                    assert 84-4*2+h-y <= 76
    # Local distance and budget checks at girths 4 through 6.
    for g in range(4, 7):
        for j in (1, 2):
            for a in range(g):
                allowed = mask(b for b in range(g) if (a-b) % g+j+1 >= g)
                assert allowed.bit_count() == j+1
        for hits in product(range(4), repeat=5):
            for collisions in range(32):
                remaining = [7-h-((collisions >> j) & 1) for j, h in enumerate(hits)]
                if not any(h == 3 and collisions >> j & 1 for j, h in enumerate(hits)):
                    assert min(remaining) >= 4
                    assert remaining.count(4) == hits.count(3)+sum(
                        h == 2 and collisions >> j & 1 for j, h in enumerate(hits))
    for f in range(-12, 44):
        cost = [size+int(size <= f) for size in range(3, 130)]
        assert cost == sorted(cost)
    print('Triangle profiles and distance checks OK')


def oriented(d):
    return all(not o & (r | (1 << i)) for i, (o, r) in enumerate(zip(d, converse(d))))


def supported(d):
    r = converse(d)
    return oriented(d) and all(r) and all(r[u] & r[v] for u, o in enumerate(d) for v in bits(o))


def controls():
    relaxed = [
        (1056, 2112, 4224, 768, 0, 10306, 12420, 8968, 9249, 9249, 10306, 12420, 8968, 31),
        (32, 576, 6272, 1280, 0, 8770, 9480, 8225, 14468, 9480, 14468, 8225, 8225, 31),
        (32, 4160, 2176, 1280, 25088, 36930, 34948, 34056, 57872, 32801, 57872, 34056,
         34948, 32801, 32801, 31),
        (2592, 4416, 128, 1024, 0, 69954, 65668, 66569, 65668, 69954, 68129, 69954,
         65668, 65561, 98313, 0, 31)]
    for i, d in enumerate(relaxed):
        x = len(d)-1
        ts = triangle_list(d)
        assert ts and oriented(d) and all(t >> x for t in ts) and not pack(d, 3)
        z = mask(u for u, row in enumerate(d) if any(row & t == t for t in ts))
        assert bool(pack(d, 2, z)) == (i == 0)
        assert all(any(t >> u & 1 for t in ts) for u in bits(z))
        for t in ts:
            count = sum(row & t == t for row in d)
            if i == 0:
                assert count == 2
            elif i in (1, 2):
                assert d[5].bit_count() == 4 and (d[5] & t == t or count >= 2)
                assert not t >> 5 & 1 or count >= 3
            else:
                assert d[13] != d[14] and d[13].bit_count() == d[14].bit_count() == 4
                assert count == 3-sum((d[l] & t).bit_count() == 2 for l in (13, 14))
        if i in (1, 2):
            assert any((t & d[5]).bit_count() <= 1 and sum(o & t == t for o in d) < 3 for t in ts)
    d = (194, 580, 81, 7, 265, 28, 560, 100, 133, 276)
    ts = triangle_list(d)
    assert oriented(d) and not pack(d, 3) and all(t & u for t, u in combinations(ts, 2))
    assert all(any(not t >> i & 1 for t in ts) for i in range(len(d)))
    assert all(any(o & t == t and image(d, t) & converse(d)[i] for i, o in enumerate(d)) for t in ts)
    for d in [(66, 72, 17, 69, 11, 28, 52), (20, 40, 34, 69, 14, 25, 37),
              (12, 96, 34, 134, 73, 25, 37, 70), (6, 160, 34, 386, 386, 73, 385, 37, 131)]:
        assert oriented(d) and not pack(d, 2) and shortest(d, converse(d)[0])
        assert all(o.bit_count() >= 2 for o in d) and sum(o.bit_count() == 2 for o in d) == 3
    d = (12, 96, 34, 134, 73, 25, 37, 70)
    h = list(d)
    for i in (1, 2):
        start = len(h)
        h[i] = 7 << start
        h += [d[i] | (1 << (start+1)), d[i] | (1 << (start+2)), d[i]]
    assert oriented(h) and not pack(h, 2) and shortest(h, converse(h)[0])
    assert [i for i, o in enumerate(h) if o.bit_count() == 2] == [0, 10, 13]
    assert not image(h, mask([0, 10, 13])) & mask([0, 10, 13])
    d = circ(11, (1, 2, 3, 6, 7))
    assert supported(d)
    before = mask((0, 1, 4, 2, 5, 6))
    after = (before ^ 1) | (1 << 10)
    assert all(t in triangle_list(d) for t in (19, 100, 1042))
    assert topo(d, whole(d) ^ before) is not None and not d[10] & ~before
    assert topo(d, whole(d) ^ after) is None and pack(d, 3)
    # Low sink 0 replaces 2 after the missed root 8 in the first triangle.
    d = circ(11, (1, 2, 3, 5, 7))
    d = (d[0] ^ 2,)+d[1:]
    a, b = mask((2, 3, 8)), mask((5, 7, 9))
    outside = whole(d) ^ (a | b)
    assert supported(d) and all(t in triangle_list(d) for t in (a, b, a ^ 5))
    assert topo(d, outside) == [10, 1, 4, 6, 0] and not d[0] & outside
    rev = converse(d)
    assert (rev[0] & rev[3]).bit_count() == 1
    assert all(d[i] & outside for i in bits(outside ^ 1))
    assert (d[0] & a).bit_count() == (d[0] & b).bit_count() == 2
    assert all(d[i] >> j & 1 for i, j in [(4, 6), (6, 2), (2, 4)])
    assert topo(d, outside ^ 5) is None and pack(d, 3)
    for k in (2, 3):
        n = 2*k-1
        f = circ(n, range(1, n))
        assert oriented(lift(f, n))
        for graph in (f, lift(f, n)):
            assert sum(o.bit_count() == n-1 for o in graph) == n
            assert pack(graph, k-1) and not pack(graph, k)
    print('Relaxed center, intersecting, residual, exchange and ceiling controls OK')


def check_packing_engine():
    for code in range(4096):
        d = tuple(mask(j for k, j in enumerate(v for v in range(4) if v != i)
                       if code >> (3*i+k) & 1) for i in range(4))
        match = any(all(d[i] >> j & 1 and d[j] >> i & 1 for i, j in pair)
                    for pair in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))))
        assert bool(pack(d, 2)) == match
    checked = 0
    for n in range(6, 19):
        for rep in range(32):
            lows = 1+rep % 2
            d = tuple(mask(rng.sample([j for j in range(n) if j != i], 5-int(i < lows)))
                      for i in range(n))
            assert pack(d, 3)
            inc = converse(d)
            for u in range(lows):
                for v in bits(d[u] & ~inc[u]):
                    h = contract(d, u, v)
                    for x in range(n):
                        if x != u:
                            assert h[x].bit_count() == d[x].bit_count()-((inc[u] & inc[v]) >> x & 1)
                    checked += 1
    print('All 4096 order-four digraphs, 416 sampled rowsystems, contractions', checked)


def branch_samples():
    """Plant center and terminal configurations first, then solve packing exactly."""
    totals = Counter()
    for n in range(17, 33):
        for _ in range(32):
            # Start with a triangle-free orientation on n-1 vertices.
            x = n-1
            labels = set(rng.sample(range(1, x), 4)) | {1}
            if len(labels) == 4:
                labels.add(next(j for j in range(1, x) if j not in labels))
            d = list(circ(x, (1, 2, 3, 4, 5)))
            d[0] = mask([x, 1]+rng.sample([2, 3, 4, 5], 2))
            for i in range(1, x):
                if i not in labels and rng.randrange(2):
                    d[i] = (d[i] ^ (1 << rng.choice(list(bits(d[i]))))) | (1 << x)
            d.append(mask(labels))
            ts = triangle_list(d)
            assert oriented(d) and all(t >> x for t in ts)
            if ts:
                totals['center'] += 1
                assert pack(d, 3)
    # Denser unpruned hosts preserving domination and double low exits.
    base = circ(22, (1, 2, 7, 9, 16, 17))
    for extra in combinations(range(2, 22), 4):
        labels = mask((1,)+extra)
        d = [mask((1, 7, 16, 22))]+[base[i] | (int(not labels >> i & 1) << 22)
                                      for i in range(1, 22)]+[labels]
        while True:
            r = converse(d)
            q = [mask(j for j in bits(o) if r[j] & r[i]) for i, o in enumerate(d)]
            if q == d:
                break
            d = q
        if d[0].bit_count() != 4 or min(o.bit_count() for o in d[1:]) < 5:
            continue
        if any((r[0] & r[i]).bit_count() < 2 for i in bits(d[0])):
            continue
        if not triangle_list(d) or not supported(d):
            continue
        assert all(t >> 22 for t in triangle_list(d)) and pack(d, 3)
        totals['supported center'] += 1
    assert totals['supported center']
    for n in range(11, 25):
        for shape, exits in [('22', 54), ('31', 15)]:
            done = 0
            for _ in range(3000):
                if done == 12:
                    break
                w = n-1
                d = [2, 4, 1, 16, 32, 8]+[0]*(n-7)+[exits]
                # Cross density adjusted for the available root capacity.
                pairs = list(product(range(3), range(3, 6)))
                rng.shuffle(pairs)
                count = max(2, 19-n)
                for j, (a, b) in enumerate(pairs[:count]):
                    if j == 1 or (j > 1 and rng.randrange(2)):
                        a, b = b, a
                    d[a] |= 1 << b
                # Root arrivals at every vertex, leaving room for four hits
                # at the penultimate vertex and three at the one before it.
                slots = [5-o.bit_count() for o in d[:6]]
                for j in reversed(range(6, n)):
                    candidates = [i for i in range(6) if slots[i] and not d[j] >> i & 1]
                    if not candidates:
                        break
                    i = rng.choice(candidates)
                    slots[i] -= 1
                    d[i] |= 1 << j
                if any(not image(d, 63) >> j & 1 for j in range(6, n)):
                    continue
                for i in range(6):
                    possible = [j for j in range(6, n) if not d[i] >> j & 1 and not d[j] >> i & 1]
                    if len(possible) < slots[i]:
                        break
                    d[i] |= mask(rng.sample(possible, slots[i]))
                if any(o.bit_count() != 5 for o in d[:6]):
                    continue
                r = converse(d)
                for j in reversed(range(6, w)):
                    nxt = rng.randrange(j+1, n)
                    choices = [i for i in list(range(6))+list(range(j+1, n))
                               if i != nxt and not r[j] >> i & 1]
                    if len(choices) < 4:
                        break
                    d[j] = (1 << nxt) | mask(rng.sample(choices, 4))
                if any(o.bit_count() != 5 for o in d[:-1]):
                    continue
                assert oriented(d)
                rest = whole(d) ^ 63
                order = topo(d, rest)
                assert order[-1] == w and d[order[-2]] & rest == 1 << w
                assert (d[order[-2]] & d[w]).bit_count() >= 2
                assert reach(converse(d), 1 << w, rest) == rest
                assert sum((o & rest).bit_count() for o in d[:6])+count == 24
                assert pack(d, 3), d
                done += 1
                totals[shape] += 1
                r = converse(d)
                if all((r[w] & r[i]).bit_count() >= 2 for i in bits(d[w])):
                    totals['double exit'] += 1
            assert done == 12, (n, shape, done)
    print('Planted branch host checks', dict(totals))


def rings():
    counts = Counter()
    for n in range(7, 17):
        for k in range(3, min(5, (n-1)//2)+1):
            for steps in combinations(range(1, n), k):
                if any(n-j in steps for j in steps):
                    continue
                if any(not any((i+j) % n in steps for i in steps) for j in steps):
                    continue
                d = circ(n, steps)
                if reach(d, 1, whole(d)) != whole(d):
                    continue
                assert supported(d) and pack(d, 2)
                counts['hosts'] += 1
                r = converse(d)
                cs = [mask(shortest(d, o)) for o in r]
                assert all(cs)
                for t in set(cs+[mask(shortest(d, whole(d)))]+triangle_list(d)):
                    ext = image(r, t) & ~t
                    assert shortest(d, ext)
                if k == 5:
                    for h in (1, 2):
                        for v in steps:
                            q = tuple(o ^ (1 << ((i+v) % n)) if i < h else o for i, o in enumerate(d))
                            if supported(q):
                                counts[h] += 1
                                assert pack(q, 3)
                                qr = converse(q)
                                if h == 1 and all((qr[0] & qr[j]).bit_count() >= 2 for j in bits(q[0])):
                                    counts['double'] += 1
    assert counts['double'] and counts[2]
    print('Supported small rings and pruned variants', dict(counts))


def payoff():
    hit = Counter()
    for n, steps, cycle in [(15, (1, 2, 3, 4, 5, 6, 8), (0, 1, 7)),
                            (45, (1, 2, 3, 4, 8, 16, 32), (1, 5, 13, 0)),
                            (63, (1, 2, 3, 4, 8, 16, 32), (3, 7, 15, 31, 0)),
                            (95, (1, 2, 4, 8, 16, 32, 64), (1, 3, 7, 15, 31, 0))]:
        d = circ(n, steps)
        t = mask(cycle)
        assert host(d) and pack(d, 4)
        assert all(d[i] & t == 1 << j for i, j in zip(cycle, cycle[1:]+cycle[:1]))
        v = whole(d) ^ t
        heavy = [i for i in bits(v) if (d[i] & t).bit_count() >= 3]
        assert len(heavy) == 1 and pack(d, 3, v)
        hit[n] = heavy[0]
        assert d[heavy[0]] & t == t
        if n != 15:
            alt = {45: (0, 1, 5, 37), 63: (0, 3, 7, 39, 55),
                   95: (0, 1, 3, 11, 75, 79)}[n]
            support = mask(alt)
            assert len(shortest(d, whole(d))) == len(alt) == len(cycle)
            assert all(d[i] & support == 1 << j for i, j in zip(alt, alt[1:]+alt[:1]))
            assert [(i, (o & support).bit_count()) for i, o in enumerate(d)
                    if (o & support).bit_count() >= 3] == [(heavy[0], 3)]
            assert pack(d, 3, whole(d) ^ support)
        for a in bits(d[heavy[0]] & v):
            b = heavy[0]
            h = contract(d, b, a)
            r = v ^ (1 << b)
            if sum((h[i] & r).bit_count() == 4 for i in bits(r)) <= 1:
                assert pack(h, 3, r)
        for x, row in enumerate(d):
            inc = converse(d)
            c = mask(shortest(d, inc[x]))
            assert c
            if len(cycle) >= 5:
                assert pack(d, 2, inc[x] | image(inc, inc[x]))
                assert (row | image(d, row)).bit_count() >= 13
            if len(cycle) >= 6:
                two = row | image(d, row)
                # The stronger forward estimate assumes an intercyclic ball.
                f = two | image(d, two)
                assert f.bit_count() >= 20 or pack(d, 2, f)
    assert hit == {15: 14, 45: 42, 63: 62, 95: 94}
    two_low = 0
    for tail in combinations(range(2, 16), 6):
        steps = (1,)+tail
        if any(16-i in steps for i in steps):
            continue
        d = circ(16, steps)
        if not host(d):
            continue
        inc = converse(d)
        for t in triangle_list(d):
            if not t & 1:
                continue
            u = [i for i, o in enumerate(d) if o & t == t]
            if len(u) >= 2:
                for y in bits(t):
                    assert inc[y].bit_count() >= len(shortest(d, inc[y]))+1
            if len(u) == 2:
                r = whole(d) ^ t
                assert pack(d, 3, r)
                for x in u:
                    for v in bits(d[x] & r):
                        collisions = inc[x] & inc[v] & r
                        if all((d[p] & t).bit_count() < 2 for p in bits(collisions)):
                            h = contract(d, x, v)
                            s = r ^ (1 << x)
                            assert min((h[p] & s).bit_count() for p in bits(s)) == 4
                            assert sum((h[p] & s).bit_count() == 4 for p in bits(s)) == 1
                            assert pack(h, 3, s)
                two_low += 1
    assert two_low
    print('Concentration controls', dict(hit), 'two-universal controls', two_low)


def local_stress():
    # Compare the chordless enumeration to direct subset recognition.
    checked = pairs = witnesses = 0
    for n in range(5, 10):
        for trial in range(32):
            d = [0]*n
            for i, j in combinations(range(n), 2):
                s = rng.randrange(3)
                if s:
                    u, v = (i, j) if s == 1 else (j, i)
                    d[u] |= 1 << v
            inc = converse(d)
            full = whole(d)
            direct = set()
            for t in range(1, full+1):
                if all((d[i] & t).bit_count() == (inc[i] & t).bit_count() == 1 for i in bits(t)):
                    if reach(d, t & -t, t) == t:
                        direct.add(t)
            actual = {mask(c) for i in range(n) for c in through(d, full, i)}
            assert direct == actual
            assert bool(pack(d, 3)) == any(not (a & b or a & c or b & c)
                                            for a, b, c in combinations(direct, 3))
            checked += 1
    # Small supported no-three hosts test ambient witness and feedback steps.
    for n in range(7, 11):
        for steps in combinations(range(1, n), 3):
            d = circ(n, steps)
            if not supported(d) or pack(d, 3):
                continue
            full, inc = whole(d), converse(d)
            cycles = {mask(p) for i in range(n) for p in through(d, full, i)}
            for a in cycles:
                for z, o in enumerate(d):
                    if o & a == a:
                        assert image(d, a) & inc[z]
                        witnesses += 1
            for a, b in combinations(cycles, 2):
                if a & b:
                    continue
                pairs += 1
                assert image(d, a) & b and image(d, b) & a
                assert image(d, a | b) == full
                assert topo(d, full ^ (a | b)) is not None
    assert pairs and witnesses
    print('Direct cycle comparisons, feedback pairs, witnesses', checked, pairs, witnesses)


def main():
    check_packing_engine()
    controls()
    branch_samples()
    rings()
    local_stress()
    swaps()
    root_checks()
    pure_checks()
    for marked in (False, True):
        intersecting(marked)
    for m in (3, 4, 5):
        centers(m)
    centers(3, True)
    seven()
    eight()
    small_layers()
    ten()
    cover_checks()
    profiles()
    payoff()
    print('Astra 136 exact checks completed, seed', SEED)


if __name__ == '__main__':
    main()
