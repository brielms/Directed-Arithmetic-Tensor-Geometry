#!/usr/bin/env python3
"""Round 2. Exact certificates and adversarial graph tests. Run with -B -W error."""
# Bitsets, shortest returns and packing recurrence adapted from Astra 134.
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

SEED = 135_004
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
    print("Triangle witness tree, marked =", marked, sum(stats.values()), sorted(stats.items()))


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


def profile(n, allowance):
    found = []
    for b in range(6, n+1):
        if 6*n+(b-6)*(n-37) > 7*n-allowance:
            break
        m = max(0, n-37-6*b-1)
        if m > 16:
            continue
        for c in range(b, n+1):
            if 6*n+(b-6)*(n-37)+(c-b)*m > 7*n-allowance:
                break
            if not m or 2*n <= 37+6*b+1+6*c+1+48:
                found.append((b, m, c))
    return found


def population():
    masks = 0
    for m in (6, 7):
        for flags in product((0, 1), repeat=m):
            r = sum(flags)
            b = sum(flags[i-1]*flags[i] for i in range(m))
            s = sum(f and (flags[i-1] or flags[(i+1) % m]) for i, f in enumerate(flags))
            if m-r <= 2:
                assert b >= 2 and s > m-4
                if m-r <= 1:
                    assert m-r+4*b+1 >= 18
                masks += 1
    for n in range(86, 130):
        for a in range(18):
            for low in range(n-a+1):
                # Minimize 2h + max(0,2L-6h) on the permissible interval.
                for high in {low//3, (low+2)//3, n-a-low}:
                    if low+high <= n-a:
                        assert 3*(n-a)-low+2*high+max(0, 2*low-6*high) > n+6*a
    profiles = {n: profile(n, 18) for n in range(89, 92)}
    print("Dense activity masks", masks, "long-cycle profiles", profiles)
    for n, rows in profiles.items():
        for b, m, c in rows:
            h = 18+(c-7)*m
            if b == 7:
                assert h >= 36
            else:
                assert b == 6 and h >= 63
        if n == 91:
            assert all(b > 6 for b, _, _ in rows)
    assert all(not profile(n, 18) for n in range(92, 130))
    assert 7+3*5 < 32 and 1+6*5 == 31
    for length in range(5, 130, 2):
        assert 63*(length-4) > length
        for i, j, k in combinations(range(length), 3):
            gaps = [j-i, k-j, length+i-k]
            if min(gaps) >= 2:
                assert any(x % 2 and x <= length-4 for x in gaps)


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


def layer_capacity():
    # Auxiliary digon. Enumerate every possible q,m,h after the initial inequalities.
    cases = []
    for h in range(6, 10):
        for q in range(9):
            for m in range(7, 17):
                n = m+q
                if n < 3*h-3 or (h-4)*m > 4*q-10:
                    continue
                if (h-4)*m == 4*q-10:
                    losses = [max(0, min(i, 4)-1) for i in range(m)]+[3]*q
                    assert sum(sorted(losses)[:3]) > 0
                    continue
                k = min(4, n-3*h+4)
                if h*m > 4*q+sum(min(i, k) for i in range(m)):
                    continue
                cases.append((n, q, m, h))
    assert cases == [(18, 8, 10, 6)]
    assert 4*18-10-6*10 == 2
    for y2, y3 in product(range(2), repeat=2):
        assert 2*(2-y2-y3) + min(4, 2+y2+y3)-1 > 2
    print("Digon equality case before last layers", cases)


def halo_certificate():
    # Halo bounds for the all-acyclic case.
    for level in (69, 90):
        cap = 141 if level == 69 else 93
        for n in range(level, 130):
            k = cap-2*n if level == 69 else cap-n
            if k < 0:
                continue
            assert k <= 3
            assert (n-31)*(n-62) > 6*30
            if k == 3:
                degree = n-31+3
                assert degree*(n-62+3) > 2*(9*6+max(21, 49+2*degree))
    # Cover six points by three adjacent pairs, with at most three extra pairs.
    base = [mask((j, (j+1) % 6)) for j in range(6)]
    pairs = [mask(p) for p in combinations(range(6), 2)]
    mx = 0
    for extra in product(pairs, repeat=3):
        t = sum((x | y | z) == 63 for x, y, z in combinations(base+list(extra), 3))
        mx = max(mx, t)
    assert mx <= 9
    for block in combinations(range(6), 3):
        assert sum(not p & mask(block) for p in base) <= 2
    print("Three-pair covers, maximum with three extras", mx)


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


def first_marks():
    # At equality every block consists of three first marks.
    for size in range(1, 10):
        for marks in range(size+1):
            if size == marks and size < 3:
                continue
            assert 3*(size-1) >= 2*marks
            if 3*(size-1) == 2*marks:
                assert (size, marks) in ((1, 0), (3, 3))
    for ell in range(3, 28):
        assert 63-ell-(2*(9-ell//6)+2)//3 <= (54 if ell == 3 else 53)
    for out in product(range(4), repeat=3):
        if sum(out) == 3:
            assert max(2+18-j-2 for j in out) >= 17
    for loss in range(5):
        for ell in range(2, 10):
            for inactive in range(7):
                if 4*inactive-min(loss, inactive) <= ell:
                    assert 30-ell-loss-(2*(6-inactive)+2)//3 <= 24
    print("Feedback charges and private targets OK")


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


def adversarial():
    for k in (2, 3):
        n = 2*k-1
        d = circ(n, range(1, n))
        lifted = lift(d, n)
        assert len(lifted) == n*(n+1)
        assert not any(a & b for a, b in zip(lifted, converse(lifted)))
        for graph in (d, lifted):
            assert Counter(o.bit_count() for o in graph)[n-1] == n
            assert min(o.bit_count() for o in graph) == n-1
            assert pack(graph, k-1) and not pack(graph, k)
    # All the relaxed finite leaves are checked as directed graphs.
    leaves = [
        (194, 580, 81, 7, 265, 28, 560, 100, 133, 276),
        (34322, 24964, 6241, 7, 24586, 32793, 32793, 108, 108, 394, 394,
         1545, 1545, 6156, 6156, 24586),
        (24594, 52, 33817, 24594, 25184, 6532, 418, 15, 15, 418, 594,
         33798, 33798, 6178, 6178, 594)]
    for index, d in enumerate(leaves):
        ts = triangle_list(d)
        rev = converse(d)
        assert not any(o & rev[i] or o >> i & 1 for i, o in enumerate(d))
        assert all(t & u for t, u in combinations(ts, 2))
        assert all(any(not t >> i & 1 for t in ts) for i in range(len(d)))
        for t in ts:
            ds = [i for i, o in enumerate(d) if o & t == t]
            assert ds and all(image(d, t) & rev[z] for z in ds)
            assert not index or len(ds) >= 2 or ds == [3 if index == 1 else 1]
        assert bool(pack(d, 3)) == bool(index)
    d = tuple([mask(((i+1) % 3, i+3)) for i in range(3)] +
              [mask(((i+1) % 3, 6)) for i in range(3)]+[7])
    rev = converse(d)
    assert not pack(d, 2) and 7 in triangle_list(d)
    assert all(all(rev[i] & rev[j] for j in bits(rev[i])) for i in range(3))
    assert not any(a & b for a, b in zip(rev, d))
    print("Threshold lifts and four relaxed counterexamples OK")


def graph_checks():
    trials = redirects = tested = 0
    for code in range(4096):
        d = tuple(mask(j for k, j in enumerate(v for v in range(4) if v != i)
                       if code >> (3*i+k) & 1) for i in range(4))
        match = any(all(d[i] >> j & 1 and d[j] >> i & 1 for i, j in pair)
                    for pair in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))))
        assert bool(pack(d, 2)) == match
    for n in range(6, 17):
        for rep in range(36):
            r = rep % 4+1
            d = tuple(mask(rng.sample([j for j in range(n) if j != i], 5-int(i < r)))
                      for i in range(n))
            assert pack(d, 3)
            rev = converse(d)
            for u in range(r):
                for v in bits(d[u] & ~rev[u]):
                    q = contract(d, u, v)
                    assert all(q[i].bit_count() == d[i].bit_count()-int(bool(rev[u] & rev[v] & (1 << i)))
                               for i in range(n) if i != u)
                    redirects += 1
            trials += 1
    # Enumerate oriented arcs on small rings, including one-cycle remainders.
    for n in range(3, 15):
        for rep in range(20):
            d = list(circ(n, [1]))
            for _ in range(n):
                i, j = rng.sample(range(n), 2)
                if not d[j] >> i & 1:
                    orig = d[i]
                    d[i] |= 1 << j
                    if pack(d, 2):
                        d[i] = orig
            for _ in range(8):
                c = shortest(d, mask(i for i, o in enumerate(d) if o.bit_count() < 5))
                if not c:
                    break
                for v in c:
                    d[v] |= 1 << len(d)
                d.append(0)
            m = mask(range(n, len(d)))
            assert topo(d, m) is not None and not pack(d, 2)
            chosen = [mask(shortest(d, o)) for o in converse(d)]
            assert all(chosen[t] for t in bits(m))
            assert all(sum(chosen[t] >> v & 1 for t in bits(m)) <= max(0, o.bit_count()-1)
                       for v, o in enumerate(d))
            for t in bits(m):
                assert all(chosen[t] & chosen[u] for u in bits(m))
            # Test the lexicographic exchange with target vertices also in the core.
            candidates = [i for i in range(n) if chosen[i]]
            core = 0
            for i in candidates:
                if topo(d, core | (1 << i)) is not None:
                    core |= 1 << i
            order = topo(d, m | core)
            cycles = {mask(p) for i in range(n) for p in through(d, whole(d), i)}
            winner = min(cycles, key=lambda c: (c.bit_count(), -(c & (m | core)).bit_count(),
                                               tuple(-int(bool(c >> j & 1)) for j in order)))
            for t in bits((m | core) & ~winner):
                assert converse(d)[t] & winner and (d[t] & winner).bit_count() <= 1
            tested += 1
    print("Graph checks, pruned samples / redirects / intercyclic", trials, redirects, tested)


def path_stress():
    # Local models with a shared z and arbitrary activity masks.
    count = 0
    for m in (6, 7):
        for active in product((0, 1), repeat=m):
            pairs = [i for i in range(m) if active[i] and active[(i+1) % m]]
            if len(pairs) < 2:
                continue
            z = m
            d = list(circ(m, [1]))+[0]
            q = {}
            for i in range(m):
                if active[i]:
                    path = list(range(len(d), len(d)+4))
                    d.extend([0]*4)
                    q[i] = [z]+path
                    d[i] |= mask(q[i])
                    cycle = [(i+1) % m]+q[i]
                    for a, b in zip(cycle, cycle[1:]+cycle[:1]):
                        d[a] |= 1 << b
            a = (1 << m)-1
            assert len(shortest(d, whole(d))) == 6
            assert not pack(d, 2)
            assert topo(d, whole(d) ^ a) is not None
            assert not shortest(d, d[z])
            for i in pairs:
                assert all(not shortest(d, d[p]) for p in q[i][1:])
            count += 1
    print("Cyclic neighborhood models", count)


def high_hosts():
    counts = Counter()
    for n, steps in [(45, (1, 2, 3, 4, 8, 16, 32)), (63, (1, 2, 3, 4, 8, 16, 32)),
                     (95, (1, 2, 4, 8, 16, 32, 64)), (127, (1, 2, 4, 8, 16, 32, 64))]:
        d = circ(n, steps)
        inc = converse(d)
        full = whole(d)
        g = len(shortest(d, full))
        assert host(d) and pack(d, 4)
        cycles = [mask(shortest(d, o)) for o in inc]
        selected = converse(cycles)
        assert all(c and c.bit_count() >= g for c in cycles)
        for x, o in enumerate(d):
            counts[g] += 1
            pred = inc[x] | image(inc, inc[x])
            assert pack(d, 2, pred)
            fwd = o | image(d, o)
            if g >= 5:
                assert not pred & fwd and fwd.bit_count() >= 13 and pred.bit_count() >= 13
            if g >= 6:
                assert (fwd | image(d, fwd)).bit_count() >= 19
                assert not pred & image(d, fwd)
            for y in bits(selected[x]):
                assert (cycles[y] & o).bit_count() == 1
            if topo(d, o) is not None:
                assert selected[x].bit_count() <= 6
            for i in bits(o):
                assert not (inc[x] & d[i])
        for p in range(6):
            c = cycles[p]
            v = full ^ (image(inc, c) | c)
            if pack(d, 2, v):
                assert pack(d, 4)
    print("Dominated host vertices by girth", dict(counts))


def extra_stress():
    # Bound all possible multiplicities in the common-center charge.
    for h in range(4):
        for q in range(h+1):
            for extra in range(h+1-q):
                outgoing = h-q-extra
                assert q+(q+2*extra)//2+5*outgoing <= 5*h < 16
    for labels in range(1, 5):
        for hits in range(5-labels):
            assert labels*hits <= hits+2*(labels-1)
    # Explicitly enumerate the possible root changes on a dominated tournament.
    d = circ(11, (1, 2, 3, 6, 7))
    rev = converse(d)
    assert all(rev[i] & rev[j] for i, o in enumerate(d) for j in bits(o))
    trial = 0
    for a, b in combinations(triangle_list(d), 2):
        if a & b:
            continue
        r = whole(d) ^ (a | b)
        if topo(d, r) is None:
            continue
        for z in bits(r):
            if d[z] & r:
                continue
            u, = bits((a | b) ^ d[z])
            v, = bits(d[u] & (a if a >> u & 1 else b))
            assert d[u] >> z & 1 and d[z] >> v & 1
            assert ((a if a >> u & 1 else b) ^ (1 << v) ^ (1 << z)) in triangle_list(d)
            assert shortest(d, r ^ (1 << z) ^ (1 << v))
            trial += 1
    assert trial == 22
    # Every possible 3+3+3 partition at first-mark equality.
    partitions = set()
    for ta in combinations(range(9), 3):
        a = mask(ta)
        for tb in combinations(bits(511 ^ a), 3):
            b = mask(tb)
            parts = tuple(sorted((a, b, 511 ^ a ^ b)))
            partitions.add(parts)
            if parts != (7, 56, 448):
                mixed = sum(t not in (7, 56, 448) for t in parts)
                assert 2*mixed > 3
    assert len(partitions) == 280
    # Verify the reverse-arc collision test on the six exceptional predecessors.
    for a, b in combinations(range(6), 2):
        for x, y in product(range(6), repeat=2):
            if x in (a, b) and y in (a, b) and x != a and y != b:
                assert x == b and y == a
    print("High swaps and first-mark partitions", trial, len(partitions))


def peel_controls():
    cases = [(95, (1, 2, 4, 8, 16, 32, 64), (1, 3, 7, 15, 31, 0), 94),
             (45, (1, 2, 3, 4, 8, 16, 32), (1, 5, 13, 0), 42),
             (63, (1, 2, 3, 4, 8, 16, 32), (3, 7, 15, 31, 0), 62)]
    checks = 0
    for n, steps, cycle, u in cases:
        d = circ(n, steps)
        k = mask(cycle)
        rev = converse(d)
        assert all(d[i] & k == 1 << j for i, j in zip(cycle, cycle[1:]+cycle[:1]))
        assert [i for i, o in enumerate(d) if (o & k).bit_count() >= 3] == [u]
        for v in bits(d[u] & ~k):
            assert all((d[p] & k).bit_count() < 2 for p in bits(rev[u] & rev[v] & ~k))
            h = contract(d, u, v)
            outside = whole(d) ^ (k | (1 << u))
            assert min((h[i] & outside).bit_count() for i in bits(outside)) >= 5
            three = pack(h, 3, outside)
            assert three
            lifted = []
            for path in three:
                out = []
                for i, j in zip(path, path[1:]+path[:1]):
                    out.append(i)
                    if not d[i] >> j & 1:
                        assert j == v and d[i] >> u & 1 and d[u] >> v & 1
                        out.append(u)
                lifted.extend(out)
            assert len(lifted) == len(set(lifted)) and not k & mask(lifted)
            checks += 1
    for degree in range(3, 8):
        sharp = circ(3*degree+1, range(1, degree+1))
        assert not triangle_list(sharp) and min(o.bit_count() for o in sharp) == degree
    print("Degree-five peels with verified projection", checks)


def absorption():
    # Positive and blocked controls for the iterated contraction in section 6.
    outcomes = Counter()
    for n in range(12, 24):
        for rep in range(18):
            q = [list() for _ in range(n)]
            for i, j in combinations(range(n), 2):
                if rng.randrange(2):
                    i, j = j, i
                q[i].append(j)
            for i in range(n):
                if len(q[i]) < 5:
                    break
            else:
                d = tuple(mask(rng.sample(o, 4 if i == 0 else min(len(o), rng.choice((5, 6, 7)))))
                          for i, o in enumerate(q))
                for v in bits(d[0]):
                    part = 1 | (1 << v)
                    depth = 0
                    while True:
                        bad = mask(i for i in bits(whole(d) ^ part)
                                   if (d[i] & ~part).bit_count()+int(bool(d[i] & part)) < 5)
                        if not bad:
                            break
                        assert all((d[i] & part & ~(1 << v)) and (d[i] & part).bit_count() >= 2
                                   for i in bits(bad))
                        part |= bad
                        depth += 1
                    assert reach(converse(d), 1 << v, part) == part
                    outside = whole(d) ^ part
                    if (d[v] & outside).bit_count() < 5:
                        assert d[v] & part
                        assert len(shortest(d, whole(d))) <= depth+2
                        outcomes["blocked"] += 1
                    else:
                        roots = outside | (1 << v)
                        h = tuple(o & outside if i == v else (o & outside) | ((1 << v) if o & part else 0)
                                  for i, o in enumerate(d))
                        assert all((h[i] & roots).bit_count() >= 5 for i in bits(roots))
                        assert pack(h, 3, roots) and pack(d, 3)
                        outcomes["success"] += 1
    assert outcomes["blocked"] and outcomes["success"]
    print("Absorption controls", sorted(outcomes.items()))


def main():
    assert __debug__
    seven()
    eight()
    intersecting(False)
    intersecting(True)
    swaps()
    first_marks()
    layer_capacity()
    halo_certificate()
    population()
    adversarial()
    graph_checks()
    path_stress()
    high_hosts()
    extra_stress()
    peel_controls()
    absorption()


if __name__ == "__main__":
    main()

