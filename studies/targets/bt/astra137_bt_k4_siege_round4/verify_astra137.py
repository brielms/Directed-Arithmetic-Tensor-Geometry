#!/usr/bin/env python3
"""Astra 137, BT Round 4. Integer masks. Graph primitives adapted from Astra 136."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

SEED = 137_004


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


def extend(d, arcs):
    """Force arcs on a partial orientation. The four low rows are 0..3."""
    rows = list(d)
    for i, j in arcs:
        if max(i, j) >= len(rows):
            rows.extend([0] * (max(i, j) + 1 - len(rows)))
        if i == j or rows[j] >> i & 1:
            return None
        rows[i] |= 1 << j
        if rows[i].bit_count() > 5 - int(i < 4):
            return None
    return tuple(rows)


def low_triangles(all_low):
    """Exhaustive forced subgraphs. Every search node adds arcs, never guesses n."""
    start = (18, 20, 17, 7, 8) if all_low else (2, 16, 0, 0, 1)
    stats, leaves = Counter(), Counter()

    @lru_cache(None)
    def visit(d):
        n = len(d)
        stats[n] += 1
        if any((a & b & c).bit_count() >= 3 for a, b, c in combinations(d, 3)):
            leaves["biclique"] += 1
            return
        ts = triangle_list(d)
        if not all_low and any(t < 16 for t in ts):
            leaves['prior'] += 1
            return
        if n >= 9 and pack(d, 3):
            leaves['packing'] += 1
            return
        inc = converse(d)
        choices = []
        for t in ts:
            ds = [i for i, o in enumerate(d) if o & t == t]
            for z in ds:
                if image(d, t) & inc[z]:
                    continue
                # z -> i -> j -> z, i on t. Only j may be new.
                branches = {e for i in bits(t) for j in range(n + 1)
                            if (e := extend(d, [(i, j), (j, z)]))}
                choices.append((1, branches))
            if any(z < 4 for z in ds):
                continue
            potential = 0
            supported = False
            almost, full = set(), set()
            for w in bits(15 & ~t):
                e = extend(d, [(w, i) for i in bits(t)])
                if e:
                    full.add(e)
                if (d[w] & t).bit_count() == 2 and inc[w] & t:
                    supported = True
                if (inc[w] & t).bit_count() <= 1 and (d[w] & ~t).bit_count() <= 2:
                    potential += 1
                    for j in bits(t):
                        e = extend(d, [(j, w)] + [(w, i) for i in bits(t ^ (1 << j))])
                        if e:
                            almost.add(e)
            if not supported:
                choices.append((0, almost | full))
            if len(ds) < 3 - potential:
                branches = set(full)
                for z in range(4, n + 1):
                    if z not in ds:
                        e = extend(d, [(z, i) for i in bits(t)])
                        if e:
                            branches.add(e)
                choices.append((2, branches))
        assert choices, ('open leaf', d)
        kind, children = min(choices, key=lambda x: (len(x[1]), x[0]))
        if not children:
            leaves[('support', 'witness', 'count')[kind]] += 1
        for child in sorted(children):
            assert sum(o.bit_count() for o in child) > sum(o.bit_count() for o in d)
            visit(child)

    visit(start)
    assert sum(stats.values()) == (5718 if all_low else 21691)
    assert leaves == (Counter(support=1645, biclique=550, packing=1302) if all_low
                      else Counter(prior=6026, support=3113, biclique=318, packing=2416))
    print('Low triangle', 3 if all_low else 2, sum(stats.values()),
          sorted(stats.items()), dict(leaves), flush=True)
    visit.cache_clear()


def cyclic(d, subset):
    """Independent test by deleting all sources until stable."""
    while subset:
        nxt = subset & image(d, subset)
        if nxt == subset:
            return True
        subset = nxt
    return False


def seven(h):
    """The order-seven alternative in the intercyclic classification."""
    d = [6, 0, 0, 0, 0, 0, 0]
    for i in range(h):
        d[3+i] = 1 | (1 << (3+(i+1) % h))
    pairs = [(i, j) for i, j in combinations(range(7), 2)
             if not (d[i] >> j & 1 or d[j] >> i & 1)]
    triples = [mask(t) for t in combinations(range(7), 3)]
    counts = [0] * 5

    def visit(k):
        if k < len(pairs):
            i, j = pairs[k]
            visit(k+1)
            if i:
                d[i] |= 1 << j
                visit(k+1)
                d[i] ^= 1 << j
            d[j] |= 1 << i
            visit(k+1)
            d[j] ^= 1 << i
            return
        counts[0] += 1
        if any(o.bit_count() < 2 for o in d):
            return
        inc = converse(d)
        if any(o.bit_count() < 2 for o in inc):
            return
        counts[1] += 1
        lows = [i for i, o in enumerate(d) if o.bit_count() == 2]
        if any(inc[i].bit_count() < 3 for i in lows):
            return
        counts[2] += 1
        if not all(cyclic(d, inc[i]) for i in lows):
            return
        counts[3] += 1
        if not any(cyclic(d, t) and cyclic(d, 127 ^ t) for t in triples):
            counts[4] += 1
            raise AssertionError(('seven', d))

    visit(0)
    assert counts == {3: [1062882, 44233, 17683, 5647, 0],
                      4: [177147, 14014, 6666, 2340, 0]}[h]
    print('Seven, cycle length', h, counts, flush=True)


def intersecting():
    """Pairwise intersecting triangles with two on-triangle dominators."""
    counts = Counter()

    def force(d, arcs):
        g = list(d)
        for i, j in arcs:
            if max(i, j) >= len(g):
                g.extend([0] * (max(i, j) + 1 - len(g)))
            if i == j or g[j] >> i & 1:
                return None
            g[i] |= 1 << j
            if g[i].bit_count() > 7:
                return None
        return tuple(g)

    @lru_cache(None)
    def visit(d):
        n = len(d)
        counts[n] += 1
        ts = triangle_list(d)
        if any(not a & b for a, b in combinations(ts, 2)):
            return
        choices = []
        for x in bits(7):
            if all(t >> x & 1 for t in ts):
                branches = set()
                for i, j, k in combinations((v for v in range(n+2) if v != x), 3):
                    if k == n+1 and j != n:
                        continue
                    if any(not mask((i, j, k)) & t for t in ts):
                        continue
                    for a, b in ((i, j), (j, i)):
                        e = force(d, [(a, b), (b, k), (k, a)])
                        if e:
                            branches.add(e)
                choices.append(branches)
        for t in ts:
            ds = {i for i, row in enumerate(d) if row & t == t}
            if len(ds) >= 2:
                continue
            branches = set()
            for z in range(n+1):
                if z in ds or t >> z & 1:
                    continue
                e = force(d, [(z, j) for j in bits(t)])
                if e:
                    for u in bits(t):
                        for w in range(len(e)+1):
                            f = force(e, [(u, w), (w, z)])
                            if f:
                                branches.add(f)
            choices.append(branches)
        assert choices, ('open transversal leaf', d)
        for child in sorted(min(choices, key=len)):
            visit(child)

    visit((2, 4, 1))
    assert sum(counts.values()) == 364
    print('Noncentral triangle test', sum(counts.values()), sorted(counts.items()))
    visit.cache_clear()


def check_cycles():
    """Independent subset test and explicit witnesses for the packing oracle."""
    rng = Random(SEED)
    for n in range(6, 12):
        for _ in range(30):
            d = [0]*n
            for a, b in combinations(range(n), 2):
                side = rng.randrange(3)
                if side:
                    i, j = (a, b) if side == 1 else (b, a)
                    d[i] |= 1 << j
            ts = {mask(t) for t in combinations(range(n), 3) if cyclic(d, mask(t))}
            assert sorted(ts) == sorted(triangle_list(d))
            minimal = []
            for s in range(1, 1 << n):
                if s.bit_count() >= 3 and cyclic(d, s):
                    if all(not cyclic(d, s ^ (1 << i)) for i in bits(s)):
                        minimal.append(s)
            actual = {mask(c) for i in range(n) for c in through(d, whole(d), i)}
            assert actual == set(minimal)
            for k in (2, 3):
                exists = any(all(not a & b for a, b in combinations(cs, 2))
                             for cs in combinations(minimal, k))
                assert exists == (pack(d, k) is not None)
    print('Packing cross-check against minimal cyclic subsets', 180)


def sharpness():
    old = tuple(31 ^ (1 << i) for i in range(5))
    d = [0]*30
    for i in range(5):
        block = list(range(5 + 5*i, 10 + 5*i))
        d[i] = mask(block)
        for x in block:
            d[x] = old[i] | ((1 << (x+1)) if x < block[-1] else 0)
    assert all(not row & ((1 << i) | inc) for i, (row, inc) in enumerate(zip(d, converse(d))))
    for g in (old, d):
        assert Counter(row.bit_count() for row in g) == Counter({4: 5, 5: len(g)-5})
        assert pack(g, 2) and pack(g, 3) is None
    print('Five-exception sharpness, orders', len(old), len(d))


def controls():
    # Three twos, two with in-cycles. Requiring only some in-cycles fails.
    h = (66, 72, 17, 69, 11, 28, 52)
    inc = converse(h)
    assert all(not row & ((1 << i) | inc[i]) for i, row in enumerate(h))
    assert [row.bit_count() for row in h] == [2, 2, 2, 3, 3, 3, 3]
    assert [cyclic(h, inc[i]) for i in range(3)] == [True, False, True]
    assert pack(h, 2) is None
    # The local two-mark control from Round 3 has three common targets.
    model = (2592, 4416, 128, 1024, 0, 69954, 65668, 66569, 65668,
             69954, 68129, 69954, 65668, 65561, 98313, 0, 31)
    assert pack(model, 3) is None
    assert model[5] == model[9] == model[11]
    assert model[5].bit_count() >= 3
    print('Two good twos, third bad. Round 3 common targets', list(bits(model[5])))

    # Explicit four-cycle packings in seven-out hosts violating the new tests.
    for n, steps, cycle in (
        (15, (1, 2, 3, 4, 5, 6, 8), (0, 1, 7)),
        (95, (1, 2, 4, 8, 16, 32, 64), (0, 1, 3, 11, 75, 79)),
    ):
        g = circ(n, steps)
        v = whole(g)
        inc = converse(g)
        assert all(o.bit_count() == 7 and not o & ((1 << i) | inc[i])
                   and all(inc[i] & inc[j] for j in bits(o)) for i, o in enumerate(g))
        assert reach(g, 1, v) == reach(inc, 1, v) == v
        c = mask(cycle)
        assert all(g[a] & c == 1 << b for a, b in zip(cycle, cycle[1:]+cycle[:1]))
        assert len(shortest(g, v)) == len(cycle)
        heavy = [(p, (g[p] & c).bit_count()) for p in bits(v ^ c)
                 if (g[p] & c).bit_count() >= 3]
        assert heavy == [(n-1, 3)]
        packing = pack(g, 4)
        assert packing
        print('Seven exits', n, 'heavy', heavy, 'four cycles', packing)


def local_checks():
    # A consecutive triple claims two adjacent edges. Repeated claims on
    # separated edges alone are impossible, including repeated input triples.
    from itertools import combinations_with_replacement
    histogram = Counter()
    for starts in combinations_with_replacement(range(6), 5):
        counts = [starts.count(i) + starts.count((i-1) % 6) for i in range(6)]
        assert sum(counts) == 10
        assert any(counts[i] >= 2 and counts[(i+1) % 6] >= 2 for i in range(6))
        histogram[sum(c >= 2 for c in counts)] += 1
    print('Five consecutive-hit rows, number of repeated edges', sorted(histogram.items()))

    # Local return constraints from every starting position on an induced six-cycle.
    checked = 0
    for a, distance in product(range(6), (1, 2)):
        possible = mask(b for b in range(6) if (a-b) % 6 + distance + 1 >= 6)
        assert possible == mask((a+i) % 6 for i in range(1, distance+2))
        for h in range(64):
            if h & ~possible == 0 and h.bit_count() >= 3:
                assert distance == 2 and h == possible
            checked += 1
    print('Return masks', checked)

    # Test the actual shortcut on all cyclic words over four labels through
    # length eight. The proof works with any number of letters and positions.
    shortcuts = 0
    for length in range(4, 9):
        for word in product(range(4), repeat=length):
            if any(word[j-1] == word[j] for j in range(length)):
                continue
            d = [0] * (length+5)
            x = length+4
            d[x] = mask(range(length, x))
            for i, c in enumerate(word):
                d[length+c] |= 1 << i
                d[i-1 if i else length-1] |= mask((i, length+c, x))
            for j in range(2, length-1):
                if word[0] != word[j]:
                    continue
                a = tuple(range(j)) + (length+word[j],)
                b = (x, length+word[j+1], j+1)
                assert not mask(a) & mask(b)
                for cycle in (a, b):
                    assert all(d[u] >> v & 1 for u, v in zip(cycle, cycle[1:]+cycle[:1]))
                shortcuts += 1
    print('Label shortcut tests', shortcuts)
    assert max(min(3*h, 6-h) for h in range(7)) == 4


def main():
    seven(3)
    seven(4)
    low_triangles(True)
    low_triangles(False)
    intersecting()
    local_checks()
    check_cycles()
    controls()
    sharpness()
    print('All Astra 137 certificates and controls passed. Seed', SEED)


if __name__ == '__main__':
    main()
