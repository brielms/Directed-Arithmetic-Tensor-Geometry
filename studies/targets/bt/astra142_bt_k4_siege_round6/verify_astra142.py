#!/usr/bin/env python3
"""Round 6 exact certificates. Bit i denotes vertex i."""
from itertools import combinations, product
from random import Random
from collections import Counter
from functools import lru_cache


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def roots():
    # rotations within sides and exchange
    for x in product(range(3), repeat=9):
        if 1 not in x or 2 not in x:
            continue
        if any(tuple(x[3*((p+s)%3)+(q+t)%3] for p in range(3) for q in range(3)) < x or
               tuple((-x[3*((q+t)%3)+(p+s)%3])%3 for p in range(3) for q in range(3)) < x
               for s in range(3) for t in range(3)):
            continue
        d = [2, 4, 1, 16, 32, 8]
        for i, mark in enumerate(x):
            a, b = i//3, 3+i%3
            if mark == 1:
                d[a] |= 1 << b
            if mark == 2:
                d[b] |= 1 << a
        yield tuple(d)


def new_cycles(d, s):
    # Induced cycles with maximum label s.
    start = 1 << s
    def extend(x, cycle, allowed):
        if d[x] & start:
            yield cycle
            return
        for y in bits(d[x] & allowed):
            if not d[y] & cycle & ~start:
                yield from extend(y, cycle | 1 << y, allowed & ~d[x])
    yield from extend(s, start, start-1)


@lru_cache(None)
def columns(n):
    # Column j has bit m iff m includes j.
    return tuple(((1 << (1 << n))-1) // ((1 << (1 << j))+1) << (1 << j) for j in range(n))


@lru_cache(10000)
def meets(n, mask):
    ans = 0
    col = columns(n)
    for i in bits(mask):
        ans |= col[i]
    return ans


def mask(xs):
    return sum(1 << i for i in xs)


def converse(d):
    a = [0] * len(d)
    for i, o in enumerate(d):
        for j in bits(o):
            a[j] |= 1 << i
    return a


def image(d, s):
    out = 0
    for i in bits(s):
        out |= d[i]
    return out


def cyclic(d, s):
    while s:
        t = s & image(d, s)
        if t == s:
            return True
        s = t
    return False


def intersecting(d):
    ts = [c for s in range(len(d)) for c in new_cycles(d, s) if c.bit_count() == 3]
    return all(t & u for t, u in combinations(ts, 2))


def canonical(x, k):
    for i in range(3):
        a = x[i:] + x[:i]
        for j in range(k):
            if tuple((f >> j) | ((f & ((1 << j)-1)) << (k-j)) for f in a) < x:
                return False
    return True


def single(k, regular):
    # T = 012, K = 3..k+2. The optional vertex y receives precisely from T.
    full = (1 << k) - 1
    y = 0 if regular else 8 << k
    outs = [f for f in range(1 << k) if f.bit_count() <= 2 + regular]
    for x in product(outs, repeat=3):
        if x[0] | x[1] | x[2] != full or not canonical(x, k):
            continue
        free = 6 - sum(f.bit_count() for f in x)
        if not regular and free < 1:
            continue
        top = tuple(t | (f << 3) | y for t, f in zip((2, 4, 1), x))
        options = [tuple(m for m in range(7)
                         if all(not (x[i] >> j & 1) for i in bits(m)))
                   for j in range(k)]
        for w in product(*options):
            if not any(w):
                continue
            if regular and any(sum(m >> i & 1 for m in w) > 3 for i in range(3)):
                continue
            d = top + tuple((8 << ((j+1) % k)) | m for j, m in enumerate(w))
            if regular:
                if intersecting(d):
                    yield d
            elif intersecting(d + (0,)):
                for out in range(1 << k):
                    if 4 - free <= out.bit_count() <= 4:
                        start = d + (out << 3,)
                        if intersecting(start):
                            yield start


def prove(k, regular=False):
    width = k + 3
    root = (1 << width) - 1
    bottom = root ^ 7
    pair = k == 3
    count = Counter()
    cover = [sum(s << (width*i) for i in bits(s)) for s in range(root+1)]

    def search(d, cycles, pairs, r, pred, active, last, waiting, missing):
        n = len(d)
        if not active:
            count['closed'] += 1
            assert waiting or any(not pred[i] & pred[j] for i, o in enumerate(d)
                                  for j in bits(o)), ('open leaf', d)
            return
        have = sum(r[:width])
        if have < max(r) or active.bit_count() < 3:
            return
        reach = image(d, active)
        bd = reach & root
        if active & ~reach or bd.bit_count() < 5 or missing & ~cover[bd]:
            return
        if regular and any(a.bit_count() > 4 or
                           (a.bit_count() < 4 and not (bd >> i & 1))
                           for i, a in enumerate(pred[:width])):
            return
        b = 1 << n
        col = columns(n)
        modes = meets(n, active & root) & ~meets(n, b-1-active) & (-1 << last)
        for i in bits(active):
            modes &= ~(col[i] & ~meets(n, pred[i] & active))
        for p in pairs:
            modes &= meets(n, p & active)
        if not modes:
            return
        count['expanded'] += 1
        while modes:
            z = modes & -modes
            modes ^= z
            m = z.bit_length()-1
            if regular and m.bit_count() != 4:
                continue
            if regular and waiting and m != bottom:
                continue
            pending = waiting and (m & bottom != bottom or bool(m & 7))
            out, supp, act = 0, 0, active
            rr = list(r)
            for i in bits(m):
                out |= d[i]
                rr[i] -= 1
                if not rr[i]:
                    act ^= 1 << i
                supp += rr[i]
            if pending and act & bottom != bottom:
                continue
            low = max(0, 4-supp, 4-have+(m & root).bit_count())
            possible = root & out & ~m
            if possible.bit_count() < low or (not act and possible.bit_count() < 4):
                continue
            reach = image(d, act)
            need = act & ~reach
            if need & ~possible or act and ((reach | possible) & root).bit_count() < 5:
                continue
            if any(rr[i] > sum(rr[j] for j in bits(pred[i] & act)) for i in bits(act & ~root)):
                continue
            dd = tuple(o | b if m >> j & 1 else o for j, o in enumerate(d))
            h = possible
            while True:
                a = 4 - h.bit_count()
                if 0 <= a <= 4-low:
                    if (not act and not a) or (act and not need & ~(h if a else 0) and
                                              ((reach | (h if a else 0)) & root).bit_count() >= 5):
                        pp = pred + [m]
                        for i in bits(h):
                            pp[i] |= b
                        extend(dd + (h,), cycles, pairs, rr+[a], pp, act | (b if a else 0),
                               0 if waiting else m, pending, missing & ~cover[h])
                if not h:
                    break
                h = (h-1) & possible

    def extend(d, cycles, pairs, r, pred, active, last, waiting, missing):
        n = len(d)
        new = set(new_cycles(d, n-1)) if d[-1] else set()
        for c in new:
            if any(not c & p for p in pairs):
                return
            out = image(d, c)
            ins = image(pred, c)
            for other in cycles:
                if c & other:
                    continue
                if not (other & out and other & ins):
                    return
                both = c | other
                if both.bit_count() == 6 and (not pair or
                        sum((d[i] & both).bit_count() for i in bits(both)) > bound):
                    return
                if (out | image(d, other)) + 1 != 1 << n:
                    return
                pairs = pairs | {both}
        search(d, cycles | new, pairs, r, pred, active, last, waiting, missing)

    for d in roots() if pair else single(k, regular):
        count['starts'] += 1
        bound = sum(o.bit_count() for o in d)
        pred = converse(d)
        r = [4-o.bit_count() for o in d]
        active = mask(i for i, a in enumerate(r) if a)
        missing = sum((o & root) << (width*i) for i, o in enumerate(d[:width]))
        for o in d:
            missing &= ~cover[o & root]
        cycles = {c for s in range(len(d)) for c in new_cycles(d, s)}
        search(d, cycles, {root}, r, pred, active, 0, not pair, missing)
    print('Root cycles', (3, k), 'indegree four' if regular else '', dict(count), flush=True)
    return count


def orientation(d):
    inc = converse(d)
    return all(not row & ((1 << i) | inc[i]) and row < 1 << len(d)
               for i, row in enumerate(d))


def check_pack(d, cs):
    used = 0
    for c in cs:
        assert len(c) >= 3 and len(set(c)) == len(c) and not used & mask(c)
        used |= mask(c)
        assert all(d[i] >> j & 1 for i, j in zip(c, c[1:] + c[:1]))


def strong(d, remaining):
    for graph in (d, converse(d)):
        s = remaining & -remaining
        while True:
            t = s | (image(graph, s) & remaining)
            if t == s:
                break
            s = t
        if s != remaining:
            return False
    return True


def pruning_control():
    d = [0] * 41
    cs = []
    for i in range(3):
        w, y, p = 1+3*i, 2+3*i, 3+3*i
        a = 10+7*i
        d[0] |= mask((w, y))
        d[w] = mask(range(a, a+4))
        d[y] = mask((w, p, a, a+1, a+4))
        d[p] = mask((0, w, a+2, a+3, a+4))
        d[a+5] = d[a+6] = mask((p, y))
        cs.append((w, a, a+4, a+5, p))
    for i in range(31):
        steps = (1, 2, 4, 8, 16)[:5 - d[10+i].bit_count()]
        d[10+i] |= mask(10+(i+j) % 31 for j in steps)
    assert orientation(d)
    inc = converse(d)
    low = mask((1, 4, 7))
    assert all(o.bit_count() == (6 if not i else 4 if low >> i & 1 else 5)
               for i, o in enumerate(d))
    assert min(s.bit_count() for s in inc) == 3 and not cyclic(d, inc[0])
    assert all(not (low & ((1 << i) | (1 << j))) or inc[i] & inc[j]
               for i, o in enumerate(d) for j in bits(o))
    assert all((a & b & c).bit_count() <= 2 for a, b, c in combinations(d, 3))
    assert all(strong(d, ((1 << 41)-1) ^ mask(xs))
               for k in range(3) for xs in combinations(range(41), k))
    for w in bits(low):
        assert inc[w] == mask((0, w+1, w+2)) and cyclic(d, inc[w])
    for j in bits(d[0]):
        g = [d[0] ^ (1 << j)] + d[1:]
        assert sum(not cyclic(g, converse(g)[w]) for w in bits(low)) == 1
    check_pack(d, cs)
    print('Three-low control passed, six indispensable arcs, positive three-packing.')


def controls():
    # The last obstruction in this graph is the packing itself.
    d = (178, 92, 105, 848, 420, 202, 897, 778, 549, 23)
    inc = converse(d)
    assert orientation(d) and all(o.bit_count() == 4 for o in d)
    assert all(inc[i] & inc[j] for i, o in enumerate(d) for j in bits(o))
    check_pack(d, [(0, 1, 2), (3, 4, 7), (5, 6, 8)])
    mixed = list(d)
    mixed[4] |= 1 << 6
    mixed[8] |= 1 << 1
    assert orientation(mixed)
    pred = converse(mixed)
    high = mask(i for i, o in enumerate(mixed) if o.bit_count() == 5)
    demands = [pred[i] & pred[j] for i, o in enumerate(mixed) for j in bits(o)
               if not pred[i] & pred[j] & ~high]
    assert sorted(demands) == [16, 16, 256, 272] and high == 272
    for s in (0, 16, 256, 272):
        assert sum(not v & ~s for v in demands) <= 2*s.bit_count()
    check_pack(mixed, [(0, 1, 2), (3, 4, 7), (5, 6, 8)])
    # Three mandatory vertices in a minimum-three orientation.
    g = [2, 4, 1, 7] + [0]*6
    for i in range(3):
        g[i] |= 3 << (4+2*i)
        g[4+2*i] = g[5+2*i] = 15 ^ (1 << i)
    assert orientation(g) and all(o.bit_count() == 3 for o in g)
    cs = [c for s in range(10) for c in new_cycles(g, s)]
    pairs = [a | b for a, b in combinations(cs, 2) if not a & b]
    assert pairs and all(p & 7 == 7 for p in pairs)
    assert all(not cyclic(g, converse(g)[j]) for j in range(4, 10))
    print('Packing, mixed Hall equality and mandatory-cycle controls passed.')


def cross_checks():
    rng = Random(142006)
    for n in range(3, 11):
        for i, col in enumerate(columns(n)):
            assert all((col >> m & 1) == (m >> i & 1) for m in range(1 << n))
        for _ in range(24):
            d = [0]*n
            for i, j in combinations(range(n), 2):
                a = rng.randrange(3)
                if a == 1:
                    d[i] |= 1 << j
                if a == 2:
                    d[j] |= 1 << i
            cs = {c for s in range(n) for c in new_cycles(d, s)}
            minimal = set()
            for s in range(1, 1 << n):
                if not any(c & s == c for c in minimal) and cyclic(d, s):
                    minimal.add(s)
            assert cs == minimal
            active = rng.randrange(1 << n)
            pred = converse(d)
            modes = meets(n, active) & ~meets(n, (1 << n)-1-active)
            for i in bits(active):
                modes &= ~(columns(n)[i] & ~meets(n, pred[i] & active))
            assert set(bits(modes)) == {m for m in range(1, 1 << n)
                                        if not m & ~active and not m & ~image(d, m)}
    # The possible fixed-position profiles of nonconstant tours.
    profiles = {a for a in product(range(4), repeat=3)
                if a[0] >= a[1] >= a[2] and sum(a) < 9}
    high = {a for a in profiles if sum(a) >= 5 and a[:2] != (3, 3)}
    assert high == {(3, 2, 0), (3, 1, 1), (3, 2, 1), (3, 2, 2), (2, 2, 2), (2, 2, 1)}
    assert all(5*size > 3*7 for size in range(5, 22))
    # Small dense triangle-free remainders of the regular case.
    for m in (7, 8, 9):
        deficit = 9-m
        assert 2*(m-deficit) + 4*deficit < 4*m-9
    assert 4*6-9 == 6*5//2
    print('192 independent cycle and predecessor-mask checks, plus profile arithmetic.')


def check_boundaries():
    """Test the suffix lemma independently on completed hosts and many DAG cuts."""
    starts = [(178, 92, 105, 848, 420, 202, 897, 778, 549, 23)]
    for n in (11, 15):
        starts.append(tuple(mask((i+j) % n for j in (1, 2, 4, 8)) for i in range(n)))
    tested = 0
    for d in starts:
        inc = converse(d)
        assert orientation(d) and all(o.bit_count() == 4 for o in d)
        assert all(inc[i] & inc[j] for i, o in enumerate(d) for j in bits(o))
        full = (1 << len(d)) - 1
        for s in range(1, full+1):
            if cyclic(d, s):
                continue
            old = full ^ s
            active = mask(i for i in bits(old) if d[i] & s)
            boundary = image(d, active) & old
            assert not active & ~boundary and boundary.bit_count() >= 5
            assert not image(d, s) & old & ~boundary
            for v in bits(s):
                # In the topological order, all parents of v are known at its entry.
                assert d[v] & ~image(d, inc[v]) == 0
                assert (d[v] & s).bit_count() <= sum((d[i] & s).bit_count()
                                                     for i in bits(inc[v]))
            tested += 1
    print('DAG boundary checks', tested)


def check_exchanges():
    """Enumerate all sink hit masks and possible incoming root sets."""
    full = (1 << 9) - 1
    sides = (7, 56, 448)
    counts = Counter()
    for i, j in combinations(range(9), 2):
        hits = full ^ mask((i, j))
        shape = tuple(sorted(((hits & t).bit_count() for t in sides), reverse=True))
        assert shape in ((3, 2, 2), (3, 3, 1))
        for entrants in (1 << i, 1 << j, mask((i, j))):
            counts[shape] += 1
            if shape != (3, 2, 2):
                continue
            for p in bits(entrants):
                step = 3*(p//3)
                nxt = step + (p+1) % 3
                prev = step + (p+2) % 3
                assert hits & mask((prev, nxt)) == mask((prev, nxt))
                assert not hits >> p & 1
                assert all((hits & mask(fixed)).bit_count() >= size-2
                           for size in range(4, 9) for fixed in combinations(range(9), size))
    assert counts == Counter({(3, 2, 2): 81, (3, 3, 1): 27})
    # The mixed-cycle shortcut in the last case of Theorem 9.
    for n in range(3, 9):
        for m in range(3, 9):
            for x, y in product(range(n), range(m)):
                left = list(range(x, n)) + [0] if x else [0]
                right = list(range(y, m)) + [0] if y else [0]
                assert (len(left) == n or len(right) == m) == (x == 1 or y == 1)
    print('108 root-incidence choices and mixed-cycle shortcuts passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_boundaries()
    check_exchanges()
    cross_checks()
    pruning_control()
    controls()
    for args, starts, expanded in [((4,), 4808, 16830), ((5,), 10018, 18854),
                                   ((4, True), 5326, 20727), ((3,), 1047, 267375)]:
        result = prove(*args)
        assert result == Counter(starts=starts, expanded=expanded)
