#!/usr/bin/env python3
"""Astra 117. Exact finite proof and regression tests. Run with assertions enabled."""
from collections import Counter, deque
from itertools import combinations, permutations, product
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask, size):
    return [sum(c) for c in combinations((1 << i for i in bits(mask)), size)]


def pairings(mask):
    if not mask:
        yield ()
        return
    a = mask & -mask
    for i in bits(mask ^ a):
        pair = a | (1 << i)
        for rest in pairings(mask ^ pair):
            yield (pair,) + rest


def transversals(pairs):
    return {sum(1 << i for i in t) for t in product(*(bits(p) for p in pairs))}


def check_exchange(bases):
    for a, b in product(bases, repeat=2):
        for i in bits(a & ~b):
            assert any(a ^ (1 << i) ^ (1 << j) in bases for j in bits(b & ~a))


def rank_four_check():
    """The only exhaustive enumeration needed in the rank-four proof."""
    V = 255
    triples = subsets(V, 3)
    quads = subsets(V, 4)

    def trans(x):
        return sum(1 << (2*i + ((x >> i) & 1)) for i in range(4))

    seeds = {frozenset(trans(i if (m >> i) & 1 else 15 ^ i)
                       for i in range(8)) for m in range(256)}
    group = [tuple(1 << (2*p[i//2] + ((i & 1) ^ ((m >> (i//2)) & 1)))
                   for i in range(8)) for p in permutations(range(4)) for m in range(16)]
    assert len(seeds) == 256 and len(set(group)) == 384
    reps = []
    while seeds:
        f = min(seeds, key=lambda s: tuple(sorted(s)))
        reps.append(f)
        for p in group:
            seeds.discard(frozenset(sum(p[i] for i in bits(q)) for q in f))
    assert len(reps) == 7
    by_tri = {t: frozenset(q for q in quads if q & t == t) for t in triples}
    by_cotri = {t: frozenset(q for q in quads if not q & t) for t in triples}

    def closure(f):
        """Every terminal forced mask. Every branch strictly grows the mask."""
        while True:
            tri = [t for t, star in by_tri.items() if star <= f]
            cotri = [t for t, star in by_cotri.items() if star <= f]
            more = set()
            for family, opposite in ((tri, by_cotri), (cotri, by_tri)):
                for a, b in combinations(family, 2):
                    if (a & b).bit_count() >= 2:
                        return
                    if a & b:
                        more.update(opposite[V ^ (a | b)])
            if any((a & b).bit_count() == 1 for a in tri for b in cotri):
                return
            if more <= f:
                break
            f = f.union(more)
        for a, b in combinations(sorted(f), 2):
            t = a & b
            if t.bit_count() == 3 and t not in tri:
                z = V ^ (a | b)
                if z not in cotri:
                    yield from closure(f | by_tri[t])
                    yield from closure(f | by_cotri[z])
                    return
        yield f

    def labels(words):
        return frozenset(sum(1 << int(i) for i in word) for word in words.split())

    split = labels('0145 0146 0156 0235 0237 0246 0257 0346 0357 0456 0467 '
                   '1234 1237 1247 1256 1347 1356 1456 1567 2347 2357 2367')
    spike = labels('0125 0126 0156 0236 0246 0247 0256 0267 0357 0467 '
                   '1235 1245 1247 1256 1257 1346 1457 2347 2457 2467')
    candidates = [f for seed in reps for f in set(closure(seed))]
    assert sorted(map(len, candidates)) == [20]*2 + [22]*6
    for f in (split, spike):
        assert all(not list(closure(f | {q})) for q in quads if q not in f)
        bases = set(quads) - f
        check_exchange(bases)
        both = {q for q in bases if V ^ q in bases}
        assert both and any(not (both & transversals(p)) for p in pairings(V))
        for x in range(1, V):
            assert 2 * max((x & b).bit_count() for b in bases) > x.bit_count()

    def triangles(f):
        return frozenset(t for t, star in by_tri.items() if star <= f)

    assert triangles(split) == labels('046 156 237')
    assert triangles(spike) == labels('026 125 247')
    assert set(subsets(0b01110011, 4)) <= split
    orbits = [set(), set()]
    ids = {q: tuple(bits(q)) for q in quads}
    for p in permutations(1 << i for i in range(8)):
        table = {q: p[i]+p[j]+p[k]+p[l] for q, (i, j, k, l) in ids.items()}
        for index, f in enumerate((split, spike)):
            orbits[index].add(frozenset(table[a] for a in f))
    assert list(map(len, orbits)) == [1680, 3360]
    universe = orbits[0] | orbits[1]
    assert set(candidates) <= universe

    def independent(f, a):
        return any(a & q == a and q not in f for q in quads)

    def replacements(f, index):
        y = 1 << index
        for g in universe:
            if any(not a & y for a in f ^ g):
                continue
            # A line and a plane sharing both distinct points must be nested.
            if any(not independent(f, line | y) and not independent(g, line | y)
                   and independent(f, h) and h | y in f and h | y in g
                   and any(a not in f for a in subsets(line | h, 4))
                   for line in subsets(V ^ y, 2) for h in subsets(V ^ y, 3)):
                continue
            yield g

    assert not list(replacements(spike, 2))
    for i, expected in [(0, '045 156 237'), (1, '046 145 237'),
                        (4, '014 156 237'), (5, '015 046 237'), (6, '016 456 237')]:
        options = list(replacements(split, i))
        assert len(options) == 1 and options[0] in orbits[0]
        assert triangles(options[0]) == labels(expected)
    print("Rank 4 proof: 256 seeds, 7 orbits, 8 terminal masks, 98 extra tests,"
          " 1680 + 3360 relabelings, replacement table OK")


def check_small_matroids():
    for v in product(range(4), repeat=4):
        if max(Counter(v).values()) <= 2:
            assert any(all(v[i] == v[j] or v.count(v[i]) == v.count(v[j]) == 1
                           for i, j in map(tuple, map(bits, p))) for p in pairings(15))
    edges = list(combinations(range(4), 2))

    def mask(es):
        return sum(1 << edges.index(tuple(sorted(e))) for e in es)

    triangles = {mask(combinations(w, 2)) for w in combinations(range(4), 3)}
    paths = {mask(zip(w, w[1:])) for w in permutations(range(4))}
    assert len(paths) == 12 and {63 ^ p for p in paths} == paths
    pairs = {m for m in subsets(63, 2) if not any(m & t == m for t in triangles)}
    assert len(pairs) == 3 and sum(pairs) == 63
    lines = pairs | triangles
    covered = [{t for t in paths if (t & line).bit_count() >= 2} for line in lines]
    assert sorted(map(len, covered)) == [4]*3 + [6]*4
    assert all(len(a | b) < 12 for a, b in combinations(covered, 2))
    for h in subsets(63, 1):
        remaining = {t for t in triangles if not t & h}
        match = next(m for m in pairs if m & h)
        completions = set()
        for p in permutations(1 << i for i in range(6)):
            y = frozenset(sum(p[i] for i in bits(t)) for t in triangles)
            if {t for t in y if not t & h} == remaining:
                completions.add(y)
        assert completions == {frozenset(triangles),
                               frozenset(remaining | {h | m for m in pairs - {match}})}
    cube = sorted(transversals((3, 12, 48)))
    seeds = [f for f in product(*[(t, 63 ^ t) for t in cube if t < 32])
             if all((a & b).bit_count() == 1 for a, b in combinations(f, 2))]
    assert len(seeds) == 2 and all(sum(f) == 126 for f in seeds)
    small = [u for u in range(64) if any(u | p == p for p in pairs)]
    for a, b in product(small, repeat=2):
        if any((63 ^ (a | b)) | line == line for line in lines):
            assert a in pairs and b in pairs and a != b
    print("Rank 2 and 3 checks, K4 completions, exchange sets and 12 paths OK")


def check_orders():
    # The two interior edges at outer root 0 are forced to agree in a
    # fixed-root Schnyder coloring, including on the directed triangle 3,0,4.
    stacked = [(3, 0), (0, 4), (4, 3), (0, 1), (0, 2), (1, 2),
               (1, 3), (2, 3), (1, 4)]
    assert fas(5, stacked)
    assert all(len(set((root, root, free))) < 3
               for root, free in product(range(3), repeat=2))
    # Exact single-vertex insertion into the plane of coordinate sum zero.
    def insert(a, b, c):
        left = {i for i in range(3) if a[i] < b[i]}
        right = {i for i in range(3) if a[i] < c[i]}
        v = [0]*3
        if left & right:
            i = min(left & right)
            j, k = (i+1) % 3, (i+2) % 3
            v[i] = 4*a[i]+1
            v[j] = 4*max(map(abs, a+b+c))*3 + 2
        else:
            i, j = min(left), min(right)
            k = 3-i-j
            v[i], v[j] = 4*b[i]-1, 4*c[j]-1
        v[k] = -v[i]-v[j]
        assert sum(v) == 0
        for p, sign in ((a, 1), (b, -1), (c, -1)):
            assert sum(sign*(x-4*y) > 0 for x, y in zip(v, p)) == 2

    grid = [(x, y, -x-y) for x, y in product(range(-3, 4), repeat=2)]
    count = 0
    for a, b, c in permutations(grid, 3):
        if all(len(set(t)) == 3 for t in zip(a, b, c)):
            insert(a, b, c)
            count += 1
    # A frozen four-neighbor star that cannot be extended even by unrestricted orders.
    points = [(0, 0, 0), (3, -1, -2), (-2, 3, -1), (-1, -2, 3)]
    orders = [sorted(range(4), key=lambda x: points[x][j]) for j in range(3)]
    for slots in product(range(5), repeat=3):
        votes = [sum(o.index(i) < k for o, k in zip(orders, slots)) for i in range(4)]
        assert votes[0] < 2 or max(votes[1:]) >= 2
    # All partial incidence constraints on up to two neighbors are realized by
    # the prefix and suffix construction, including the all-in and all-out cases.
    for size in range(1, 7):
        full = (1 << size)-1
        chain = {(1 << i)-1 for i in range(size+1)}
        options = chain | {full ^ m for m in chain}
        for mask in range(full+1):
            if mask.bit_count() <= 2:
                assert len({m & mask for m in options}) == 1 << mask.bit_count()
        if size == 3:
            for u, v in product(range(8), repeat=2):
                assert any({u, v}.isdisjoint({1 << j, 7 ^ (1 << j)}) for j in range(3))
    # Among four anchors monotone in each order, read in the direction
    # increasing in at least two, no center beats precisely positions 0 and 2.
    for reverse in (False, True):
        for a, b, c in product(range(5), repeat=3):
            wins = {i for i in range(4)
                    if (i >= a)+(i >= b)+((3-i if reverse else i) >= c) >= 2}
            assert wins != {0, 2}
    print("Order checks:", count, "plane insertions, star obstruction, intervals, monotone anchors OK")


# Enumerate sphere triangulations by splitting a vertex along two spokes.
def embed(f):
    return {(i, j): k for a, b, c in f for i, j, k in ((a, b, c), (b, c, a), (c, a, b))}

def normalize(f):
    E = embed(f)

    def gen(x, y):
        ids = {x: 0, y: 1}
        stack = deque([(x, y)])
        seen = {(x, y)}
        data = []
        while stack:
            a, b = stack.popleft()
            c = E[a, b]
            data.append(ids.setdefault(c, len(ids)))
            for t in ((b, a), (c, b), (a, c)):
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
        return tuple(data)
    a = min((gen(x, y) for x, y in E))
    E = {(y, x): z for (x, y), z in E.items()}
    return min(a, min((gen(x, y) for x, y in E)))

def grow(f, n):
    E = embed(f)
    for i in range(n):
        a = next((b for a, b in E if a == i))
        r = [a]
        while E[i, r[-1]] != a:
            r.append(E[i, r[-1]])
        for p, q in combinations(range(len(r)), 2):
            V = {r[t] for t in range(p, q)}
            m = tuple(((n, a, E[i, a]) for a in V))
            b = tuple(((i, a, E[i, a]) for a in r if a not in V))
            yield (tuple((t for t in f if i not in t)) + m + b + ((i, r[p], n), (i, n, r[q])))

def alltri(N):
    f = ((0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2))
    Q = {normalize(f): f}
    for n in range(4, N + 1):
        yield (n, list(Q.values()))
        if n == N:
            break
        Q = {normalize(t): t for q in Q.values() for t in grow(q, n)}

def planar_search(n, f):
    E = sorted(((a, b) for a, b in embed(f) if a < b))
    m = len(E)
    if min((sum((i in e for e in E)) for i in range(n))) <= 3:
        return (0, 0, 0)
    full = (1 << (1 << m)) - 1
    # Each bit of a large integer denotes one orientation.
    bits = {}
    for i, (a, b) in enumerate(E):
        k = 1 << i
        bits[a, b] = u = ((1 << k) - 1) << k
        size = 2 * k
        while size < 1 << m:
            u |= u << size
            size *= 2
        bits[a, b] = u
        bits[b, a] = full ^ bits[a, b]
    hard = full
    for a, b in E:
        mask = 0
        for i in range(n):
            if (a, i) in bits and (i, b) in bits:
                mask |= bits[a, i] & bits[i, b] | bits[b, i] & bits[i, a]
        hard &= mask
    count = hard.bit_count()
    data = hard.to_bytes((1 << m) // 8, 'little')
    for offset in range(0, 1 << m, 4096):
        word = int.from_bytes(data[offset//8:offset//8+512], 'little')
        while word:
            x = (word & -word).bit_length() - 1 + offset
            word &= word - 1
            A = [(a, b) if x >> i & 1 else (b, a) for i, (a, b) in enumerate(E)]
            edges = set(A)
            used = set()
            order = []
            for a, b in A:
                for c in range(n):
                    if (b, c) in edges and (c, a) in edges:
                        for z in ((a, b), (b, c), (c, a)):
                            if z not in used:
                                order.append(z)
                                used.add(z)
            assert fas(n, order + [z for z in A if z not in used])
    return (1, 1 << m, count)

def fas(n, A):
    """Maintain the three transitive closures, reversing each arc in one order."""
    init = [1 << i for i in range(n)]
    val = [init[:] for i in range(3)]

    def visit(k):
        if k == len(A):
            return True
        x, y = A[k]
        for c in range(3 if k else 1):
            old = []
            for j in range(3):
                a, b = (x, y) if j != c else (y, x)
                if val[j][b] >> a & 1:
                    break
                r = val[j]
                for v in range(n):
                    if r[v] >> a & 1:
                        old.append((j, v, r[v]))
                        r[v] |= r[b]
            else:
                if visit(k + 1):
                    return True
            for j, v, t in old:
                val[j][v] = t
        return False
    return visit(0)


def check_planar():
    rows = []
    for n, maps in alltri(9):
        for f in maps:
            assert len(f) == 2*n-4 and len(embed(f)) == 6*n-12
        cases = [planar_search(n, f) for f in maps]
        rows.append((len(maps), sum(x for x, _, _ in cases), sum(z for _, _, z in cases)))
    print("Triangulations, minimum degree four, surviving orientations (n=4..9):", rows)
    assert [r[0] for r in rows] == [1, 1, 2, 5, 14, 50]
    assert [r[2] for r in rows] == [0, 0, 178, 760, 4968, 49466]


# Lazy separation.  Adding the reverse of the selected arcs must make the
# whole graph strongly connected. A failed test supplies a missed initial cut.
def solve(n, arcs):
    N = (1 << n) - 1
    out = [0] * n
    inc = [0] * n
    for i, (u, v) in enumerate(arcs):
        out[u] |= 1 << i
        inc[v] |= 1 << i
    cuts = {a for a, b in zip(inc + out, out + inc) if not b}
    q = len(cuts)
    if any((c.bit_count() < 3 for c in cuts)):
        return ('too small', 0, 0)

    def violating(col):
        forward = [0] * n
        backward = [0] * n
        for i, (u, v) in enumerate(arcs):
            forward[u] |= 1 << v
            backward[v] |= 1 << u
            if col >> i & 1:
                forward[v] |= 1 << u
                backward[u] |= 1 << v
        for j, f in enumerate((backward, forward)):
            visited = 1
            new = 1
            while new:
                nodes = 0
                for v in bits(new):
                    nodes |= f[v]
                new = nodes & ~visited
                visited |= new
            if visited != N:
                B = N ^ visited if j else visited
                return sum((1 << e for e, (u, v) in enumerate(arcs) if B >> u & 1 and (not B >> v & 1)))
        return None
    m = len(arcs)
    M = (1 << m) - 1
    costs = 0

    def branch(assign, avail):
        nonlocal costs
        costs += 1
        while True:
            prop = False
            best = None
            bound = m + 1
            for c in cuts:
                for j in range(3):
                    if c & assign[j]:
                        continue
                    e = avail & c
                    r = e.bit_count()
                    if r == 0:
                        return None
                    if r == 1:
                        prop = True
                        assign[j] |= e
                        avail ^= e
                    elif r < bound:
                        bound = r
                        best = (e, j)
            if not prop:
                break
        if best is None:
            assign[0] |= avail
            return assign
        e, j = best
        for x in bits(e):
            new = assign.copy()
            new[j] |= 1 << x
            ok = branch(new, avail ^ 1 << x)
            if ok is not None:
                return ok
        return None
    while True:
        first = min(cuts, key=lambda c: (c.bit_count(), c))
        if first.bit_count() == 3:
            assign = [1 << e for e in bits(first)]
            ans = branch(assign, M ^ first)
        else:
            ans = branch([0, 0, 0], M)
        if ans is None:
            return ('UNSAT', len(cuts) - q, costs)
        assert (ans[0] | ans[1] | ans[2]) == M and sum(map(int.bit_count, ans)) == m
        for c in ans:
            v = violating(c)
            if v is not None:
                if v.bit_count() < 3:
                    return ('too small', len(cuts) - q, costs)
                assert v not in cuts
                cuts.add(v)
                break
        else:
            return ('packed' if first.bit_count() == 3 else 'packed ≥3', len(cuts) - q, costs)

def snark(rng, blanusa=False):
    p = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
    if not blanusa:
        n = 12
        triples = p + [()]
        deg = [4] * n
    else:
        ed1 = [e for e in p if e not in ((0, 1), (2, 3))]
        ed2 = [(8 + u, 8 + v) for u, v in p if u not in (0, 1) and v not in (0, 1)]
        edges = ed1 + ed2 + [(0, 12), (1, 13), (2, 10), (3, 14)]
        n = 18
        assert len(edges) == 27 and all((sum((i in e for e in edges)) == 3 for i in range(n)))
        triples = rng.sample(edges, 22)
        deg = [4] * 12 + [3] * 6
        rng.shuffle(deg)
    free = [v for v, j in enumerate(deg) for _ in range(j - sum((v in t for t in triples)))]
    while True:
        rng.shuffle(free)
        nodes = iter(free)
        ts = [tuple(t) + tuple((next(nodes) for _ in range(3 - len(t)))) for t in triples]
        if all((len(set(t)) == 3 for t in ts)):
            break
    return (n + len(ts), [(u, n + j) for j, t in enumerate(ts) for u in t])

def schrijver(rng, d=2):
    h = 3 * d
    arcs = []
    for i in range(h):
        j = i - i % 3 + (i + 1) % 3
        arcs.extend([(j, i + h), (j + 2 * h, i + 3 * h), (i, i + 3 * h)])
    for x, y in [(0, 1), (2, 3), (0, 2), (1, 3)]:
        perm = list(range(h))
        rng.shuffle(perm)
        for i, j in enumerate(perm):
            if x == 0 and y == 1 and (j // 3 == i // 3 and i % 3 == (j + 1) % 3):
                continue
            if x == 2 and y == 3 and (j // 3 == i // 3 and i % 3 == (j + 1) % 3):
                continue
            if y - x == 2 or rng.randrange(2):
                arcs.append((i + x * h, j + y * h))
    return (4 * h, arcs)


def check_search():
    rng = Random(117)
    cases = [('Petersen', lambda: snark(rng), 5000),
             ('Petersen dot product', lambda: snark(rng, True), 5000),
             ('Sch2', lambda: schrijver(rng), 4506),
             ('Sch3', lambda: schrijver(rng, 3), 4694)]
    for case, generate, expected in cases:
        freq = Counter()
        for _ in range(5000):
            n, arcs = generate()
            status, _, _ = solve(n, arcs)
            assert status in ('packed', 'too small'), (n, arcs, status)
            freq[status] += 1
        print(case, "packed", freq['packed'], "rejected", freq['too small'])
        assert freq['packed'] == expected


def initial_cuts(n, arcs, support):
    """Keep the zero arcs in the shore test. Return active cut masks."""
    for shore in range(1, (1 << n)-1):
        inside = lambda u: (shore >> u) & 1
        if not any(inside(v) and not inside(u) for u, v in arcs):
            yield shore, sum(1 << j for j, (u, v) in enumerate(support)
                             if inside(u) and not inside(v))


def transship(n, arcs, demand):
    """Route signed demands on a forest. Callers check the resulting boundary."""
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(arcs):
        adj[a].append((b, i, 1))
        adj[b].append((a, i, -1))
    seen = set()
    value = [0]*len(arcs)
    components = []
    for root in range(n):
        if root in seen:
            continue
        part = [root]
        seen.add(root)
        parent = {}
        for u in part:
            for v, i, sign in adj[u]:
                if v not in seen:
                    seen.add(v)
                    part.append(v)
                    parent[v] = (u, i, -sign)
        components.append(sum(1 << v for v in part))
        for v in reversed(part[1:]):
            u, i, sign = parent[v]
            value[i] = demand[v]*sign
            demand[u] += demand[v]
    return components, value


def boundary(n, arcs, values):
    result = [0]*n
    for (u, v), y in zip(arcs, values):
        result[u] += y
        result[v] -= y
    return result


def check_residual():
    # Structural arcs first, active arcs second. Test Schrijver and all
    # single structural promotions, including two-component supports.
    zero, active = [], []
    for i in range(3):
        j = (i+1) % 3
        zero.extend([(i, i+3), (i+6, i+9), (i, i+6), (i+3, i+9)])
        active.extend([(j, i+3), (j+6, i+9), (i, i+9)])
    cases = Counter()
    for extra in [[]] + [[z] for z in zero]:
        support = active + extra
        cuts = list(initial_cuts(12, zero+active, support))
        assert len(cuts) == 127 and min(c.bit_count() for _, c in cuts) == 2
        b = boundary(12, support, [1]*len(support))
        q = [v//2 for v in b]
        odd = sum(1 << i for i, v in enumerate(b) if v & 1)
        comps, _ = transship(12, support, [0]*12)
        p = [(x, 1-sum(q[i] for i in bits(x))) for x, _ in cuts]
        bases = {s for s in subsets(odd, odd.bit_count()//2)
                 if all((s & x).bit_count() >= k for x, k in p)}
        check_exchange(bases)
        both = {s for s in bases if odd ^ s in bases}
        assert both
        for x in range(1 << odd.bit_count()):
            w = sum(1 << i for j, i in enumerate(bits(odd)) if x >> j & 1)
            assert any(abs(2*(s & w).bit_count()-w.bit_count()) <= 1 for s in both)
        balanced = [s for s in both if all(2*(s & c).bit_count() == (odd & c).bit_count()
                                          for c in comps)]
        packings = [m for m in range(1 << len(support))
                    if all(0 < c & m < c for _, c in cuts)]
        assert bool(packings) == bool(balanced) == bool(extra)
        for s in balanced:
            demand = [v + ((s >> i) & 1) for i, v in enumerate(q)]
            _, values = transship(12, support, demand.copy())
            assert boundary(12, support, values) == demand
            assert sum(1 << i for i, v in enumerate(values) if v >= 1) in packings
        cases[len(comps), odd.bit_count(), bool(packings)] += 1
    print("Schrijver and promotions (components, odd vertices, feasible):", dict(cases))

    # All arcs now have unit capacity. Attach a transitive K4 at s_0.
    original = zero + active
    old = (1 << len(original)) - 1
    peel = (1 << len(zero)) - 1
    original_cuts = {c for _, c in initial_cuts(12, original, original)}
    assert min(c.bit_count() for c in original_cuts) == 4
    assert min((c & peel).bit_count() for c in original_cuts) == 2
    arcs = original + list(combinations((0, 12, 13, 14), 2))
    peel |= 1 << (len(original)+2)
    word = (0, 0, 0, 1)*3 + (1, 0, 2)*3 + (1, 2, 0, 1, 1, 2)
    cuts = [c for _, c in initial_cuts(15, arcs, arcs)]
    assert len(cuts) == 472 and min(c.bit_count() for c in cuts) == 3
    assert all(1 <= (c & peel).bit_count() <= c.bit_count()-2 for c in cuts)
    assert all({word[i] for i in bits(c)} == {0, 1, 2} for c in cuts)
    assert original_cuts == {c for c in cuts if c & ~old == 0}
    print("Planar unit bad peel and successful alternative: 472 shores OK")


def matching(triples, repeat):
    """Assign each sink once, each source once plus its repeat bit."""
    n = max(max(t) for t in triples)+1
    copies = [u for u in range(n) for _ in range(1+((repeat >> u) & 1))]
    assert len(copies) == len(triples)
    owner = {}
    def augment(i, seen):
        for t, edge in enumerate(triples):
            if copies[i] in edge and t not in seen:
                seen.add(t)
                if t not in owner or augment(owner[t], seen):
                    owner[t] = i
                    return True
        return False
    for i in range(len(copies)):
        assert augment(i, set())
    return [copies[owner[t]] for t in range(len(triples))]


def check_cores():
    # Cyclic triples plus one extra sink per consecutive group of three.
    for r in range(1, 5):
        n = 3*r
        full = (1 << n)-1
        triples = [tuple((i+j) % n for j in range(3)) for i in range(n)]
        triples += [(i, i+1, i+2) for i in range(0, n, 3)]
        edge_masks = [sum(1 << v for v in t) for t in triples]
        p = {}
        for x in range(1, full):
            inside = sum(m & x == m for m in edge_masks)
            assert 4*x.bit_count() - 3*inside >= 4
            if inside >= x.bit_count():
                p[x] = 1 + inside - x.bit_count()
            for j in range(3):
                assert sum((x >> t[j]) & 1 for t in triples) > inside
        bases = {b for b in subsets(full, r)
                 if all((b & x).bit_count() >= bound for x, bound in p.items())}
        check_exchange(bases)
        for b in sorted(bases):
            rest = full ^ b
            both = {s for s in subsets(rest, r) if s in bases and rest ^ s in bases}
            if both and all(both & transversals(m) for m in pairings(rest)):
                break
        else:
            raise AssertionError("No robust first basis")
        chosen = matching(triples, b)
        residual = [(u, n+i) for i, t in enumerate(triples) for u in t if u != chosen[i]]
        size = n+len(triples)
        degrees = boundary(size, residual, [1]*len(residual))
        assert sum(d & 1 for d in degrees) == 2*r
        comps, _ = transship(size, residual, [0]*size)
        for s in both:
            if all(2*(s & c).bit_count() == (rest & c).bit_count() for c in comps):
                break
        else:
            raise AssertionError("No component balance")
        demand = [1+((s >> i) & 1) for i in range(n)] + [-1]*len(triples)
        _, flow = transship(size, residual, demand.copy())
        assert boundary(size, residual, flow) == demand
        for sign in (True, False):
            assigned = [(u, v) for (u, v), z in zip(residual, flow) if (z >= 1) == sign]
            assert sorted(v for u, v in assigned) == list(range(n, size))
            counts = Counter(u for u, v in assigned)
            assert all(1 <= counts[i] <= 2 for i in range(n))
            actual = sum(1 << u for u, c in counts.items() if c == 2)
            assert actual in both
        if r <= 2:
            count = 0
            for choice in product(*triples):
                freq = Counter(choice)
                if not all(1 <= freq[i] <= 2 for i in range(n)):
                    continue
                if all(1 <= sum((x >> i) & 1 for i in choice) - sum(m & x == m for m in edge_masks)
                       <= 4*x.bit_count() - 3*sum(m & x == m for m in edge_masks)-2
                       for x in range(1, full)):
                    count += 1
                    assert sum(freq[i] % 2 for i in range(n)) == 2*r
            assert count
        print("Cyclic core: rank", r, "bases", len(bases), "odd after peel", 2*r)


def check_lift():
    # Local block check for the height-two lift. Nonconstant port choices cost
    # at least two internally. A proper split not moving the ports costs three.
    for d in range(3, 10):
        k = d % 3
        ns = d + d//3
        triples = [(i, (i+1) % d, i if i < k else d+(i-k)//3) for i in range(d)]
        assert [sum(t.count(u) for t in triples) for u in range(ns)] == [
            3 if i < k or i >= d else 2 for i in range(ns)]
        for x in range(1, (1 << ns)-1):
            cost = sum(q if q < 3 else 0 for q in
                       (sum((x >> i) & 1 for i in t) for t in triples))
            assert cost >= (3 if x % (1 << d) in (0, (1 << d)-1) else 2)
    print("Local lift checks for 3 through 9 ports OK")


def check_flips():
    """Test the projection identity on all simple digraphs of order three."""
    edges = list(permutations(range(3), 2))
    cases = 0
    for a in range(1, 1 << len(edges)):
        arcs = [edges[i] for i in bits(a)]
        if any(c.bit_count() < 3 for _, c in initial_cuts(3, arcs, arcs)):
            continue
        cases += 1
        found = False
        for colors in product(range(3), repeat=len(arcs)):
            valid = True
            for x in range(1, 7):
                out = [i for i, (u, v) in enumerate(arcs) if x >> u & 1 and not x >> v & 1]
                inc = [i for i, (u, v) in enumerate(arcs) if x >> v & 1 and not x >> u & 1]
                assert len(out) + 2*len(inc) >= 3
                for j in range(3):
                    incoming = sum(colors[i] == j for i in out) + sum(colors[i] != j for i in inc)
                    lifted = sum(j == colors[i] for i in out)
                    lifted += sum(j in ((colors[i]+1) % 3, (colors[i]+2) % 3) for i in inc)
                    assert lifted == incoming
                    valid &= incoming > 0
            found |= valid
        assert found
    assert cases
    print("Strong-flip projection checks:", cases, "eligible order-three digraphs")


def check_crossing():
    """Test all reference directions on a star and a path."""
    edges = [(0, 1), (1, 2), (1, 3), (4, 5), (5, 6)]
    # Test a crossing-closed family of cuts separating two fixed terminals.
    family = [x for x in range(128) if x & 1 and not x & 4 and x & 16 and not x & 64]
    assert all((x & y) in family and (x | y) in family for x, y in product(family, repeat=2))
    for orient in product((0, 1), repeat=len(edges)):
        ref = [(v, u) if z else (u, v) for z, (u, v) in zip(orient, edges)]
        q = [b//2 for b in boundary(7, ref, [1]*len(ref))]
        p = {x: 1-sum((x >> v & 1) and not (x >> u & 1) for u, v in ref)
             -sum(q[i] for i in bits(x)) for x in family}
        odd = 0b1011111
        bases = {s for s in subsets(odd, 3) if all((s & x).bit_count() >= d for x, d in p.items())}
        check_exchange(bases)
        splits = [s for s in bases if odd ^ s in bases and (s & 15).bit_count() == 2]
        assert splits
        for s in splits:
            demand = [b + (s >> i & 1) for i, b in enumerate(q)]
            _, y = transship(7, ref, demand.copy())
            assert boundary(7, ref, y) == demand
            oriented = [(v, u) if d > 0 else (u, v) for (u, v), d in zip(ref, y)]
            for x in family:
                assert {(x >> u & 1, x >> v & 1) for u, v in oriented} >= {(1, 0), (0, 1)}
    print("Crossing-family orientation checks: 32 reference orientations OK")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rank_four_check()
    check_small_matroids()
    check_lift()
    check_flips()
    check_crossing()
    check_residual()
    check_cores()
    check_orders()
    check_planar()
    check_search()
    print("All checks passed")
