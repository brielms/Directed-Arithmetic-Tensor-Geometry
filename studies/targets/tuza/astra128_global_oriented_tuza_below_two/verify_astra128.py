"""Astra 128. Exact checks. Basic encodings and witness data adapted from Astra 127."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from random import Random

def tri(a, b, c):
    return frozenset(((a, b), (b, c), (c, a)))


def parse(words):
    return tuple(tri(*map(int, w)) for w in words.split())


def union(rows):
    return frozenset().union(*rows)


def vertices(arcs):
    return sorted({x for e in arcs for x in e})


def oriented(arcs):
    return all((y, x) not in arcs for x, y in arcs)


def clique(arcs, k):
    return any(all((x, y) in arcs or (y, x) in arcs for x, y in combinations(s, 2))
               for s in combinations(vertices(arcs), k))


def i52(arcs):
    return any(all(sum((x, y) in arcs for y in s) == 2 for x in s)
               for s in combinations(vertices(arcs), 5))


def triangles(arcs):
    return tuple(t for a, b, c in combinations(vertices(arcs), 3)
                 for t in (tri(a, b, c), tri(a, c, b)) if t <= arcs)


def steps(n, ds):
    return frozenset((x, (x + d) % n) for x in range(n) for d in ds)


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


class System:
    """Exact row-set DP. Coverage and independence use separate recurrences."""
    def __init__(self, rows):
        self.rows = tuple(rows)
        self.full = (1 << len(rows)) - 1
        assert len(set(rows)) == len(rows) and oriented(union(rows))
        books = defaultdict(int)
        for i, row in enumerate(rows):
            for e in row:
                books[e] |= 1 << i
        self.books = dict(books)
        self.cols = [tuple(books[e] for e in r) for r in rows]
        self.nbr = [a | b | c for a, b, c in self.cols]

        for i, (a, b, c) in enumerate(self.cols):
            assert a & b == b & c == c & a == 1 << i
            for col in (a, b, c):
                for j in bits(col ^ (1 << i)):
                    assert self.nbr[i] & self.nbr[j] == col

    def table(self):
        n = 1 << len(self.rows)
        nu, tau, opt = [0]*n, [0]*n, [()] * n
        opt[0] = (0,)
        for s in range(1, n):
            bit = s & -s
            i = bit.bit_length() - 1
            rest, skip = s & ~self.nbr[i], s ^ bit
            a, b, c = self.cols[i]
            tau[s] = 1 + min(tau[s & ~a], tau[s & ~b], tau[s & ~c])
            take = 1 + nu[rest]
            nu[s] = max(take, nu[skip])
            opt[s] = ((tuple(bit | m for m in opt[rest]) if take >= nu[skip] else ())
                      + (opt[skip] if take <= nu[skip] else ()))
        return nu, tau, opt

    def private(self, s, m):
        groups = {i: 0 for i in bits(m)}
        for r in bits(s ^ m):
            h = self.nbr[r] & m
            assert h
            if h.bit_count() == 1:
                groups[h.bit_length() - 1] |= 1 << r
        return groups


    def structural(self, s, pack, profile=False):
        active = heavy = anchored = 0
        private, others = {}, []
        for j in bits(s ^ pack):
            c = self.nbr[j] & pack
            assert c
            if c & (c - 1):
                others.append((j, c))
            else:
                private[c] = private.get(c, 0) | 1 << j
        for bit, p in private.items():
            active |= bit
            if p & (p - 1):
                heavy |= bit
            a, b, c = self.cols[bit.bit_length() - 1]
            col = a if p & a else b if p & b else c
            assert p & ~col == 0
            anchored |= col
        distinct, f = {}, defaultdict(set)
        for j, c in others:
            if anchored >> j & 1:
                continue
            size = c.bit_count()
            assert 2 <= size <= 3
            if c & ~active == 0:
                assert (c & ~heavy).bit_count() >= 2
            if size == 2 and c & heavy and c & ~active:
                k = (c & ~active).bit_length() - 1
                label = self.rows[k] & self.rows[j]
                assert distinct.setdefault(k, label) == label
            if profile and (c & ~active).bit_count() == 1:
                k = (c & ~active).bit_length() - 1
                f[k].update(self.rows[k] & self.rows[j])
        if profile:
            return active.bit_count(), tuple(sorted(len(f[k]) for k in bits(pack & ~active)))

    def fractional(self, q, opt):
        m = max(opt, key=lambda p: sum(q[i] for i in bits(p)))
        loads = {e: sum(q[i] for i in bits(b)) for e, b in self.books.items()}
        assert min(q, default=0) >= 0 and max(loads.values(), default=0) <= 1
        p = self.private(self.full, m)
        z = sum(q[i] for i in bits(self.full ^ m) if (self.nbr[i] & m).bit_count() == 3)
        h = sum(v.bit_count() >= 2 for v in p.values())
        n = m.bit_count()
        u = sum(1 - loads[e] for i in bits(m) for e in self.rows[i])
        a = sum(q[j] for v in p.values() for j in bits(v))
        b = sum(q[i] for i in bits(m))
        d = max(2, max((c.bit_count() for c in self.books.values()), default=0))
        extra = 2 * sum(q) - 3*n
        assert extra == a - b - z - u
        assert extra <= Q(d - 2, d)*h - z
        assert extra <= n - 2*h + z
        assert (3*d - 2)*sum(q) <= (5*d - 4)*n

    def pivots(self, size=None):
        for v in vertices(self.books):
            edges = {}
            for i, r in enumerate(self.rows):
                if any(a == v for a, _ in r):
                    x = next(e for e in r if e[0] == v)
                    y = next(e for e in r if e[1] == v)
                    edges[x, y] = i
            adj = defaultdict(list)
            for a, b in edges:
                adj[a].append(b)
            mate = {}

            def aug(x, seen):
                for y in adj[x]:
                    if y in seen:
                        continue
                    seen.add(y)
                    if y not in mate or aug(mate[y], seen):
                        mate[y] = x
                        return True
                return False

            for a in adj:
                aug(a, set())
            left, right = set(adj) - set(mate.values()), set()
            todo = list(left)
            while todo:
                for y in adj[todo.pop()]:
                    right.add(y)
                    if mate[y] not in left:
                        left.add(mate[y])
                        todo.append(mate[y])
            cover = (set(adj) - left) | right
            labels = {next(e for e in self.rows[edges[x, y]] if v not in e)
                      for y, x in mate.items()}
            assert len(cover) == len(labels) == len(mate)
            assert all(self.rows[i] & cover for i in edges.values())
            paired_link(self, v, edges)
            rest = sum(1 << i for i, t in enumerate(self.rows)
                       if not t & labels and not any(v in e for e in t))
            assert all(not (self.nbr[edges[x, y]] & rest) for y, x in mate.items())
            if size:
                nu, tau = size
                assert nu[-1] >= len(mate) + nu[rest]
                assert tau[-1] <= 2*len(mate) + tau[rest]
            for t in self.rows:
                if all(v not in e for e in t):
                    assert sum((b, v) in self.books and (v, a) in self.books
                               for a, b in t) <= 1


def paired_link(f, v, edges):
    # Integral link flow, two copies of each vertex and unit edge capacities.
    left = {x for x, _ in edges}
    right = {y for _, y in edges}
    flow = set()
    while True:
        degree = Counter(x for e in flow for x in e)
        parent = {x: None for x in left if degree[x] < 2}
        children = defaultdict(list)
        for x, y in edges:
            if (x, y) in flow:
                children[y].append(x)
            else:
                children[x].append(y)
        todo = list(parent)
        for x in todo:
            for y in children[x]:
                if y not in parent:
                    parent[y] = x
                    todo.append(y)
        end = next((y for y in right if y in parent and degree[y] < 2), None)
        if end is None:
            cut = 2*(len(left-set(parent)) + len(right & set(parent)))
            cut += sum(x in parent and y not in parent for x, y in edges)
            assert cut == len(flow)
            break
        while parent[end] is not None:
            x = parent[end]
            e = (x, end) if x in left else (end, x)
            flow.symmetric_difference_update([e])
            end = x
    by_vertex = defaultdict(list)
    for e in flow:
        for x in e:
            by_vertex[x].append(e)
    color = {}
    for e in flow:
        if e in color:
            continue
        color[e] = 0
        todo = [e]
        for a in todo:
            for x in a:
                for b in by_vertex[x]:
                    if a != b:
                        if b not in color:
                            color[b] = 1-color[a]
                            todo.append(b)
                        assert color[b] != color[a]
    drops = []
    for side in (0, 1):
        first = {e for e in flow if color[e] == side}
        second = flow - first
        mate = {y: x for x, y in second}
        left_seen = left - set(mate.values())
        right_seen = set()
        todo = list(left_seen)
        adj = defaultdict(list)
        for x, y in edges.keys() - first:
            adj[x].append(y)
        for x in todo:
            for y in adj[x]:
                right_seen.add(y)
                assert y in mate
                if mate[y] not in left_seen:
                    left_seen.add(mate[y])
                    todo.append(mate[y])
        cover = (left-left_seen) | right_seen
        assert len(cover) == len(second)
        assert all(x in cover or y in cover for x, y in edges.keys() - first)
        kill = 0
        for e in first:
            kill |= f.nbr[edges[e]]
        drops.append(kill)
    assert all(any(v in e for e in f.rows[i]) for i in bits(drops[0] & drops[1]))


def lp(fam, cap=None):
    """Exact primal simplex with Bland ties. Check both certificates."""
    n = len(fam.rows)
    constraints = [(b, Q(1)) for b in fam.books.values()]
    if cap is not None:
        constraints += [(1 << i, cap) for i in range(n)]
    m = len(constraints)
    basis = list(range(n, n + m))
    tab = [[Q(b >> j & 1) for j in range(n)]
           + [Q(int(i == k)) for k in range(m)] + [rhs]
           for i, (b, rhs) in enumerate(constraints)]
    obj = [Q(-1)]*n + [Q(0)]*(m + 1)
    while any(x < 0 for x in obj[:-1]):
        j = next(k for k, x in enumerate(obj[:-1]) if x < 0)
        i = min((a for a in range(m) if tab[a][j] > 0),
                key=lambda a: (tab[a][-1] * Q(1, tab[a][j]), basis[a]))
        basis[i] = j
        inv = Q(1, tab[i][j])
        tab[i] = [x*inv for x in tab[i]]
        for k, row in enumerate(tab + [obj]):
            if k != i and row[j]:
                factor = row[j]
                row[:] = [x - factor*y for x, y in zip(row, tab[i])]
    y = [Q(0)] * (n + m)
    for k, row in zip(basis, tab):
        y[k] = row[-1]
    y = y[:n]
    x = dict(zip(fam.books, obj[n:n + len(fam.books)]))
    z = obj[n + len(fam.books):-1] if cap else [Q(0)]*n
    assert all(a >= 0 for a in y + list(x.values()) + z)
    assert all(sum(y[i] for i in bits(b)) <= 1 for b in fam.books.values())
    assert all(sum(x[e] for e in r) + z[i] >= 1 for i, r in enumerate(fam.rows))
    assert sum(y) == sum(x.values()) + (cap or 0)*sum(z) == obj[-1]
    if cap:
        assert all(v <= cap for v in y)
    return y, x, z


PROFILES = list(combinations_with_replacement((1, 2, 3), 3))
W = dict(zip(PROFILES, (Q(1), Q(1, 2), Q(1, 3), Q(2, 5), Q(153, 500),
                       Q(431, 1625), Q(17, 50), Q(1049, 3750),
                       Q(44019, 178750), Q(617603, 2770625))))
JOINT = {(2, 2): Q(11, 120), (2, 3): Q(13, 180), (3, 3): Q(71, 1260)}


def lower(k, inds):
    return tuple(sorted(x - (i in inds) for i, x in enumerate(k)))


def charge(k):
    js = [j for j in k if j > 1]
    c = sum((Q(1, 2) - Q(3, 5*(j+2))) * Q(1, j) for j in js)
    c += sum(JOINT[p]*Q(1, 5) for p in combinations(js, 2))
    if len(js) == 2:
        c += Q(1, 6) + sum(Q(3, 10*(j+2)) - Q(7, 50)*(j-1)*JOINT[j, 3] for j in js)
    return c


def cap_table():
    gains = defaultdict(list)
    for k, w in W.items():
        d = sum(k) - 3
        delta = {i: W[lower(k, [i])] - w for i, j in enumerate(k) if j > 1}
        for i, x in delta.items():
            assert x >= 0
            gains[k[i]].append((d, x))
        for b in range(8):
            s = set(bits(b))
            if s <= delta.keys():
                assert W[lower(k, s)] >= w + sum(delta[i] for i in s), (k, s)
        value = (1+d)*w - sum((k[i]-1)*(d+1-k[i])*x for i, x in delta.items())
        assert value <= 1, (k, value)
        if k[1] > 1:
            assert 25*charge(k) <= 49*w, (k, charge(k), w)
        print('cap', k, w, value, charge(k) if k[1] > 1 else 'peel')
    for group in gains.values():
        for (d, x), (e, y) in combinations(group, 2):
            assert (d-e)*(x-y) <= 0, (d, e, x, y)
    for k, l in product((2, 3), repeat=2):
        table = [0]*4
        for x, y, z, *u in permutations(range(k+l+1)):
            if x < y < z and all(t < x or t > y for t in u[:k-1]) and all(
                    t < y or t > z for t in u[k-1:]):
                table[2*(u[0] > y) + (u[k-1] > z)] += 1
        total = sum(table)
        assert Q(total, factorial(k+l+1)) == JOINT[min(k, l), max(k, l)]
        for a, b in product((-1, 0, 1), repeat=2):
            remain = sum(v for i, v in enumerate(table)
                         if a in (-1, i >> 1) and b in (-1, i & 1))
            loss = (0, 44, 26)[a+1] + (0, 26, 44)[b+1]
            assert 100*remain <= (100-loss)*total, (k, l, a, b, table)
        print('joint', k, l, table)
    for k in (2, 3):
        for h in range(k+1):
            for a in range(h+1):
                count = sum(x < y and all(t < x for t in u[:a])
                            and all(t > y for t in u[a:h])
                            and all(t < x or t > y for t in u[h:])
                            for x, y, *u in permutations(range(k+2)))
                p = Q(count, factorial(k+2))
                assert p == Q(factorial(a)*factorial(h-a), factorial(h+1)*(k+2))
                if h >= 2:
                    slack = Q(3, 5)*(p - Q(2-h, 2*(k+2))) + (Q(1, 60) if h == 2 else 0)
                    assert slack >= h*Q(7, 50)*(k-1)*JOINT[k, 3]


def local_weights(f, n=None, t=None):
    deg = {e: b.bit_count() for e, b in f.books.items()}
    if max(deg.values(), default=0) > 3:
        return
    profiles = [tuple(sorted(deg[e] for e in r)) for r in f.rows]
    weight = sum(W[k] for k in profiles)
    if n is not None:
        assert weight <= n and 25*t <= 49*n
    if all(k[1] > 1 for k in profiles) and t is not None:
        assert t <= sum(charge(k) for k in profiles)
    total = 0
    for cut in f.nbr:
        rem = 0
        for i in bits(f.full ^ cut):
            assert all((c & cut).bit_count() <= 1 for c in f.cols[i])
            rem += W[tuple(sorted((c & ~cut).bit_count() for c in f.cols[i]))]
        total += 1 + rem - weight
    assert total >= 0


def paired(f, nu, tau):
    """Optimize the two edge-disjoint matchings for every local link mask."""
    for v in vertices(f.books):
        link = sum(1 << i for i, t in enumerate(f.rows) if any(x == v for x, _ in t))
        absent = f.full ^ link
        matchings = []
        sub = link
        while True:
            if nu[sub] == sub.bit_count():
                matchings.append(sub)
            if sub == 0:
                break
            sub = (sub - 1) & link
        results = {}
        for s in range(f.full+1):
            z = s & link
            if z not in results:
                a = max((p for p in matchings if p & ~z == 0),
                        key=lambda p: p.bit_count()+nu[z ^ p])
                b = next(p for p in matchings if not p & ~(z ^ a)
                         and p.bit_count() == nu[z ^ a])
                assert tau[z ^ a] == b.bit_count() and tau[z ^ b] == a.bit_count()
                masks = []
                for m in (a, b):
                    keep = absent
                    for i in bits(m):
                        keep &= ~f.nbr[i]
                    masks.append(keep)
                assert masks[0] | masks[1] == absent
                results[z] = a.bit_count(), b.bit_count(), *masks
            p, q, u, w = results[z]
            c, d = s & u, s & w
            assert nu[s] >= max(p+nu[c], q+nu[d])
            assert tau[s] <= p+q+min(tau[c], tau[d])
            assert 2*(2*nu[s]-tau[s]) >= 2*(nu[c]+nu[d])-tau[c]-tau[d]


def representatives():
    reps = [frozenset()]
    for j in range(7):
        new = {}
        for g in reps:
            for w in range(1 << j):
                h = g | frozenset((x, j) if w >> x & 1 else (j, x) for x in range(j))
                groups = defaultdict(list)
                for x in range(j + 1):
                    groups[sum(u == x for u, _ in h)].append(x)

                def code(order):
                    return sum(1 << k for k, e in enumerate(combinations(sum(order, ()), 2))
                               if e in h)

                p = product(*(permutations(groups[d]) for d in sorted(groups)))
                new.setdefault(min(map(code, p)), h)
        reps = list(new.values())
        assert len(reps) == (1, 1, 2, 4, 12, 56, 456)[j]
        yield j + 1, reps


def exhaustive():
    scale = 1
    for v in W.values():
        scale *= v.denominator
    weights = {k: int(w*scale) for k, w in W.items()}
    for n, reps in representatives():
        totals = defaultdict(Counter)
        for g in reps:
            reg = n == 7 and all(sum(u == v for u, _ in g) == 3 for v in range(n))
            st = totals['regular' if reg else 'other']
            st['types'] += 1
            f = System(triangles(g))
            nu, tau, opt = f.table()
            paired(f, nu, tau)
            for s, packs in enumerate(opt):
                st['masks'] += 1
                st['maxima'] += len(packs)
                if s:
                    assert tau[s] < 2*nu[s]
                    st['peak'] = max(st['peak'], Q(tau[s], nu[s]))
                for m in packs:
                    f.structural(s, m)
                profiles = [tuple(sorted((b & s).bit_count() for b in f.cols[i])) for i in bits(s)]
                loads = sorted(sum(k)-3 for k in profiles)
                assert all((2*nu[s]-tau[s])*(1 << r)*comb(r+3, 3) >= i+1
                           for i, r in enumerate(loads))
                if all(k[2] <= 3 for k in profiles):
                    assert sum(weights[k] for k in profiles) <= nu[s]*scale
                    assert 25*tau[s] <= 49*nu[s]
                    if profiles and all(k == (3, 3, 3) for k in profiles):
                        assert 50*tau[s] <= 93*nu[s]
            q, _, _ = lp(f)
            f.fractional(q, opt[-1])
            if nu[-1]:
                st['LPpeak'] = max(st['LPpeak'], sum(q)*Q(1, nu[-1]))
            f.pivots((nu, tau))
            local_weights(f, nu[-1], tau[-1])
            tournament_check(g, n, nu[-1], tau[-1])
        print('census', n, dict(totals))
        if n == 7:
            assert sum(s['masks'] for s in totals.values()) == 606999


def ordered(g, n):
    inc = [sum(1 << j for j in range(n) if (j, i) in g) for i in range(n)]

    @cache
    def solve(s):
        if not s:
            return 0, ()
        return min(((inc[i] & s).bit_count() + d, (i,) + tail)
                   for i in bits(s) for d, tail in (solve(s ^ (1 << i)),))

    b, order = solve((1 << n) - 1)
    pos = {v: i for i, v in enumerate(order)}
    h = frozenset((pos[i], pos[j]) for i, j in g)
    back = {(j, i) for j, i in h if j > i}
    assert len(back) == b
    for i in range(n):
        for j in range(i+1, n):
            assert 2*sum((x, i) in h for x in range(i+1, j+1)) <= j-i
            assert 2*sum((j, x) in h for x in range(i, j)) <= j-i
            if (j, i) in back:
                assert any((i, k) in h and (k, j) in h for k in range(i+1, j))
    return h, back


def partition(back, n, threshold, L, rng):
    # Intervals here are inclusive. Density witnesses include their endpoints.
    intervals = []
    witness = {}
    for s in range(n, 1, -1):
        for a in range(n-s+1):
            sub = [(j, i) for j, i in back if a <= i < j < a+s]
            if len(sub) >= threshold*s*s:
                intervals.append((a, s))
                for e in sub:
                    witness.setdefault(e, (a, s))
    cores = []
    for a, s in intervals:
        if all(a-L*s >= b+(L+1)*t or b-L*t >= a+(L+1)*s for b, t in cores):
            cores.append((a, s))
    assert threshold * sum(s*s for _, s in cores) <= len(back)
    for a, s in set(witness.values()):
        assert any(t >= s and b-4*L*t <= a and a+s <= b+(1+4*L)*t for b, t in cores)
        bound = Q(0)
        for b, t in cores:
            if t < s:
                continue
            cut = sum(b-r < a+s and a < b+t+r and not (b-r <= a and a+s <= b+t+r)
                      for r in range(4*L*t, 5*L*t+1))
            assert cut <= 2*s
            bound += Q(cut, L*t+1)
        assert bound <= Q(52, L)
    owner = list(range(n))
    for a, s in reversed(cores):
        r = rng.randint(4*L*s, 5*L*s)
        for i in range(max(0, a-r), min(n, a+s+r)):
            owner[i] = n+a
    block = [0]
    for i in range(1, n):
        block.append(block[-1] + int(owner[i-1] != owner[i]))
    sizes = Counter(block)
    assert threshold*sum(x*x for x in sizes.values() if x > 1) <= 121*L*L*len(back)
    return block, set(witness)


def cross_test(h, back, block, delta, alpha, fine=False):
    sizes = Counter(block)
    dist = lambda e: e[0]-e[1]
    cross = {e for e in back if block[e[0]] != block[e[1]]}
    load = Counter()
    used, failed = set(), Counter()
    busy, allowed = set(), set()
    for j, i in sorted(cross, key=lambda e: (dist(e), e)):
        width = j-i
        if width*delta < max(sizes[block[i]], sizes[block[j]]):
            continue
        a = sum((x, i) in back for x in range(i+1, j+1))
        b = sum((j, x) in back for x in range(i, j))
        allowed.add((j, i))
        if min(a, b) >= delta*width:
            busy.add((j, i))
            continue
        key = (i, 0) if b < delta*width else (j, 1)
        d = a if key == (i, 0) else b
        if fine:
            assert sum(load[k] for k in range(i+1, j)) <= 16*alpha*width*width
            assert sum(load[k] >= delta*width for k in range(i+1, j)) <= delta*width
        for k in range(i+1, j):
            if block[k] in (block[i], block[j]) or load[k] >= delta*width:
                continue
            r = tri(i, k, j)
            if r <= h and not r & used:
                assert all(block[x] != block[y] for x, y in r)
                used.update(r)
                load[k] += 1
                break
        else:
            if fine:
                assert width-1 <= 2*d-2-failed[key]+13*delta*width
                assert 3*d >= width and failed[key]+1 <= 13*delta*width
            failed[key] += 1
    assert len(used) == 3*(len(allowed)-len(busy)-sum(failed.values()))
    if fine:
        assert sum(failed.values()) <= 78*delta*len(back)
    return len(used) // 3


def tournament_check(g, n, nu=None, tau=None):
    h, back = ordered(g, n)
    if nu is not None:
        assert nu <= len(back) <= 3*tau
    rng = Random(128+n)
    block, dense = partition(back, n, Q(1, 7), 2, rng)
    for e in back - dense:
        j, i = e
        assert all(7*sum(a <= y < x <= b for x, y in back) < (b-a+1)**2
                   for a in range(i+1) for b in range(j, n))
    cross_test(h, back, block, Q(1, 3), Q(1, 7))
    cross_test(h, back, list(range(n)), Q(1, 3), Q(1, 7))
    return len(back)


def constants():
    # Capped-matching and padding inequalities are tested without constructing towers.
    p, delta, seed = Q(1, 1000), Q(1, 10**24), Q(1, 10**32)
    r = 1-p
    assert r**5000 < Q(7, 1000) and seed <= delta*r**10000
    assert (1-p*delta)**10 * (1+delta) >= 1
    assert p*(1-3*p)*Q(993, 1000) > Q(99, 100)*(p+Q(18, 10**12))
    assert Q(9, 5)*Q(100, 99)**2 <= Q(37, 20)
    L, d, ratio = 10**6, Q(1, 10**6), Q(1, 10**32)
    assert max(Q(52, L), 78*d, 3025*L*L*ratio*10**12,
               108*26*ratio*10**12) <= Q(1, 10000)
    assert ratio*16 <= d*d and 2**23 >= 6*10**6
    assert Q(37, 20) + 6*Q(2, 1000) < Q(15, 8)
    prob = (0, 12, 18, 21, 24, 30)
    for i, j, k in product(range(6), repeat=3):
        # Buckets ((i-1),i] in ninths, with 0 a singleton.
        if sum(max(a-1, 0) for a in (i, j, k)) < 9 <= i+j+k:
            assert prob[i]+prob[j]+prob[k] <= 72
    for a, b in ((4, 0), (3, 1), (2, 2)):
        assert a+b+5 == 9 and 3*b <= 9


def nibble_check(f, y):
    p = Q(1, 1000)
    r = 1-p
    delta = max(y, default=Q(0))
    books = f.books
    # Conditional expected load and second moment, by the exact product formula.
    def survival(cols):
        factor = r**len(cols)
        logs = Counter(i for e in cols for i in bits(books[e]))
        for i, c in logs.items():
            if c >= 2:
                factor *= Q(1, (1-p*y[i])**(c-1))
        return factor

    for e, b in books.items():
        live = [i for i in bits(b) if y[i]]
        load = sum(y[i] for i in live)
        mean = sum(y[i]*survival(f.rows[i]) for i in live)*Q(1, r**3)
        sq = sum(y[i]*y[j]*survival(f.rows[i] | f.rows[j])
                 for i, j in product(live, repeat=2))*Q(1, r**5)
        assert load <= mean <= (1+delta)*load
        assert 0 <= sq - mean**2 <= 3*delta*load
    if len(f.rows) <= 10:
        # Independently sum proposal events for one set of up to five columns.
        cols = set(sorted(books)[:5])
        pads = Q(1)
        for e in cols:
            prob = Q(1)
            for i in bits(books[e]):
                prob *= 1-p*y[i]
            pads *= Q(r, prob)
        total = 0
        for s in range(f.full+1):
            if any(cols & f.rows[i] for i in bits(s)):
                continue
            mass = Q(1)
            for i, q in enumerate(y):
                mass *= p*q if s >> i & 1 else 1-p*q
            total += mass
        assert total*pads == survival(cols)


def overlap_test(f, nu, tau, opt, cap):
    # Pilot caps expose more dual patterns than the theorem's tiny cap.
    y, x, z = lp(f, cap)
    e = sum(1 << i for i, q in enumerate(z) if q > Q(1, 100))
    g = f.full ^ e
    mass, cost = sum(y), sum(x.values())
    assert cap*e.bit_count() <= 100*mass
    assert all(100*sum(x[a] for a in f.rows[i]) >= 99 for i in bits(g))
    assert 11*tau[g] <= 20*cost
    for pack in opt[e]:
        killed = 0
        for i in bits(pack):
            killed |= f.nbr[i]
        loss = sum(y[i] for i in bits(killed))
        residual = f.full ^ killed
        h = sum((f.nbr[i] & e).bit_count()-1 for i in bits(pack))
        assert h <= 3*e.bit_count()
        assert nu[-1] >= nu[e] + nu[residual]
        # At pilot caps the rounding premise must be verified directly.
        if 100*nu[residual] >= 99*(mass-loss) and 20*(mass-loss) >= 19*cost:
            assert 20*(tau[-1]-tau[e]) <= 39*(nu[-1]-nu[e])
    return y


def marked(f, order):
    deg = {e: c.bit_count() for e, c in f.books.items()}
    if any(d > 3 for d in deg.values()):
        return
    if any(sum(deg[e] == 1 for e in t) >= 2 for t in f.rows):
        return
    pos = {x: i for i, x in enumerate(order)}
    back = {e for e, d in deg.items() if d > 1 and pos[e[0]] > pos[e[1]]}
    marks = set(back)
    requests = []
    for t in f.rows:
        if len(t & back) == 1:
            marks -= t
        elif not t & back:
            requests.append(t)
            assert sum(deg[e] == 1 for e in t) == 1
    edges = [t & marks for t in f.rows if len(t & marks) == 2]
    graph = {e: set() for e in marks}
    for x, y in edges:
        graph[x].add(y)
        graph[y].add(x)
    assert all(len(v) <= 3 for v in graph.values())
    assert all(not graph[x] & graph[y] for x, y in edges)
    removed = set()
    todo = set(marks)
    while todo:
        if max(len(graph[x] & todo) for x in todo) >= 3:
            todo.remove(next(x for x in todo if len(graph[x] & todo) >= 3))
        else:
            x = min(todo, key=lambda a: len(graph[a] & todo))
            removed.add(x)
            todo -= graph[x] | {x}
    assert 5*len(removed) >= 3*len(marks)-len(edges)
    cover = back - removed
    mixed = {t for t in f.rows if any(deg[e] == 1 for e in t)}
    users = Counter(e for t in mixed for e in t if deg[e] >= 2)
    req = {t: set() for t in requests}
    for t, u in combinations(requests, 2):
        if any(users[e] == 2 for e in t & u):
            req[t].add(u)
            req[u].add(t)
    assert all(len(v) <= 2 for v in req.values())
    assert all(not req[t] & req[u] for t in req for u in req[t])
    todo = set(req)
    saved = 0
    while todo:
        t = min(todo, key=lambda x: len(req[x] & todo))
        todo.remove(t)
        if req[t] & todo:
            u = next(iter(req[t] & todo))
            todo.remove(u)
            cover.update(t & u)
            saved += 1
        else:
            cover.add(next(e for e in t if deg[e] == 1))
    assert 5*saved >= sum(map(len, req.values()))
    assert all(t & cover for t in f.rows)


def small_case(name, rows, pair, profiles=None):
    f = System(rows)
    nu, tau, opt = f.table()
    assert (nu[-1], tau[-1]) == pair
    freq = Counter(f.structural(f.full, m, True) for m in opt[-1])
    if profiles is not None:
        assert freq == profiles
    local_weights(f, *pair)
    f.pivots((nu, tau))
    y, _, _ = lp(f)
    f.fractional(y, opt[-1])
    capped = overlap_test(f, nu, tau, opt, Q(1, 4))
    overlap_test(f, nu, tau, opt, Q(1, 10**32))
    nibble_check(f, capped)
    for order in permutations(vertices(f.books)) if len(vertices(f.books)) <= 7 else (vertices(f.books),):
        marked(f, order)
    print(name, pair, 'LP', sum(y), 'profiles', sorted(freq.items()))


def blow(g, k):
    return frozenset((k*a+i, k*b+j) for a, b in g for i in range(k) for j in range(k))


def large_case(rows, rng):
    f = System(rows)
    f.pivots()
    local_weights(f)
    for _ in range(4):
        order = vertices(f.books)
        rng.shuffle(order)
        marked(f, order)
    # This is a lower and upper certificate, without asserting optimality.
    used, count = set(), 0
    for t in sorted(rows, key=lambda r: sum(f.books[e].bit_count() for e in r)):
        if not used & t:
            used.update(t)
            count += 1
    assert len(used) == 3*count and all(used & t for t in rows)
    assert count <= len(f.books) // 3


def witnesses(rng):
    c7 = triangles(steps(7, (1, -2)))
    i5 = triangles(steps(5, (1, 2)))
    eight = parse('012 013 124 205 136 246 056 367 467 567')
    nine = parse('012 013 124 205 053 136 174 265 534 618 745 658')
    assert not clique(union(c7), 4) and not clique(union(nine), 4)
    assert not i52(union(eight)) and set(triangles(union(eight))) == set(eight)
    assert set(triangles(union(nine))) - set(nine) == set(parse('134 365 245 126'))
    small_case('I52', i5, (2, 3))
    small_case('C7', c7, (3, 4), {(2, (2,)): 7})
    small_case('eight', eight, (4, 5), {(3, (3,)): 1, (3, (2,)): 12, (2, (2, 2)): 3})
    small_case('nine', nine, (5, 6), {(4, (3,)): 4, (3, (1, 2)): 12, (3, (2, 2)): 8})
    small_case('completion on support', triangles(union(nine)), (6, 6), {(0, (0,)*6): 4})
    for k in (5, 7, 9, 15):
        rim = tuple(tri(i, (i+1) % k, (i+2) % k) for i in range(k))
        outer = tuple(tri(i, (i+1) % k, i+k) for i in range(k))
        assert set(triangles(union(rim + outer))) == set(rim + outer)
        assert len(union(outer)) == 3*k and all(t & steps(k, (1,)) for t in outer + rim)
        large_case(rim+outer, rng)
    for k in (3, 31, 257):
        book = tuple(tri(0, 1, i+2) for i in range(k))
        assert all((0, 1) in t for t in book)
        large_case(book, rng)
        outside = tuple(tri(1, i+2, i+2+k) for i in range(k))
        assert len(union(outside)) == 3*k
        assert all((1, i+2) in book[i] & outside[i] for i in range(k))
        large_case(book + outside, rng)
    for k in (4, 13, 31):
        rows = tuple(tri(0, i+1, k+j+1) for i, j in product(range(k), repeat=2))
        assert len(union(rows[::k+1])) == 3*k
        assert all(any(x == 0 for x, _ in t) for t in rows)
        large_case(rows, rng)
    for g in (steps(5, (1, 2)), steps(7, (1, -2)), steps(7, (1, 2, 4)),
              steps(11, (1, 3, 4, 5, 9)), steps(3, (1,))):
        for k in (1, 2, 3, 4):
            rows = triangles(blow(g, k))
            assert len(rows) == len(triangles(g))*k**3
            large_case(rows, rng)
            if len(g) == 3:
                latin = [tri(i, k+j, 2*k+(i+j) % k) for i, j in product(range(k), repeat=2)]
                assert set(latin) <= set(rows) and len(union(latin)) == 3*k*k
                if k == 3:
                    assert len(rows) == 27 and len(union(rows)) == 27
    small_case('QR7', triangles(steps(7, (1, 2, 4))), (7, 7))


def qr11():
    ds = (1, 3, 4, 5, 9)
    arcs = [(x, (x+d) % 11) for x in range(11) for d in ds]
    graph = frozenset(arcs)
    rows = [tri(x, y, z) for x, y, z in permutations(range(11), 3)
            if x < min(y, z) and tri(x, y, z) <= graph]
    assert len(rows) == 55 and set(rows) == {tri(x, (x+d) % 11, (x+2*d) % 11)
                                            for x in range(11) for d in ds}
    sys = System(rows)
    assert {c.bit_count() for c in sys.books.values()} == {3}
    pack = [0, 7, 14, 23, 45, 9, 5, 27, 19, 47, 53, 36, 33, 29, 20, 26, 40]
    cover = [0, 1, 2, 3, 4, 10, 13, 6, 7, 30, 31, 52, 54, 11, 34, 12, 15, 39, 40, 53]
    assert len(set(pack)) == 17 and len(union(rows[i] for i in pack)) == 51
    assert len(set(cover)) == 20 and all(t & {arcs[i] for i in cover} for t in rows)
    assert all(sum(x == v for x, _ in arcs) == sum(y == v for _, y in arcs) for v in range(11))
    assert 55 - 3 * 18 == 1
    for xs in product(range(12), repeat=5):
        if sum(xs) == 19:
            assert any(2*xs[i] + xs[ds.index(-2*d % 11)] < 11 for i, d in enumerate(ds))

    sys.pivots()
    local_weights(sys, 17, 20)
    q = [Q(1, 3)]*55
    sys.fractional(q, [sum(1 << i for i in pack)])
    assert sys.structural(sys.full, sum(1 << i for i in pack), True)[0] == 2
    assert tournament_check(graph, 11, 17, 20) >= 17
    print('QR11 certificates', 17, 20, sum(q))


def stress():
    rng = Random(128)
    witnesses(rng)
    qr11()
    runs = exact = 0
    for n in range(8, 16):
        for i in range(8):
            g = frozenset((a, b) if rng.randrange(2) else (b, a)
                          for a, b in combinations(range(n), 2))
            if i == 0:
                g = frozenset((a, b) if b-a <= n // 2 else (b, a)
                              for a, b in combinations(range(n), 2))
            if i == 1:
                g = frozenset((a, b) if b-a < n-2 else (b, a)
                              for a, b in combinations(range(n), 2))
            tournament_check(g, n)
            for graph in (g, frozenset(e for e in sorted(g) if rng.randrange(5))):
                rows = triangles(graph)
                large_case(rows, rng)
                short = rng.sample(rows, min(len(rows), 12))
                f = System(short)
                nu, tau, opt = f.table()
                for m in opt[-1]:
                    f.structural(f.full, m)
                f.pivots((nu, tau))
                local_weights(f, nu[-1], tau[-1])
                y, _, _ = lp(f)
                f.fractional(y, opt[-1])
                assert tau[-1] <= 2*nu[-1] - int(bool(rows))
                if i < 2:
                    nibble_check(f, overlap_test(f, nu, tau, opt, Q(1, 3)))
                    overlap_test(f, nu, tau, opt, Q(1, 10**32))
                runs += 1
                exact += len(opt[-1])
    # Separated dense blocks and a long sparse interface. Exercise actual
    # radius choices as well as the greedy invariants with nonempty input.
    n = 90
    back = {(j, i) for start in (0, 71) for i in range(start, start+5)
            for j in range(i+3, start+5)}
    block, dense = partition(back, n, Q(1, 10), 1, rng)
    assert dense and len(set(block)) > 1
    n = 360
    back = {(n-1, 0), (n-2, 1), (n-3, 2)}
    h = frozenset((j, i) if (j, i) in back else (i, j)
                  for i, j in combinations(range(n), 2))
    assert cross_test(h, back, list(range(n)), Q(1, 40), Q(1, 30000), True) == 3
    print('dense and thinned hosts', runs, 'selected maxima', exact)


if __name__ == '__main__':
    assert __debug__
    constants()
    cap_table()
    exhaustive()
    stress()
    print('Astra 128 checks passed')
