#!/usr/bin/env python3
"""Astra 127. Integer searches, exact witnesses and local proof checks."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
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


def tournaments(n, regular=False):
    """All representatives, deleting labelled orbits under the symmetric group."""
    pairs = list(combinations(range(n), 2))
    code = {e: 1 << i for i, e in enumerate(pairs)}
    if regular:
        def generate(x, arcs):
            if x == n:
                yield arcs
                return
            k = n // 2 - sum(a == x for a, _ in arcs)
            if 0 <= k <= n - x - 1:
                for wins in combinations(range(x + 1, n), k):
                    yield from generate(x + 1, arcs + [(x, y) if y in wins else (y, x)
                                                       for y in range(x + 1, n)])
        words = {sum(code.get(e, 0) for e in edges) for edges in generate(0, [])}
        assert n == 7 and len(words) == 2640
    else:
        words = set(range(1 << len(pairs)))
    while words:
        w = min(words)
        arcs = frozenset(e if w & code[e] else e[::-1] for e in pairs)
        orbit = {sum(code.get((p[x], p[y]), 0) for x, y in arcs)
                 for p in permutations(range(n))}
        assert orbit <= words
        words.difference_update(orbit)
        yield arcs, len(orbit)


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

        @cache
        def solve(s):
            if not s:
                return 0, 0
            i = (s & -s).bit_length() - 1
            take = 1 + solve(s & ~self.nbr[i])[0]
            skip = solve(s ^ (1 << i))[0]
            tau = 1 + min(solve(s & ~c)[1] for c in self.cols[i])
            return max(take, skip), tau

        self.solve = solve

    def maxima(self, s):
        if not s:
            yield 0
            return
        bit = s & -s
        rest = s & ~self.nbr[bit.bit_length() - 1]
        best = self.solve(s)[0]
        if self.solve(rest)[0] + 1 == best:
            for m in self.maxima(rest):
                yield m | bit
        if self.solve(s ^ bit)[0] == best:
            yield from self.maxima(s ^ bit)

    def private(self, s, m):
        groups = {i: 0 for i in bits(m)}
        for r in bits(s ^ m):
            h = self.nbr[r] & m
            assert h
            if h.bit_count() == 1:
                groups[h.bit_length() - 1] |= 1 << r
        return groups

    def inspect(self, s, m, tau, groups, activity, deep):
        rows, nbr = self.rows, self.nbr
        private = {i: tuple(bits(g)) for i, g in groups.items() if g}
        a, d = len(private), len(groups) - len(private)
        inactive = {i for i in groups if not groups[i]}
        anchors = {}
        for i, ps in private.items():
            common = rows[i].intersection(*(rows[p] for p in ps))
            assert len(common) == 1
            anchors[i] = next(iter(common))
        fixed = frozenset(anchors.values())
        seen, pairs, forced, two, three = set(), [], set(), [], []
        ia = defaultdict(list)
        for r in bits(s ^ m):
            if rows[r] & fixed:
                continue
            touch = set(bits(nbr[r] & m))
            js = touch & inactive
            act = touch - js
            assert 2 <= len(touch) <= 3
            assert all(not (nbr[p] >> r & 1) for i in act for p in private[i])
            if not js:
                conflicts = [(i, j) for i, j in combinations(sorted(act), 2)
                             if any(nbr[p] & groups[j] for p in private[i])]
                assert len(conflicts) == 1
                i, j = conflicts[0]
                assert len(private[i]) == len(private[j]) == 1
                assert seen.isdisjoint((i, j))
                seen.update((i, j))
                pairs.append((r, i, j))
                five = union(rows[k] for k in (r, i, j, private[i][0], private[j][0]))
                assert len(five) == 10 and i52(five)
            elif len(js) == 1:
                j = next(iter(js))
                forced.update(rows[j] & rows[r])
                ia[j].append((r, act))
            elif len(js) == 2:
                two.append((r, js))
            else:
                three.append(r)
        t, f, b = len(pairs), len(forced), len(two)
        assert 2 * t <= sum(len(ps) == 1 for ps in private.values())
        assert 6 * tau <= 6 * (a + t) + 9 * d + 3 * f + b
        assert 4 * tau <= 4 * (a + t) + 9 * d + f
        if d and (deep or d <= 3):
            blocks = [rows[j] for j in sorted(inactive)]
            support = union(blocks)
            clauses = [rows[r] & support for r in [i for i, _ in two] + three]
            assert split_test(blocks, clauses, forced, tau - a - t)
        j_only = sum(1 << r for r in bits(s) if set(bits(nbr[r] & m)) <= inactive)
        if activity is not None:
            assert self.solve(j_only)[0] == d
        # IA and mixed II must be included in any recursive accounting.
        mix = [r for r, js in two if (nbr[r] & m).bit_count() > len(js)]
        assert tau <= a + t + f + len(mix) + self.solve(j_only)[1]
        if max(((s & col).bit_count() for col in self.books.values()), default=0) <= 3:
            assert 2 * b + f <= 6 * d
            assert 60 * tau <= 60 * (a + t) + 90 * d + 30 * f + 10 * b - max(0, 2*b - 3*d)
        if deep:
            self.check_choices(fixed, inactive, pairs, forced, two, three)
        if activity is not None:
            self.check_swaps(s, m, groups, activity, ia, deep)
        return (d, tuple(sorted(len(rows[j] & forced) for j in inactive)), t)

    def local_extras(self):
        """Count and check all locally 3-exchange-maximal nonoptima over all masks."""
        if self.solve(self.full)[0] < 5:
            return 0
        packings = [0]
        for i, nbr in enumerate(self.nbr):
            packings += [p | (1 << i) for p in packings if not p & nbr]
        count = 0
        for m in packings:
            k = m.bit_count()
            if not 4 <= k < self.solve(self.full)[0]:
                continue
            extension_masks = []
            for stay in combinations(bits(m), k-3):
                allowed = self.full
                for i in stay:
                    allowed &= ~self.nbr[i]
                extension_masks.append(allowed)
            rest = self.full ^ m
            while rest:
                s = rest | m
                nu, tau = self.solve(s)
                if nu > k and all(self.solve(s & z)[0] <= 3 for z in extension_masks):
                    self.inspect(s, m, tau, self.private(s, m), None, False)
                    count += 1
                rest = (rest-1) & ~m
        return count

    def check_swaps(self, s, m, groups, activity, ia, deep):
        if deep:
            for new in activity:
                if new == m:
                    continue
                lost, add = m & ~new, new & ~m
                assert lost.bit_count() == add.bit_count()
                assert all(not (self.nbr[r] & m & ~lost) for r in bits(add))
                predicted = {i: 0 for i in bits(new)}
                for r in bits(s & ~new):
                    h = (self.nbr[r] & (m & ~lost)) | (self.nbr[r] & add)
                    if h.bit_count() == 1:
                        predicted[h.bit_length() - 1] |= 1 << r
                assert predicted == self.private(s, new)
        for i, g in groups.items():
            for p in bits(g):
                new = m ^ (1 << i) ^ (1 << p)
                assert new in activity
                gained = {j for j, rs in ia.items() if any(h == {i} for _, h in rs)}
                lost = {k for k, h in groups.items() if k != i and h and not h & ~self.nbr[p]}
                assert all(groups[k].bit_count() == 1 for k in lost)
                assert activity[new] >= activity[m] + len(gained) - len(lost)
        if activity[m] == max(activity.values()):
            n = sum(g.bit_count() == 1 for g in groups.values())
            cap = max(((s & c).bit_count() for c in self.books.values()), default=1)
            demand = sum(g.bit_count()*sum(any(h == {i} for _, h in rs) for rs in ia.values())
                         for i, g in groups.items())
            assert demand <= 2*(cap-1)*n
            for rs in ia.values():
                for _, act in rs:
                    for ps in product(*(tuple(bits(groups[i])) for i in act)):
                        if all(not (self.nbr[p] >> q & 1) for p, q in combinations(ps, 2)):
                            forbidden = 0
                            for p in ps:
                                forbidden |= self.nbr[p]
                            assert any(g and not g & ~forbidden for i, g in groups.items()
                                       if i not in act)

    def check_choices(self, fixed, inactive, pairs, forced, two, three):
        rows = self.rows
        initial = set(fixed)
        for r, i, _ in pairs:
            initial.update(rows[r] & rows[i])
        assert len(initial) == len(fixed) + len(pairs)
        vs = vertices(union(rows[j] for j in inactive))
        if len(vs) <= 6:
            total = count = 0
            for order in permutations(vs):
                pos = {v: k for k, v in enumerate(order)}
                buy = {(x, y) for j in inactive for x, y in rows[j] if pos[x] > pos[y]}
                assert all(rows[r] & buy for r in three)
                cost = len(buy | forced) + sum(not any(rows[r] & rows[j] & buy for j in js)
                                                for r, js in two)
                total += cost
                count += 1
            assert 6 * total == count * (9 * len(inactive) + 3 * len(forced) + len(two))

    def scan(self, s, deep=False):
        nu, tau = self.solve(s)
        assert nu <= tau and (tau < 2 * nu or not s)
        groups = {m: self.private(s, m) for m in self.maxima(s)}
        activity = {m: sum(map(bool, g.values())) for m, g in groups.items()}
        profiles = Counter(self.inspect(s, m, tau, g, activity, deep) for m, g in groups.items())
        return (nu, tau), profiles


def split_test(blocks, clauses, forced, goal):
    """Check the bipartition construction, and the forest sufficient condition."""
    choices = [[z for e in sorted(r) for z in (frozenset([e]), r - {e})] for r in blocks]
    support = union(blocks)
    projected = set()
    for c in clauses:
        i, j = [i for i, r in enumerate(blocks) if r & c][:2]
        projected.add((i, j))
    comps = list(range(len(blocks)))
    forest = True
    for i, j in sorted(projected):
        if comps[i] == comps[j]:
            forest = False
            break
        comps = [comps[i] if x == comps[j] else x for x in comps]
    for assignment in product(*choices):
        x = union(assignment)
        y = support - x
        if all(c & x and c & y for c in clauses):
            assert min(len(x | forced), len(y | forced)) >= goal
            assert 2*goal <= len(support) + len(forced)
            return True
    return not forest


def obstruction_search(n, k4):
    # Normalize J and three witnesses. All possible cyclic orders are allowed.
    j = tri(0, 1, 2)
    rs = [tri(i, (i + 1) % 3, i + 3) for i in range(3)]
    fixed = j | union(rs)

    def ok(arcs):
        return oriented(arcs) and (not k4 or not clique(arcs, 4))

    ts = [tri(a, b, c) for a, b, c in permutations(range(n), 3)
          if a == min(a, b, c) and ok(fixed | tri(a, b, c))]
    centers = [t for t in ts if t & fixed and not t & j]
    stats = []
    for q in range(3, 7):
        stage = [0] * 4
        for ms in combinations(centers, q):
            support = union(ms)
            if len(support) != 3 * q or not ok(support | fixed):
                continue
            groups = [{i for i, t in enumerate(ms) if t & r} for r in rs]
            if any(a <= b for a, b in permutations(groups, 2)):
                continue
            stage[0] += 1
            pools = [[p for p in ts if not p & fixed and p & t and len(p & support) == 1
                      and ok(fixed | support | p)] for t in ms]
            if not all(pools):
                continue
            stage[1] += 1
            for ps in product(*pools):
                if not ok(fixed | support | union(ps)):
                    continue
                stage[2] += 1

                def conflict(u):
                    return any(ps[x] & ps[y] for x, y in combinations(u, 2))

                if not any(map(conflict, groups)) and all(
                        conflict(a | b) for a, b in combinations(groups, 2)):
                    stage[3] += 1
        assert stage[-1] == 0
        stats.append(tuple(stage))
    print("normalized", n, "K4-free", k4, "pools", len(ts), len(centers), stats)
    return stats


def witnesses():
    cases = [
        ("single", parse("012"), (1, 1)),
        ("path", parse("012 013 124"), (2, 2)),
        ("I52", triangles(steps(5, (1, 2))), (2, 3)),
        ("C7", triangles(steps(7, (1, -2))), (3, 4)),
        ("eight", parse("012 013 124 205 136 246 056 367 467 567"), (4, 5)),
        ("nine", parse("012 013 124 205 053 136 174 265 534 618 745 658"), (5, 6)),
    ]
    for name, rows, answer in cases:
        graph = union(rows)
        full = triangles(graph)
        sys = System(rows)
        pair, prof = sys.scan(sys.full, True)
        assert pair == answer
        if name in ("single", "path", "C7", "nine"):
            assert not clique(graph, 4) and min(prof)[0] > 0
        if name in ("eight", "nine"):
            assert not clique(graph, 5) and prof[1, (3,), 0]
            if name == "nine":
                assert prof == {(1, (3,), 0): 4, (2, (1, 2), 0): 12, (2, (2, 2), 0): 8}
                assert set(full) - set(rows) == set(parse("134 365 245 126"))
            else:
                assert set(full) == set(rows)
                assert prof == {(1, (3,), 0): 1, (1, (2,), 0): 12, (2, (2, 2), 0): 3}
        else:
            assert set(full) == set(rows)
        host = System(full)
        host_pair, host_prof = host.scan(host.full, True)
        check_numeric(sys, sys.full)
        check_numeric(host, host.full)
        pivot_test(sys, sys.full)
        pivot_test(host, host.full)
        if name == "nine":
            assert host_pair == (6, 6) and host_prof == {(6, (0,)*6, 0): 4}
        if name == "C7":
            assert prof == {(1, (2,), 0): 7}
        print(name, len(graph), len(rows), pair, dict(prof), "full", len(full), host_pair,
              dict(host_prof))
    assert obstruction_search(7, False) == [(35, 9, 14, 0), (45, 0, 0, 0),
                                             (15, 0, 0, 0), (2, 0, 0, 0)]
    assert obstruction_search(8, True) == [(13, 1, 0, 0), (24, 0, 0, 0),
                                            (0, 0, 0, 0), (0, 0, 0, 0)]


# Numerators, in units of 1/3024.
W = {(1, 1, 1): 3024, (1, 1, 2): 1512, (1, 1, 3): 1008,
     (1, 2, 2): 504, (1, 2, 3): 280, (1, 3, 3): 80,
     (2, 2, 2): 138, (2, 2, 3): 70, (2, 3, 3): 30, (3, 3, 3): 18}
CREDIT = {(1, 2, 2): 2016, (1, 2, 3): 1344}


def dec(k, i):
    return tuple(sorted(x - (j == i) for j, x in enumerate(k)))


def side(k, i):
    a, b = k[:i] + k[i+1:]
    return min({1: 0, 2: 50, 3: 24}[a], {1: 0, 2: 50, 3: 24}[b])


@cache
def base(z):
    return Q(4, (1 << z) * comb(z + 3, 3)) if z else Q(1)


def table_checks():
    assert set(W) == set(combinations_with_replacement((1, 2, 3), 3))
    slack = {}
    for k, w in W.items():
        assert w >= 18 * sum(Q(1, x) for x in k)
        rhs = CREDIT.get(k, 0)
        for i, x in enumerate(k):
            if x > 1:
                down = W[dec(k, i)]
                assert down - w >= {2: 50, 3: 12}[x]
                assert down >= side(k, i)
                rhs += (x - 1) * (down + side(k, i))
        if k[1] == 1:
            assert w * k[2] == 3024
        else:
            slack[k] = rhs - 2 * sum(k) * w
            assert slack[k] >= 0
    for z in range(1, 301):
        assert (z + 1) * base(z) <= 1
        if z >= 2:
            assert z * base(z - 1) == (2*z + 6) * base(z)
    # Per chosen private edge, own charge plus worst incoming endpoint charges.
    for a, b in combinations_with_replacement((2, 3), 2):
        for copies in (1, 2):
            incoming = sum(({2: 0, 3: 672} if copies == 1 else {2: 2016, 3: 2688})[k]
                           for k in (a, b))
            assert CREDIT.get((1, a, b), 0) + incoming <= 3024 * copies
    print("two-matching table slack", slack)


def degrees(sys, s):
    return {r: tuple(sorted((s & c).bit_count() for c in sys.cols[r])) for r in bits(s)}


def check_numeric(sys, s):
    nu, tau = sys.solve(s)
    deg = degrees(sys, s)
    high = max((k[2] for k in deg.values()), default=0)
    defect = 2 * nu - tau
    assert defect >= sum(base(sum(k) - 3) for k in deg.values())
    if high >= 2:
        assert ((1 << (3*high - 3))*comb(3*high, 3) + 8)*defect >= 12*nu
    if high <= 3:
        m = sum(bool(c & s) for c in sys.books.values())
        assert 7 * tau <= 3 * m
        assert 3024 * defect >= sum(W[k] for k in deg.values()) >= 18 * m
        assert 73 * tau <= 144 * nu
    return high


def pivot_test(sys, s, local_only=False):
    """Direct matching-pair optimization, both residuals and the collateral count."""
    deg = degrees(sys, s)
    cap3 = all(k[-1] <= 3 for k in deg.values())
    scale = 3024 if cap3 else 1

    def potential(mask):
        triples = degrees(sys, mask).values()
        return sum(W[k] if cap3 else base(sum(k)-3) for k in triples)

    start = potential(s)
    if any(k[1] == 1 for k in deg.values()):
        for i, k in deg.items():
            if k[1] == 1:
                book = max((s & c for c in sys.cols[i]), key=int.bit_count)
                r = s ^ book
                n, t = sys.solve(s)
                n1, t1 = sys.solve(r)
                assert n >= n1 + 1 and t <= t1 + 1
                assert start <= scale + potential(r)
        return
    if not local_only:
        n, t = sys.solve(s)
    g = gain = 0
    rows = sys.rows
    for v in vertices(union(rows[i] for i in bits(s))):
        at = sum(1 << i for i in bits(s) if any(x == v for x, _ in rows[i]))
        opp = {i: next(e for e in rows[i] if v not in e) for i in bits(at)}
        books = {i: sys.books[e] & s for i, e in opp.items()}
        private = sum(1 << i for i, b in books.items() if b.bit_count() == 1)
        matchings = [0]
        for i in bits(at):
            matchings += [p | (1 << i) for p in matchings if not p & sys.nbr[i]]
        left, right = max(((p, q) for p in matchings for q in matchings
                           if not p & q & ~private),
                          key=lambda pq: (sum(p.bit_count() for p in pq),
                                          sum((p & private).bit_count() for p in pq)))
        for a, b in ((left, right), (right, left)):
            shared = a & ~private
            assert sys.solve(at & ~shared) == (b.bit_count(), b.bit_count())
            gone = at
            for i in bits(a):
                gone |= books[i]
            r = s & ~gone
            if not local_only:
                n1, t1 = sys.solve(r)
                assert n1 + a.bit_count() <= n and t <= t1 + b.bit_count() + shared.bit_count()
            g += (a & private).bit_count()
            gain += potential(r) - start
            for i in bits(a):
                for j in bits(books[i] & ~at):
                    assert any(not (sys.books[e] & gone & ~(1 << j))
                               for e in rows[j] - {opp[i]})
    if cap3:
        assert 3024 * g >= sum(CREDIT.get(k, 0) for k in deg.values())
    assert scale * g + gain >= 0


def marked_orders(sys):
    """Sum the removable-arc test over every order of a small full support."""
    vs = vertices(sys.books)
    count = 0
    times = Counter()
    for order in permutations(vs):
        count += 1
        pos = {x: i for i, x in enumerate(order)}
        back = {e for e in sys.books if pos[e[0]] > pos[e[1]]}
        hits = [r & back for r in sys.rows]
        assert all(1 <= len(h) <= 2 for h in hits)
        marked = back - union(h for h in hits if len(h) == 1)
        times.update(marked)
        adj = {e: set() for e in marked}
        for h in hits:
            if len(h) == 2 and h <= marked:
                e, f = h
                adj[e].add(f)
                adj[f].add(e)
        assert all(not adj[e] & adj[f] for e in marked for f in adj[e])
        if all(len(neighbors) <= 3 for neighbors in adj.values()):
            need = (5*len(marked) + 13) // 14
            chosen = next(c for c in combinations(sorted(marked), need)
                          if all(y not in adj[x] for x, y in combinations(c, 2)))
            assert all(r & (back - set(chosen)) for r in sys.rows)
    assert all(times[e] * (b.bit_count() + 2) == count for e, b in sys.books.items())


def unbounded_links():
    for k in (2, 3, 4, 5, 12, 31):
        rows = [tri(0, 1+i, 1+k+j) for i in range(k) for j in range(k)]
        graph = union(rows)
        assert set(triangles(graph)) == set(rows)
        blocks = rows[::k+1]
        cover = {e for e in graph if e[0] == 0}
        assert len(union(blocks)) == 3*k and len(cover) == k and all(r & cover for r in rows)
        support = union(blocks)
        assert sum(len(r & support) == 2 for r in rows) == k*(k-1)
        assert all(r & cover and r & (support - cover) for r in rows)
        if k <= 5:
            sys = System(rows)
            pair, profiles = sys.scan(sys.full)
            assert pair == (k, k) and set(profiles) == {(k, (0,)*k, 0)}
            check_numeric(sys, sys.full)
            if k <= 4:
                pivot_test(sys, sys.full)
    print("complete bipartite links through k=31, diagonal packing and complementary covers")


def exhaustive():
    qr = steps(7, (1, 2, 4))
    assert len({frozenset((p[x], p[y]) for x, y in qr)
                for p in permutations(range(7))}) == 240
    for n in range(3, 8):
        counts = Counter()
        ratios = defaultdict(int)
        census = []
        for arcs, size in tournaments(n, n == 7):
            counts["orbits"] += 1
            counts["labelled"] += size
            sys = System(triangles(arcs))
            counts["local_extra"] += sys.local_extras()
            marked_orders(sys)
            if n == 7:
                census.append((size, sys.solve(sys.full)))
            for s in range(sys.full + 1):
                (nu, tau), profiles = sys.scan(s, n < 7)
                high = check_numeric(sys, s)
                pivot_test(sys, s)
                counts["selected"] += 1
                counts["packings"] += sum(profiles.values())
                if not s:
                    continue
                ratio = Q(tau, nu)
                support = union(sys.rows[i] for i in bits(s))
                # Full systems of all suborientations are exactly the closed masks.
                closed = all((s >> i & 1) or not r <= support for i, r in enumerate(sys.rows))
                counts["closed_nonempty"] += closed
                for label, accept in (("any", True), ("full_host", s == sys.full),
                                      ("cap3", high <= 3), ("closed_cap3", closed and high <= 3),
                                      ("forced_D", min(profiles)[0] > 0)):
                    if accept:
                        ratios[label] = max(ratios[label], ratio)
                if tau > nu and not i52(support):
                    assert n >= 7
                    ratios["I52free"] = max(ratios["I52free"], ratio)
                    if not clique(support, 4):
                        ratios["K4free"] = max(ratios["K4free"], ratio)
        assert counts["labelled"] == (2640 if n == 7 else 1 << comb(n, 2))
        assert counts["orbits"] == {3: 2, 4: 4, 5: 12, 6: 56, 7: 3}[n]
        print("n", n, dict(counts), {k: str(v) for k, v in ratios.items()}, census)


def all_seven():
    """Every seven-tournament is a one-vertex extension, modulo isomorphism."""
    reps = {}
    for arcs, _ in tournaments(6):
        for w in range(64):
            g = arcs | frozenset((i, 6) if w >> i & 1 else (6, i) for i in range(6))
            classes = defaultdict(list)
            for x in range(7):
                classes[sum(a == x for a, _ in g)].append(x)
            orders = product(*(permutations(classes[d]) for d in sorted(classes)))
            def code(order):
                perm = sum(order, ())
                return sum(1 << j for j, e in enumerate(combinations(perm, 2)) if e in g)
            key = (tuple(sorted((k, len(v)) for k, v in classes.items())), min(map(code, orders)))
            reps.setdefault(key, g)
    assert len(reps) == 456
    hist = Counter()
    totals = Counter()
    for g in reps.values():
        sys = System(triangles(g))
        for s in [sys.full] + [sys.full ^ (1 << r) for r in bits(sys.full)]:
            (nu, tau), profiles = sys.scan(s)
            high = check_numeric(sys, s)
            pivot_test(sys, s)
            if s == sys.full:
                hist[nu, tau] += 1
            totals["cases"] += 1
            totals["packings"] += sum(profiles.values())
            if nu:
                for label, cond in (("any", True), ("cap3", high <= 3),
                                    ("full_cap3", s == sys.full and high <= 3)):
                    if cond:
                        totals[label] = max(totals[label], Q(tau, nu))
    print("all seven, full histogram", sorted(hist.items()), "full + single deletions", totals)


def regular_test():
    from math import gcd
    # Exhaust all nonempty exact-3 step sets, up to multiplication by units.
    census = {}
    for n in range(9, 24):
        reps = set()
        for ds in product((-1, 0, 1), repeat=(n - 1) // 2):
            if sum(map(abs, ds)) < 3:
                continue
            s = {i*d % n for i, d in enumerate(ds, 1) if d}
            if all(sum((-x-y) % n in s for y in s) == 3 for x in s):
                reps.add(min(tuple(sorted(i*x % n for x in s)) for i in range(1, n)
                             if gcd(i, n) == 1))
        if reps:
            census[n] = sorted(reps)
    assert census == {9: [(1, 4, 7)], 11: [(1, 3, 4, 5, 9)], 15: [(1, 4, 7, 13)],
                      18: [(2, 8, 14)], 22: [(2, 6, 8, 10, 18)]}
    print("exact-3 circulants on used steps", census)
    for n in (9, 15):
        ds = census[n][0]
        graph = steps(n, ds)
        rows = triangles(graph)
        assert len(rows) == len(graph) and set(Counter(e for r in rows for e in r).values()) == {3}
        pack = [tri(x, (x+d) % n, (x+2*d) % n) for x in range(0, n, 3) for d in ds]
        if n == 9:
            pack = [tri(3*i, 3*j+1, 3*((i+j) % 3)+2) for i in range(3) for j in range(3)]
        cover = {e for e in graph if e[0] % 3 == 0}
        assert set(pack) <= set(rows) and len(union(pack)) == 3 * len(pack) == len(graph)
        assert len(cover) == len(pack) and all(t & cover for t in rows)
        print("regular", n, "nu=tau", len(pack))
    qr11()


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

    def possible(s, k):
        if not s:
            return True
        need = s.bit_count() - 3*(k-1)
        if not k or need > 3:
            return False
        opts = min(([c for c in sys.cols[r] if (s & c).bit_count() >= need]
                    for r in bits(s)), key=len)
        return any(possible(s & ~c, k-1) for c in opts)

    assert not possible(sys.full, 19)
    def exact(h, p):
        if not h:
            yield p
            return
        candidates = min(([r for r in bits(sys.books[e]) if rows[r] <= h] for e in h), key=len)
        for r in candidates:
            yield from exact(h - rows[r], p | (1 << r))

    stats = Counter()
    for a, b, c, d in permutations(range(11), 4):
        leave = frozenset(((a, b), (b, c), (c, d), (d, a)))
        if a == min(a, b, c, d) and leave <= graph:
            for m in exact(graph - leave, 0):
                assert m.bit_count() == 17
                stats[sum(map(bool, sys.private(sys.full, m).values()))] += 1
    assert stats == {2: 440}
    pivot_test(sys, sys.full, True)
    print("QR11 nu=17 tau=20, all maximum packings by A", stats)


def adversarial():
    # A fixed seed and integer sampling only. Bias deletions toward high tau/nu.
    rng = Random(127)
    stats = Counter()
    best = defaultdict(int)

    def visit(label, rows, full):
        sys = System(rows)
        s = sys.full
        (nu, tau), profiles = sys.scan(s)
        high = check_numeric(sys, s)
        pivot_test(sys, s)
        stats[label] += 1
        stats["packings"] += sum(profiles.values())
        if nu:
            for key, condition in ((label, True), ("full_cap3", full and high <= 3),
                                   ("selected_cap3", not full and high <= 3),
                                   ("density3", high == 3), ("unavoidable_D", min(profiles)[0] > 0)):
                if condition:
                    best[key] = max(best[key], Q(tau, nu))
        return sys

    # A full orientation with an inactive packing whose projected constraints
    # include an odd cycle. Check that complementary splitting can fail.
    for k in (5, 7, 9):
        centers = [tri(i, (i+1) % k, i+k) for i in range(k)]
        rim = [tri(i, (i+1) % k, (i+2) % k) for i in range(k)]
        h = union(centers + rim)
        assert set(triangles(h)) == set(centers + rim)
        sys = visit("rim", centers + rim, True)
        assert sys.solve(sys.full) == (k, k)
        assert len(list(sys.maxima(sys.full))) == 1
        assert all(any((w >> i & 1) == (w >> ((i+1) % k) & 1) for i in range(k))
                   for w in range(1 << k))
    for n in (8, 9, 10):
        for _ in range(45):
            g = frozenset((x, y) if rng.randrange(2) else (y, x)
                          for x, y in combinations(range(n), 2))
            full = triangles(g)
            if len(full) <= 23:
                visit("tournament", full, True)
            light = set(g)
            while True:
                rs = triangles(light)
                loads = Counter(e for r in rs for e in r)
                if max(loads.values(), default=0) <= 3:
                    break
                e = max(sorted(loads), key=loads.get)
                light.remove(e)
            visit("pruned", rs, True)
            pool = list(full)
            rng.shuffle(pool)
            used = Counter()
            selected = []
            for r in pool:
                if max(used[e] for e in r) < 3 and len(selected) < 20:
                    used.update(r)
                    selected.append(r)
            sys = visit("greedy", selected, False)
            s = sys.full
            while s.bit_count() > 5:
                def score(r):
                    n1, t1 = sys.solve(s ^ (1 << r))
                    return Q(t1, n1), rng.randrange(1 << 30)
                s ^= 1 << max(bits(s), key=score)
                if s.bit_count() in (5, 7, 10, 14):
                    visit("delete", [selected[i] for i in bits(s)], False)
    for n, ds in ((9, (1, 4, 7)), (11, (1, 3, 4, 5, 9)), (15, (1, 4, 7, 13))):
        full = triangles(steps(n, ds))
        for _ in range(35):
            start = rng.choice(full)
            selected = [start]
            for _ in range(16):
                neighbors = [r for r in full if r not in selected and r & union(selected)]
                selected.append(rng.choice(neighbors))
            visit("regular_patch", selected, False)
        if n == 11:
            visit("regular_patch", [r for r in full if set(vertices(r)) <= {0, 1, 2, 4, 7}], False)
    print("adversarial", dict(stats), "observed peaks", {k: str(v) for k, v in best.items()})


def main():
    table_checks()
    witnesses()
    unbounded_links()
    exhaustive()
    all_seven()
    regular_test()
    adversarial()
    print("Astra 127 checks passed")


if __name__ == "__main__":
    main()
