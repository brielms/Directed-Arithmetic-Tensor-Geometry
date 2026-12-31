"""Exact certificates and stress tests for the accompanying DATG study."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, lcm
from random import Random


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def full(n):
    return (1 << n) - 1


def maskof(it):
    m = 0
    for i in it:
        m |= 1 << i
    return m


def cycle_edges(xs):
    return tuple(zip(xs, xs[1:] + xs[:1]))


def graph(n, arcs):
    d = [0] * n
    for u, v in arcs:
        assert u != v
        d[u] |= 1 << v
    return tuple(d)


def reverse(d):
    return graph(len(d), ((v, u) for u, r in enumerate(d) for v in bits(r)))


def circ(n, steps):
    return graph(n, ((x, (x + s) % n) for x in range(n) for s in steps))


def triangles(arcs, oriented=True):
    edges = set(arcs)
    if not oriented:
        edges |= {(y, x) for x, y in edges}
    vert = sorted({i for e in edges for i in e})
    return [(x, y, z) for x in vert for y in vert if y > x and (x, y) in edges
            for z in vert if z > x and (y, z) in edges and (z, x) in edges
            and (oriented or y < z)]


def lift_slots(arcs, tickets, q, forms, extra=1, oriented=True, complete=True):
    """Realize prescribed ticket multiplicities with linear forms on q^2 points."""
    def norm(e):
        return e if oriented else tuple(sorted(e))
    assert set(map(norm, arcs)) == set(arcs)
    b = q * q * extra
    fibers = {}
    used = set()
    load = Counter()
    for tri in tickets:
        edges = list(map(norm, cycle_edges(tri)))
        assert set(edges) <= set(arcs)
        slots = [load[e] for e in edges]
        load.update(edges)
        assert max(slots) < q
        groups = []
        for i, v in enumerate(tri):
            key = v, edges[i-1], edges[i]
            if key not in fibers:
                table = defaultdict(list)
                for x in range(b):
                    a, c = divmod(x // extra, q)
                    def port(e):
                        f, g = forms[v, e]
                        return (a*f + c*g) % q
                    table[port(edges[i-1]), port(edges[i])].append(x)
                assert len(table) == q*q and all(len(z) == extra for z in table.values())
                fibers[key] = table
            groups.append(fibers[key])
        for lab in product(range(q), repeat=3):
            buckets = [groups[i][(slots[i-1]-lab[i-1]) % q, lab[i]] for i in range(3)]
            for a, c in product(range(extra), repeat=2):
                idx = (a, c, (a+c) % extra)
                vs = tuple((tri[i], buckets[i][idx[i]]) for i in range(3))
                for e in cycle_edges(vs):
                    e = norm(e)
                    assert e not in used
                    used.add(e)
    assert len(used)*q == 3*b*b*len(tickets)
    if complete:
        assert used == {((u, i), (v, j)) for u, v in arcs
                        for i, j in product(range(b), repeat=2)}
    return len(used) // 3


def io_forms(arcs):
    return {(v, e): ((1, 0) if v == e[0] else (0, 1)) for e in arcs for v in e}


def min_small(rows):
    columns = sorted(set().union(*rows))
    cover = next(k for k in range(len(columns)+1) if any(
        all(set(t) & row for row in rows) for t in combinations(columns, k)))
    nu = max(k for k in range(len(rows)+1) if any(
        len(set().union(*part)) == 3*k for part in combinations(rows, k)))
    return nu, cover


def templates():
    # Recheck QR11 from earlier studies with their step indexing.
    ds = sorted({i*i % 11 for i in range(1, 11)})
    arcs = [(x, (x+d) % 11) for x in range(11) for d in ds]
    index = {e: i for i, e in enumerate(arcs)}
    tris = triangles(arcs)
    def row(t):
        return frozenset(index[e] for e in cycle_edges(t))
    rows = [row(((x-d) % 11, x, (x+d) % 11)) for x in range(11) for d in ds]
    assert set(rows) == set(map(row, tris)) and len(tris) == len(arcs) == 55
    cover = {0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 36, 40, 20, 23, 39, 16, 44}
    assert len(cover) == 20 and all(cover & r for r in rows)
    cols = [maskof(i for i, r in enumerate(rows) if j in r) for j in range(55)]
    assert all(s.bit_count() == 3 for s in cols)
    def possible(left, budget):
        if not left:
            return True
        if left.bit_count() > 3*budget:
            return False
        return any(possible(left & ~cols[j], budget-1) for j in rows[next(bits(left))])
    assert not possible(full(55), 19)
    pack = (0, 1, 2, 3, 4, 10, 6, 7, 8, 11, 24, 13, 20, 31, 17, 39, 44)
    assert len(set().union(*(rows[i] for i in pack))) == 3*len(pack) == 51
    assert all(sum(x == v for x, y in arcs) == sum(y == v for x, y in arcs) == 5
               for v in range(11)) and 55 - 3*18 == 1
    for m in (1, 2):
        assert lift_slots(arcs, tris, 3, io_forms(arcs), m) == 1485*m*m
    assert 20*81 == 1620 and F(55, 3)*81 == 1485
    k4 = list(combinations(range(4), 2))
    forms = {(v, e): f for v in range(4)
             for e, f in zip([e for e in k4 if v in e], [(0, 1), (1, 0), (1, 1)])}
    assert lift_slots(k4, triangles(k4, False), 2, forms, oriented=False) == 32
    assert min_small([set(combinations(t, 2)) for t in combinations(range(4), 3)]) == (1, 2)
    wheel = [(i, 5) for i in range(5)] + [tuple(sorted((i, (i+1) % 5))) for i in range(5)]
    wt = triangles(wheel, False)
    assert len(wt) == 5 and min_small([set(combinations(t, 2)) for t in wt]) == (2, 3)
    c5 = [(x, (x+d) % 5) for x in range(5) for d in (1, 2)]
    rows5 = [set(cycle_edges(t)) for t in triangles(c5)]
    assert len(rows5) == 5 and min_small(rows5) == (2, 3)
    assert sorted(Counter(e for r in rows5 for e in r).values()) == [1]*5+[2]*5
    assert lift_slots(c5, triangles(c5), 2, io_forms(c5), complete=False) == 40
    chain = [(0, 1, 2), (1, 2, 3), (2, 3, 4)]
    ca = set(e for t in chain for e in cycle_edges(t))
    cr = [set(cycle_edges(t)) for t in chain]
    assert set(triangles(ca)) == set(chain) and min_small(cr) == (2, 2)
    assert cr[1] & cr[0] and cr[1] & cr[2] and not cr[0] & cr[2]
    print("TEMPLATES  QR11 17,20 -> 1485,1620 at 9; K4, wheel, T5, sparse chain OK")


def absorber():
    def gadget(c, tag):
        m = len(c)
        z = [(tag, j if j % 3 else 0) for j in range(m)]
        idle = [(z[i], c[i], z[i-1]) for i in range(m)]
        live = [(c[i-1], c[i], z[i-1]) for i in range(m)]
        live += [tuple(z[j:j+3]) for j in range(0, m, 3)]
        def resources(rows):
            p = [e for t in rows for e in cycle_edges(t)]
            assert len(set(p)) == 3*len(rows) and all(a != b and (b, a) not in p for a, b in p)
            return set(p)
        aux, on = resources(idle), resources(live)
        assert not aux.intersection(cycle_edges(c)) and on == aux.union(cycle_edges(c))
        return aux, on
    for n in range(6, 61, 3):
        gadget(tuple(range(n)), n)
    left = {i: ('s', ('l', i, 0), ('l', i, 1), 't') for i in range(10)}
    right = {j: ('t', ('r', j, 0), ('r', j, 1), 's') for j in range(12)}
    edges = {(i, j) for i in range(10) for j in (i, i+1, i+2)}
    tiles = {(i, j): gadget(left[i][:-1] + right[j][:-1], ('z', i, j)) for i, j in edges}
    aux = set().union(*(t[0] for t in tiles.values()))
    assert len(aux) == 18*len(edges)
    for deleted in combinations(range(4), 2):
        kept = sorted(set(right)-set(deleted))
        matched = set(enumerate(kept))
        assert matched <= edges
        picked = [t[int(e in matched)] for e, t in tiles.items()]
        want = aux.union(*(set(zip(p, p[1:])) for p in
                           list(left.values())+[right[j] for j in kept]))
        assert set.union(*picked) == want and sum(map(len, picked)) == len(want) == 600
        assert not any((y, x) in want for x, y in want)
    print("ABSORB  19 cycle lengths; 30 switches, 6 deletions, 600 arcs each")


def translates(n, plus, minus, cycle):
    """Greedy when the difference set is small, exact search otherwise."""
    assert len(cycle) == len(set(cycle))
    dif = {minus[x][y] for x in cycle for y in cycle}
    if 3*len(dif) < n:
        return True
    rest = full(n) ^ maskof(dif)
    def avoid(i):
        return ~maskof(plus[i][d] for d in dif)
    while rest:
        b = rest & -rest
        rest ^= b
        left = rest & avoid(b.bit_length()-1)
        while left:
            c = left & -left
            left ^= c
            if left & avoid(c.bit_length()-1):
                return True
    return False


def groups(n):
    for a in (1, 2, 3):
        if n % (a*a):
            continue
        b = n // a
        plus = [[((i//b+j//b) % a)*b+(i+j) % b for j in range(n)] for i in range(n)]
        minus = [[((i//b-j//b) % a)*b+(i-j) % b for j in range(n)] for i in range(n)]
        ok = {j for j in range(n) if 4*lcm(a//gcd(j//b, a), b//gcd(j, b)) > n}
        if len(ok) < 14:
            continue
        roots = ok if a > 1 else {i for i in (1, 2, 3) if n % i == 0}
        yield plus, minus, ok, roots


def labels(length, plus, minus, ok, roots):
    def grow(xs, used):
        x, start = xs[-1], xs[0]
        if len(xs) == length:
            u = minus[start][x]
            if u not in ok or (u in xs and u != x):
                return
            steps = used | {u}
            if len(steps) > 7 or any(minus[0][i] in steps for i in steps):
                return
            if any(minus[y][z] in steps and y != xs[(i+1) % length]
                   for i, z in enumerate(xs) for y in xs):
                return
            assert set(xs) | {minus[j][i] for i, j in cycle_edges(xs)} == steps
            yield xs, steps
            return
        choices = (used-set(xs)) | {x}
        if len(used)-len(xs) < 7-length:
            choices = ok-(set(xs)-{x})
        for u in choices:
            y = plus[x][u]
            if y not in ok or y in used or (y in roots and y < start):
                continue
            if minus[0][y] in used or minus[0][u] in used or minus[0][u] == y:
                continue
            steps = used | {u, y}
            if any(minus[y][z] in steps for z in xs[:-1]):
                continue
            if any(minus[z][y] in steps for z in (xs[1:] if len(xs)+1 == length else xs)):
                continue
            yield from grow(xs+(y,), steps)
    for x in roots:
        yield from grow((x,), {x})


def shortest_word(n, plus, minus, steps):
    for size in range(3, 8):
        found = False
        for word in combinations_with_replacement(sorted(steps), size):
            xs = [0]
            for d in word:
                xs.append(plus[xs[-1]][d])
            if xs[-1] != 0:
                continue
            found = True
            if translates(n, plus, minus, xs[:-1]):
                return True
        if found:
            return False
    return False


def cayley():
    counts = []
    for length in range(3, 8):
        total = failed = still = extensions = 0
        for n in range(15, 3*(length*length-length+1)+1):
            for plus, minus, ok, roots in groups(n):
                for xs, used in labels(length, plus, minus, ok, roots):
                    total += 1
                    if translates(n, plus, minus, xs):
                        continue
                    failed += 1
                    if shortest_word(n, plus, minus, used):
                        continue
                    still += 1
                    viable = ok-used-{minus[0][i] for i in used}
                    for more in combinations(sorted(viable), 7-len(used)):
                        steps = used | set(more)
                        if any(minus[0][i] in steps for i in steps):
                            continue
                        extensions += 1
                        assert shortest_word(n, plus, minus, steps)
        counts.append((total, failed, still, extensions))
    assert counts == [(492, 9, 1, 240), (39556, 874, 4, 128), (59204, 1084, 1, 180),
                      (2612, 157, 0, 0), (1, 0, 0, 0)]
    print("TRANSLATES  orders through 129", counts)


def square_composition(sizes):
    groups = [list(range(sum(sizes[:j]), sum(sizes[:j+1]))) for j in range(4)]
    return graph(sum(sizes), [e for g in groups if len(g) == 4 for e in cycle_edges(g)] +
                 [(i, j) for a, b in cycle_edges(groups) for i in a for j in b])


def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t-1) & s


def order_audit(d, w, minimal=False):
    # For a locked pivot, the DAG orders of its sides are accounted for recursively.
    n = len(d)
    allv = full(n)
    inn = reverse(d)
    mass, missing, beta = [[0]*(allv+1) for _ in range(3)]
    for s in range(1, allv+1):
        t = s & (s-1)
        u = (s ^ t).bit_length()-1
        mass[s] = mass[t]+w[u]
        missing[s] = missing[t]+w[u]*mass[t & ~(d[u] | inn[u])]
        beta[s] = min(beta[s ^ (1 << v)] + w[v]*mass[inn[v] & s] for v in bits(s))
    def margins(s, v):
        free = s & ~(d[v] | inn[v] | (1 << v))
        for t in submasks(free):
            left = (inn[v] & s) | t
            right = s ^ left ^ (1 << v)
            yield (missing[s]-missing[left]-missing[right]
                   - 2*sum(w[i]*mass[d[i] & left] for i in bits(right)))
    if minimal:
        for s in range(1, allv):
            assert any(z >= 0 for v in bits(s) for z in margins(s, v))
        return beta[-1], missing[-1], [max(margins(allv, v)) for v in range(n)]
    assert 2*beta[-1] <= missing[-1]
    return beta[-1], missing[-1]


def acyclic(d, s):
    while s:
        v = next((u for u in bits(s) if not d[u] & s), None)
        if v is None:
            return False
        s ^= 1 << v
    return True


def link_system(d):
    inn = reverse(d)
    assert not any(x & y for x, y in zip(d, inn))
    mids = {(i, j): d[i] & inn[j] for i in range(len(d)) for j in range(len(d))}
    assert not any(mids[j, i] for i, r in enumerate(d) for j in bits(r))
    roles = set()
    for (a, b), m in mids.items():
        for i, r in combinations(bits(m), 2):
            for j in bits(mids[b, a]):
                assert not (d[i] | inn[i]) >> r & 1
                roles.add((i, r, j))
    assert len({frozenset(t) for t in roles}) == len(roles)
    links = [set() for _ in d]
    for i, r, j in roles:
        links[i].add(tuple(sorted((j, r))))
        links[r].add(tuple(sorted((i, j))))
        if mids[i, r] or mids[r, i]:
            links[j].add((i, r))
    for v, link in enumerate(links):
        assert all(not ((d[v] | inn[v] | 1 << v) & ((1 << x) | (1 << y))) for x, y in link)
        assert any(all((s >> x ^ s >> y) & 1 for x, y in link) for s in range(1 << len(d)))
    return roles, mids, links


def sign_identity(d, w, roles, mids, links):
    """Recompute expected cross margin from conditional laws and from triple charges."""
    n, inn = len(d), reverse(d)
    b, rho = {}, {}
    cost = diag = total = single = independent = F(0)
    for i, j in permutations(range(n), 2):
        if (d[i] | inn[i]) >> j & 1:
            continue
        k, ell = [sum(w[x] for x in bits(mids[e])) for e in ((i, j), (j, i))]
        b[i, j] = F(k-ell, 2*(k+ell)) if k+ell else F(0)
        rho[i, j] = 1-4*b[i, j]**2
        cost += w[i]*w[j]*rho[i, j]*F(k+ell, 2)
        diag += w[i]**2*w[j]
    for v in range(n):
        free = full(n) & ~(d[v] | inn[v] | (1 << v))
        component, side = {}, {}
        for root in bits(free):
            if root in component:
                continue
            component[root], side[root] = root, 1
            stack = [root]
            while stack:
                x = stack.pop()
                for pair in links[v]:
                    if x not in pair:
                        continue
                    y = sum(pair)-x
                    if y not in component:
                        component[y], side[y] = root, -side[x]
                        stack.append(y)
                    assert component[y] == root and side[x] == -side[y]
        def prob(x, z):
            if x not in component:
                return F(d[v] >> x & 1)
            bias = b[v, x]
            return int(z*side[x] > 0)*(1-abs(bias))+max(bias, 0)
        def rl(x, y):
            if x in component and component[x] == component.get(y):
                return sum(prob(x, z)*(1-prob(y, z)) for z in (-1, 1))*F(1, 2)
            return sum(prob(x, z) for z in (-1, 1))*sum(1-prob(y, z) for z in (-1, 1))*F(1, 4)
        for x in component:
            assert prob(x, -1)+prob(x, 1) == 1+b[v, x]
        total += w[v]**2*sum(w[u] for u in component)
        for x, y in combinations(bits(full(n) ^ (1 << v)), 2):
            f, g = rl(x, y), rl(y, x)
            mass = w[v]*w[x]*w[y]
            if (d[x] | inn[x]) >> y & 1:
                total -= 2*mass*(f if d[x] >> y & 1 else g)
                if x in component and y in component:
                    single += mass*(1-f-g)
            else:
                total += mass*(f+g)
                if x in component and y in component:
                    independent += mass*(f+g)
    charge = sum(w[i]*w[r]*w[j]*(rho[i, j]+rho[r, j]) for i, r, j in roles)
    assert cost <= diag+charge <= diag+independent
    assert total == diag-cost+single+independent >= 0


def square_tests():
    for n, codes in ((7, "01 02 13 23 34 40 15 52 26 61"),
                     (8, "01 02 13 23 34 40 15 52 26 61 45 67 74 06")):
        d = graph(n, [(int(a), int(b)) for a, b in codes.split()])
        roles, mids, links = link_system(d)
        assert roles == ({(1, 2, 4)} if n == 7 else {(1, 2, 4), (0, 5, 3)})
        assert mids[1, 2] and mids[2, 1]
        rng = Random(133+n)
        for _ in range(80):
            w = [rng.randrange(10) for _ in d]
            order_audit(d, w)
            sign_identity(d, w, roles, mids, links)
        if n == 8:
            # A closed walk of length <=4 in a 3-free quotient is constant or injective.
            blocks = [0, 1, 1, 3, 4, 5, 6, 7]
            for walk in ((1, 5, 2, 6), (6, 7, 4, 5), (0, 1, 3, 4)):
                assert all(d[i] >> j & 1 for i, j in zip(walk, walk[1:]))
                if blocks[walk[0]] != blocks[walk[-1]]:
                    assert d[walk[-1]] >> walk[0] & 1 and len(set(blocks[i] for i in walk)) < 4
                blocks = [1 if b in {blocks[i] for i in walk} else b for b in blocks]
            assert len(set(blocks)) == 1
    grid = [F(i, 16) for i in range(-8, 9)]
    for s, t in product(grid, repeat=2):
        assert abs(s)-4*s*s <= F(1, 16)
        flips = sum(abs(u) for u in (s, t))
        at_center = F(0)
        for z in (-1, 1):
            p, q = [abs(u) if z*u < 0 else F(0) for u in (s, t)]
            at_center += (p+q-2*p*q)*F(1, 2)
        assert 2-flips*F(1, 2)+at_center == 2-max(s*t, 0) >= 2-4*s*s-4*t*t
        assert 3-flips-F(1, 2) >= 2-4*s*s-4*t*t
    for x in product(range(-2, 3), repeat=4):
        sides = sum((u-v)**2 for u, v in cycle_edges(x))
        assert (x[0]-x[2])**2+(x[1]-x[3])**2-sides == -(x[0]-x[1]+x[2]-x[3])**2
    d = square_composition([4]*4)
    bet, gam, m = order_audit(d, [1]*16, True)
    assert (bet, gam, m) == (20, 40, [-4]*16)
    for r, np in ((d, 2), (reverse(d), 1)):
        for s in r:
            choices = [t for t in submasks(s) if acyclic(d, t)]
            opt = [t for t in choices if t.bit_count() == max(z.bit_count() for z in choices)]
            assert len(opt) == 4 and all(t.bit_count() == 4 for t in opt)
            for t in opt:
                assert sum(bool(d[v] & (s ^ t)) for v in bits(t)) == np
    d = square_composition([4, 4, 1, 4])
    w = [19]*4+[16]*4+[64]+[16]*4
    bet, gam, m = order_audit(d, w, True)
    assert m == [-448]*4+[-256]*4+[-768]+[-256]*4
    assert (bet, gam) == (4969, 10706)
    assert 2*bet <= gam and -768+2*19**2 == -46 and 2*(76-64) >= 16
    print("PIVOTS  160 weighted tests; 16 and 13 induced-minimal, weighted beta/gamma", bet, gam)


def shortest(d, s):
    best = None
    for root in bits(s):
        seen = 1 << root
        queue = [(root,)]
        for path in queue:
            v = path[-1]
            if best and len(path) >= len(best):
                break
            if (d[v] >> root) & 1:
                best = path
                break
            new = d[v] & s & ~seen
            seen |= new
            queue.extend(path+(u,) for u in bits(new))
    return best


def arc_dom(d):
    inc = reverse(d)
    return all(inc[x] & inc[y] for x, r in enumerate(d) for y in bits(r))


def reach(d, start):
    prev, cur = 0, 1 << start
    while prev != cur:
        prev = cur
        for x in bits(prev):
            cur |= d[x]
    return cur


def valid(d):
    inv = reverse(d)
    return (all(r.bit_count() == 7 and not r & inv[x] for x, r in enumerate(d)) and
            arc_dom(d) and reach(d, 0) == reach(inv, 0) == full(len(d)))


def check_pack(d, pack):
    allv = set()
    for c in pack:
        assert len(c) == len(set(c)) and not allv.intersection(c)
        assert all(d[u] >> v & 1 for u, v in cycle_edges(c))
        allv.update(c)


def find_pack(d, s, k):
    if not k:
        return []
    if s.bit_count() < 3*k:
        return None
    first = shortest(d, s)
    if first is None or k*len(first) > s.bit_count():
        return None
    tail = find_pack(d, s ^ maskof(first), k-1)
    if tail is not None:
        return [first]+tail
    # Branch on one vertex only. If used, enumerate its induced cycle.
    x = first[0]
    avoid = find_pack(d, s ^ (1 << x), k)
    if avoid is not None:
        return avoid
    def through(path, used):
        v = path[-1]
        if (d[v] >> x) & 1:
            if used != maskof(first):
                rest = find_pack(d, s ^ used, k-1)
                if rest is not None:
                    return [path]+rest
            return None
        for y in bits(d[v] & s & ~used):
            if any((d[u] >> y) & 1 for u in path[:-1]) or d[y] & used & ~(1 << x):
                continue
            result = through(path+(y,), used | (1 << y))
            if result is not None:
                return result
        return None
    return through((x,), 1 << x)


def backward_pair(d, v):
    inv = reverse(d)
    a = shortest(d, inv[v])
    assert a
    parents = 0
    for u in a:
        parents |= inv[u]
    b = shortest(d, parents & ~maskof(a))
    assert b
    return [a, b]


def obstruction_and_lift():
    for n in range(3, 31):
        s, t = n, n+1
        arcs = list(cycle_edges(tuple(range(n))))+[(t, s)]
        arcs.extend((s, x) for x in range(n))
        arcs.extend((x, t) for x in range(n))
        d = graph(n+2, arcs)
        tree1 = {(s, x) for x in range(n)} | {(0, t)}
        tree2 = {(t, s), (0, 1)} | {(x, t) for x in range(1, n)}
        assert not tree1 & tree2
        for tr in (tree1, tree2):
            assert len(tr) == n+1 and tr <= set(arcs)
            assert reach(graph(n+2, tr | {(y, x) for x, y in tr}), s) == full(n+2)
        for i in range(n):
            assert d[s] >> i & d[i] >> t & 1 and acyclic(d, full(n) ^ (1 << i))
    # Four cyclically arranged triples of roots, each with a private two-edge path.
    d = graph(36, [(i, i+12) for i in range(12)] + [(i+12, i+24) for i in range(12)]
              + [(i+24, (i//3)*3+(i+1) % 3) for i in range(12)])
    roots = [tuple(range(i, i+3)) for i in range(0, 12, 3)]
    q = graph(12, [e for c in roots for e in cycle_edges(c)])
    check_pack(q, roots)
    check_pack(d, [tuple(j for i in c for j in (i, i+12, i+24)) for c in roots])
    for n, steps in ((63, (1, 2, 3, 4, 8, 16, 32)), (127, (1, 2, 4, 8, 16, 32, 64))):
        d = circ(n, steps)
        assert valid(d) and arc_dom(reverse(d))
        assert len(shortest(d, full(n))) == (5 if n == 63 else 7)
        for v in range(n):
            check_pack(d, backward_pair(d, v)+[c[::-1] for c in backward_pair(reverse(d), v)])
    print("LINKAGE  28 ring obstructions; lifted trees; 190 two-ball certificates")


def stress():
    rng = Random(133)
    samples = []
    qr19 = sorted({i*i % 19 for i in range(1, 19)})
    assert len(qr19) == 9 and len({i*i % 15 for i in range(1, 15)}) != 7
    for st in combinations(qr19, 7):
        h = circ(19, st)
        if valid(h):
            samples.append(('QR19 trim', h))
    assert len(samples) == 36
    for m in range(3, 9):
        h = graph(m*5, [(i, j) for i, j in permutations(range(5*m), 2)
                        if (j//5-i//5) % m == 1 or (j//5 == i//5 and (j-i) % 5 in (1, 2))])
        assert valid(h)
        samples.append(('blocks', h))
    for n in (15, 17, 19):
        h = circ(n, range(1, 8))
        assert not arc_dom(h)
        samples.append(('interval', h))
    for n in range(15, 41):
        for _ in range(20000):
            st = [rng.choice((i, n-i)) for i in rng.sample(range(1, (n+1)//2), 7)]
            h = circ(n, st)
            if valid(h):
                break
        assert valid(h)
        samples.append(('circulant', h))
        for _ in range(8):
            for _ in range(90):
                x, y, z = rng.sample(range(n), 3)
                if not (h[x] >> y & 1) or ((h[x] >> z | h[z] >> x) & 1):
                    continue
                cand = list(h)
                cand[x] ^= (1 << y) | (1 << z)
                if valid(cand):
                    h = tuple(cand)
            # Random relabeling also varies shortest-cycle ties, including at order 15.
            p = rng.sample(range(n), n)
            samples.append(('perturbed', graph(n, [(p[i], p[j]) for i, row in enumerate(h)
                                                    for j in bits(row)])))
    for n, st in ((24, (1, 4, 5, 9, 13, 17, 21)), (27, (1, 2, 3, 4, 5, 7, 14)),
                  (32, (1, 2, 3, 4, 6, 9, 18)), (40, (1, 2, 3, 4, 6, 12, 29))):
        samples.append(('no triangles', circ(n, st)))
    counts = Counter()
    for kind, h in samples:
        if kind != 'interval':
            assert valid(h)
        s = full(len(h))
        if kind == 'no triangles':
            assert len(shortest(h, s)) >= 4
        pack = find_pack(h, s, 4)
        assert pack is not None and len(pack) == 4
        check_pack(h, pack)
        # The cut path, two reserved cycles and the fourth cycle are explicit.
        for i in range(4):
            path = pack[i]
            assert h[path[-1]] >> path[0] & 1
            assert not (maskof(path) & maskof(pack[(i+1) % 4]))
        c = shortest(h, s)
        cm = maskof(c)
        out = s ^ cm
        parents = maskof(v for v in bits(out) if h[v] & cm)
        counts['peel'] += int(all((h[v] & cm).bit_count() <= 2 for v in bits(out)))
        counts['no entry'] += int(find_pack(h, out & ~parents, 2) is not None)
        counts['irregular'] += int(any(i.bit_count() != 7 for i in reverse(h)))
        greedy = []
        for _ in range(4):
            a = shortest(h, s)
            if a is None:
                break
            greedy.append(a)
            s ^= maskof(a)
        check_pack(h, greedy)
        counts['greedy'] += int(len(greedy) == 4)
    assert (len(samples), counts["peel"], counts["no entry"], counts["greedy"], counts["irregular"]) == (283, 143, 166, 282, 189)
    print("STRESS ", len(samples), dict(Counter(t for t, h in samples)), dict(counts))


def two_routes(d, interior, pairs):
    """Paired DAG linkage, splitting each start and finish into formal terminals."""
    order = []
    s = interior
    while s:
        v = next(x for x in bits(s) if not d[x] & s)
        order.append(v)
        s ^= 1 << v
    states = {tuple(a for a, b in pairs)}
    for v in reversed(order):
        new = set(states)
        for p in states:
            for i, x in enumerate(p):
                if d[x] >> v & 1:
                    new.add(p[:i]+(v,)+p[i+1:])
        states = new
    return any(all(d[x] >> b & 1 for x, (_, b) in zip(p, pairs)) for p in states)


def triangle_link():
    checked = 0
    for r in range(4):
        c = (0, 1, 2)
        allowed = [(i, j) for i in c for j in range(3, 3+r)] + list(combinations(range(3, 3+r), 2))
        # Ternary choices across the boundary, binary inside a fixed DAG order.
        for z in range(3**(3*r)*2**(r*(r-1)//2)):
            arcs = list(cycle_edges(c))
            for i, (a, b) in enumerate(allowed):
                z, digit = divmod(z, 3 if i < 3*r else 2)
                if digit:
                    arcs.append((a, b) if digit == 1 else (b, a))
            d = graph(3+r, arcs)
            inside = full(3+r) ^ 7
            # At six vertices two cycles in an orientation must be complementary triples.
            brute = r == 3 and any(not acyclic(d, s) and not acyclic(d, 63 ^ s)
                                   for s in (7, 11, 13, 19, 21, 25, 35, 37, 41, 49))
            linked = any(two_routes(d, inside, [(a, a), (b, b)]) or
                         two_routes(d, inside, [(a, a), (f, b)])
                         for a, b, f in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
            assert linked == brute
            if r == 3:
                assert (find_pack(d, 63, 2) is not None) == brute
            checked += 1
    d = (998, 1004, 1016, 1009, 995, 31936, 32128, 32512, 32288, 31840,
         6175, 12319, 24607, 17439, 3103)
    p = [(0, 1, 3), (2, 5, 10), (4, 6, 11)]
    check_pack(d, p)
    vertices = full(15)
    for t in p:
        assert shortest(d, vertices) == t
        vertices ^= maskof(t)
    arcs = [(i, j) for i, row in enumerate(d) for j in bits(row)]
    assert len(arcs) == 105 and all((j//5-i//5) % 3 == 1 or
                                    (j//5 == i//5 and (j-i) % 5 in (1, 2)) for i, j in arcs)
    assert Counter((d[a] & d[b] & d[c]).bit_count() for a, b, c in triangles(arcs)) == {0: 125, 5: 15}
    rem = full(15) ^ maskof(v for t in p for v in t)
    assert valid(d) and acyclic(d, rem)
    assert not two_routes(d, rem, [(4, 4), (11, 6)])
    assert two_routes(d, rem, [(6, 6), (4, 11)])
    check_pack(d, p[:2]+[(4, 7, 11), (6, 8, 9)])
    print("TRIANGLE LINK  fixed DAG tests", checked, "and a repaired cut at 15; all 140 no-entry tests fail")


def pairings(xs):
    if not xs:
        yield ()
        return
    for j in range(1, len(xs)):
        for p in pairings(xs[1:j]+xs[j+1:]):
            yield ((xs[0], xs[j]),)+p


def shadow(family):
    return {s ^ (1 << i) for s in family for i in bits(s)}


def parity_families(p):
    even, odd = set(), set()
    for word in product((0, 1), repeat=len(p)):
        (odd if sum(word) % 2 else even).add(maskof(e[i] for e, i in zip(p, word)))
    return even, odd


def cube_check():
    ref = parity_families(tuple((2*i, 2*i+1) for i in range(5)))[0]
    assert len(shadow(ref)) == 80
    total, candidates = 0, []
    for x in range(10):
        possible = []
        for p in pairings(tuple(i for i in range(11) if i != x)):
            for h in parity_families(p):
                total += 1
                if len(shadow(h | ref)) == 5*len(h | ref):
                    assert len(h & ref) == 4
                    possible.append(h)
        assert len(possible) == 6
        candidates.append(possible)
    tested = 0
    for a, b in combinations(candidates, 2):
        for u, v in product(a, b):
            assert len(shadow(u | v)) < 5*len(u | v)
            tested += 1
    assert (total, tested) == (18900, 1620)
    other = parity_families(((1, 10), (2, 4), (3, 5), (6, 9), (7, 8)))[0]
    assert other in candidates[0]
    bad = ref | other
    assert len(bad) == 28 and len(shadow(bad)) == 140
    ground = full(11)
    blocked = []
    for x in range(11):
        s = ground ^ (1 << x)
        if any(a <= bad or b <= bad for a, b in
               (parity_families(p) for p in pairings(tuple(bits(s))))):
            blocked.append(x)
    assert blocked == [0, 10]
    # Four distinct parallel copies of an independent 4-set of the sparse restriction.
    # The second four vertices of every pair are original points, indices 11..14 are copies.
    def rank(s):
        a = (s & ground) | (s >> 11)
        return min(5, a.bit_count()) - int(a in bad)
    assert all(s.bit_count() < 3*rank(s) for s in range(1, full(15)))
    f = full(15) ^ ground
    extensions = [x for x in range(11) if rank(f | (1 << x)) == 5]
    assert extensions == list(range(4, 11)) and set(extensions)-set(blocked)
    good = next(x for x in extensions if x not in blocked)
    residual = ground ^ (1 << good)
    assert all(any(rank(t) == rank(residual ^ t) == 5 for t in a | b)
               for a, b in (parity_families(p) for p in pairings(tuple(bits(residual)))))
    # Ordinary components of three involutions, and the exceptional 3- and 7-point components.
    def comparison(matchings):
        choices = []
        for i, j in ((0, 1), (1, 2), (2, 0)):
            p, q = matchings[i], matchings[j]
            a, b = (set.union(*parity_families(m)) for m in (p, q))
            choices.append(a & b)
        return {sum((u ^ v).bit_count()//2 for u, v in cycle_edges(t)) % 2
                for t in product(*choices)}
    assert comparison([[(1, 2)], [(2, 0)], [(0, 1)]]) == {1}
    assert comparison([[(1, 3), (2, 4), (5, 6)], [(0, 3), (2, 5), (4, 6)],
                       [(0, 4), (1, 5), (3, 6)]]) == {0}
    for n, jumps, val in ((4, (1, 2, 3), 1), (8, (1, 2, 4), 0)):
        assert comparison([[(j, j ^ s) for j in range(n) if j < j ^ s] for s in jumps]) == {val}
    # In rank 3 the seven nonzero binary vectors give a bad deletion at every point.
    for x in range(1, 8):
        p = [(i, i ^ x) for i in range(1, 8) if i < (i ^ x)]
        assert any(all(a ^ b ^ c == 0 for a, b, c in map(lambda t: tuple(bits(t)), family))
                   for family in parity_families(p))
    print("PAIRINGS  18900 candidates, 60 compatible, 1620 pairs, no third; sharp", blocked,
          "extensions", extensions)


def patches():
    octa = {(x, y) for x, y in permutations(range(6), 2) if (y//2-x//2) % 3 == 1}
    patch = octa - {(0, 2)}
    def boundary(edges, s):
        return sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
    assert len(octa) == 12
    for s in range(1, 63):
        assert boundary(octa, s) >= 4
        assert boundary(patch, s) >= 4-((s ^ (s >> 2)) & 1)
    def divergence(edges, i):
        return sum((x == i)-(y == i) for x, y in edges)
    assert [divergence(patch, i) for i in range(6)] == [-1, 0, 1, 0, 0, 0]
    enlarged = set(cycle_edges((0, 1, 2)))
    for j, (u, v) in enumerate(cycle_edges((0, 1, 2))):
        ids = [v, 3+4*j, u, 4+4*j, 5+4*j, 6+4*j]
        enlarged.update((ids[x], ids[y]) for x, y in patch)
    assert len(enlarged) == 36 and all((v, u) not in enlarged for u, v in enlarged)
    assert not any(divergence(enlarged, i) for i in range(15))
    assert min(boundary(enlarged, s) for s in range(1, full(15))) == 4
    print("PATCH  62 pole cuts and 32766 enlarged cuts")


def woodall():
    # In units of k the least contribution of a crossing packet is its signed charge.
    for k in range(2, 23):
        for w in range(1, k):
            assert min(k*int(i < w)-w for i in range(k)) == -w
            assert min(w-k*int(i < w) for i in range(k)) == -(k-w)
            assert w + (k-w) == k
        for u in range(1, k+1):
            for rem in range(u+1):
                for bit in {rem//u, (rem+u-1)//u}:
                    assert 0 <= rem-bit <= u-1
    # Exercise (1) on general shores, including incoming edges and movable hubs.
    # A packet of colors uses the same directed edge in the two networks.
    # Each extra hub receives one unit of every color. Each original bundle has k arcs.
    signed = 0
    for k in range(2, 12):
        original = [(a, b, c) for a, b in ((0, 1), (1, 2), (2, 3)) for c in range(k)]
        helper = []
        for h, sink in ((4, 1), (5, 2)):
            for c in range(k):
                u = (sink+1+c % 3) % 4
                helper.append((u, h, {c}))
                original.append((u, sink, c))
        for u, v, colors in ((3, 0, set(range(k-1))), (2, 1, set(range(1, k, 2)))):
            helper.append((u, v, colors))
            original.extend((u, v, c) for c in colors)
        for x in range(1, full(4)):
            def jump(a, b, y):
                return (y >> a & 1)-(y >> b & 1)
            cuts = [sum(jump(a, b, x) for a, b, j in original if j == c) for c in range(k)]
            entering = sum(jump(a, b, x) < 0 for a, b, _ in original)
            costs = []
            for y in (x, x+16, x+32, x+48):
                partial = sum(jump(a, b, y)*len(cs) for a, b, cs in helper)
                charges = sum(len(cs) if jump(a, b, y) > 0 else k-len(cs)
                              for a, b, cs in helper if jump(a, b, y))
                costs.append(charges)
                for c in range(k):
                    flow = sum(jump(a, b, y) for a, b, cs in helper if c in cs)
                    assert k*cuts[c] == sum(cuts)-partial+k*flow >= sum(cuts)-charges
                    reversed_in = sum(jump(a, b, x)*(1-2*int(c == j)) < 0
                                      for a, b, j in original)
                    assert reversed_in == entering+cuts[c]
                    signed += 1
            assert k*min(cuts) >= sum(cuts)-min(costs)
            if min(costs) < sum(cuts)+k*entering:
                assert min(cuts)+entering > 0
    assert signed == 3640
    odd = {(0, 0, 0)}
    for f in range(1, 10):
        odd = {tuple(v+int(i != j) for i, v in enumerate(t)) for j in range(3) for t in odd}
        assert all(sum(t) == 2*f for t in odd)
        assert any(min(t) >= 6 and all(v % 2 == 0 for v in t) for t in odd) == (f == 9)
    checked = 0
    for k, m in ((3, 1), (3, 5), (4, 3), (5, 2), (6, 2)):
        n = k*m
        sinks = [[(i, c) for c in range(k-1)]+[((i+1) % n, k-1)] for i in range(n)]
        extra = [[(k*j+c, c) for c in range(k)] for j in range(m)]
        stars = sinks+extra
        assert all(sorted(c for x, c in t) == list(range(k)) for t in stars)
        assert set(Counter(x for t in stars for x, c in t).values()) == {k+1}
        assert sum((k+1) % k for _ in range(n)) == k*m
        assert sum((-k-1) % k for _ in range(n)) == (k-1)*k*m
        # A neutral hub per extra star, one unit per supplier, same color as at extra.
        for s in range(1, full(n)):
            cut = [0]*k
            cost = 0
            aux = [0]*k
            for j, t in enumerate(stars):
                if all((s >> i) & 1 for i, c in t):
                    continue
                for i, c in t:
                    if s >> i & 1:
                        cut[c] += 1
                        if j >= n:
                            cost += 1
                            aux[c] += 1
            runs = sum(s >> i & 1 and not s >> ((i+1) % n) & 1 for i in range(n))
            complete = sum(all(s >> i & 1 for i, c in t) for t in extra)
            assert cost == s.bit_count()-k*complete and sum(cut) == k*runs+cost
            assert min(cut) >= runs >= 1
            assert all(k*cut[i] == sum(cut)-cost+k*aux[i] for i in range(k))
            checked += 1
    print("CUTS  signed extensions", signed, "parity barrier 9; ring ideal minima", checked)


def slack_checks():
    # Prices of tight cover rows. All order types occur already on the finite grid.
    for row in product(range(13), repeat=3):
        if sum(row) != 12:
            continue
        a = sum(0 < x < 6 for x in row)
        c = sum(6 < x < 12 for x in row)
        price = sum(1 if 0 < x < 6 else 2*int(x >= 6) for x in row)
        assert c <= a and price <= 4-2*int(12 in row)
    for p in range(3, 201):
        left = p//2
        right = p-left
        assert 2*(left*(left-1)+right*(right-1)) <= (p-1)**2
        assert F(1, 3)*(1-F(1, 2*p))-F(1, 6*p) == F(1, 3)*(1-F(1, p))
    assert F(7, 24)-F(1, 24) == F(1, 4)
    # Both cover savings dominate one tenth of the square root when their class is large.
    assert F(2, 36*4) >= F(1, 100) and F(1, 16*4) >= F(1, 100)
    assert F(6, 36) >= F(15, 200)**2
    for n in range(1, 90):
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(min(a, n-a-b)+1):
                    d = n-a-b-c
                    bound = a+ b+2*c+2*d  # upper bound on 2Y
                    assert 8*max(a, b, d) >= bound
    for m in range(1, 500):
        assert 3*((m+1)//2) >= m+1
    for q in range(1, 401):
        for r in (0, 1, q*q-1):
            b = q**3+r
            t = q*q*(b//(q*q))
            assert q*t >= (q-1)*b
            assert q*t*t*(q-3) >= b*b*q*(q-5)
    assert 2*F(5, 100) <= F(1, 10) and 3*F(5, 100) <= 2*F(1, 10)
    assert 2*(1-F(5, 100)) > F(42, 25)
    print("ROUNDING  cover margins, port truncation and loss identities OK")


def ch_moment(d):
    n = len(d)
    r = d[0].bit_count()
    assert all(row.bit_count() == r for row in d)
    inn = reverse(d)
    gamma = n*(n-1)//2-n*r
    gsum = sq = extra = other = inside = 0
    for i, j in combinations(range(n), 2):
        assert not ((d[i] >> j) & (d[j] >> i) & 1)
        a, b = d[i] & inn[j], d[j] & inn[i]
        if (d[i] | inn[i]) >> j & 1:
            assert not (a if d[j] >> i & 1 else b)
            continue
        k, ell = a.bit_count(), b.bit_count()
        gsum += k+ell
        if a and b:
            assert 2*r*(k+ell-r) <= k*k+ell*ell
            for m in (a, b):
                e = sum((d[u] & m).bit_count() for u in bits(m))
                assert 2*e <= m.bit_count()
                sq += m.bit_count()**2
                extra += e
                other += m.bit_count()*(m.bit_count()-1)//2-e
    for m in d:
        inside += r*(r-1)//2-sum((d[u] & m).bit_count() for u in bits(m))
    assert 2*gsum == n*r*(r+1)+2*inside
    assert 2*r*(gsum-r*gamma) <= sq <= gsum+2*(extra+other)
    assert other <= r*inside and 2*extra <= gsum and 3*r+1 <= n
    return extra


def moments_and_boundary():
    for size in range(3, 14):
        n = size*4
        d = graph(n, [(i, j) for i, j in permutations(range(n), 2)
                      if (j//size-i//size) % 4 == 1 or
                      (i//size == j//size and i % size % 2 == 0 and j == i+1)])
        h = tuple(v & ~(1 << ((i//size+1) % 4*size)) if v.bit_count() > size else v
                  for i, v in enumerate(d))
        assert ch_moment(h) > 0
    # Union of two matchings on a four-point boundary. Same sizes, different cycle ranks.
    matchings = list(pairings(tuple(range(4))))
    tested = 0
    for p, q in product(matchings, repeat=2):
        parent = list(range(8))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        nullity = 0
        for j, (u, v) in enumerate(p+q):
            for e in (u, v):
                if root(e) == root(j+4):
                    nullity += 1
                else:
                    parent[root(e)] = root(j+4)
        assert nullity == 4-2-2+len({root(i) for i in range(4)}) == 1+int(p == q)
        tested += 1
    # Two length-two paths through distinct private vertices on a three-point boundary.
    for p, q in product(combinations(range(3), 2), repeat=2):
        h = graph(5, [(x, y) for v, pair in enumerate((p, q), 3)
                      for u in pair for x, y in ((u, v), (v, u))])
        parts = {reach(h, v) for v in range(5)}
        assert 4-5+len(parts) == 3-2-2+len(parts) == int(p == q)
        tested += 1
    print("MOMENTS  11 trims with adjacent parallels; boundary tests", tested)


if __name__ == "__main__":
    cube_check()
    patches()
    woodall()
    cayley()
    obstruction_and_lift()
    triangle_link()
    stress()
    templates()
    absorber()
    slack_checks()
    square_tests()
    moments_and_boundary()

