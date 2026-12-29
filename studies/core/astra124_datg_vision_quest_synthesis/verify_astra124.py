#!/usr/bin/env python3
"""Independent integer replay for DATG study 124. No repository imports."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def sides(face):
    return zip(face, face[1:] + face[:1])


def ring(n):
    return list(sides(list(range(n))))


def rows(n, arcs):
    out = [[] for _ in range(n)]
    for x, y in arcs:
        out[x].append(y)
    return out


def reverse(arcs):
    return [(y, x) for x, y in arcs]


def dist(n, arcs, s):
    out = rows(n, arcs)
    d = {s: 0}
    q = deque([s])
    while q:
        u = q.popleft()
        for v in out[u]:
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    return d


def strong(n, arcs):
    return all(len(dist(n, e, 0)) == n for e in (arcs, reverse(arcs)))


def topo(n, arcs):
    out = rows(n, arcs)
    deg = [len(z) for z in rows(n, reverse(arcs))]
    order = [u for u in range(n) if not deg[u]]
    for u in order:
        for v in out[u]:
            deg[v] -= 1
            if not deg[v]:
                order.append(v)
    return order if len(order) == n else None


def dag(n, arcs, vertices):
    return topo(n, [(x, y) for x, y in arcs if x in vertices and y in vertices]) is not None


def flip(arcs, flags):
    assert len(arcs) == len(flags)
    return [(v, u) if t else (u, v) for (u, v), t in zip(arcs, flags)]


def certify(n, arcs, labels, dual=None):
    rank = []
    for k in range(3):
        rev = [t == k for t in labels]
        order = topo(n, flip(arcs, rev))
        assert order
        rank.append({x: i for i, x in enumerate(order)})
        if dual is not None:
            assert strong(1 + max(max(e) for e in dual), flip(dual, rev))
    for u, v in arcs:
        assert sum(r[u] < r[v] for r in rank) == 2


def sphere(n, arcs, triangles):
    """Reconstruct coherent face walks. Check closed links, not just Euler."""
    assert set(range(n)) == {x for e in arcs for x in e}
    assert all(x != y for x, y in arcs)
    assert len(set(arcs + reverse(arcs))) == 2 * len(arcs)
    incidence = defaultdict(list)
    for i, face in enumerate(triangles):
        assert len(set(face)) == len(face) == 3
        for x, y in sides(face):
            incidence[min(x, y), max(x, y)].append((i, int(x > y)))
    assert len(incidence) == len(arcs) and n - len(arcs) + len(triangles) == 2
    adj = defaultdict(list)
    for (i, s), (j, t) in incidence.values():
        adj[i].append((j, 1 ^ s ^ t))
        adj[j].append((i, 1 ^ s ^ t))
    sign = {0: 0}
    todo = [0]
    for i in todo:
        for j, t in adj[i]:
            if j not in sign:
                sign[j] = sign[i] ^ t
                todo.append(j)
            assert sign[j] == sign[i] ^ t
    assert len(todo) == len(triangles)
    face_of = {}
    links = [{} for _ in range(n)]
    for i, face in enumerate(triangles):
        a, b, c = face[::-1] if sign[i] else face
        for u, v, w in [(a, b, c), (b, c, a), (c, a, b)]:
            assert (u, v) not in face_of
            face_of[u, v] = i
            links[v][u] = w
    for link in links:
        y = next(iter(link))
        seen = set()
        while y not in seen:
            seen.add(y)
            y = link[y]
        assert y == next(iter(link)) and seen == set(link)
    return [(face_of[u, v], face_of[v, u]) for u, v in arcs]


def loads(n, edges):
    val = [0] * n
    for u, v in edges:
        val[u] += 1
        val[v] += 2
    return tuple(val)


def tails(n, edges):
    return tuple(map(len, rows(n, edges)))


def cuts(n, edges):
    for mask in range(1, (1 << n) - 1):
        inside = [i for i in range(n) if mask >> i & 1]
        out = sum(x in inside and y not in inside for x, y in edges)
        inc = sum(x not in inside and y in inside for x, y in edges)
        both = sum(x in inside and y in inside for x, y in edges)
        yield inside, out, inc, both


def bits(n, arcs, c, marks):
    g = [[] for _ in range(n)]
    for (u, v), t in zip(arcs, c):
        if u not in marks and v not in marks:
            g[u].append((v, t))
            g[v].append((u, t))
    p = {}
    for s in range(n):
        if s in marks or s in p:
            continue
        p[s] = 0
        queue = [s]
        for u in queue:
            for v, t in g[u]:
                if v not in p:
                    p[v] = p[u] ^ t
                    queue.append(v)
                assert p[v] == p[u] ^ t
    return p


def split_labels(arcs, c, p):
    # Second orientation directs available edges from bit 0 to bit 1.
    result = []
    for (x, y), t in zip(arcs, c):
        if not t:
            result.append(0)
        else:
            bit = p[x] if x in p else 1 - p[y]
            result.append(1 if bit else 2)
    return result


def metric(n, arcs, c):
    inf = 3 * n
    d = [[inf] * n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for (x, y), t in zip(arcs, c):
        d[x][y] = t
        d[y][x] = 2 - t
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    assert all(d[u][v] + d[v][u] >= 2 for u, v in combinations(range(n), 2))
    return d


def switched(n, arcs, c, a, b, dual=None):
    h = topo(n, flip(arcs, c))
    assert h
    d = metric(n, arcs, c)
    need = d[a][b] == d[b][a] == 1
    if need:
        old = c
        front = set(h[:min(h.index(a), h.index(b)) + 1])
        c = [t + int(u in front) - int(v in front) for (u, v), t in zip(arcs, c)]
        assert set(c) <= {0, 1} and topo(n, flip(arcs, c))
        after = metric(n, arcs, c)
        for i, j in product(range(n), repeat=2):
            assert after[i][j] == d[i][j] + int(i in front) - int(j in front)
        assert {after[a][b], after[b][a]} == {0, 2}
        if dual:
            nf = 1 + max(max(e) for e in dual)
            assert tails(nf, flip(dual, c)) == tails(nf, flip(dual, old))
    p = bits(n, arcs, c, {a, b})
    certify(n, arcs, split_labels(arcs, c, p), dual)
    return need


def bipyramid(m):
    edges = ring(m) + [(i, j) for i in (m, m + 1) for j in range(m)]
    faces = [(a, i, j) for a in (m, m + 1) for i, j in ring(m)]
    return edges, faces


def box_replay():
    edges, faces = bipyramid(4)
    g = sphere(6, edges, faces)
    # All realizable strongly-oriented degree rows. One H per row suffices.
    rep = {}
    orientations = []
    for f in product(range(2), repeat=12):
        dual = flip(g, f)
        orientations.append((f, dual, loads(8, dual)))
        if strong(8, dual):
            rep.setdefault(tails(8, dual), f)
    assert all(min(o + 2 * i, i + 2 * o) >= 3 for _, o, i, _ in cuts(8, g))
    cache = {}
    moves = 0
    for f, dual, d in orientations:
        if d not in cache:
            box = list(product(*(range(v // 3, (v + 2) // 3 + 1) for v in d)))
            box = [x for x in box if x in rep]
            feasible = set(box)
            a, b, z = next((x, y, z) for x in box for y in box
                           if (z := tuple(v - i - j for v, i, j in zip(d, x, y))) in feasible)
            for X, _, _, internal in cuts(8, g):
                for row in (a, b, z):
                    assert sum(row[i] for i in X) >= internal + 1
            row = next(x for x in (a, b, z) if sum(d[i] - x[i] for i in range(4)) % 2 == 0)
            cache[d] = rep[row]
        c = [u ^ v for u, v in zip(f, cache[d])]
        moves += switched(6, flip(edges, f), c, 4, 5, dual)
    assert (len(orientations), len(cache), moves) == (4096, 2656, 767)
    print("Octahedron | orientations, degree vectors, prefix switches:",
          len(orientations), len(cache), moves)


def cube():
    # Faces of the cube become vertices of its octahedral dual.
    g = [(4, 0), (7, 3), (3, 0), (7, 4), (5, 1), (1, 0),
         (4, 5), (6, 2), (1, 2), (5, 6), (3, 2), (6, 7)]
    faces = [set(q) for q in [(0, 1, 2, 3), (4, 5, 6, 7)] +
             [(i, j, j + 4, i + 4) for i, j in ring(4)]]
    witness = list(map(int, "002011021000"))
    edges, tri = bipyramid(4)
    dual = sphere(6, edges, tri)
    idx = [next(i for i, t in enumerate(dual) if set(t) == set(e)) for e in g]
    arcs = flip([edges[i] for i in idx], [e != dual[i] for e, i in zip(g, idx)])
    certify(6, arcs, witness, g)
    triple = [(2, 1, 2, 1, 2, 1, 1, 2), (2, 2, 2, 1, 1, 2, 1, 1),
              (2, 1, 2, 2, 1, 1, 2, 1)]
    d = loads(8, g)
    assert tuple(map(sum, zip(*triple))) == d
    assert tails(8, flip(g, [v != 0 for v in witness])) == triple[0]
    assert all(sum(d[i]-triple[0][i] for i in f) % 2 == 0 for f in faces[:2])
    for a in triple:
        assert all(t//3 <= v <= (t+2)//3 for t, v in zip(d, a))
        assert all(sum(a[i] for i in X) >= 1+t for X, _, _, t in cuts(8, g))
    for graph in (g, reverse(g)):
        d = loads(8, graph)
        assert d in [(6, 4, 6, 4, 4, 4, 4, 4), (3, 5, 3, 5, 5, 5, 5, 5)]
        data = list(cuts(8, graph))
        assert min(o + i for _, o, i, _ in data) == 3
        ok = []
        for a in product(*(range(z // 3, (z + 2) // 3 + 1) for z in d)):
            if sum(a) != 12:
                continue
            if all(1 + t <= sum(a[x] for x in X) <= sum(d[x] for x in X) - 2*t - 2
                   for X, _, _, t in data):
                odd = {x for x in range(8) if (d[x] - a[x]) % 2}
                assert not any(odd <= f for f in faces)
                ok.append(a)
        assert ok
    print("Cube | both polarities fail the one-face box test")


def frozen():
    arcs = [(0, 2), (2, 1), (1, 3), (3, 0), (4, 2), (4, 3)]
    c = [1, 0, 1, 0, 0, 0]
    p = bits(5, arcs, c, {0, 1})
    assert p[2] == p[3]
    for i in range(2):
        j = split_labels(arcs, c, {x: v ^ i for x, v in p.items()})
        assert len(set(j[:4])) == 2
    assert switched(5, arcs, c, 0, 1)
    edges, faces = bipyramid(3)
    e = [(0, 1), (1, 2), (0, 2), (3, 0), (3, 1), (2, 3), (4, 0), (1, 4), (4, 2)]
    sphere(5, e, faces)
    assert {frozenset(a) for a in e} == {frozenset(a) for a in edges}
    assert dist(5, e + reverse(e), 3)[4] == 2
    assert not any(all(dag(5, e, {3, 4} | {v for v in range(3) if w[v] == t})
                       for t in range(2)) for w in product(range(2), repeat=3))
    assert dag(5, e, {3, 4}) and dag(5, e, {0, 1, 2})
    print("Frozen bit rule and sharp simultaneous precoloring threshold | passed")


def height_tests():
    # Check (2) independently by exhausting normalized integer heights. In a
    # connected four-vertex graph every feasible height has range at most 3.
    passed = failed = 0
    for base in (ring(4), ring(4)+[(0, 2)], ring(3)+[(1, 3)], [(0, i) for i in (1, 2, 3)]):
        steps = set(base + reverse(base))
        walks = [list(sides(v)) for r in range(2, 5) for v in permutations(range(4), r)
                 if min(v) == v[0] and set(sides(v)) <= steps]
        for word in product(range(2), repeat=len(base)):
            hgraph = flip(base, word)
            if not topo(4, hgraph):
                continue
            sources = []
            for h in product(range(4), repeat=4):
                if min(h):
                    continue
                c = [h[x]-h[y] for x, y in hgraph]
                if set(c) <= {0, 1}:
                    result = flip(hgraph, c)
                    assert topo(4, result)
                    sources.append(set(range(4)) - {v for _, v in result})
            for mask in range(16):
                marks = {x for x in range(4) if mask >> x & 1}
                if any(x in marks and y in marks for x, y in base):
                    continue
                ok = all(sum(int(e in hgraph)-int(e[0] in marks) for e in w) >= 0
                         for w in walks)
                assert ok == any(marks <= s for s in sources)
                passed += ok
                failed += not ok
    assert passed and failed
    print("Integer source switches | feasible, infeasible:", passed, failed)


def orient_copies(edges, demand, j):
    """Assign tails to j copies of each edge by reversing excess paths."""
    graph = [list(e) for e in edges for _ in range(j)]
    n = len(demand)
    excess = [a - b for a, b in zip(tails(n, graph), demand)]
    assert min(demand) >= 0 and sum(excess) == 0
    out = [set() for _ in range(n)]
    for i, (u, _) in enumerate(graph):
        out[u].add(i)
    for s in range(n):
        while excess[s] > 0:
            parent = {s: None}
            queue = [s]
            for u in queue:
                if excess[u] < 0:
                    break
                for i in sorted(out[u]):
                    v = graph[i][1]
                    if v not in parent:
                        queue.append(v)
                        parent[v] = i
            else:
                raise AssertionError("unreachable deficit")
            excess[u] += 1
            excess[s] -= 1
            while u != s:
                i = parent[u]
                x, y = graph[i]
                assert y == u
                out[x].remove(i)
                out[y].add(i)
                graph[i].reverse()
                u = x
    assert tails(n, graph) == tuple(demand)
    return graph


def balanced_rows(edges, demand, groups, j=3):
    """Decompose the copies, preserving all nested cluster counts."""
    oriented = orient_copies(edges, demand, j)
    n = len(demand)
    root = frozenset(range(n))
    leaf = [frozenset([v]) for v in range(n)]
    family = {frozenset(g) for g in groups if g} | set(leaf) | {root}
    hierarchy = sorted(family, key=lambda g: (len(g), sorted(g)))
    assert hierarchy[-1] == root
    assert all(not a & b or a <= b for a, b in combinations(hierarchy, 2))
    pending = {g: [] for g in family}
    for i, (x, _) in enumerate(oriented):
        pending[leaf[x]].append(i)
    bundles = []
    left = len(edges)
    for g in hierarchy:
        seq = pending[g]
        r = len(seq) % j
        assert r == sum(demand[x] for x in g) % j
        bundles.extend(seq[t:t+j] for t in range(0, len(seq)-r, j))
        if r:
            parent = next(h for h in hierarchy if g < h)
            connector = list(range(j*left, j*(left+1)))
            bundles.append(seq[-r:] + connector[r:])
            pending[parent].extend(connector[:r])
            left += 1
    assert len(bundles) == left
    assert sorted(i for b in bundles for i in b) == list(range(j*left))
    answer = []
    for k in range(j):
        match = {}
        for start in range(left):
            assert len(bundles[start]) == j-k
            pred = {start: None}
            queue = [start]
            for t in queue:
                for i in bundles[t]:
                    e = i // j
                    if e not in match:
                        break
                    nxt = match[e][0]
                    if nxt not in pred:
                        pred[nxt] = (t, i)
                        queue.append(nxt)
                else:
                    continue
                break
            else:
                raise AssertionError("augmenting path missing")
            while True:
                match[i // j] = (t, i)
                if t == start:
                    break
                t, i = pred[t]
        assert len(match) == left
        for t, i in match.values():
            bundles[t].remove(i)
        answer.append([int(oriented[match[e][1]][0] != arc[0])
                       for e, arc in enumerate(edges)])
    vals = [tails(n, flip(edges, f)) for f in answer]
    for g in hierarchy:
        seq = [sum(val[x] for x in g) for val in vals]
        assert max(seq) - min(seq) <= 1 and sum(seq) == sum(demand[x] for x in g)
    return answer


def hierarchy_tests():
    # Enumerate every edge multiplicity split on a cycle, plus loops and parallels.
    e = list(combinations(range(4), 2))
    clusters = [{0, 1}, {0, 1, 2}]
    tested = 0
    for j in (1, 2, 3, 4, 5):
        for counts in product(range(j+1), repeat=4):
            g = ring(4)
            b = [counts[x] + j - counts[x-1] for x in range(4)]
            balanced_rows(g, b, clusters, j)
            tested += 1
        balanced_rows(e + [(0, 0), (0, 1)], [2*j, 2*j, 2*j, 2*j], clusters, j)
    assert tested == 2274
    print("Nested orientation balances | indexed cycle instances:", tested)


def reserve_shores(g, d, star, u, arows):
    """Check (3) through (5) by counting the crossing edges on every shore."""
    m = len(d)
    star_ids = set(star)
    total = 0
    for X, out, inc, internal in cuts(m, g):
        side = set(X)
        boundary = [i for i, (x, y) in enumerate(g) if (x in side) != (y in side)]
        count = len(star_ids.intersection(boundary))
        marked_internal = sum(g[i][0] in side and g[i][1] in side for i in star_ids)
        s, r = divmod(count, 2)
        assert not r and sum(u[i] for i in X) == marked_internal + s
        k = out + 2*inc
        assert k == sum(d[i] for i in X) - 3*internal and k >= 3*s
        slack = sum(d[i]-3*u[i] for i in X) - 3*(internal-marked_internal)
        assert slack == k-3*s
        vals = [sum(a[i] for i in X)-internal for a in arows]
        assert sum(vals) == k and min(vals) >= s
        for v in vals:
            assert k-v >= 2*s
            if s == 0:
                assert abs(3*v-k) <= 2 and v >= 1 and k-v >= 2
        total += 1
    assert total == (1 << m)-2
    print("Marked cut inequalities | shores:", total)


def marked(arcs, faces, marks, signed_only=False):
    n = 1 + max(max(e) for e in arcs)
    g = sphere(n, arcs, faces)
    m = len(faces)
    d = loads(m, g)
    owner = []
    for face in faces:
        members = set(face) & marks
        assert len(members) <= 1
        owner.append(next(iter(members), None))
    groups = [{i for i, t in enumerate(owner) if t == a} for a in sorted(marks)]
    unmarked = {i for i, t in enumerate(owner) if t is None}
    assert all(d[i] % 3 == 0 for i in unmarked)
    assert sum(sum(d[i] for i in part) % 3 != 0 for part in groups) <= 2
    distance = min(dist(n, arcs + reverse(arcs), x)[y] for x, y in combinations(marks, 2))
    assert distance == 2 if signed_only else distance >= 3
    if signed_only:
        # Enumerate each simple traversal starting at its smallest vertex.
        nb = rows(n, arcs + reverse(arcs))
        def extend(path, cost):
            for y in nb[path[-1]]:
                k = cost + 1 + int((y, path[-1]) in arcs)
                if y == path[0] and len(path) >= 3:
                    assert k >= 3*len(marks.intersection(path))
                elif y > path[0] and y not in path:
                    extend(path + [y], k)
        for x in range(n):
            extend([x], 0)
    free = [i for i, (x, y) in enumerate(arcs) if x not in marks and y not in marks]
    fixed = [i for i, (x, y) in enumerate(arcs) if x in marks or y in marks]
    star = [g[i] for i in fixed]
    cs = [int(arcs[i][1] in marks) for i in fixed]
    u = tails(m, flip(star, cs))
    assert u == tails(m, reverse(flip(star, cs)))
    flags = balanced_rows([g[i] for i in free], [d[i] - 3*u[i] for i in range(m)],
                          groups + [unmarked])
    candidates = []
    arows = []
    for flag in flags:
        c = [None] * len(g)
        for i, val in list(zip(free, flag)) + list(zip(fixed, cs)):
            c[i] = val
        assert topo(n, flip(arcs, c))
        a = tails(m, flip(g, c))
        arows.append(a)
        assert all(3*a[i] == d[i] for i in unmarked)
        if all(sum(d[i] - a[i] for i in part) % 2 == 0 for part in groups):
            candidates.append(c)
    assert candidates
    if m <= 16:
        reserve_shores(g, d, fixed, u, arows)
    c = candidates[0]
    p = bits(n, arcs, c, marks)
    for t in range(2):
        assert dag(n, arcs, marks | {v for v in p if p[v] == t})
    assert all(x not in marks and y not in marks or x in marks
               for x, y in flip(arcs, c))
    certify(n, arcs, split_labels(arcs, c, p), g)
    return d


def cylinder(m, height):
    faces, arcs = [], []
    a, b = m*(height+1), m*(height+1)+1
    for h in range(height+1):
        for i, j in ring(m):
            x, y = h*m+i, h*m+j
            arcs.append((x, y))
            if h < height:
                arcs.extend([(x, x+m), (y+m, x)])
                faces.extend([(x, y, y+m), (x, x+m, y+m)])
            if h in (0, height):
                t = b if h else a
                arcs.append((t, x) if 2*i < m else (x, t))
                faces.append((t, x, y))
    return arcs, faces, {a, b}


def large_maps():
    # Identical mixed spoke directions give signed spacing at distance two.
    edges, faces = bipyramid(3)
    oriented = flip(edges, [int(x >= 3 and y == 0) for x, y in edges])
    marked(oriented, faces, {3, 4}, signed_only=True)
    for m, height in [(4, 1), (7, 6), (13, 12), (19, 18)]:
        arcs, faces, marks = cylinder(m, height)
        d = marked(arcs, faces, marks)
        assert Counter(v % 3 for v in d if v % 3) == {1: m-1, 2: m-1}
        for a in marks:
            assert sum(d[i] for i, f in enumerate(faces) if a in f) % 3
        n = max(marks) + 1
        assert dist(n, arcs + reverse(arcs), min(marks))[max(marks)] == height+2
        assert max(sum(v in f and d[i] % 3 != 0 for i, f in enumerate(faces))
                   for v in range(n)) < 2*(m-1)-1
        # Every triangle is facial, and a disjoint triangular packing lies on the strip.
        nb = [set(r) for r in rows(n, arcs + reverse(arcs))]
        assert sum(len(nb[u] & nb[v]) for u, v in arcs) == 3*len(faces)
        packing = [(h*m+i, h*m+i+1, (h+1)*m+i+1)
                   for h in range(0, height, 2) for i in range(0, m-1, 2)]
        assert len(set(v for tri in packing for v in tri)) == 3*len(packing)
        assert all(set(sides(t)) <= set(arcs) for t in packing)
        print("Cylinder | circumference, height, order, rank, packed:", m, height,
              n, m-1, len(packing))
    # Arbitrarily many balanced groups: place new marks in distant clean triangles.
    arcs, faces, marks = cylinder(13, 12)
    for h in (2, 5, 8):
        x = 13*h
        tri = (x, x+1, x+14)
        faces.remove(tri)
        t = max(marks) + 1
        marks.add(t)
        for i, j in sides(tri):
            arcs.append((t, i))
            faces.append((i, j, t))
    marked(arcs, faces, marks)
    print("Five marked stars | robust dicoloring and exact triple passed")


def three_groups():
    arcs = ring(3) + [(i, 3) for i in range(3)]
    faces = [(0, 1, 2)]
    marks = set()
    for i, j in ring(3):
        a, b, c = i, j, 3
        for r in range(4):
            v = 4 + 4*i + r
            arcs.extend([(b, v), (v, a), (c, v)])
            faces.extend([(a, b, v), (a, c, v)])
            a, b, c = b, c, v
        faces.append((a, b, c))
        marks.add(c)
    d = loads(len(faces), sphere(16, arcs, faces))
    dirty = [i for i, x in enumerate(d) if x % 3]
    assert len(dirty) == 3 and len({d[i] % 3 for i in dirty}) == 1
    assert len({x for i in dirty for x in faces[i]}) == 9
    assert min(dist(16, arcs+reverse(arcs), a)[b] for a, b in combinations(marks, 2)) >= 4
    groups = [[i for i, f in enumerate(faces) if a in f] for a in marks]
    sums = [sum(d[i] for i in g) for g in groups]
    assert len({v % 3 for v in sums}) == 1 and sums[0] % 3
    assert not any(3*sum(vals) == sum(sums) and all((x-y) % 2 == 0 for x, y in zip(sums, vals))
                   for vals in product(*(range(s//3, (s+2)//3+1) for s in sums)))
    # Construct exact orders on the stacked graph by gap insertion.
    orders = [[], [], []]
    for v in range(16):
        adj = {x for x in range(v) if (x, v) in arcs or (v, x) in arcs}
        slots = next(s for s in product(range(v+1), repeat=3)
                     if all(sum(o.index(x) < gap for o, gap in zip(orders, s))
                            == 1 + int((x, v) in arcs) for x in adj))
        for o, gap in zip(orders, slots):
            o.insert(gap, v)
    certify(16, arcs, [next(i for i, o in enumerate(orders) if o.index(x) > o.index(y))
                       for x, y in arcs])
    assert any(dag(16, arcs, w) and dag(16, arcs, set(range(16))-w)
               for r in range(17) for w in map(set, combinations(range(16), r)))
    print("Three separated unbalanced groups | parity obstruction, both targets feasible")


def sector_case(n, arcs, a, b, sectors):
    # Each sector is (vertex set, local arcs). The cyclic order is supplied.
    common = {v for v in range(n) if all((v, x) in arcs or (x, v) in arcs for x in (a, b))}
    assert set().union(*(w for w, _ in sectors)) == set(range(n)) - {a, b}
    assert set().union(*(set(e) for _, e in sectors)) == {e for e in arcs if not {a, b} & set(e)}
    phases = []
    for verts, e in sectors:
        phase = {}
        for u in sorted(verts):
            if u in phase:
                continue
            phase[u] = 0
            queue = [u]
            for v in queue:
                for x, y in e + reverse(e):
                    if x == v:
                        t = (phase[v] + (1 if (x, y) in e else -1)) % 3
                        if y not in phase:
                            phase[y] = t
                            queue.append(y)
                        assert phase[y] == t
        assert set(phase) == verts and len(verts & common) <= 2
        phases.append(phase)
    z = None if dag(n, arcs, common) else min(common)
    blue = {a, b}
    for phase in phases:
        t = phase[z] if z in phase else min({0, 1, 2} - {phase[x] for x in phase if x in common})
        local = {v for v in phase if phase[v] == t}
        assert local & common == ({z} if z in phase else set())
        blue.update(local)
    assert dag(n, arcs, blue) and dag(n, arcs, set(range(n)) - blue)
    return z is not None


def near_tests():
    hits = total = 0
    good = 0
    for m in (3, 4):
        edges, _ = bipyramid(m)
        # All short simple traversals through both poles, rooted at the first.
        full = set(edges + reverse(edges))
        walks = [list(sides((m,) + p)) for size in (4, 5)
                 for p in permutations([m+1] + list(range(m)), size-1)
                 if m+1 in p and set(sides((m,) + p)) <= full]
        for word in product(range(2), repeat=len(edges)):
            e = flip(edges, word)
            sectors = [(set(f), [f]) for f in e[:m]]
            hits += sector_case(m+2, e, m, m+1, sectors)
            costs = [sum(1+int(edge not in e) for edge in walk) for walk in walks]
            paths = {2 + int((m, v) not in e) + int((v, m+1) not in e) for v in range(m)}
            local = len(paths) == 1 and 5 not in costs
            assert local == (min(costs) >= 6)
            if local:
                good += 1
                assert any(all(dag(m+2, e, {m, m+1} | {v for v in range(m) if w[v] == t})
                               for t in range(2)) for w in product(range(2), repeat=m))
            total += 1
    # A channel broken by the edge between poles, and a channel with interiors.
    for m in (4, 9):
        star = [(v, i) for i in range(m) for v in (m, m+1)]
        path = ring(m)[:-1]
        sector_case(m+2, star + path + [(m, m+1)], m, m+1,
                    [(set(e), [e]) for e in path])
        parts = [({i, j, i+m+2}, [(i, i+m+2), (i+m+2, j)]) for i, j in ring(m)]
        sector_case(2*m+2, star + [e for _, local in parts for e in local], m, m+1, parts)
    assert hits == sum(2 * (1 << (2*m)) for m in (3, 4))
    assert total == 4608 and good == 368
    print("Near marks | bipyramids, directed rims recolored:", total, hits)
    print("Distance two | signed spacing and robust color checks:", good)


def qfree(n, arcs, q):
    d = [dist(n, arcs, x) for x in range(n)]
    return all(d[v].get(u, q) >= q for u, v in arcs)


def qk(n, arcs, chosen):
    if any(u in chosen and v in chosen for u, v in arcs):
        return False
    reached = set(chosen)
    for _ in range(2):
        reached = reached | {x for x, y in arcs if y in reached}
    return len(reached) == n


def transfer_tests():
    # For every oriented graph on four vertices, compare the distance test
    # with direct girth after all admissible one-recipient mergers.
    cnt = 0
    for code in product(range(3), repeat=6):
        e = [(u, v) if b == 1 else (v, u)
             for (u, v), b in zip(combinations(range(4), 2), code) if b]
        for u, z in product(range(4), repeat=2):
            if u == z or (z, u) in e:
                continue
            old = [(x, y) for x, y in e if u not in (x, y)]
            parents = {x for x, y in e if y == u}
            new = list(set(old) | {(x, z) for x in parents})
            d = dist(4, old, z)
            w = [1, 2, 3, 4]
            wp = w.copy()
            wp[z] += wp[u]
            for v in set(range(4)) - {u}:
                assert sum(wp[y] for x, y in new if x == v) >= sum(w[y] for x, y in e if x == v)
            for q in (2, 3, 4):
                if qfree(4, e, q):
                    assert qfree(4, new, q) == all(d.get(x, q) >= q for x in parents)
                    cnt += 1
    # p,y,z,r,a,u in cyclic order.
    assert qfree(6, ring(6), 3)
    assert not qfree(6, ring(6)[:4] + [(4, 2)], 3)
    for q in range(2, 11):
        assert qfree(q+1, ring(q+1), q) and not qfree(q, ring(q), q) and strong(q, ring(q))
    for r in (2, 3, 4):
        for n, size in [(3*r, r), (3*r+1, r+1)]:
            assert qfree(n, ring(n), 3*r-1)
            assert next(k for k in range(n+1) if any(qk(n, ring(n), set(s))
                        for s in combinations(range(n), k))) == size
        assert qk(3*r, ring(3*r), set(range(1, 3*r, 3)))
    print("Transfers | exact tests plus gate and coverage obstructions:", cnt)


def simultaneous_tests():
    # Old arcs run forward in a fixed order. New arcs run backward.
    pairs = list(combinations(range(4), 2))
    tested = 0
    for flags in product(range(2), repeat=6):
        base = [edge for edge, present in zip(pairs, flags) if present]
        d = [dist(4, base, x) for x in range(4)]
        for changes in combinations(reverse(pairs), 2):
            (a, b), (c, f) = changes
            # Two changed edges allow two one-node cycles and one two-node cycle.
            best = min(1+d[b].get(a, 5), 1+d[f].get(c, 5),
                       2+d[b].get(c, 5)+d[f].get(a, 5))
            assert all(qfree(4, base + list(changes), q) == (best > q) for q in (2, 3, 4))
            tested += 1
    base = [(0, 1), (2, 3)]
    assert all(topo(4, base+[e]) for e in [(1, 2), (3, 0)])
    assert not qfree(4, base+[(1, 2), (3, 0)], 4)
    print("Two simultaneous changes | comparisons:", tested)


def ch_radius():
    # Study 123, continuous out-prime family. Test closure from every pair.
    for q in range(2, 14):
        for delta in [F(q+2), F(2*q+3, 2)]:
            t = list(range(q+1))
            b, c = q+1, q+2
            path = list(range(q+3, 2*q+3))
            o = path[-1]
            e = ring(q+1) + [(o, i) for i in t] + [(i, c) for i in t]
            e += [(i, b) for i in t[1:]] + [(b, c), (b, path[1]), (c, path[0])]
            e += list(zip(path, path[1:]))
            w = [1]*(q+1) + [1, delta-2] + [delta]*q
            w[1] = 2
            n = len(w)
            out = [set(z) for z in rows(n, e)]
            assert qfree(n, e, q) and strong(n, e) and min(w) >= 1
            assert min(sum(w[i] for i in z) for z in out) >= delta
            mass = sum(w[i] for i, h in dist(n, e, o).items() if 1 <= h <= 2)
            assert mass == q+1+delta < 2*delta and sum(w) >= q*delta+1
            for x, y in combinations(range(n), 2):
                m = {x, y}
                while True:
                    add = set().union(*(out[z] ^ out[x] for z in m)) - m
                    if not add:
                        break
                    m |= add
                assert len(m) == n
    print("Out-prime second balls | integer and half-integer floors passed")


def analytic_tests():
    out = ((1, 2), (2, 3), (3,), (4,), (0,))
    arcs = [(x, y) for x in range(5) for y in out[x]]
    assert qfree(5, arcs, 3) and strong(5, arcs)
    w = [2, 1, 1, 2, 2]
    pi = [F(i, 25) for i in (6, 3, 4, 6, 6)]
    s = [sum(w[y] for y in line) for line in out]
    assert sum(pi) == 1
    x = [F(v, 41) for v in (11, 20, -10, 17, 8)]
    assert sum((-1)**sum(p[i] > p[j] for i, j in combinations(range(5), 2))
               * prod(int(i == v)+3*int(v in out[i]) for i, v in enumerate(p))
               for p in permutations(range(5))) == 82
    value = 0
    for i in range(5):
        assert sum(pi[j] * F(w[i], s[j]) for j in range(5) if i in out[j]) == pi[i]
        assert x[i] + 3*sum(x[j] for j in out[i]) == 1
        r = sum(w[j] for j in range(5) if i != j and i not in out[j] and j not in out[i])
        value += pi[i] * F(r-s[i], s[i])
    assert value == F(-1, 25)
    # Compare stationary reward to return-epoch reward through a transient state.
    for a, b in product(range(1, 8), repeat=2):
        p, r = F(a, 8), F(b, 8)
        # State 0 sends p to 1 and the remainder to 2. State 1 sends to 2.
        # State 2 stays with probability r, returning to 0 otherwise.
        y = F(1, 1-r)
        mat = [(0, p, 1-p), (0, 0, 1), (1-r, 0, r)]
        mu = [1, p, y]
        assert all(sum(mu[i]*mat[i][j] for i in range(3)) == mu[j] for j in range(3))
        trace = [[mat[i][j]+mat[i][2]*y*mat[2][j] for j in range(2)] for i in range(2)]
        assert all(sum(mu[i]*trace[i][j] for i in range(2)) == mu[j] for j in range(2))
        for j in range(3):
            assert sum(mu[i]*(int(i == j)+mat[i][2]*y*int(j == 2))
                       for i in range(2)) == mu[j]
    qr = [(x, (x+i) % 7) for x in range(7) for i in (1, 2, 4)]
    assert len(set(qr + reverse(qr))) == 42
    assert max(r for r in range(8) for s in combinations(range(7), r) if dag(7, qr, set(s))) == 3
    assert all(qk(7, qr, {i}) and sum(v == i for _, v in qr)*2+1 == 7 for i in range(7))
    for w0 in (3, 4):
        # One heavy triangle of the ES minimum-QK relaxation.
        choices = [set(q) for r in range(4) for q in combinations(range(3), r)
                   if qk(3, ring(3), set(q))]
        for q in choices:
            incoming = {x for x, y in ring(3) if y in q}
            e = (w0-1)*len(incoming | q)
            loss = 3*(w0-1)
            assert 7*e + 7*len(incoming) - 6*loss == {3: -1, 4: -5}[w0]
    print("Five-vertex stationary score, trace arithmetic, QR7 |", value, "passed")


def triangles(n, arcs):
    return [{(i, j), (j, k), (k, i)} for i in range(n)
            for j, k in product(range(i+1, n), repeat=2)
            if (i, j) in arcs and (j, k) in arcs and (k, i) in arcs]


def other_walls():
    book = [(0, 1)] + [(1, i) for i in range(2, 5)] + [(i, 0) for i in range(2, 5)]
    t = triangles(5, book)
    assert len(t) == 3 and set.intersection(*t) == {(0, 1)}
    dual = [(i, j) for i, j in combinations(range(len(t)), 2) if t[i] & t[j]]
    matching = max(k for k in range(len(dual)+1) for es in combinations(dual, k)
                   if len({v for e in es for v in e}) == 2*k)
    assert len(dual) == 3 and len(t)-matching == 2
    # K4: explicitly compute edge packing and transversal.
    k4 = [set(combinations(t, 2)) for t in combinations(range(4), 3)]
    assert all(len(a & b) == 1 for a, b in combinations(k4, 2))
    assert not set.intersection(*k4) and all(a & {(0, 1), (2, 3)} for a in k4)
    # Vertex-incidence minor in the planar K4 plus a vertex on an edge.
    arcs = [(0, 1), (1, 2), (1, 3), (2, 0), (3, 0), (2, 3), (3, 4), (4, 2)]
    t = triangles(5, arcs)
    assert len(t) == 3
    vertex = [set().union(*map(set, r)) for r in t]
    assert vertex == [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}]
    (a, b, c), (d, e, f), (g, h, i) = [[int(x in r) for x in (0, 2, 3)] for r in vertex]
    assert abs(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) == 2
    assert not set.intersection(*vertex)
    # A square remains after all (here nonempty) directed triangle rows are met.
    m = ring(4) + [(0, 4), (4, 5), (5, 0)]
    lab = [0]*4 + [0, 1, 2]
    assert len(triangles(6, m)) == 1 and all({lab[m.index(e)] for e in row} == {0, 1, 2}
                                           for row in triangles(6, m))
    assert not dag(6, m[:4], set(range(4)))
    assert dag(4, ring(4)[:2], set(range(4))) and dag(4, ring(4)[2:], set(range(4)))
    print("Triangle, matching and separator counterchecks | passed")


def arithmetic():
    # A+R=K per signed dart; R parity is independent of direction.
    for c, backwards in product(range(2), repeat=2):
        a = c if backwards else 1-c
        r = 2-c if backwards else c
        assert a+r == 1+backwards and r % 2 == c
    # Each residue and rounding, with the free multiple of three removed.
    for rem in range(3):
        choices = [0]*(3-rem) + [1]*rem
        assert sum(choices) == rem and any((rem-x) % 2 == 0 for x in choices)
        for x in choices:
            assert abs(3*x-rem) <= 2
            # Minimum possible K >= 3 for this residue. Increasing K by 3
            # increases A by 1 and R by 2.
            k = 3+rem
            assert 1 <= (k-rem)//3+x <= k-2
    for odd in product(range(2), repeat=3):
        if sum(odd) % 2 == 0:
            assert 0 in odd
    for a, b in product(range(3), repeat=2):
        assert set(range(3)) - {a, b}
    # Two opposite short paths; a unit shift removes the tie.
    assert [(a, b) for a, b in product(range(2), repeat=2) if a+b >= 2] == [(1, 1)]
    assert sorted([1+1, 1-1]) == [0, 2]
    print("Signed costs, rounding residues and parity cases | passed")


def main():
    transfer_tests()
    simultaneous_tests()
    ch_radius()
    analytic_tests()
    other_walls()
    arithmetic()
    cube()
    frozen()
    height_tests()
    box_replay()
    near_tests()
    hierarchy_tests()
    large_maps()
    three_groups()
    print("DATG 124 | all exact checks passed")


if __name__ == "__main__":
    main()

