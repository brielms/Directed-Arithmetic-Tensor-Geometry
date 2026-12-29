#!/usr/bin/env python3
"""DATG Study 125. Standalone, with graph primitives adapted from Study 124."""
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations, product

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
        assert len(set(face)) == len(face) >= 3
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
        f = face[::-1] if sign[i] else face
        for j, v in enumerate(f):
            u, w = f[j-1], f[(j+1) % len(f)]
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


def orient_copies(edges, demand, j):
    """Assign tails to j copies of each edge by reversing excess paths."""
    graph = [list(e) for e in edges for _ in range(j)]
    n = len(demand)
    excess = [a - b for a, b in zip(tails(n, graph), demand)]
    assert sum(excess) == 0
    if min(demand) < 0:
        return None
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
                return None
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


def check_votes(n, E, G, votes):
    assert all(sorted(o) == list(range(n)) for o in votes)
    dissent = [[i for i, o in enumerate(votes) if o.index(x) > o.index(y)] for x, y in E]
    assert all(len(z) == 1 for z in dissent)
    certify(n, E, [z[0] for z in dissent], G)


def robust(n, E, S, p):
    assert set(p) == set(range(n))-S
    return all(dag(n, E, S | {v for v in p if p[v] == i}) for i in (0, 1))


def transship(n, arcs, supply):
    """Integral divergence with signed residual augmentations."""
    adj = [[] for _ in range(n)]
    for i, (x, y, cap) in enumerate(arcs):
        assert cap >= 0
        adj[x].append((i, y, 1))
        adj[y].append((i, x, -1))
    bal, f = supply[:], [0] * len(arcs)
    for s in range(n):
        while bal[s] > 0:
            q, prev = [s], {s: None}
            for v in q:
                if bal[v] < 0:
                    break
                for i, w, t in adj[v]:
                    if w not in prev and 0 <= f[i] + t <= arcs[i][2]:
                        prev[w] = (v, i, t)
                        q.append(w)
            else:
                return None
            bal[v] += 1
            bal[s] -= 1
            while v != s:
                v, i, t = prev[v]
                f[i] += t
    assert not any(bal)
    div = [0] * n
    for (x, y, cap), t in zip(arcs, f):
        assert 0 <= t <= cap
        div[x] += t
        div[y] -= t
    assert div == supply
    return f


def contracted(n, E, faces, S, error, P, exhaust=False, colors_only=False):
    """Two-slot construction on ordinary edges. Face IDs negative, marks nonnegative."""
    G = sphere(n, E, faces)
    assert all(x not in S or y not in S for x, y in E)
    assert P <= set(range(n))-S and all((x not in S or y in P) and
                                        (y not in S or x not in P) for x, y in E)
    groups = [next(iter(S.intersection(f)), -1-i) for i, f in enumerate(faces)]
    assert all(len(S.intersection(f)) <= 1 for f in faces)
    names = sorted(set(groups))
    index = {g: i for i, g in enumerate(names)}
    r = len(names)
    e = [error.get(g, 0) for g in names]
    L, caps, free, fixed, force = [], [], [], Counter(), []
    c = [None] * len(E)
    for j, ((x, y), (a, b)) in enumerate(zip(E, G)):
        i, k = index[groups[a]], index[groups[b]]
        if {x, y} & S:
            assert i == k
            c[j] = int(y in S)
            continue
        L.append((i, k))
        forced = int(x in P and y not in P)
        force.append(forced)
        shift = int(y in P)-int(x in P)
        caps.extend([(i, k, 1+shift), (k, i, 2-shift-3*forced)])
        if forced:
            c[j] = 1
            fixed[k] += 1
        else:
            free.append((j, i, k))
    d = loads(r, L)
    assert sum(e) == 0 and all(t % 2 == 0 and (t+s) % 3 == 0 for t, s in zip(e, d))
    assert all(g >= 0 or e[i] == d[i] % 3 == 0 for i, g in enumerate(names))
    a = [(v+t)//3 for v, t in zip(d, e)]
    target = [v-fixed[i] for i, v in enumerate(a)]
    flow = transship(r, caps, [-t for t in e])
    sol = orient_copies([(i, k) for _, i, k in free], target, 1)
    assert (sol is None) == (flow is None)
    if exhaust:
        good = True
        for X, out, inc, _ in cuts(r, L):
            X = set(X)
            q = sum(w for i, k, w in caps if i in X and k not in X)
            err = sum(e[i] for i in X)
            B = sum(t and k in X and i not in X for (i, k), t in zip(L, force))
            assert q == out+2*inc-3*B
            good &= q+err >= 0
        assert good == (flow is not None)
    if sol is None:
        return False
    for (j, i, _), (x, _) in zip(free, sol):
        c[j] = int(i != x)
    co = [t for z, t in zip(E, c) if not S.intersection(z)]
    assert tails(r, flip(L, co)) == tuple(a)
    p = bits(n, E, c, S)
    assert robust(n, E, S, p)
    if not colors_only:
        assert topo(n, flip(E, c))
        certify(n, E, split_labels(E, c, p), G)
    return True


def metric(n, E, c):
    A, R = [], []
    for table in (A, R):
        table.extend([[0 if x == y else 1000 for y in range(n)] for x in range(n)])
    for (x, y), t in zip(E, c):
        A[x][y], A[y][x] = 1-t, t
        R[x][y], R[y][x] = t, 2-t
    for table in (A, R):
        for k, i, j in product(range(n), repeat=3):
            table[i][j] = min(table[i][j], table[i][k]+table[k][j])
    return A, R


def rank_test(A, R, rank, binary):
    a = lambda x, y: min(A[x][y], 1 if binary else 1000)
    w = [[min(a(x, y), R[y][x]-2 if i < j else 1000)
          for j, y in enumerate(rank)] for i, x in enumerate(rank)]
    for k, i, j in product(range(len(rank)), repeat=3):
        w[i][j] = min(w[i][j], w[i][k]+w[k][j])
    ok = all(w[i][i] >= 0 for i in range(len(rank)))
    if len(rank) == 3:
        x, y, z = rank
        assert ok == (all(a(v, u)+R[v][u] >= 2 for u, v in combinations(rank, 2))
                      and R[y][x]+R[z][y]+a(z, x) >= 4)
    return ok


def heights(n, E, c):
    """All feasible heights normalized at vertex zero on connected inputs."""
    adj = [[] for _ in range(n)]
    for x, y in flip(E, c):
        adj[x].append((y, -1))
        adj[y].append((x, 1))
    h = {0: 0}

    def visit():
        if len(h) == n:
            yield tuple(h[i] for i in range(n))
            return
        x = min((v for v in range(n) if v not in h),
                key=lambda v: -sum(u in h for u, _ in adj[v]))
        possible = [{h[u], h[u]-s} for u, s in adj[x] if u in h]
        for z in set.intersection(*possible):
            h[x] = z
            yield from visit()
            del h[x]
    yield from visit()


def switching():
    runs = Counter()
    for n, U in [(3, ring(3)), (4, ring(4)), (4, ring(4)+[(0, 2)]),
                 (5, [(0, i) for i in range(1, 5)]), (5, ring(5))]:
        for d in product(range(2), repeat=len(U)):
            E = flip(U, d)
            for c in product(range(2), repeat=len(E)):
                if topo(n, flip(E, c)) is None:
                    continue
                A, R = metric(n, E, c)
                if any(R[x][y]+R[y][x] < 2 for x, y in U):
                    continue
                hs = list(heights(n, E, c))
                for h in hs:
                    cc = [t+h[u]-h[v] for (u, v), t in zip(E, c)]
                    assert set(cc) <= {0, 1}
                for size in range(3, min(n, 4)+1):
                    for pi in permutations(range(n), size):
                        for binary in (False, True):
                            got = rank_test(A, R, pi, binary)
                            truth = any((not binary or max(h)-min(h) <= 1) and
                                        all(R[y][x]+h[y]-h[x] >= 2
                                            for x, y in combinations(pi, 2)) for h in hs)
                            assert truth == got
                            runs[binary, got] += 1
    examples = [(3, ring(3), [0, 1, 1], (0, 1, 2)),
                (6, [(0, 1), (3, 0), (0, 5), (2, 1), (1, 4), (2, 3), (3, 4), (4, 5)],
                 [0, 1, 0, 1, 0, 0, 0, 0], (0, 2, 4))]
    for L in (2, 3, 7):
        E, c, n = [], [], 3
        for x, y in permutations(range(3), 2):
            path = [x]+list(range(n, n+L-1))+[y]
            E.extend(zip(path, path[1:]))
            n += L-1
            c.extend([1]+[0]*(L-1))
        examples.append((n, E, c, (0, 1, 2)))
        if L >= 3:
            certify(n, E, [i % L % 3 for i in range(len(E))])
    for n, E, c, S in examples:
        A, R = metric(n, E, c)
        assert topo(n, flip(E, c)) and all(R[x][y]+R[y][x] >= 2 for x, y in E)
        bits(n, E, c, set(S))
        assert not any(rank_test(A, R, p, False) for p in permutations(S))
    print("Rank tests vs all heights", sorted(runs.items()), "resistant examples", len(examples))

def all_faces(n, E, five):
    """Find all triangles and, when requested, exclude chordless squares."""
    adj = [set(z) for z in rows(n, E+reverse(E))]
    assert min(map(len, adj)) >= (5 if five else 4)
    faces = [(x, y, z) for x in range(n) for y in adj[x] if x < y
             for z in adj[x] & adj[y] if y < z]
    if five:
        for x in range(n):
            for y in set().union(*(adj[t] for t in adj[x])) - adj[x] - {x}:
                assert all(v in adj[u] for u, v in combinations(adj[x] & adj[y], 2))
    assert len(faces) == 2*n-4
    return faces


def pentagons(n, E, S):
    adj = list(map(set, rows(n, E+reverse(E))))
    count = 0
    for s in S:
        for u in adj[s]:
            for x in adj[u]-adj[s]-{s}:
                for y in adj[x]-adj[s]-adj[u]-{s}:
                    for v in (adj[y] & adj[s])-adj[x]-adj[u]-{u}:
                        assert len({s, u, x, y, v}) == 5
                        centers = adj[s] & adj[u] & adj[x] & adj[y] & adj[v]
                        assert any(len(adj[w]) == 5 for w in centers)
                        count += 1
    return count//2


def unit_windows():
    # Empty W has s=0, P endpoints 1 and n-1, possible Q vertices in between.
    count = 0
    for n, signs in [(3, [1]), (4, [-1, -1]), (5, [1, 1, -1])]:
        base = [(0, 1), (0, n-1)] + [(j, j+1) if t == 1 else (j+1, j)
                                      for j, t in enumerate(signs, 1)]
        diagonals = [e for e in combinations(range(n), 2) if e not in base+reverse(base)]
        for chords in combinations(diagonals, n-3):
            if any(a < c < b < d or c < a < d < b for (a, b), (c, d) in combinations(chords, 2)):
                continue
            for w in product(range(2), repeat=n-3):
                E = base+flip(chords, w)
                if any(x == 0 and y not in (1, n-1) for x, y in E):
                    continue
                F = [t for t in combinations(range(n), 3)
                     if all(e in E+reverse(E) for e in sides(t))]
                assert len(F) == n-2
                dirty = [t for t in F if dag(n, E, set(t))]
                if all(0 in t for t in dirty):
                    assert len(dirty) == 1
                    count += 1
    print("Admissible triangulated unit windows", count)


def large(r, spacing=4, patch=False):
    """Glue punctured triangular cylinders along paths, then along six-cycles."""
    ar, holes, aliases, poles, chosen, cols = set(), set(), {}, [], [], []
    m, H = (13, 14), 3*spacing
    ring6 = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]

    def point(j, a, i, h):
        return (j, 0 if h == H and i <= 4 else a, i, h)

    for j in range(r-1):
        holes.update([(j, 0, 2, 2*spacing), (j+1, 0, 2, spacing)])
        for k, (x, y) in enumerate(ring6):
            u, v = ring6[-k]
            aliases[j+1, 0, 2+u, spacing+v] = (j, 0, 2+x, 2*spacing+y)
    for j in range(r):
        top = (j, 2, 0, H+1)
        poles.extend([(j, a, 0, -1) for a in range(2)]+[top])
        chosen.append(point(j, 0, 4, H))
        for a, width in enumerate(m):
            bottom = (j, a, 0, -1)
            chosen.append(point(j, a, 1, 0))
            for h in range(H+1):
                for i in range(width):
                    u = point(j, a, i, h)
                    v = point(j, a, (i+1) % width, h)
                    ar.add((u, v))
                    if h < H:
                        ar.add((u, point(j, a, i, h+1)))
                        ar.add((point(j, a, (i+1) % width, h+1), u))
                    if h == 0:
                        ar.add((bottom, u) if i == 1 else (u, bottom))
                    if h == H and (i == 0 or i >= 4):
                        ar.add((top, u) if i == 4 else (u, top))
            for i in range(6, 11):
                cols.append([bottom]+[point(j, a, i, h) for h in range(H+1)]+[top])
    ar = {(aliases.get(x, x), aliases.get(y, y)) for x, y in ar if not holes.intersection((x, y))}
    if patch:
        # Frequency-two octahedron: old vertices 0..5 in pairs (i,i+3).
        old = [e for e in combinations(range(6), 2) if (e[0]-e[1]) % 3]
        mid = {e: i+6 for i, e in enumerate(old)}
        color = list(range(3))*2+[(-u-v) % 3 for u, v in old]
        edges = [(x, mid[e]) for e in old for x in e]
        for t in product(*[(i, i+3) for i in range(3)]):
            edges += list(sides([mid[tuple(sorted(e))] for e in sides(t)]))
        small = [(x, y) if (color[y]-color[x]) % 3 == 1 else (y, x) for x, y in edges]
        faces = all_faces(18, small, False)
        sphere(18, small, faces)
        center = (0, 0, 2, spacing)
        rim = [(0, 0, 2+x, spacing+y) for x, y in ring6]
        near = {y for x, y in small+reverse(small) if x == 6}
        for perm in permutations(sorted(near)):
            label = dict(zip(perm, rim))
            if all((label[x], label[y]) in ar for x, y in small if x in near and y in near):
                break
        else:
            raise AssertionError("oriented rim")
        ar = {e for e in ar if center not in e}
        for x in range(18):
            label.setdefault(x, (-1, 0, 0, x))
        ar.update((label[x], label[y]) for x, y in small if 6 not in (x, y))
    ids = {v: i for i, v in enumerate(sorted({t for edge in ar for t in edge}))}
    n = len(ids)
    assert n == (27*(H+1)-2)*r-8*(r-1)+10*int(patch)
    E = sorted((ids[x], ids[y]) for x, y in ar)
    S, P = {ids[x] for x in poles}, {ids[x] for x in chosen}
    assert all(any(x == s for x, _ in E) and any(y == s for _, y in E) for s in S)
    F = all_faces(n, E, not patch)
    if patch:
        assert min(map(len, rows(n, E+reverse(E)))) == 4
    anchor = (ids[poles[0]], ids[0, 0, 0, 0], ids[0, 0, 1, 0])
    F.remove(tuple(sorted(anchor)))
    F.insert(0, anchor)
    und = E+reverse(E)
    assert min(dist(n, und, x)[y] for x, y in combinations(S, 2)) >= spacing
    used = set()
    neighbors = {v for u, v in und if u in P} | P
    for path in cols:
        path = [ids[t] for t in path]
        assert all(edge in und for edge in zip(path, path[1:]))
        assert not (neighbors | used) & set(path[1:-1])
        used.update(path[1:-1])
    err = {ids[p]: (2 if i % 3 != 2 else -4) for i, p in enumerate(poles)}
    assert contracted(n, E, F, S, err, P)
    if not patch:
        assert pentagons(n, E, S) > 0
    if r == 1:
        assert min(dist(n, und, x)[y] for x, y in combinations(S, 2)) >= 5
        # Try concentrated and near-alternating patterns, including arbitrary shifts.
        for b in range(6):
            pp = {v for u, v in und if u in S and (v+b) % (2+b % 3) != 0}
            mixed = [(y, x) if ((x in S and y not in pp) or (y in S and x in pp))
                     else (x, y) for x, y in E]
            dd = loads(len(F), sphere(n, mixed, F))
            donor = max(S, key=lambda s: sum(s in f and d % 3 != 0 for f, d in zip(F, dd)))
            ee = {v: -4 if v == donor else 2 for v in S}
            assert contracted(n, mixed, F, S, ee, pp)
    print("Mixed-spoke chain, connectivity", 4 if patch else 5, "blocks", r, n, len(E), "unbalanced groups", len(S))


def square_wall():
    ar = set()
    S = {5, 11, 17}
    for i in range(3):
        a, b, c, d, u, s = range(6*i, 6*i+6)
        ar.update(sides([a, b, c, d]))
        ar.update((s, x) for x in (a, b, c, d))
        for t in [(d, a, (d-6) % 18), (a, b, u), (b, c, (b+6) % 18),
                  (c, d, (u+6) % 18), (a, (d-6) % 18, u), (b, u, (c-6) % 18)]:
            ar.update(sides(t))
    ar.update(sides((3, 9, 15)))
    ar.update(sides((1, 13, 7)))
    E = sorted(ar)
    F = all_faces(18, E, False)
    F.remove((0, 1, 5))
    F.insert(0, (5, 0, 1))
    G = sphere(18, E, F)
    assert min(dist(18, E+reverse(E), x)[y] for x, y in combinations(S, 2)) == 3
    assert [3*A-4 for A in range(1, 4) if 4-A >= 2 and (4-A) % 2 == 0] == [2]
    for s in S:
        assert contracted(18, E, F, S, {v: -4 if v == s else 2 for v in S},
                          set(range(18))-S, colors_only=True)
    check_votes(18, E, G, [[8,12,9,13,10,2,6,14,7,15,1,3,4,0,5,11,16,17],
                           [5,3,11,4,7,9,17,0,14,16,1,10,15,8,12,2,6,13],
                           [5,0,1,17,13,11,15,2,6,7,16,3,4,8,12,9,10,14]])
    for height in (1, 7):
        grown = [(x, y) for x, y in E if x not in S]
        n = 18
        for i in range(3):
            rim = list(range(6*i, 6*i+4))
            for _ in range(height):
                layer = list(range(n, n+4))
                n += 4
                grown.extend(sides(layer))
                grown.extend(zip(rim, layer))
                grown.extend(zip(layer[1:]+layer[:1], rim))
                rim = layer
            grown.extend((6*i+5, x) for x in rim)
        faces = all_faces(n, grown, False)
        t = faces.index((0, 1, 4))
        faces[t], faces[0] = faces[0], (0, 4, 1)
        assert min(dist(n, grown+reverse(grown), x)[y] for x, y in combinations(S, 2)) == 3+2*height
        assert contracted(n, grown, faces, S, {5: -4, 11: 2, 17: 2},
                          set(range(n))-S, colors_only=True)
    print("Four-connected square obstruction", len(E), len(F), "color-only and exact votes")


def matching_paint(n, E, F, G):
    """Find a matching within the weighted Petersen bound on small inputs."""
    d = loads(len(F), G)
    cost = []
    for (x, y), (i, j) in zip(E, G):
        cost.append(sum((x, z) in E and (z, y) in E for k in (i, j)
                        for z in set(F[k])-{x, y}))
    ports = [[] for _ in F]
    for k, (i, j) in enumerate(G):
        ports[i].append((k, j))
        ports[j].append((k, i))

    def search(free, chosen, budget):
        if not free:
            return chosen
        v = min(free, key=lambda u: sum(w in free for _, w in ports[u]))
        for k, w in ports[v]:
            if w in free and cost[k] <= budget:
                y = search(free-{v, w}, chosen | {k}, budget-cost[k])
                if y is not None:
                    return y
        return None
    N = sum(x % 3 != 0 for x in d)
    chosen = search(set(range(len(F))), set(), N//3)
    assert chosen is not None
    c = [int(k not in chosen) for k in range(len(E))]
    p = bits(n, E, c, set())
    a = tails(len(F), flip(G, c))
    z = [3*t-v for t, v in zip(a, d)]
    assert sum(max(0, t) for t in z) == N+sum(cost[k] for k in chosen)
    assert robust(n, E, set(), p)
    return z


def stacked(depth=4):
    n = 4+3*depth
    E = ring(3)+[(i, 3) for i in range(3)]
    F, S = [(0, 2, 1)], set()
    for i, j in ring(3):
        u, v, w = i, j, 3
        for r in range(depth):
            x = 4+depth*i+r
            E.extend([(v, x), (x, u), (w, x)])
            F.extend([(u, v, x), (u, w, x)])
            u, v, w = v, w, x
        F.append((u, v, w))
        S.add(w)
    G = sphere(n, E, F)
    d = loads(len(F), G)
    assert [x for x in d if x % 3] == [4]*3
    assert not any(sum(a) == 4 and all(x % 2 == 0 for x in a)
                   for a in product((1, 2), repeat=3))
    P = {y for x, y in E if x in S}
    for s in S:
        assert not contracted(n, E, F, S, {v: -4 if v == s else 2 for v in S}, P)
    assert min(dist(n, E+reverse(E), x)[y] for x, y in combinations(S, 2)) >= 2*((depth+2)//3)
    if depth != 4:
        assert sorted(x for x in matching_paint(n, E, F, G) if x) == [-4, 2, 2]
        return
    O = sorted(set(range(16))-S)
    assert not any(robust(16, E, S, dict(zip(O, t))) for t in product(range(2), repeat=len(O)))
    assert sorted(x for x in matching_paint(16, E, F, G) if x) == [-4, 2, 2]
    # Every box peel of this instance has two odd residual faces.
    # Build one by peeling off a feasible degree row.
    solved = False
    for up in [i for i, x in enumerate(d) if x == 4]:
        a = [x//3+int(i == up) for i, x in enumerate(d)]
        H = orient_copies(G, a, 1)
        if H is not None and strong(len(F), H):
            c = [int(x != y) for (x, _), (y, _) in zip(G, H)]
            if min_residual(len(F), G, c) >= 2:
                labels = euler_split(len(F), G, c)
                certify(16, E, labels, G)
                solved = True
                break
    assert solved
    out = list(map(set, rows(16, E)))
    assert all(out)
    pair = [{4, 10, 14}, {6, 8, 12}]
    covered = set()
    for Q in pair:
        assert all(not out[x] & Q for x in Q)
        Y = Q | {x for x in range(16) if out[x] & Q}
        assert all(x in Y or out[x] & Y for x in range(16))
        covered |= Y
    assert not pair[0] & pair[1] and len(covered) == 16
    print("Stacked 16: all", 1 << len(O), "robust colorings rejected, two independent certificates")


def min_residual(n, G, c):
    """Detect a directed mincut below two by deleting one unit from the residual network."""
    support = [((x, y) if b else (y, x)) for (x, y), b in zip(G, c)]
    support += [(y, x) for x, y in G]
    if not strong(n, support):
        return 0
    return 2 if all(strong(n, support[:i]+support[i+1:]) for i in range(len(support))) else 1


def euler_split(n, G, c):
    M = [g for g, t in zip(G, c) if t]
    d = [x+y for x, y in zip(tails(n, M), tails(n, reverse(M)))]
    T = [i for i in range(n) if d[i] % 2]
    assert len(T) <= 4
    for plus in combinations(T, len(T)//2):
        demand = [x//2+int(i in plus) for i, x in enumerate(d)]
        orient = orient_copies(M, demand, 1)
        if orient is None:
            continue
        it = iter(orient)
        labels = [(1 if next(it)[0] != x else 2) if b else 0 for (x, _), b in zip(G, c)]
        if all(strong(n, flip(G, [a == k for a in labels])) for k in range(3)):
            return labels
    raise AssertionError(T)


def four_terminals():
    # Exhaust all 3-row degree decompositions on the tetrahedron and all available first rows.
    E0 = list(combinations(range(4), 2))
    F = list(combinations(range(4), 3))
    count = Counter()
    for word in product(range(2), repeat=6):
        E = flip(E0, word)
        G = sphere(4, E, F)
        d = loads(4, G)
        rows_by_degree = defaultdict(list)
        for c in product(range(2), repeat=6):
            H = flip(G, c)
            a = tails(4, H)
            if strong(4, H) and all(x//3 <= y <= (x+2)//3 for x, y in zip(d, a)):
                rows_by_degree[a].append(c)
        assert any(tuple(v-x-y for v, x, y in zip(d, a, b)) in rows_by_degree
                   for a in rows_by_degree for b in rows_by_degree)
        for a in rows_by_degree:
            for c in rows_by_degree[a]:
                if min_residual(4, G, c) >= 2:
                    count[sum((x-y) % 2 for x, y in zip(d, a))] += 1
                    certify(4, E, euler_split(4, G, c), G)
        matching_paint(4, E, F, G)
    assert count[4] > 0
    print("Tetrahedron strong first choices by odd count", sorted(count.items()))


def six_terminals():
    # Dual coordinates A_i, U_i, v_i, B_i. M is shown in its H orientation.
    M = [(x+j, x+k) for x in range(0, 12, 4) for j, k in [(0, 1), (2, 1), (2, 3)]]
    Z = [(6, 0), (0, 5), (10, 3), (3, 9), (10, 4), (4, 9),
         (2, 7), (7, 1), (2, 8), (8, 1), (6, 11), (11, 5)]
    G = reverse(M+Z)
    H = M+reverse(Z)
    assert strong(12, H)
    d, a = loads(12, G), tails(12, H)
    assert d == (5, 4, 8, 4)*3 and a == (2, 2, 2, 1)*3
    assert min_residual(12, G, [1]*9+[0]*12) == 2
    faces = []
    for i in range(0, 12, 4):
        faces += [(i+2, (i-4) % 12, i+1), (i+2, i+1, (i+7) % 12),
                  ((i+7) % 12, i+1, i, (i+6) % 12)]
    faces += [(1, 8, 9, 4, 5, 0), (2, 7, 6, 11, 10, 3)]
    dual_edges = sphere(12, G, faces)
    assert len(set(dual_edges+reverse(dual_edges))) == 2*len(G)
    tags = ["12", "124", "4", "34", "13", "123", "2", "24", "14", "134", "3", "23"]
    parts = set()
    for k in "1234":
        X = {i for i, t in enumerate(tags) if k in t}
        assert all(x not in X or y in X for x, y in Z)
        assert sum((x in X) != (y in X) for x, y in M) == 3
        w = tuple(int(i in X) for i in (0, 4, 8))
        parts.add(min(w, tuple(1-t for t in w)))
    assert len(parts) == 4
    assert min(sum((x in X) != (y in X) for x, y in M)
               + 2*sum(x in X and y not in X for x, y in Z)
               for X, _, _, _ in cuts(12, G)) == 2
    assert not any(strong(12, reverse(Z)+flip(M, t)) and
                   strong(12, reverse(Z)+reverse(flip(M, t))) for t in product(range(2), repeat=9))
    word = dict(zip(sorted(G), map(int, "020011000210022002102")))
    cols = [word[e] for e in G]
    change = [h for h, b, k in zip(H, [1]*9+[0]*12, cols) if b != int(k != 0)]
    assert set(change) == {(2, 1), (1, 8), (8, 2)}
    certify(11, dual_edges, cols, G)
    print("Six odd terminals: 4094 shores, all 512 frozen splits fail, switched partition passes")

def profiles():
    # Cyclic labels 0,1,2. E_j ties in voter i with label j-i.
    T = (1, 2, 0)
    types = [tuple((j-i) % 3 for i in range(3)) for j in range(3)]
    def pos(s, i):
        return (s[i]-i) % 3
    for s in types+[T]:
        for lab in range(3):
            assert sorted(((lab-i) % 3 > pos(s, i))-((lab-i) % 3 < pos(s, i))
                          for i in range(3)) == [-1, 0, 1]
    for j in range(3):
        assert sum(pos(types[j], i) < pos(types[(j+1) % 3], i) for i in range(3)) == 2
    roots = list(permutations(range(3)))
    words = 0
    for R in product(roots, repeat=3):
        if any(sum(o.index(u) < o.index(v) for o in R) not in (1, 2)
               for u, v in combinations(range(3), 2)):
            continue
        score = [sum(sum(o.index(x) < o.index(y) for o in R) == 2 for x in range(3))
                 for y in range(3)]
        for banned in product(range(3), repeat=3):
            # Banned is the one potential common-neighbor label for each pair.
            for triple in permutations(types+[T], 3):
                if any(any(s[i] == t[i] == bad for i in range(3))
                       for (s, t), bad in zip(combinations(triple, 2), banned)):
                    continue
                votes = tuple(tuple(sorted(range(3), key=lambda a: (pos(triple[a], i), score[a])))
                              for i in range(3))
                if sorted(votes) == sorted(R):
                    break
            else:
                raise AssertionError((R, banned))
            words += 1
    print("Labeled root profiles with three forbidden labels", words)


def palettes():
    # Parse each ordinary connector by its cyclic label, with 3 denoting absence.
    count = 0
    for same, x, y in product(range(4), repeat=3):
        for b, r, f in permutations(range(3)):
            if f not in (x, y) and b != same:
                break
        else:
            raise AssertionError("triangle palette")
        if same != 3:
            choices = [(b, r, f) for b, r, f in permutations(range(3))
                       if f not in (x, y) and b != same]
            if not any(r == same for b, r, f in choices):
                assert {(r-same) % 3 for b, r, f in choices if f == same} == {1, 2}
        count += 1
    for labels in product(range(3), repeat=4):
        for spoke in (1, 2):
            assert any(labels.count(f) == 0 or (labels.count(f) == 1 and (b-f) % 3 == spoke)
                       for b, _, f in permutations(range(3)))
            count += 1
    print("Triangle, quadrangle and four mixed connector palettes", count)


def cut_replays():
    count = 0
    for m in range(3, 8):
        S = {m, m+1}
        F = [(s, x, y) for s in sorted(S) for x, y in ring(m)]
        for w in product(range(2), repeat=m):
            E0 = flip(ring(m), w)
            k = m+sum(w)
            charge = (0, 2, -2)[k % 3]
            for mask in range(1 << m):
                P = {x for x in range(m) if mask >> x & 1}
                E = E0+[(s, x) if x in P else (x, s) for s in sorted(S) for x in range(m)]
                assert contracted(m+2, E, F, S, {m: charge, m+1: -charge}, P, True)
                count += 1
    # Signed capacity threshold: test all integral correction values in these intervals.
    for n in range(3, 15):
        for b in range(n+1):
            K = n+b
            for e in range(-2*n, 2*n+1, 2):
                if (e+K) % 3:
                    continue
                A = (e+K)//3
                assert (A >= 1 and K-A >= 2) == (3-K <= e <= 2*K-6)
                if abs(e) <= 4:
                    assert K-A >= 2
                    assert (A < 1) == (K == 4 and e == -4)
    # Minimum discrepancy for every attainable pair of residue counts through size 13.
    for n in range(1, 14):
        for a in range(n+1):
            b = n-a
            if (a-b) % 3:
                continue
            best = min(sum(max(0, z) for z in row) for row in
                       product(*([(2, -4)]*a+[(-2, 4)]*b)) if sum(row) == 0)
            assert best == 2*min(a, b)+4*(abs(a-b)//3)
    # A laminar relay carries the sum of its child loads, only its net demand leaves.
    for leaves in product(((2, -2), (2, 2, -4), (-2, -2, 4)), repeat=3):
        errs = sum(leaves, ())
        sub = [sum(errs[i::3]) for i in range(3)]
        net = [(i, len(errs)+i % 3, abs(v)) if v > 0 else (len(errs)+i % 3, i, -v)
               for i, v in enumerate(errs)]
        root = len(errs)+3
        net += [(len(errs)+i, root, v) if v > 0 else (root, len(errs)+i, -v)
                for i, v in enumerate(sub)]
        assert transship(root+1, net, list(errs)+[0]*4) is not None
    print("All contracted shores and force patterns on two-pole rims", count)


def close_replays():
    core = [(0, 1), (0, 2), (1, 2)]
    links = [(i, 3+j) for i in range(3) for j in range(3) if i != j]
    C = [(3, 4), (4, 5), (5, 3)]
    types = [(0, 2, 1), (1, 0, 2), (2, 1, 0), (1, 2, 0)]
    count = 0
    for root in product(range(2), repeat=3):
        D = flip(core, root)
        choices = []
        for assignment in permutations(types, 3):
            if any(sum(assignment[x][i] == assignment[y][i] == 3-x-y
                       for i in range(3)) for x, y in core):
                continue
            pos = [[(t[i]-i) % 3 for t in assignment]+[(j-i) % 3 for j in range(3)]
                   for i in range(3)]
            if all(sum(p[x] <= p[y] for p in pos) == 2 for x, y in D):
                choices.append(pos)
        for word in product(range(2), repeat=6):
            E = D+C+flip(links, word)
            F = all_faces(6, E, False)
            G = sphere(6, E, F)
            found = set()
            for ranks in choices:
                votes = []
                for pos in ranks:
                    forced = [(u, v) for u, v in permutations(range(6), 2) if pos[u] < pos[v]]
                    votes.append(topo(6, forced+[(u, v) for u, v in E if pos[u] == pos[v]]))
                check_votes(6, E, G, votes)
                found.add(tuple(sorted(tuple(x for x in o if x < 3) for o in votes)))
            assert len(found) == (1 if topo(3, D) is None else 3)
            for red in range(3):
                blue = set(range(3))-{red}
                for B, R, f in permutations(range(3)):
                    if B == red or f != red:
                        continue
                    W = blue | {3+B}
                    assert dag(6, E, W) and dag(6, E, set(range(6))-W)
                    break
                else:
                    raise AssertionError("octahedron color")
            count += 1
    assert not topo(4, ring(4))  # two constant fibers 02 and 13
    # A directed rim forces the exceptional connector repair on a path of marks.
    for m in range(3, 9):
        for mask in range(1 << m):
            E = ring(m)+[(s, i) if mask >> i & 1 else (i, s)
                         for i in range(m) for s in (m, m+1)]
            W = {m, m+1, 1}
            assert dag(m+2, E, W) and dag(m+2, E, set(range(m+2))-W)
    E = [(int(x), int(y)) for x, y in "01 12 02 30 31 23 40 14 42".split()]
    assert not any(robust(5, E, {3, 4}, dict(enumerate(z))) for z in product(range(2), repeat=3))
    print("Rooted octahedra with cyclic ordinary triangle", count)


def extras():
    # A three-page book and a mixed gate-budget test on directed cyclic words.
    book = [(0, 1)]+[(v, w) for i in range(2, 5) for v, w in [(1, i), (i, 0)]]
    triangles = [set(sides(t)) for t in permutations(range(5), 3)
                 if t[0] == min(t) and set(sides(t)) <= set(book)]
    assert len(triangles) == 3 and set.intersection(*triangles) == {(0, 1)}
    for n in range(3, 11):
        for word in product(range(2), repeat=n):
            gaps = [i for i, t in enumerate(word) if t]
            if not gaps:
                continue
            pieces = [(j-i) % n or n for i, j in sides(gaps)]
            for q in range(1, n+2):
                threshold = (q+len(gaps))//len(gaps)
                h = [0]*len(gaps)
                for i in range(len(gaps)-1):
                    h[i+1] = h[i]+pieces[i]-threshold
                shifted = [d+h[i]-h[(i+1) % len(h)] for i, d in enumerate(pieces)]
                assert sum(shifted) == n and (min(shifted) >= threshold) == (n >= len(gaps)*threshold)
                if sum(pieces) >= len(gaps)*threshold:
                    assert n > q


if __name__ == "__main__":
    unit_windows()
    profiles()
    palettes()
    close_replays()
    four_terminals()
    six_terminals()
    stacked()
    stacked(10)
    square_wall()
    large(1)
    large(3)
    large(2, 6)
    large(2, patch=True)
    cut_replays()
    switching()
    extras()
    print("All Study 125 checks passed.")

