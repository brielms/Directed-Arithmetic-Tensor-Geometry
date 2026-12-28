#!/usr/bin/env python3
"""Directed Arithmetic Tensor Geometry, Woodall study 122. Run with -B -W error.

Each universal finite lemma checks all inputs of its stated type. The last
search block only provides evidence, with positive certificates checked from
scratch. No local dependencies. The map generator follows Astra 117.
"""

from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random


def fas_size(n, arcs):
    pred = [0]*n
    for u,v in arcs:
        pred[v] |= 1 << u
    dp = [0]*(1 << n)
    for mask in range(1,1 << n):
        rem = mask
        best = len(arcs)
        while rem:
            bit = rem & -rem
            rem -= bit
            v = bit.bit_length()-1
            best = min(best, dp[mask ^ bit] + (pred[v] & mask).bit_count())
        dp[mask] = best
    return dp[-1]


def rim_edges(t):
    return list(zip(t, t[1:]+t[:1]))


def sphere(faces):
    """Check darts, vertex links, connectivity and the sphere Euler count."""
    n = len(faces)//2+2
    assert len(faces) == 2*n-4
    darts = [(u,v) for f in faces for u,v in rim_edges(f)]
    assert len(set(darts)) == len(darts)
    assert set(darts) == {(v,u) for u,v in darts}
    links = [{} for _ in range(n)]
    for a,b,c in faces:
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            links[u][v]=w
    for row in links:
        v=min(row)
        for _ in range(len(row)):
            v=row.pop(v)
        assert not row
    seen={0}
    adj=[[] for _ in range(n)]
    for u,v in darts:
        adj[u].append(v)
    todo=[0]
    for v in todo:
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    assert seen==set(range(n))
    return sorted((u,v) for u,v in darts if u<v)


def check_votes(n, arcs, profile):
    assert len(profile)==3
    assert all(sorted(p)==list(range(n)) for p in profile)
    assert all(sum(p.index(x)<p.index(y) for p in profile)==2 for x,y in arcs)


def profile_search(n, arcs, budget=10000):
    """Branch on the dissenting voter, then verify the final permutations."""
    nodes=0
    def branch(R, rest):
        nonlocal nodes
        nodes+=1
        if nodes>budget: raise OverflowError
        if not rest:
            return [tuple(sorted(range(n),key=lambda i:-r[i].bit_count())) for r in R]
        best=4
        for u,v in rest:
            pos=(R[0][u]>>v&1)+2*(R[1][u]>>v&1)+4*(R[2][u]>>v&1)
            neg=(R[0][v]>>u&1)+2*(R[1][v]>>u&1)+4*(R[2][v]>>u&1)
            if neg & (neg-1):return None
            choices=neg or 7^pos
            cost=choices.bit_count()
            if not cost:return None
            if cost<best:
                best=cost
                pair=(u,v)
                options=choices
                if cost==1:break
        u,v=pair
        sub=rest.copy()
        sub.remove(pair)
        for k in range(3):
            if not (options>>k&1):continue
            S=[]
            for l,r in enumerate(R):
                a,b=(v,u) if l==k else (u,v)
                if r[a]>>b&1:
                    S.append(r)
                else:
                    mask=r[b]|(1<<b)
                    S.append([x|mask if i==a or x>>a&1 else x for i,x in enumerate(r)])
            ans=branch(S,sub)
            if ans:return ans
        return None
    U=list(arcs)
    E=set(U)
    cnt={(u,v):sum((v,w) in E and (w,u) in E for w in range(n)) for u,v in U}
    U.sort(key=lambda a:-cnt[a])
    stream=Random(918)
    for _ in range(128):
        nodes=0
        try:
            ans=branch([[0]*n]*3,U)
            break
        except OverflowError:
            stream.shuffle(U)
            seed = U.pop()
            q = [seed]
            used = set(seed)
            while U:
                e = max(U, key=lambda a: ((a[0] in used)+(a[1] in used), cnt[a]))
                q.append(e)
                U.remove(e)
                used.update(e)
            U=q
    else:
        raise AssertionError("search budget exhausted")
    assert ans
    check_votes(n,arcs,ans)
    return ans


def ico():
    F=[]
    for i in range(5):
        j=(i+1)%5
        F.extend([(10,i,j),(11,j+5,i+5),(j,i,i+5),(j,i+5,j+5)])
    return F


def octa():
    return [(4,i,(i+1)%4) for i in range(4)]+[(5,(i+1)%4,i) for i in range(4)]


def split(faces):
    ids={}
    def mid(a,b):
        return ids.setdefault(tuple(sorted((a,b))),len(faces)//2+2+len(ids))
    F=[]
    for a,b,c in faces:
        x,y,z=mid(b,c),mid(c,a),mid(a,b)
        F.extend([(a,z,y),(b,x,z),(c,y,x),(x,y,z)])
    return F


def black(F):
    side={F[0]:1}
    idx={e:f for f in F for e in rim_edges(f)}
    todo=[F[0]]
    for f in todo:
        for u,v in rim_edges(f):
            g=idx[v,u]
            if g not in side:
                side[g]=1-side[f]
                todo.append(g)
            assert side[g]!=side[f]
    assert len(side)==len(F)
    return [f for f in F if side[f]]


def run_hunt(F,it,pack):
    E=sphere(F)
    n=len(F)//2+2
    rng=Random(122)
    W=black(F) if pack else None
    tally=Counter()
    costs=Counter()
    for r in range(it):
        if pack:
            U=[e for t in W for e in rim_edges(t if rng.randrange(2) else t[::-1])]
        else:
            rng.shuffle(E)
            U=set()
            H=F[:]
            rng.shuffle(H)
            for t in H:
                if not any((x,y) in U or (y,x) in U for x,y in rim_edges(t)):
                    U.update(rim_edges(t if rng.randrange(2) else t[::-1]))
            for u,v in E:
                if (u,v) not in U and (v,u) not in U:
                    U.add((u,v) if rng.randrange(2) else (v,u))
            U=sorted(U)
            adj=[{w for x,w in U if x==v} for v in range(n)]
            for _ in range(4):
                rng.shuffle(U)
                for i,(u,v) in enumerate(U):
                    old=sum(u in adj[w] for w in adj[v])
                    new=sum(v in adj[w] for w in adj[u])
                    if new>old or (old==new and rng.randrange(2)):
                        U[i]=v,u
                        adj[u].remove(v)
                        adj[v].add(u)
        assert sorted(tuple(sorted(e)) for e in U)==sorted(E)
        C=sum(all(e in U for e in rim_edges(f)) or all(e in U for e in rim_edges(f[::-1])) for f in F)
        profile_search(n,U,1200)
        tally[C]+=1
        if n==12:costs[fas_size(n,U)]+=1
    assert sum(tally.values()) == it
    assert (min(tally), max(tally)) == {12:(13,14),42:(56,68),18:(16,27),66:(76,83)}[n]
    expected = {
        12: {13:7, 14:249},
        42: {56:1, 57:2, 59:3, 60:1, 61:3, 62:7, 63:5, 64:6, 65:2, 66:1, 68:1},
        18: {16:12, 17:24, 18:72, 19:105, 20:122, 21:84, 22:56, 23:24,
             24:8, 25:2, 26:2, 27:1},
        66: {76:3, 77:2, 78:1, 79:4, 80:3, 81:2, 83:1},
    }
    assert tally == expected[n]
    if n == 12:
        assert costs == {7:179,8:77}
    print("Search", n, it, "cyclic faces", sorted(tally.items()), "FAS sizes", sorted(costs.items()))


def check_bipyramid_residues():
    """Check the unbounded-remainder construction for the first fifteen even rims."""
    for m in range(4, 33, 2):
        faces = [(m, i, (i+1)%m) for i in range(m)]
        faces += [(m+1, (i+1)%m, i) for i in range(m)]
        colors = [i%2 for i in range(m)] + [2,2]
        arcs = set()
        for u,v in sphere(faces):
            if v == m+1 or (colors[v]-colors[u])%3 == 2:
                u,v = v,u
            arcs.add((u,v))
        b = [sum(1 if e in arcs else -1 for e in rim_edges(f)) for f in faces]
        assert all(abs(x)==3 for x in b[:m])
        assert all(abs(x)==1 and x==-b[m+(i+1)%m] for i,x in enumerate(b[m:]))
        for sign in [1,-1]:
            assert sum((sign*x)%3 for x in b)==3*(m//2)


def check_rounding_limit():
    """Exhaust the cofacial candidates on both orientations of the cube."""
    dual, faces = projections(octa())
    D = [(4,0),(7,3),(3,0),(7,4),(5,1),(1,0),
         (4,5),(6,2),(1,2),(5,6),(3,2),(6,7)]
    assert sorted(tuple(sorted(e)) for e in D)==sorted(tuple(sorted(e)) for e in dual)
    primal = [(u,v) if e in D else (v,u) for (u,v),e in zip(sphere(octa()),dual)]
    profile_search(6, primal)
    atoms = range(8)
    subsets = [{v for v in atoms if t >> v & 1} for t in range(1,255)]
    assert min(sum((x in X)!=(y in X) for x,y in D) for X in subsets)==3
    for arcs in (D, [(v,u) for u,v in D]):
        d = [sum((v==x)+2*(v==y) for x,y in arcs) for v in atoms]
        assert d == ([6,4,6,4,4,4,4,4] if arcs==D else [3,5,3,5,5,5,5,5])
        defects = {i for i in atoms if d[i]%3}
        assert defects == {1,3,4,5,6,7}
        assert min(len(defects-F) for F in faces)==2
        candidates = []
        for a in product(*(range(x//3,(x+2)//3+1) for x in d)):
            if sum(a)!=12:
                continue
            odd = {i for i in atoms if (d[i]-a[i])%2}
            if not any(odd<=F for F in faces):
                continue
            assert odd=={4,5,6,7}
            bad = []
            for X in subsets:
                k = sum(u in X and v in X for u,v in arcs)
                if sum(a[i] for i in X)<1+k:
                    bad.append(X)
            assert bad==[{4,5,6,7} if arcs==D else {0,1,2,3}]
            candidates.append(a)
        assert candidates == ([(2,2,2,2,1,1,1,1)] if arcs==D else [(1,1,1,1,2,2,2,2)])
    print("Two exceptions can defeat cofacial box rounding, even after reversal")


def check_apex():
    # Exhaust residual cuts on G-a, all spoke subsets and direction words.
    edges = sphere(octa())
    apex = 5
    full = (1 << (1 << len(edges)))-1
    bits = {}
    for i,(u,v) in enumerate(edges):
        k = 1 << i
        x = (full // ((1 << k)+1)) << k
        bits[u,v] = x
        bits[v,u] = full ^ x
    cycles = []
    for size in range(3,7):
        for t in permutations(range(6),size):
            if min(t) != t[0]:
                continue
            C = rim_edges(t)
            if all(e in bits for e in C):
                m = full
                for e in C:
                    m &= bits[e]
                cycles.append((C,m))
    count = 0
    masks = set()
    for p,spokes in product(range(16),repeat=2):
        def vote(u,v):
            if apex in (u,v):
                a = v if u == apex else u
                if not (spokes >> a & 1):
                    return -1
                return (p >> a & 1) ^ int(u == apex)
            a,b = (p >> u & 1), (p >> v & 1)
            return a if a != b else -1
        R = sum(1 << i for i,e in enumerate(edges) if vote(*e) >= 0)
        assert R not in masks
        masks.add(R)
        ok = full
        bad = 0
        for C,m in cycles:
            labels = [vote(*e) for e in C]
            if not 1 <= labels.count(-1) <= len(C)-2:
                ok &= ~m
            if set(labels) != {-1,0,1}:
                bad |= m
        assert not ok & bad
        count += ok.bit_count()
    assert len(masks) == 256 and count == 321718
    print("Apex, 256 residuals on the octahedron", count)


def projections(faces):
    e=sphere(faces)
    idx={a:i for i,f in enumerate(faces) for a in rim_edges(f)}
    dual=[(idx[u,v],idx[v,u]) for u,v in e]
    support=[{i for i,f in enumerate(faces) if v in f} for v in range(len(faces)//2+2)]
    return dual, support


def check_rounding():
    dual, support=projections(octa())
    U=range(8)
    bounds=[]
    for z in range(1,255):
        X=[i for i in U if z>>i&1]
        a=sum(u in X and v in X for u,v in dual)
        bounds.append((X,a))
    counts=Counter()
    for t in range(1<<12):
        D=[(u,v) if t>>j&1 else (v,u) for j,(u,v) in enumerate(dual)]
        d=[sum((u==i)+2*(v==i) for u,v in D) for i in U]
        Q={i for i,x in enumerate(d) if x%3}
        best=min(len(Q-S) for S in support)
        if best>1:continue
        counts[best]+=1
        X0=next(Q-S for S in support if len(Q-S)==best)
        for a in product(*[range(x//3,(x+2)//3+1) for x in d]):
            if sum(a)!=len(dual) or any((a[i]-d[i])%2 for i in X0):continue
            if all(1<=sum(a[i] for i in X)-b<=sum(d[i] for i in X)-3*b-2 for X,b in bounds):break
        else:raise AssertionError
    assert counts == {1:496,0:158}
    print("Cubic dual rounding by minimum number of exceptions", sorted(counts.items()))


def check_rainbow_limit():
    # Each apex is a source, and the rim goes around the square.
    F = octa()
    E = {(x,y) for x in (4,5) for y in range(4)} | set(rim_edges((0,1,2,3)))
    col = {e:0 for e in E}
    selected = black(F)
    faces = [f for f in F if f not in selected]
    n = 6
    for f in selected:
        d = tuple(e in E for e in rim_edges(f))
        disk, _ = saturation_disk(d,(0,0,0))
        ids = f+(n,n+1,n+2)
        n += 3
        col.update({(ids[u],ids[v]):c for (u,v),c in disk.items()})
        faces.extend(tuple(ids[i] for i in t) for t in
                     [(0,1,5),(1,2,3),(2,0,4),(0,5,4),(1,3,5),(2,4,3),(3,4,5)])
    assert n == 18 and sorted(tuple(sorted(e)) for e in col) == sphere(faces)
    tight = [rim_edges(t) for t in permutations(range(n),3)
             if t[0]==min(t) and all(e in col for e in rim_edges(t))]
    assert all({col[e] for e in t}=={0,1,2} for t in tight)
    assert set().union(*map(set,tight)) == set(col)
    assert {col[e] for e in rim_edges((0,1,2,3))} == {0}
    assert len(tight) == 18
    print("Rainbow directed triangles, missed square", len(tight))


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


def rgs(n):
    def extend(p):
        if len(p) == n:
            yield p
        else:
            for c in range(max(p)+2):
                yield from extend(p+(c,))
    yield from extend((0,))


def cover8(f):
    E = sorted((i,j) for i,j in embed(f) if i<j)
    assert len(E)==18
    full = (1 << (1<<18)) - 1
    bits = {}
    for i, (u,v) in enumerate(E):
        k = 1<<i
        b = (full // ((1 << k)+1)) << k
        bits[u,v] = (1<<i,b)
        bits[v,u] = (1<<i,full ^ b)
    cyc = {}
    def dfs(s,v,seen,X,U):
        for w in range(s,8):
            if (v,w) not in bits: continue
            a,b = bits[v,w]
            if w == s and seen.bit_count() >= 3:
                cyc[X|a] = cyc.get(X|a,0) | (U & b)
            elif not seen>>w&1:
                dfs(s,w,seen|1<<w,X|a,U&b)
    for s in range(8):
        dfs(s,s,1<<s,0,full)
    miss = full
    for j,p in enumerate(sorted(rgs(8), key=max)):
        X = sum(1<<i for i,(u,v) in enumerate(E) if p[u]==p[v])
        bad=0
        for Y,U in cyc.items():
            if X&Y in (0,Y):
                bad |= U
        miss &= bad
        if not miss:
            return j+1,max(p)+1
    raise AssertionError(miss.bit_count())


def check_induced_obstruction():
    for n,F in alltri(8):
        assert len(F)=={4:1,5:1,6:2,7:5,8:14}[n]
    for f in F:
        assert cover8(f)[1]<=3
    E=[(int(u),int(v)) for u,v in '01 20 03 12 13 23 41 24 34 51 35 45 61 64 56 72 37 74 38 48 87'.split()]
    faces={(0,1,2)}
    und={(0,1),(0,2),(1,2)}
    for v,t in enumerate(('012','123','134','145','234','347'),3):
        a=tuple(map(int,t))
        faces.remove(a)
        faces.update((x,y,v) for x,y in combinations(a,2))
        und.update((x,v) for x in a)
    assert {tuple(sorted(e)) for e in E}==und
    assert forest_peel(9,set(E),{(7,4),(1,2),(4,5),(7,2),(1,3)})
    assert profile_search(9, E)
    E.remove((2,4))
    def ok(arcs,p):
        for same in (True,False):
            rows=[1<<i for i in range(9)]
            for u,v in arcs:
                if (p[u]==p[v])==same:
                    if rows[v]>>u&1:
                        return False
                    for i in range(9):
                        if rows[i]>>u&1:
                            rows[i]|=rows[v]
        return True
    pts=list(rgs(9))
    assert len(pts)==21147 and not any(ok(E,p) for p in pts)
    for e in E:
        assert any(ok([a for a in E if a!=e],p) for p in pts)
    print("A fails first on 9 vertices, edge-minimal witness with 20 arcs. Verified 14 x 262144 orders of edge directions at n=8.")


def two_color_test(n, arcs, base, aux):
    """Integrate the three signed differences, then break ties in each coordinate."""
    assert set(base) <= set(range(3)) and set(aux) <= set(range(4))
    assert all(base[x] != base[y] and aux[x] != aux[y] for x,y in arcs)
    index = {(x,y): (aux[x] ^ aux[y])-1 for x,y in arcs}
    profile = []
    for k in range(3):
        g = [[] for _ in range(n)]
        zero = set()
        for (x,y), i in index.items():
            d = (int(i == k) - int(i == (k+1)%3)) * (1 if (base[y]-base[x])%3 == 1 else -1)
            g[x].append((y,d))
            g[y].append((x,-d))
            if not d:
                zero.add((x,y))
        height = {0:0}
        todo = [0]
        for x in todo:
            for y,d in g[x]:
                if y not in height:
                    height[y] = height[x]+d
                    todo.append(y)
                assert height[y]-height[x] == d
        assert len(height) == n
        R = forest_closure(n,zero)
        assert all(not (row >> v & 1) for v,row in enumerate(R))
        profile.append(sorted(range(n),key=lambda x:(height[x],-R[x].bit_count())))
    check_votes(n,arcs,profile)


def check_color_limit():
    layers = [(0,2),(1,3),(4,5)]
    E = set()
    for (x,y),(z,w) in combinations(layers,2):
        E.update(rim_edges((x,z,y,w)))
    assert sorted(tuple(sorted(e)) for e in E)==sphere(octa())
    assert profile_search(6, sorted(E))
    count=0
    for labels in product(range(4),repeat=6):
        if all(labels[x]!=labels[y] for x,y in E):
            count += 1
            assert sum(labels[x]==labels[y] for x,y in layers) >= 2
    assert count == 96
    print("Three directed squares on the octahedron", count, "proper four-colorings obstructed")


def check_17():
    T=[(3,2,1),(6,5,4),(9,8,7),(12,11,10),(15,14,13),
       (0,1,6),(9,0,5),(8,2,0),(11,4,1),(10,9,4),
       (16,7,10),(15,3,8),(14,11,3),(13,8,16),(14,16,12)]
    orders=[[8,14,7,11,10,5,9,2,4,16,1,13,6,15,0,3,12],
            [4,10,6,16,0,1,12,5,7,11,3,9,13,8,15,2,14],
            [15,3,2,9,0,12,14,1,13,6,8,5,11,16,4,7,10]]
    V=set(range(17))
    arcs={(x,y):i for i,t in enumerate(T) for x,y in zip(t,t[1:]+t[:1])}
    assert all(set(o)==V and len(o)==17 for o in orders)
    assert all(sum(o.index(x)<o.index(y) for o in orders)==2 for x,y in arcs)
    edges=set(arcs)|{(y,x) for x,y in arcs}
    assert len(edges)==90
    col=[0,1,2,0,0,1,2,0,1,2,1,2,0,0,1,2,2]
    assert all(col[x]!=col[y] for x,y in edges)
    faces=[t[::-1] for t in T[:5]]+T[5:]
    pairs=[[] for _ in range(5)]
    for x,y in arcs:
        for z in V:
            if (x,z) in arcs and (z,y) in arcs:
                i=arcs[x,y]
                a,b=sorted((arcs[x,z],arcs[z,y]))
                assert i<5<=a<b
                pairs[i].append((a,b))
                faces.append((x,y,z))
    assert len(faces)==30
    assert {tuple(sorted(t)) for t in faces}=={
        t for t in combinations(sorted(V),3) if set(combinations(t,2))<=edges}
    # Oppositely paired edges, cyclic vertex links, connected through 3 deletions.
    successor={(x,y):z for t in faces for x,y,z in (t,t[1:]+t[:1],t[2:]+t[:2])}
    assert set(successor)==edges and 17-45+30==2
    nbr=[{y for x,y in edges if x==i} for i in V]
    for x in V:
        start=min(nbr[x])
        u=start
        for k in range(len(nbr[x])):
            u=successor[x,u]
            assert (u==start)==(k+1==len(nbr[x]))
        assert len(nbr[x])%2==0
    for d in range(4):
        for deleted in combinations(sorted(V),d):
            W=V-set(deleted)
            seen={min(W)}
            for _ in V:
                seen|=W & set().union(*(nbr[v] for v in seen))
            assert seen==W
    aux = [1,0,2,1,1,0,3,1,0,2,0,3,1,3,0,2,2]
    two_color_test(17, arcs, col, aux)
    assert list(map(sorted,pairs)) == [
        [(5,7),(7,11),(8,12)], [(5,6),(5,8),(6,9)], [(6,7),(9,10),(10,13)],
        [(8,9),(10,14),(12,14)], [(11,12),(11,13),(13,14)]]
    assert all(len(row)==3 for row in pairs)
    assert all(len(set().union(*map(set,choice)))<10 for choice in product(*pairs))
    print("A fails on a 4-connected Eulerian triangulation, 17 vertices, 45 arcs, 15 disjoint directed triangles and three orders.")


def build_forest_obstruction(length=3):
    a,b=length,length+1
    arcs=[]
    faces=[]
    blocks=[]
    for i in range(length):
        j=(i+1)%length
        arcs.extend([(i,j),(a,i),(b,i)])
        for x in (a,b):
            y,z=i,j
            X=length+2+3*len(blocks)
            Y,Z=X+1,X+2
            # Each new vertex is opposite its corresponding boundary vertex.
            block=((x,y,Z),(y,z,X),(x,z,Y),(X,Y,Z))
            blocks.append(block)
            arcs.extend([(y,Z),(Z,x),(z,X),(X,y),(z,Y),(Y,x),(X,Y),(Y,Z),(Z,X)])
            disk=[(x,y,Z),(y,z,X),(z,x,Y),(x,Z,Y),(y,X,Z),(z,Y,X),(X,Y,Z)]
            faces.extend(disk if x==a else [(q,p,r) for p,q,r in disk])
    return length*7+2,arcs,faces,blocks


def forest_closure(n, edges):
    row = [0] * n
    for x, y in edges:
        row[x] |= 1 << y
    for mid in range(n):
        for x in range(n):
            if row[x] >> mid & 1:
                row[x] |= row[mid]
    return row


def forest_peel(n, arcs, selected):
    # Independent test via transitive closures and component merging.
    parts = list(range(n))
    for x, y in selected:
        i, j = parts[x], parts[y]
        if i == j:
            return False
        parts = [i if h == j else h for h in parts]
    reach = forest_closure(n, selected)
    cross = forest_closure(n, arcs - selected)
    return (not any(reach[y] >> x & 1 for x, y in arcs)
            and not any(cross[x] >> x & 1 for x in range(n)))


def verify_forest_obstruction():
    n, edges, faces, blocks = build_forest_obstruction()
    arcs = set(edges)
    assert (n, len(edges), len(arcs), len(faces)) == (23, 63, 63, 42)
    assert not arcs.intersection((v, u) for u, v in arcs)
    def ring(t):
        return set(zip(t, t[1:] + t[:1]))
    darts = [e for f in faces for e in ring(f)]
    assert len(set(darts)) == len(darts) == 126
    assert set(darts) == arcs | {(v, u) for u, v in arcs}
    for w in range(n):
        link = {f[(f.index(w)+1)%3]: f[(f.index(w)+2)%3] for f in faces if w in f}
        start = min(link)
        v = start
        for _ in range(len(link)):
            v = link.pop(v)
        assert not link and v == start
    # Exhaust all 3^4 ways of picking one per packed directed triangle.
    patch = blocks[0]
    for b in blocks:
        union = set().union(*(ring(t) for t in b))
        assert len(union) == 12 and union <= arcs
    x, y, _ = patch[0]
    z = patch[1][1]
    local = set().union(*(ring(t) for t in patch))
    traces = set()
    for choice in product(*(ring(t) for t in patch)):
        selected = set(choice)
        if not forest_peel(n, local, selected):
            continue
        trace = sum(1 << i for i, e in enumerate(((x,y), (y,z), (x,z))) if e in selected)
        traces.add(trace)
        if not trace:
            und = forest_closure(n, selected | {(v,u) for u,v in selected})
            assert any(und[v] >> u & 1 for u,v in ((x,y), (y,z), (x,z)))
    assert traces == {0, 1, 2, 5, 6}
    # Edge-deletion certificates for each orbit under C3 x C2.
    masks = {
        0: 0x1a92a14a6a122288, 1: 0x4888252aa8526428,
        3: 0x488a252a6a1264a0, 4: 0x488a252a6a1268a0,
        5: 0x488a252a6a126910, 6: 0x488a252a6a126910,
        7: 0x488a252a6a126250, 8: 0x488a252a6a126250,
        9: 0x488a252a6a126150, 10: 0x488a252a6a126150,
        11: 0x488a252a6a126150,
    }
    covered = set()
    for rot, swap in product(range(3), range(2)):
        def move(v):
            if v < 3:
                return (v+rot)%3
            if v < 5:
                return 3 + ((v-3)^swap)
            block, pos = divmod(v-5, 3)
            return 5 + 3 * (((block+2*rot)%6)^swap) + pos
        perm = [(move(u), move(v)) for u,v in edges]
        assert set(perm) == arcs
        for i, mask in masks.items():
            selected = {e for j,e in enumerate(perm) if mask >> j & 1}
            remaining = arcs - {perm[i]}
            assert selected <= remaining and forest_peel(n, remaining, selected)
            covered.add(perm[i])
    assert covered == arcs
    orders = [
        (11,14,1,2,5,8,0,18,21,6,9,12,15,19,22,7,10,13,16,3,4,17,20),
        (6,9,19,22,7,10,12,15,17,20,13,16,18,21,3,4,2,5,8,0,11,14,1),
        (3,4,0,1,17,20,2,7,10,13,16,5,8,11,14,18,21,6,9,12,15,19,22),
    ]
    assert all(sorted(p) == list(range(n)) for p in orders)
    assert all(sum(p.index(u) < p.index(v) for p in orders) == 2 for u,v in arcs)
    print("Forest obstruction: 23 vertices, 63 arcs, 42 faces, 81 patch choices, "
          "63 deletion witnesses, exact majority verified.")


def cycle_color_check(n, color):
    for k in range(3):
        adj = [[] for _ in range(n)]
        indeg = [0] * n
        for (x, y), c in color.items():
            a, b = (y, x) if k == c else (x, y)
            adj[a].append(b)
            indeg[b] += 1
        queue = [v for v in range(n) if not indeg[v]]
        for a in queue:
            for b in adj[a]:
                indeg[b] -= 1
                if not indeg[b]:
                    queue.append(b)
        if len(queue) != n:
            return False
    return True


@lru_cache(None)
def saturation_disk(direction, dissent):
    # Boundary labels 0,1,2. Opposite vertices of the octahedron are 3,4,5.
    packed = [(u,v,6-u-v) if d else (v,u,6-u-v)
              for (u,v),d in zip(rim_edges((0,1,2)),direction)]
    for flips in product(range(2), repeat=3):
        col = {}
        for t, i, b in zip(packed, dissent, flips):
            a, c = sorted({0,1,2}-{i})
            col.update(zip(rim_edges(t), (i,c,a) if b else (i,a,c)))
        for perm in permutations(range(3)):
            col.update(zip(rim_edges((3,4,5)), perm))
            if cycle_color_check(6,col):
                return col, packed+[(3,4,5)]
    raise AssertionError((direction,dissent))


def bridge_count(n, faces, col, k):
    def find(p, i):
        while p[i] != i:
            p[i] = p[p[i]]
            i = p[i]
        return i
    primal = list(range(n))
    dual = list(range(len(faces)))
    idx = {e:i for i,f in enumerate(faces) for e in rim_edges(f)}
    for (u,v), c in col.items():
        if c == k:
            primal[find(primal,u)] = find(primal,v)
        else:
            dual[find(dual,idx[u,v])] = find(dual,idx[v,u])
    return len({find(dual,idx[u,v]) for (u,v),c in col.items()
                if c != k and find(primal,u) == find(primal,v)})


def check_large():
    n, E, F, blocks = build_forest_obstruction(4)
    assert sorted(tuple(sorted(e)) for e in E) == sphere(F)
    P = profile_search(n, E, 1200)
    base = {(x,y):next(k for k,p in enumerate(P) if p.index(y)<p.index(x)) for x,y in E}
    # On one cap the only induced traces are empty and full.
    patch = blocks[0]
    edges = set(e for t in patch for e in rim_edges(t))
    traces = Counter()
    for C in product(*(rim_edges(t) for t in patch)):
        J = set(C)
        U = forest_closure(n, J | {(v,u) for u,v in J})
        V = forest_closure(n, edges-J)
        W = forest_closure(n, J)
        if (not any(U[v] >> u & 1 for u,v in edges-J)
                and not any((V[i] | W[i]) >> i & 1 for i in range(n))):
            traces[len(J & {(4,0),(0,1),(4,1)})] += 1
    assert traces == {0:2, 3:1}
    color = base.copy()

    def attach(t):
        nonlocal n
        for f in F:
            for a in permutations(t):
                image = dict(zip(f, a))
                boundary = [(x,y,c) for (x,y),c in base.items() if x in f and y in f]
                if any((image[x],image[y]) not in color for x,y,c in boundary):
                    continue
                for sigma in permutations(range(3)):
                    if all(sigma[c] == color[image[x],image[y]] for x,y,c in boundary):
                        for i in range(30):
                            if i not in image:
                                image[i] = n
                                n += 1
                        color.update({(image[x],image[y]):sigma[c] for (x,y),c in base.items()})
                        reflected = (a[0],a[1]) in rim_edges(t)
                        return [tuple(image[i] for i in (g[::-1] if reflected else g))
                                for g in F if g != f]
        raise AssertionError(t)

    seam = next(t for t in F if all(e in color for e in rim_edges(t)))
    coarse = [t for t in F if t != seam] + attach(seam)
    assert n == 57 and len(coarse) == 110
    refined = [g for f in coarse for g in attach(f)]
    assert n == 3027 and len(refined) == 6050
    selected = set(black(refined))
    faces = [f for f in refined if f not in selected]
    tiling = []
    for f in sorted(selected):
        d = tuple(e in color for e in rim_edges(f))
        s = tuple(color[e if b else e[::-1]] for e,b in zip(rim_edges(f),d))
        disk, packed = saturation_disk(d,s)
        ids = f+(n,n+1,n+2)
        n += 3
        color.update({(ids[u],ids[v]):c for (u,v),c in disk.items()})
        tiling.extend(tuple(ids[i] for i in t) for t in packed)
        faces.extend(tuple(ids[i] for i in t) for t in
                     [(0,1,5),(1,2,3),(2,0,4),(0,5,4),(1,3,5),(2,4,3),(3,4,5)])
    assert n == 12102 and len(color) == 3*n-6 and len(tiling) == n-2
    assert sorted(tuple(sorted(e)) for e in color) == sphere(faces)
    assert {e for t in tiling for e in rim_edges(t)} == set(color)
    assert {tuple(sorted(t)) for t in tiling} <= {tuple(sorted(f)) for f in faces}
    assert cycle_color_check(n,color)
    bc = [bridge_count(n,faces,color,k) for k in range(3)]
    assert bc == [759,295,708]
    print("Saturated two-copy construction", n, len(color), len(tiling), bc)


def check_triangle_profiles():
    """Boundary cases including exact extension of every orientation of K4."""
    edges = ((0, 1), (1, 2), (0, 2))
    truth = Counter()
    for p in combinations_with_replacement(permutations(range(3)), 3):
        dissent = tuple(sum(a.index(u) > a.index(v) for a in p) for u, v in edges)
        if max(dissent[:2]) > 1:
            continue
        cyclic = dissent[2] >= 2
        exact = all(c in (1, 2) for c in dissent)
        good = set()
        for slots in product(range(4), repeat=3):
            counts = [sum(a.index(i) < j for a, j in zip(p, slots)) for i in range(3)]
            if exact and (min(counts) == 0 or max(counts) == 3):
                continue
            good.add(tuple(c >= 2 for c in counts))
        truth[cyclic, exact, len(good)] += 1
    assert truth == {(True, True, 8): 1, (False, True, 8): 3, (False, False, 4): 1,
                     (False, False, 5): 2, (False, False, 6): 3}
    print("Triangle profiles and insertion counts:", sorted(truth.items()))


def check_tw4():
    """All bag transitions and arbitrary exact triangle prescriptions."""
    def votes(p, u, v):
        return sum(a.index(u) < a.index(v) for a in p)

    def profiles(vertices):
        return [p for p in combinations_with_replacement(permutations(sorted(vertices)), 3)
                if all(votes(p, u, v) in (1, 2) for u, v in combinations(vertices, 2))]

    def word(p, edges):
        return sum((votes(p, u, v) == 2) << i for i, (u, v) in enumerate(edges))

    rim = [(i, (i+1) % 4) for i in range(4)]
    kinds = {p: word(p, rim) for p in profiles(range(4))}
    assert len(kinds) == 616
    sizes = Counter(kinds.values())
    assert [sizes[i] for i in range(16)] == [16, 35, 35, 42, 35, 68, 42, 35,
                                            35, 42, 68, 35, 42, 35, 35, 16]
    index = {p: 1 << i for i, p in enumerate(kinds)}
    full = [sum(index[p] for p in kinds if kinds[p] == t) for t in range(16)]
    # Mask m specifies the spokes present. An absent spoke at (i+2) mod 4
    # gives a child rim replacing vertex i by the center 4.
    shapes = [15, 14, 13, 11, 7, 5, 10]
    holes = {m: [i for i in range(4) if not (m >> ((i+2) % 4) & 1)] for m in shapes}
    rows = defaultdict(set)
    rooted = defaultdict(set)
    child_types = {}
    for p, t in kinds.items():
        for slots in product(range(5), repeat=3):
            counts = [sum(a.index(i) < j for a, j in zip(p, slots)) for i in range(4)]
            if min(counts) < 1 or max(counts) > 2:
                continue
            s = sum((c == 2) << i for i, c in enumerate(counts))
            q = [a[:j] + (4,) + a[j:] for a, j in zip(p, slots)]
            kids = [tuple(sorted(tuple(i if x == 4 else x for x in a if x != i)
                                 for a in q)) for i in range(4)]
            faces = [tuple(sorted(tuple(x for x in a if x in (u, v, 4)) for a in q))
                     for u, v in rim]
            for m in shapes:
                key = t, m, s & m
                ty = tuple(kinds[kids[i]] for i in holes[m])
                assert child_types.setdefault(key, ty) == ty
                row = (index[p],) + tuple(index[kids[i]] for i in holes[m])
                rows[key].add(row)
                for i, (u, v) in enumerate(rim):
                    if (m >> u & 1) and (m >> v & 1):
                        rooted[key, i, faces[i]].add(row)
    assert len(rows) == 896
    assert len(rooted) == 5120

    def children(key):
        return product(*(family[h] for h in child_types[key]))

    def accepted(table, masks):
        ans = 0
        for r in table:
            if all(bit & mask for bit, mask in zip(r[1:], masks)):
                ans |= r[0]
        return ans

    family = [[a] for a in full]
    for step in range(3):
        raw = [set() for _ in full]
        for key, table in rows.items():
            for masks in children(key):
                raw[key[0]].add(accepted(table, masks))
        reduced = [sorted(x for x in group if not any(y != x and y & x == y for y in group))
                   for group in raw]
        assert sum(map(len, reduced)) == (68, 64, 64)[step]
        assert (family == reduced) == (step == 2)
        family = reduced
    assert all(a & b for group in family for a, b in product(group, repeat=2))
    assert Counter(x.bit_count() for group in family for x in group) == {
        16: 2, 28: 4, 29: 8, 31: 8, 32: 8, 33: 16, 44: 2, 64: 8, 66: 8}
    # Enumerate prescriptions independently to avoid overlooking empty tables.
    trials = cases = 0
    triangles = [profiles((u, v, 4)) for u, v in rim]
    for t, m, s in rows:
        key = t, m, s
        for i, (u, v) in enumerate(rim):
            if not (m >> u & 1 and m >> v & 1):
                continue
            for p in triangles[i]:
                if word(p, [(u, v), (u, 4), (v, 4)]) != (
                        (t >> i & 1) + 2*(s >> u & 1) + 4*(s >> v & 1)):
                    continue
                cases += 1
                table = rooted[key, i, p]
                assert table
                for masks in children(key):
                    result = accepted(table, masks)
                    for parent in family[t]:
                        assert result & parent
                        trials += 1
    assert (cases, trials) == (5120, 54400)
    print("Width four: 616 profiles, 896 transitions, 64 minimal masks, 54400 rooted checks")


def check_wheel_reduction():
    """For each oriented W4/W5 use an oriented triangulation of its rim."""
    for d in (4, 5):
        vs = range(d)
        orders = list(permutations(vs))
        rim = [(i, (i+1) % d) for i in vs]
        chords = [(i, (i+2) % d) for i in range(2 if d == 4 else 5)]
        edges = rim + chords
        words = [sum((p.index(u) < p.index(v)) << j for j, (u, v) in enumerate(edges))
                 for p in orders]
        slots = [[sum(1 << v for v in p[:i]) for i in range(d+1)] for p in orders]
        rm = (1 << d)-1
        full = (1 << len(edges))-1
        triangulations = [(1, 1), (2, 2)] if d == 4 else [
            (1 << i, 1 << ((i+2) % d)) for i in vs]
        forbidden = {mask: [0]*(1 << len(edges)) for x, y in triangulations
                     for mask in [rm | ((x | y) << d)]}
        for i, j, k in combinations_with_replacement(range(len(words)), 3):
            a, b, c = words[i], words[j], words[k]
            majority = (a & b) | (a & c) | (b & c)
            unanimous = (a & b & c) | (full & ~(a | b | c))
            use = [m for m in forbidden if not (unanimous & m)]
            if not use:
                continue
            bad = (1 << (1 << d))-1
            for a, b, c in product(slots[i], slots[j], slots[k]):
                if not a & b & c and (a | b | c) == rm:
                    bad &= ~(1 << ((a & b) | (a & c) | (b & c)))
            for m in use:
                forbidden[m][majority & m] |= bad
        failures = Counter()
        for r in range(1 << d):
            always_bad = (1 << (1 << d))-1
            for x, y in triangulations:
                m = rm | ((x | y) << d)
                for code in {0, x, y, x | y}:
                    always_bad &= forbidden[m][r | (code << d)]
            for s in range(1 << d):
                if always_bad >> s & 1:
                    failures[s.bit_count()] += 1
        assert failures == ({2: 26} if d == 4 else {1: 20, 2: 80, 3: 80, 4: 20})
        print("Degree", d, "wheel failures by indegree", sorted(failures.items()))


def check_three_slots():
    P = [(0,1,2),(1,2,0),(2,0,1)]
    # Patterns 0,1,2,4,5,6,7 in this order.
    S = [(1,2,0),(1,3,0),(2,2,0),(1,2,1),(1,2,2),(3,2,0),(1,2,3)]
    assert [sum(1 << z for z in range(3) if
                sum(p.index(z)<j for p,j in zip(P,s)) >= 2) for s in S] == [0,1,2,4,5,6,7]
    assert all(sum(x > y for x,y in zip(a,b)) <= 1 for a,b in product(S,repeat=2))
    assert all(len({q & m for q in (0,1,2,4,5,6,7)}) == 4 for m in (3,5,6))


def check_twin():
    """The 80 prescriptions for a merged rim edge and its other two neighbors."""
    cases = Counter()
    for P in combinations_with_replacement(permutations(range(3)),3):
        if any(sum(q.index(i)<q.index(j) for q in P) not in (1,2)
               for i,j in combinations(range(3),2)):
            continue
        for r in range(4):
            count = 0
            for a,b,c in permutations(P):
                for i,j in product(range(a.index(0)+1),range(b.index(0)+1,4)):
                    v = [(a.index(z)<i)+(b.index(z)<j)+(c.index(z)<c.index(0)) for z in (1,2)]
                    if v == [1+(r>>z&1) for z in range(2)]:
                        count += 1
            cases[count] += 1
    assert cases == {4:24, 2:14, 9:12, 5:8, 10:6, 3:6, 1:4, 6:4, 7:2}
    print("Twin extension", sum(cases.values()), "cases")


def check_fvs4():
    """A bit of a neighbor mask means z precedes h by majority."""
    anchors = range(4)
    pairs = [3, 5, 9, 6, 10, 12]
    slots = list(product(range(5), repeat=3))

    def later(a, b):
        return sum(x > y for x, y in zip(a, b)) <= 1

    def mates(a, b):
        return later(a, b) and later(b, a)

    neighbors = [sum(1 << j for j, b in enumerate(slots) if mates(a, b)) for a in slots]
    perms = list(permutations(anchors))
    prefixes = {p: [sum(1 << z for z in p[:k]) for k in range(5)] for p in perms}
    profiles = []
    for P in combinations_with_replacement(perms, 3):
        t = sum(1 << k for k, (u, v) in enumerate(combinations(anchors, 2))
                if sum(p.index(u) < p.index(v) for p in P) >= 2)
        M = [(x & y) | (y & z) | (z & x) for x, y, z in product(*(prefixes[p] for p in P))]
        profiles.append((t, M))
    assert len(profiles) == 2600

    # The center already counts each anchor in exactly one coordinate.
    stars = set()
    for F in product(range(3), repeat=4):
        if F[0] or (2 in F and (1 not in F or F.index(1) > F.index(2))):
            continue
        A = [tuple(z for z in anchors if F[z] == i) for i in range(3)]
        B = [tuple(z for z in anchors if F[z] != i) for i in range(3)]
        center = tuple(map(len, A))
        rays = [center] + [center[:i] + (j,) + center[i+1:]
                           for i in range(3) for j in range(center[i]+1, 5)]
        assert all(mates(a, b) for a, b in combinations(rays, 2))
        for Q in product(*(permutations(s) for s in A)):
            for P in product(*(permutations(s) for s in B)):
                V = [q+p for q, p in zip(Q, P)]
                t = sum(1 << k for k, (u, v) in enumerate(combinations(anchors, 2))
                        if sum(p.index(u) < p.index(v) for p in V) >= 2)
                masks = frozenset(sum(1 << z for z in anchors if
                                      sum(p.index(z) < j for p, j in zip(V, s)) >= 2)
                                  for s in rays)
                stars.add((t, masks))
                stars.add((63 ^ t, frozenset(15 ^ b for b in masks)))

    def covers_region(M, fixed, required):
        allowed = (1 << 125)-1
        for w in fixed:
            allowed &= neighbors[w]
        requests = []
        for q in required:
            for p in range(16):
                if p & ~q:
                    continue
                bits = sum(1 << i for i, m in enumerate(M) if m & q == p)
                if not bits & allowed:
                    return False
                requests.append(bits & allowed)

        def compatible(L):
            if not L:
                return True
            a = min(L, key=int.bit_count)
            while a:
                bit = a & -a
                a -= bit
                near = neighbors[bit.bit_length()-1]
                if compatible([m & near for m in L if not m & bit]):
                    return True
            return False
        return compatible(requests)

    # Allowed pairs, high sets, regions (high indices, pairs), total, residual.
    chord = [3, 5, 6, 9, 12]
    cycle = [3, 6, 9, 12]
    templates = [
        (pairs, [7, 11, 13, 14], [], 262144, 0),
        ([3, 5, 6, 9, 10], [7, 7, 11, 11], [], 131072, 0),
        (chord, [15], [], 512, 0),
        (chord, [15, 7], [((0, 1), q) for q in [[3], [6], [5, 9, 12]]], 4096, 8),
        (chord, [15, 7, 13], [((0, 1), [3]), ((0, 1), [6]), ((0, 2), [9]),
                               ((0, 2), [12]), ((1, 2), [5])], 32768, 192),
        (cycle, [15, 15], [((0, 1), [q]) for q in cycle], 4096, 132),
    ]
    for allowed, high, regions, total, leftover in templates:
        scope = sum(1 << j for j, s in enumerate(pairs) if s in allowed)
        by_type = defaultdict(list)
        for t, M in profiles:
            by_type[t & scope].append(M)
        common = defaultdict(set)
        for t, masks in stars:
            if all(len({m & s for m in masks}) == 4 for s in allowed):
                common[t & scope].add(masks)
        patterns = set(product(*[[p for p in range(16) if not p & ~q] for q in high]))
        left = []
        for t in range(64):
            if t & ~scope:
                continue
            todo = patterns.copy()
            for masks in common[t]:
                todo.difference_update(product(*[{m & q for m in masks} for q in high]))
                if not todo:
                    break
            left.extend((t, p) for p in sorted(todo))
        assert len(patterns) * (1 << len(allowed)) == total and len(left) == leftover
        for t, P in left:
            orders = set(permutations(range(len(P))))
            for M in by_type[t]:
                opts = [[i for i, m in enumerate(M) if m & q == p] for p, q in zip(P, high)]
                for I in product(*opts):
                    possible = {r for r in orders if all(later(slots[I[i]], slots[I[j]])
                                                         for i, j in combinations(r, 2))}
                    if possible and all(covers_region(M, [I[i] for i in f], Q)
                                        for f, Q in regions):
                        orders -= possible
                        if not orders:
                            break
                if not orders:
                    break
            assert not orders, (allowed, high, t, P, orders)
        print("Four anchors", high, total, "cases,", leftover, "needed regional slots")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_induced_obstruction()
    verify_forest_obstruction()
    check_17()
    check_triangle_profiles()
    check_tw4()
    check_three_slots()
    check_fvs4()
    check_twin()
    check_wheel_reduction()
    check_color_limit()
    check_rainbow_limit()
    check_apex()
    check_rounding()
    check_bipyramid_residues()
    check_rounding_limit()
    check_large()
    for faces, count, packed in [(ico(),256,False), (split(ico()),32,False),
                                 (split(octa()),512,True), (split(split(octa())),16,True)]:
        run_hunt(faces,count,packed)
    print("All Astra 122 checks passed.")


if __name__ == "__main__":
    main()
