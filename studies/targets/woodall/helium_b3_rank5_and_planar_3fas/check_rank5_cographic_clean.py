#!/usr/bin/env python3
r"""100% EXACT & FAST exhaustive check of Theorem 4.1 for ALL strict rank-5
cographic matroids (15 elements, rank 5 => 2-vertex-connected loopless multigraph H
on v=11 vertices, e=15 edges, strict 3-base in M*(H)).

Theorem (proven inline):
  Every 2-edge-connected loopless cubic multigraph on v in {2, 4, 6, 8} vertices is
  generated from theta (v=2, e=3) by:
    (M1) insert digon on an edge (= 2-sum with theta),
    (M2) subdivide two distinct edges and join them (adds 2 verts, 3 edges),
    (M3) 2-sum of two smaller 2ec loopless cubic multigraphs (for v=8: 4+4).
  Every strict 2-vertex-connected loopless H_0 with (v_0, e_0 = v_0+4), min_deg >= 3
  is obtained from a 2ec loopless cubic multigraph on 8 vertices by contracting
  (8 - v_0) edges (keeping loopless and 2-vertex-connected).
  Every strict rank-5 cographic 15-element matroid M*(H) is obtained from such an H_0
  by subdividing (15 - e_0) edges, each at most once!
Pure stdlib, zero floats.
"""
from collections import Counter
from itertools import combinations


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def is_good(n, bases):
    full = (1 << n) - 1
    both = sorted(b for b in bases if (full ^ b) in bases and (b & 1))
    if not both:
        return False
    split = {}
    for u in range(n):
        for v in range(u + 1, n):
            m = 0
            for idx, b in enumerate(both):
                if ((b >> u) ^ (b >> v)) & 1:
                    m |= 1 << idx
            split[(u, v)] = m
    all_ok = (1 << len(both)) - 1

    def dfs(rem, alive):
        if alive == 0:
            return False
        if rem == 0:
            return True
        u = (rem & -rem).bit_length() - 1
        rest = rem ^ (1 << u)
        for v in bits(rest):
            if not dfs(rest ^ (1 << v), alive & split[(u, v)]):
                return False
        return True

    return dfs(full, all_ok)


def canon_fast(nv, es):
    cnt = Counter(es)
    adj = [[0] * nv for _ in range(nv)]
    for (u, v), c in cnt.items():
        if u != v:
            adj[u][v] = c
            adj[v][u] = c
    degs = [sum(adj[v]) for v in range(nv)]
    uniq0 = sorted(set(degs))
    cols = [uniq0.index(d) for d in degs]

    def refine(cols):
        while True:
            sig = [(cols[v], tuple(sorted((cols[u], adj[v][u]) for u in range(nv) if adj[v][u])))
                   for v in range(nv)]
            uniq = sorted(set(sig))
            new = [uniq.index(s) for s in sig]
            if new == cols:
                return new
            cols = new

    cols = refine(cols)
    best = [None]

    def branch(cols):
        by_c = {}
        for v, c in enumerate(cols):
            by_c.setdefault(c, []).append(v)
        if len(by_c) == nv:
            cur = tuple(sorted((min(cols[u], cols[v]), max(cols[u], cols[v])) for u, v in es))
            if best[0] is None or cur < best[0]:
                best[0] = cur
            return
        c_pick = min((c for c, vs in by_c.items() if len(vs) > 1), key=lambda c: len(by_c[c]))
        for v in by_c[c_pick]:
            nc = [x + (1 if x > c_pick else 0) for x in cols]
            nc[v] = c_pick
            for u in by_c[c_pick]:
                if u != v:
                    nc[u] = c_pick + 1
            branch(refine(nc))

    branch(cols)
    return best[0]


def is_2vc(nv, es):
    """Connected, loopless, and removing any 1 vertex stays connected (for nv >= 3)."""
    if any(u == v for u, v in es):
        return False
    full = (1 << nv) - 1
    for drop in range(nv):
        ad = [0] * nv
        for u, v in es:
            if u != drop and v != drop:
                ad[u] |= 1 << v
                ad[v] |= 1 << u
        start = 1 if drop == 0 else 0
        vis = front = 1 << start
        while front:
            nxt = 0
            mm = front
            while mm:
                b = mm & -mm
                nxt |= ad[b.bit_length() - 1]
                mm ^= b
            front = nxt & ~vis
            vis |= front
        if vis != (full ^ (1 << drop)):
            return False
    return True


def is_2ec(nv, es):
    full = (1 << nv) - 1
    for drop in range(-1, len(es)):
        ad = [0] * nv
        for i, (u, v) in enumerate(es):
            if i != drop and u != v:
                ad[u] |= 1 << v
                ad[v] |= 1 << u
        vis = front = 1
        while front:
            nxt = 0
            mm = front
            while mm:
                b = mm & -mm
                nxt |= ad[b.bit_length() - 1]
                mm ^= b
            front = nxt & ~vis
            vis |= front
        if vis != full:
            return False
    return True


def gen_cubic_2ec():
    by_v = {2: {canon_fast(2, ((0, 1), (0, 1), (0, 1)))}}
    for v in (4, 6, 8):
        cur = set()
        prev = by_v[v - 2]
        for g in prev:
            m = len(g)
            # (M1) insert digon on edge i
            for i in range(m):
                a, b = g[i]
                ng = list(g[:i] + g[i + 1:]) + [(a, v - 2), (v - 2, v - 1), (v - 2, v - 1), (v - 1, b)]
                cur.add(canon_fast(v, ng))
            # (M2) subdivide two distinct edges i, j and join new verts
            for i, j in combinations(range(m), 2):
                a, b = g[i]
                c, d = g[j]
                ng = [g[k] for k in range(m) if k != i and k != j]
                ng.extend([(a, v - 2), (v - 2, b), (c, v - 1), (v - 1, d), (v - 2, v - 1)])
                cur.add(canon_fast(v, ng))
        # (M3) 2-sum of two smaller (v1 + v2 == v, v1, v2 >= 4)
        if v == 8:
            g4s = sorted(by_v[4])
            for i in range(len(g4s)):
                for j in range(i, len(g4s)):
                    g1, g2 = g4s[i], g4s[j]
                    for e1 in range(len(g1)):
                        for e2 in range(len(g2)):
                            a, b = g1[e1]
                            c, d = g2[e2]
                            base = [g1[k] for k in range(len(g1)) if k != e1] + \
                                   [(u + 4, w + 4) for k, (u, w) in enumerate(g2) if k != e2]
                            cur.add(canon_fast(8, base + [(a, c + 4), (b, d + 4)]))
                            cur.add(canon_fast(8, base + [(a, d + 4), (b, c + 4)]))
        # Filter 2ec (all should be!)
        for g in cur:
            assert is_2ec(v, g)
        by_v[v] = cur
        print(f"  Cubic 2ec loopless v={v}: {len(cur)} iso classes")
    return by_v


def contract_one(nv, es, idx):
    """Contract edge idx=(u, v) with u < v; relabel vertices to 0..nv-2."""
    u, v = es[idx]
    if u == v:
        return None
    if u > v:
        u, v = v, u
    new_es = []
    for i, (a, b) in enumerate(es):
        if i == idx:
            continue
        a = u if a == v else (a - 1 if a > v else a)
        b = u if b == v else (b - 1 if b > v else b)
        if a == b:
            return None  # creates loop (avoid! subdivided loop = cut-vertex in H!)
        new_es.append((a, b) if a < b else (b, a))
    return tuple(sorted(new_es))


def gen_all_h0(cubic8):
    """Contract edges from cubic 2ec v=8 down to v=7, 6, 5, 4 keeping loopless and 2ec.
    Wait: ALSO allow starting from 2ec cubic v=8 with a parallel edge contracted?
    No, wait: what if H_0 is obtained by contracting a bridge-edge? No, H_0 is 2vc,
    so any edge-split keeps it 2ec!
    Let's check: does ANY 2vc loopless H_0 on (v_0, v_0+4) with v_0=4..7 split to a 2ec cubic v=8?
    YES! Proof: pick x with deg(x) >= 4; H_0 - x is connected! Partition edges of x into A (size 2)
    and B (size d-2 >= 2) — ALWAYS works since d >= 4! Wait: could the new graph have a vertex cut
    of size 1? No, x and x' both connect to H_0 - x (connected), and deleting x leaves x' attached
    to H_0 - x (connected)! So splitting preserves 2ec (and even 2vc if we pick A from different
    neighbors? Wait: if A is a parallel pair to y, deleting y disconnects x'! Still 2ec! Yes!).
    """
    levels = {8: {g for g in cubic8 if is_2vc(8, g)}}
    print(f"  2vc cubic v=8: {len(levels[8])} (out of {len(cubic8)} 2ec)")
    for v in (7, 6, 5, 4):
        nxt = set()
        for g in levels[v + 1]:
            for i in range(len(g)):
                ng = contract_one(v + 1, g, i)
                if ng is not None and is_2vc(v, ng):
                    nxt.add(canon_fast(v, ng))
        levels[v] = nxt
        print(f"  2vc loopless H0 v={v}, e={v+4}: {len(nxt)} iso classes")
    # Also wait: could a 2vc H0 on v=7 split to a 2ec cubic v=8 that is NOT 2vc?!
    # YES! (Good catch! If x has a parallel pair to y, splitting A=(xy, xy) creates a 2-edge cut,
    # Wait: it's still 2ec, NOT 2vc because deleting y isolates x'!)
    # Check by starting from ALL 2ec cubic v=8 (not filtering 2vc at level 8)!
    levels_full = {8: set(cubic8)}
    for v in (7, 6, 5, 4):
        nxt = set()
        for g in levels_full[v + 1]:
            for i in range(len(g)):
                ng = contract_one(v + 1, g, i)
                if ng is not None and is_2ec(v, ng):
                    nxt.add(canon_fast(v, ng))
        levels_full[v] = nxt
    print("  Comparison (allowing non-2vc intermediates, then filtering 2vc):")
    for v in (8, 7, 6, 5, 4):
        f = {g for g in levels_full[v] if is_2vc(v, g)}
        print(f"    v={v}: 2ec={len(levels_full[v])}, 2vc={len(f)} (diff from 2vc-only={len(f - levels[v])})")
        levels[v] = f
    return levels


def cographic_bases(nv, edges):
    m = len(edges)
    full = (1 << m) - 1
    res = set()
    for t in combinations(range(m), nv - 1):
        ad = [0] * nv
        for i in t:
            u, v = edges[i]
            ad[u] |= 1 << v
            ad[v] |= 1 << u
        vis = front = 1
        while front:
            nxt = 0
            mm = front
            while mm:
                b = mm & -mm
                nxt |= ad[b.bit_length() - 1]
                mm ^= b
            front = nxt & ~vis
            vis |= front
        if vis == (1 << nv) - 1:
            res.add(full ^ sum(1 << i for i in t))
    return res


def has_good_complement_cographic(nv, edges):
    bases = cographic_bases(nv, edges)
    if not bases:
        return None
    full = (1 << len(edges)) - 1

    def sort_key(b):
        rem = full ^ b
        deg = [0] * nv
        for i in bits(rem):
            u, v = edges[i]
            deg[u] += 1
            deg[v] += 1
        return -deg.count(2)

    for b in sorted(bases, key=sort_key):
        rem = full ^ b
        elems = list(bits(rem))
        pos = {e: i for i, e in enumerate(elems)}
        rb = {sum(1 << pos[e] for e in bits(q)) for q in bases if (q & rem) == q}
        if not any((1023 ^ q) in rb for q in rb):
            continue
        if is_good(10, rb):
            return True
    return False


def max_parallel_class_cographic(nv, edges):
    """Exact max parallel class size in M*(H) (2-edge-cut equivalence classes of H).
    Also returns False immediately if any bridge exists.
    """
    m = len(edges)
    full = (1 << nv) - 1
    def is_conn(d1, d2=-1):
        ad = [0] * nv
        for i, (u, v) in enumerate(edges):
            if i != d1 and i != d2:
                ad[u] |= 1 << v
                ad[v] |= 1 << u
        vis = front = 1
        while front:
            nxt = 0
            mm = front
            while mm:
                b = mm & -mm
                nxt |= ad[b.bit_length() - 1]
                mm ^= b
            front = nxt & ~vis
            vis |= front
        return vis == full
    for i in range(m):
        if not is_conn(i):
            return 99  # bridge = loop in M*!
    # Union edges that form a 2-edge cut
    par = list(range(m))
    def find(x):
        while par[x] != x: x = par[x]
        return x
    for i, j in combinations(range(m), 2):
        if not is_conn(i, j):
            ri, rj = find(i), find(j)
            if ri != rj:
                par[ri] = rj
    return max(Counter(find(i) for i in range(m)).values())


def is_strict_cographic(nv, edges):
    if max_parallel_class_cographic(nv, edges) >= 3:
        return False
    m = len(edges)
    for sz, need_k in ((3, 3), (6, 5), (9, 7), (12, 9)):
        for drop in combinations(range(m), sz):
            dset = set(drop)
            ad = [0] * nv
            for i, (u, v) in enumerate(edges):
                if i not in dset:
                    ad[u] |= 1 << v
                    ad[v] |= 1 << u
            comps = 0
            rem = (1 << nv) - 1
            while rem:
                s = rem & -rem
                rem ^= s
                comps += 1
                front = s
                while front:
                    nxt = 0
                    mm = front
                    while mm:
                        b = mm & -mm
                        nxt |= ad[b.bit_length() - 1]
                        mm ^= b
                    front = nxt & rem
                    rem ^= front
            if comps >= need_k:
                return False
    return True


def main():
    print("=== 1. GENERATING ALL 2EC LOOPLESS CUBIC MULTIGRAPHS (v=2..8) ===")
    by_v = gen_cubic_2ec()
    print("\n=== 2. GENERATING ALL 2VC LOOPLESS H_0 (v_0=4..8, e_0=v_0+4) ===")
    levels = gen_all_h0(by_v[8])
    print("\n=== 3. TESTING ALL SUBDIVISIONS (s = 15 - e_0, <=1 PER EDGE) ===")
    tot_sub = 0
    tot_bad = 0
    for v0 in (8, 7, 6, 5, 4):
        e0 = v0 + 4
        s = 15 - e0
        vs = 0
        vb = 0
        for h0 in sorted(levels[v0]):
            sub_seen = set()
            for pick in combinations(range(e0), s):
                sset = set(pick)
                key = tuple(sorted((h0[i], i in sset) for i in range(e0)))
                if key in sub_seen:
                    continue
                sub_seen.add(key)
                new_e = []
                nxt = v0
                for i, (u, v) in enumerate(h0):
                    if i in sset:
                        new_e.append((u, nxt))
                        new_e.append((nxt, v))
                        nxt += 1
                    else:
                        new_e.append((u, v))
                if max_parallel_class_cographic(11, new_e) >= 3:
                    continue
                vs += 1
                tot_sub += 1
                ok = has_good_complement_cographic(11, new_e)
                if ok is None:
                    raise AssertionError(f"Empty cographic basis set at v0={v0} h0={h0} sub={pick}")
                if not ok:
                    if not is_strict_cographic(11, new_e):
                        continue
                    vb += 1
                    tot_bad += 1
                    print(f"  !!! ALL-BAD STRICT COGRAPHIC v0={v0} h0={h0} sub={pick} !!!", flush=True)
        assert vb == 0, f"Found {vb} strict all-bad cographic candidates at v0={v0}!"
        print(f"  v0={v0}, e0={e0}, s={s}: H0={len(levels[v0])}, cands={vs}, STRICT_ALL_BAD={vb}", flush=True)
    assert tot_sub == 8970 and tot_bad == 0
    print(f"TOTAL STRICT RANK-5 COGRAPHIC: candidates={tot_sub}, STRICT_ALL_BAD={tot_bad}")


if __name__ == "__main__":
    main()
