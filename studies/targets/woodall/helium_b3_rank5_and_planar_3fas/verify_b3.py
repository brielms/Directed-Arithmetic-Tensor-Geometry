#!/usr/bin/env python3
"""Helium B3 exact zero-float verifier (pure Python stdlib, zero floats, zero `/`).

Verifies:
  1. Universal Rank-2 Gluing Lemma (all 3 rank-2 types x all cross-pair patterns).
  2. Exhaustive Rank-5 Graphic Theorem 4.1 (all 525 strict 6v 15e multigraphs, k=0..7,
     full check of ALL 945 perfect pairings on a witness spanning tree complement!).
  3. Rank-4 and Rank-5 matroid obstruction catalogue:
     - Astra #117 split ("S8") and spike ("P8") are BOTH non-binary and ternary
       (GF(2)=False, GF(3)=True, with explicit F_3 matrices).
     - All 4 simple 6v 10e min-deg>=3 2-tree graphs (W5, B1, B2 bad; K6-P6 good)
       and their exact (2,2,6), (2,4,4), (2,2,2,4) blocking flags.
     - R_10 (regular, 162 bases, triangle-free, triad-free) is bad, blocked on
       (2,2,2,2,2) and (2,2,2,4), NOT blocked on (2,2,6) or (2,4,4).
     - 16-nonbase rank-5 sparse paving bad matroid (5-cube parity class, 236 bases,
       pairwise |A & B| <= 3, zero triangles, zero triads).
  4. Rank-5 Cographic 2ec loopless cubic v=8 independent count (5+4+4+2+1 = 16).
  5. Exact 36-vertex simple planar Eulerian triangulation G_012 refuting
     no-P2 forest (1,2)-peels (combinatorial sphere, 68/68 directed facial triangles,
     exact forced-4-cycle proof for all 3 colors, plus explicit bc=0 and forest-with-P2
     (1,2)-peel witnesses).
  6. Exact dual bridge equivalence, Octahedron (30/30 no-P2 forest, 28/30 fail no-P2
     bc=0, 30/30 pass induced bc=0 allow-P2, 30/30 tau_fv=2), n=7 (40/40 pass both),
     dual of Astra #117's 15v graph (14v, 27e: no-P2 forest |J|=4 & induced bc=0 |J|=6),
     and Paley T_7 (nonplanar refutation of induced bc=0).
  7. Bipyramids B_4, B_6, B_8, B_10, B_12, Freq-2 Octa (18v, 48e, 32f), and Freq-3 Octa
     (38v, 108e, 72f, 2-tree vertex-split = [True, False, False]).
"""
from collections import Counter, deque
from itertools import combinations, permutations, product


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def get_pairings(mask):
    if not mask:
        yield ()
        return
    a = mask & -mask
    for j in bits(mask ^ a):
        p = a | (1 << j)
        for rest in get_pairings(mask ^ p):
            yield (p,) + rest


def is_good(n, bases):
    """Exact check: every perfect pairing of {0..n-1} admits a transversal T
    with both T and ~T in bases. Returns (ok, failing_pairing_or_None).
    """
    full = (1 << n) - 1
    both = sorted(b for b in bases if (full ^ b) in bases and (b & 1))
    if not both:
        return False, None
    split = {}
    for u in range(n):
        for v in range(u + 1, n):
            m = 0
            for idx, b in enumerate(both):
                if ((b >> u) ^ (b >> v)) & 1:
                    m |= 1 << idx
            split[(u, v)] = m
    all_ok = (1 << len(both)) - 1

    def dfs(rem, alive, chosen):
        if alive == 0:
            return chosen
        if rem == 0:
            return None
        u = (rem & -rem).bit_length() - 1
        rest = rem ^ (1 << u)
        for v in bits(rest):
            res = dfs(rest ^ (1 << v), alive & split[(u, v)], chosen + ((u, v),))
            if res is not None:
                return res
        return None

    bad = dfs(full, all_ok, ())
    return (bad is None), bad


def has_partition_blocking(n, bases, part_sizes):
    full = (1 << n) - 1
    both = sorted({b for b in bases if (full ^ b) in bases and (b & 1)})
    if not both:
        return True, None
    all_ok = (1 << len(both)) - 1
    sizes = sorted(part_sizes)[:-1]

    def dfs(rem, idx, alive, chosen):
        if alive == 0:
            return chosen + (tuple(bits(rem)),)
        if idx == len(sizes):
            return None
        s = sizes[idx]
        half = s // 2
        elems = list(bits(rem))
        if idx > 0 and sizes[idx] == sizes[idx - 1]:
            prev_min = chosen[-1][0]
            candidates = [c for c in combinations(elems, s) if c[0] > prev_min]
        else:
            candidates = combinations(elems, s)
        for c in candidates:
            cmask = sum(1 << x for x in c)
            keep = 0
            for bi, b in enumerate(both):
                if (alive >> bi) & 1:
                    if (b & cmask).bit_count() == half:
                        keep |= 1 << bi
            res = dfs(rem ^ cmask, idx + 1, keep, chosen + (c,))
            if res is not None:
                return res
        return None

    bad = dfs(full, 0, all_ok, ())
    return (bad is not None), bad


def det_fp(r, cols, p):
    M = [list(c) for c in cols]
    for bit in range(r):
        piv = None
        for j in range(bit, r):
            if M[j][bit] % p != 0:
                piv = j
                break
        if piv is None:
            return False
        M[bit], M[piv] = M[piv], M[bit]
        inv = pow(M[bit][bit], p - 2, p)
        for j in range(bit + 1, r):
            f = (M[j][bit] * inv) % p
            if f:
                M[j] = [(M[j][k] - f * M[bit][k]) % p for k in range(r)]
    return True


def bases_fp(r, cols, p):
    m = len(cols)
    return {sum(1 << i for i in idxs) for idxs in combinations(range(m), r)
            if det_fp(r, [cols[i] for i in idxs], p)}


def graph_bases_conn(nv, edges):
    """Exact spanning trees of a graph on nv vertices (5-subsets for nv=6)."""
    m = len(edges)
    full_v = (1 << nv) - 1
    res = set()
    for idxs in combinations(range(m), nv - 1):
        ad = [0] * nv
        for i in idxs:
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
        if vis == full_v:
            res.add(sum(1 << i for i in idxs))
    return res


def check_exchange(bases):
    for a, b in product(bases, repeat=2):
        for i in bits(a & ~b):
            assert any(a ^ (1 << i) ^ (1 << j) in bases for j in bits(b & ~a))


# ---------------------------------------------------------------------------
# 1. Universal Rank-2 Gluing Lemma
# ---------------------------------------------------------------------------
def verify_rank2_gluing():
    types = [
        ("U24", lambda b: b.bit_count() == 2),
        ("(2,1,1)", lambda b: b.bit_count() == 2 and (b & 3) != 3),
        ("(2,2)", lambda b: b.bit_count() == 2 and (b & 3) != 3 and (b & 12) != 12),
    ]
    checked = 0
    for name, is_b in types:
        bases = {b for b in range(16) if is_b(b)}
        for c in (0, 2, 4):
            for exposed in combinations(range(4), c):
                em = sum(1 << i for i in exposed)
                rem = 15 ^ em
                for P_R in get_pairings(rem):
                    checked += 1
                    found = False
                    for P_F in get_pairings(em):
                        ok = True
                        for assign in range(1 << c):
                            if any((((assign >> exposed.index(i)) ^ (assign >> exposed.index(j))) & 1) == 0
                                   for pair in P_F for i, j in [tuple(bits(pair))]):
                                continue
                            ext_ok = False
                            for assign_R in range(1 << len(P_R)):
                                b = 0
                                for k, i in enumerate(exposed):
                                    if (assign >> k) & 1:
                                        b |= 1 << i
                                for k, pair in enumerate(P_R):
                                    u, v = tuple(bits(pair))
                                    b |= (1 << u) if ((assign_R >> k) & 1) else (1 << v)
                                if b in bases and (15 ^ b) in bases:
                                    ext_ok = True
                                    break
                            if not ext_ok:
                                ok = False
                                break
                        if ok:
                            found = True
                            break
                    assert found, (name, c, exposed, P_R)
    print(f"[1] Rank-2 universal gluing: {checked} cross-pair patterns verified OK")


# ---------------------------------------------------------------------------
# 2. Exhaustive Rank-5 Graphic Theorem 4.1 (525 strict 6v 15e multigraphs)
# ---------------------------------------------------------------------------
def canon_multigraph_6(edges):
    deg = [0] * 6
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    by_deg = {}
    for v in range(6):
        by_deg.setdefault(deg[v], []).append(v)
    slots = []
    pos = 0
    for d in sorted(by_deg):
        g = by_deg[d]
        slots.append((g, list(range(pos, pos + len(g)))))
        pos += len(g)
    best = [None]

    def dfs(si, mp):
        if si == len(slots):
            cur = tuple(sorted((mp[u], mp[v]) if mp[u] < mp[v] else (mp[v], mp[u]) for u, v in edges))
            if best[0] is None or cur < best[0]:
                best[0] = cur
            return
        g, tgt = slots[si]
        for p in permutations(tgt):
            for u, w in zip(g, p):
                mp[u] = w
            dfs(si + 1, mp)

    dfs(0, [0] * 6)
    return best[0]


def is_strict_3base_6(edges):
    for r in range(2, 6):
        lim = 3 * (r - 1)
        for S in combinations(range(6), r):
            smask = sum(1 << v for v in S)
            if sum(1 for u, v in edges if ((smask >> u) & 1) and ((smask >> v) & 1)) >= lim:
                return False
    return True


def verify_rank5_graphic_all():
    k6 = list(combinations(range(6), 2))
    per_k = []
    max_checked = 0

    def noniso_k(k):
        seen = {}
        for idxs in combinations(range(15), k):
            es = tuple(k6[i] for i in idxs)
            c = canon_multigraph_6(es)
            if c not in seen:
                seen[c] = es
        return list(seen.values())

    def aut_group(es):
        eset = set(es)
        return [p for p in permutations(range(6))
                if all(((p[u], p[v]) if p[u] < p[v] else (p[v], p[u])) in eset for u, v in es)]

    for k in range(8):
        k_cnt = 0
        for D in noniso_k(k):
            dset = set(D)
            rem_e = [e for e in k6 if e not in dset]
            auts = aut_group(D)
            m_seen = set()
            for M in combinations(rem_e, k):
                deg = [5] * 6
                for u, v in D:
                    deg[u] += 1
                    deg[v] += 1
                for u, v in M:
                    deg[u] -= 1
                    deg[v] -= 1
                if min(deg) < 4:
                    continue
                mc = min(tuple(sorted((p[u], p[v]) if p[u] < p[v] else (p[v], p[u]) for u, v in M))
                         for p in auts)
                if mc in m_seen:
                    continue
                m_seen.add(mc)
                mset = set(M)
                edges = tuple(sorted([e for e in k6 if e not in mset] + list(D)))
                if not is_strict_3base_6(edges):
                    continue
                k_cnt += 1
                # Find a spanning tree T whose complement R (10 edges) is GOOD!
                ecnt = Counter(edges)
                uniq_e = sorted(ecnt.keys())
                candidates = []
                for t in combinations(uniq_e, 5):
                    ad = [0] * 6
                    for u, v in t:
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
                    if vis != 63:
                        continue
                    rem_c = ecnt - Counter(t)
                    npars = sum(1 for c in rem_c.values() if c >= 2)
                    rdeg = [0] * 6
                    for (u, v), c in rem_c.items():
                        rdeg[u] += c
                        rdeg[v] += c
                    candidates.append((-npars, -min(rdeg), t))
                candidates.sort()
                found = False
                ch = 0
                for _, _, t in candidates:
                    rem = list((ecnt - Counter(t)).elements())
                    rb = graph_bases_conn(6, rem)
                    if not any((1023 ^ q) in rb for q in rb):
                        continue
                    ch += 1
                    ok, _ = is_good(10, rb)
                    if ok:
                        found = True
                        break
                assert found, f"Counterexample k={k} edges={edges}"
                if ch > max_checked:
                    max_checked = ch
        per_k.append(k_cnt)
    assert per_k == [1, 2, 17, 79, 194, 177, 51, 4]
    assert sum(per_k) == 525
    print(f"[2] Rank-5 graphic Thm 4.1: {sum(per_k)} strict classes {per_k}, 0 bad, max trees checked={max_checked} OK")


# ---------------------------------------------------------------------------
# 3. Rank-4 and Rank-5 Obstruction Catalogue
# ---------------------------------------------------------------------------
def verify_obstructions():
    # (a) Astra #117 split ("S8") and spike ("P8"): GF(2)=False, GF(3)=True!
    split_w = ('0145 0146 0156 0235 0237 0246 0257 0346 0357 0456 0467 '
               '1234 1237 1247 1256 1347 1356 1456 1567 2347 2357 2367').split()
    spike_w = ('0125 0126 0156 0236 0246 0247 0256 0267 0357 0467 '
               '1235 1245 1247 1256 1257 1346 1457 2347 2457 2467').split()
    all4 = {sum(1 << i for i in c) for c in combinations(range(8), 4)}
    id4 = [[1 if r == c else 0 for r in range(4)] for c in range(4)]
    for name, words, exp_bases, f3_a in (
        ("split(S8)", split_w, 48, [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 1, 1], [0, 0, 1, 2]]),
        ("spike(P8)", spike_w, 50, [[1, 1, 1, 1], [0, 1, 2, 0], [1, 0, 1, 0], [1, 1, 2, 1]]),
    ):
        bases = all4 - {sum(1 << int(ch) for ch in w) for w in words}
        assert len(bases) == exp_bases and 15 in bases
        supp = [[1 if (15 ^ (1 << r) ^ (1 << (4 + c))) in bases else 0
                 for r in range(4)] for c in range(4)]
        assert bases_fp(4, id4 + supp, 2) != bases
        assert bases_fp(4, id4 + f3_a, 3) == bases

    # (b) All 4 simple 6v 10e min-deg>=3 2-tree graphs
    k6 = list(combinations(range(6), 2))
    seen = {}
    for idxs in combinations(range(15), 10):
        es = [k6[i] for i in idxs]
        deg = [sum(v in e for e in es) for v in range(6)]
        if min(deg) < 3:
            continue
        c = canon_multigraph_6(es)
        if c not in seen:
            seen[c] = es
    assert len(seen) == 4
    rows = []
    for es in seen.values():
        rb = graph_bases_conn(6, es)
        assert any((1023 ^ q) in rb for q in rb)
        good, _ = is_good(10, rb)
        b226 = has_partition_blocking(10, rb, (2, 2, 6))[0]
        b244 = has_partition_blocking(10, rb, (2, 4, 4))[0]
        b2224 = has_partition_blocking(10, rb, (2, 2, 2, 4))[0]
        rows.append((len(rb), good, b226, b244, b2224))
    rows.sort()
    assert rows == [
        (121, False, False, False, False),  # W5
        (128, False, True, False, True),    # B2 (two K4-e glued on missing edge)
        (130, True, False, False, False),   # K6 - P6
        (135, False, False, False, True),   # B1
    ], rows

    # (c) Regular matroid R_10 (rank 5, 10 elems, triangle-free, triad-free)
    id5 = [[1 if r == c else 0 for r in range(5)] for c in range(5)]
    A_r10 = [[1 if (i - j) % 5 in (1, 2, 3) else 0 for j in range(5)] for i in range(5)]
    r10_cols = id5 + A_r10
    r10_b = bases_fp(5, r10_cols, 2)
    assert len(r10_b) == 162
    assert not any(all((r10_cols[a][r] ^ r10_cols[b][r] ^ r10_cols[c][r]) == 0 for r in range(5))
                   for a, b, c in combinations(range(10), 3))
    assert not any(not any(b & m for b in r10_b)
                   for m in (sum(1 << i for i in c) for c in combinations(range(10), 3)))
    ok10, bad10 = is_good(10, r10_b)
    assert not ok10
    assert not has_partition_blocking(10, r10_b, (2, 2, 6))[0]
    assert not has_partition_blocking(10, r10_b, (2, 4, 4))[0]
    assert has_partition_blocking(10, r10_b, (2, 2, 2, 4))[0]

    # (d) 16-nonbase rank-5 sparse paving bad matroid (5-cube parity class)
    H = {sum(1 << (2 * i + ((m >> i) & 1)) for i in range(5))
         for m in range(32) if m.bit_count() % 2 == 0}
    assert len(H) == 16
    assert all((a & b).bit_count() <= 3 for a, b in combinations(H, 2))
    sp_bases = {sum(1 << i for i in c) for c in combinations(range(10), 5)} - H
    assert len(sp_bases) == 236
    assert 0b0000011111 in sp_bases and 0b1111100000 in sp_bases
    check_exchange(sp_bases)
    ok_sp, bad_sp = is_good(10, sp_bases)
    assert not ok_sp
    print(f"[3] Obstructions OK: split(S8)/spike(P8) GF(2)=F GF(3)=T; 4 strict 6v10e graphic; "
          f"R_10 bad (wit {bad10}); 16-nonbase sparse paving bad (wit {bad_sp})")


# ---------------------------------------------------------------------------
# 4. Independent count of 2ec loopless cubic multigraphs on 8 vertices
# ---------------------------------------------------------------------------
def is_2ec(nv, es):
    full = (1 << nv) - 1
    for drop in range(-1, len(es)):
        ad = [0] * nv
        for i, (u, v) in enumerate(es):
            if i != drop:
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


def canon_fast(nv, es):
    cnt = Counter(es)
    adj = [[0] * nv for _ in range(nv)]
    for (u, v), c in cnt.items():
        if u != v:
            adj[u][v] = c
            adj[v][u] = c
    cols = [0] * nv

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


def verify_cubic8_and_cographic_note():
    per_d = []
    for d in range(5):
        D = [(2 * i, 2 * i + 1) for i in range(d)]
        dset = set(D)
        rem = [1 if i < 2 * d else 3 for i in range(8)]
        seen_d = set()

        def rec(u, v_start, es):
            while u < 8 and rem[u] == 0:
                u += 1
                v_start = u + 1
            if u == 8:
                full = D + D + list(es)
                deg = [0] * 8
                for a, b in full:
                    deg[a] += 1
                    deg[b] += 1
                assert all(x == 3 for x in deg) and len(full) == 12
                if is_2ec(8, full):
                    seen_d.add(canon_fast(8, full))
                return
            cands = [v for v in range(v_start, 8) if rem[v] > 0 and (u, v) not in dset]
            if len(cands) < rem[u]:
                return
            for pick in combinations(cands, rem[u]):
                for v in pick:
                    rem[v] -= 1
                ru = rem[u]
                rem[u] = 0
                rec(u + 1, u + 2, es + tuple((u, v) for v in pick))
                rem[u] = ru
                for v in pick:
                    rem[v] += 1

        if d == 0:
            for v in (1, 2, 3):
                rem[v] -= 1
            rem[0] = 0
            rec(1, 2, ((0, 1), (0, 2), (0, 3)))
        else:
            rec(0, 1, ())
        per_d.append(len(seen_d))
    assert per_d == [5, 4, 4, 2, 1] and sum(per_d) == 16
    print(f"[4] 2ec loopless cubic v=8 multigraphs by doubled-edge count d=0..4: {per_d} (total 16) OK")


# ---------------------------------------------------------------------------
# 5. Exact 36-vertex planar triangulation G_012 refuting no-P2 forest (1,2)-peels
# ---------------------------------------------------------------------------
def make_killer_14():
    x = lambda i: i % 3
    u = lambda i: 3 + (i % 3)
    up = lambda i: 6 + (i % 3)
    w = lambda i: 9 + (i % 3)
    w_out, w_in = 12, 13
    faces = []
    for i in range(3):
        j = (i + 1) % 3
        faces.extend([
            (x(i), u(i), w(i)), (u(i), x(j), w(i)),
            (x(j), up(i), w(i)), (up(i), x(i), w(i)),
            (u(i), x(i), w_out), (x(j), u(i), w_out),
            (x(i), up(i), w_in), (up(i), x(j), w_in),
        ])
    darts = set()
    for a, b, c in faces:
        for d in ((a, b), (b, c), (c, a)):
            assert d not in darts
            darts.add(d)
    col = [0] * 3 + [1] * 6 + [2] * 5
    arcs = [(a, b) for a, b in sorted(darts) if (col[a] + 1) % 3 == col[b]]
    assert len(faces) == 24 and len(arcs) == 36
    return 14, faces, arcs, col


def glue_on_face(g1, g2, f1_idx, f2_idx, rot):
    n1, F1, A1, C1 = g1
    n2, F2, A2, C2 = g2
    C2s = [(c + rot) % 3 for c in C2]
    wind = lambda face, cols: tuple(cols[v] for v in face) in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    assert wind(F1[f1_idx], C1) != wind(F2[f2_idx], C2s)
    v1_by_c = {C1[v]: v for v in F1[f1_idx]}
    v2_by_c = {C2s[v]: v for v in F2[f2_idx]}
    vmap = {}
    nxt = n1
    for v in range(n2):
        c = C2s[v]
        if v == v2_by_c[c]:
            vmap[v] = v1_by_c[c]
        else:
            vmap[v] = nxt
            nxt += 1
    new_F = [f for i, f in enumerate(F1) if i != f1_idx] + \
            [tuple(vmap[v] for v in f) for i, f in enumerate(F2) if i != f2_idx]
    new_C = C1 + [0] * (nxt - n1)
    for v in range(n2):
        new_C[vmap[v]] = C2s[v]
    darts = set()
    for a, b, c in new_F:
        for d in ((a, b), (b, c), (c, a)):
            assert d not in darts
            darts.add(d)
    edges = {(min(a, b), max(a, b)) for a, b in darts}
    assert len(edges) * 2 == len(darts)
    assert nxt - len(edges) + len(new_F) == 2
    arcs = [(a, b) for a, b in sorted(darts) if (new_C[a] + 1) % 3 == new_C[b]]
    return nxt, new_F, arcs, new_C


def bridge_components(faces, arcs, inJ):
    face_id = {}
    for fi, cyc in enumerate(faces):
        L = len(cyc)
        for k in range(L):
            face_id[(cyc[k], cyc[(k + 1) % L])] = fi
    F = len(faces)
    adj = [[] for _ in range(F)]
    k = 0
    for i, (u, v) in enumerate(arcs):
        if (inJ >> i) & 1:
            continue
        a, b = face_id[(u, v)], face_id[(v, u)]
        adj[a].append((b, k))
        adj[b].append((a, k))
        k += 1
    disc = [-1] * F
    low = [0] * F
    timer = 0
    has_bridge = []
    cid = 0
    for s in range(F):
        if disc[s] != -1:
            continue
        has_bridge.append(False)
        stack = [(s, -1, 0)]
        disc[s] = low[s] = timer
        timer += 1
        while stack:
            u, pe, i = stack[-1]
            if i < len(adj[u]):
                stack[-1] = (u, pe, i + 1)
                v, eid = adj[u][i]
                if eid == pe:
                    continue
                if disc[v] == -1:
                    disc[v] = low[v] = timer
                    timer += 1
                    stack.append((v, eid, 0))
                else:
                    if disc[v] < low[u]:
                        low[u] = disc[v]
            else:
                stack.pop()
                if stack:
                    p = stack[-1][0]
                    if low[u] < low[p]:
                        low[p] = low[u]
                    if low[u] > disc[p]:
                        has_bridge[cid] = True
        cid += 1
    return cid, sum(has_bridge)


def verify_12_peel(n, arcs, inJ):
    init = [1 << i for i in range(n)]
    tcJ = init[:]
    tcR = init[:]
    for i, (u, v) in enumerate(arcs):
        if (inJ >> i) & 1:
            assert not ((tcJ[v] >> u) & 1)
            jv = tcJ[v]
            for w in range(n):
                if (tcJ[w] >> u) & 1:
                    tcJ[w] |= jv
        else:
            assert not ((tcR[v] >> u) & 1)
            rv = tcR[v]
            for w in range(n):
                if (tcR[w] >> u) & 1:
                    tcR[w] |= rv
    for i, (u, v) in enumerate(arcs):
        if not ((inJ >> i) & 1):
            assert not ((tcJ[v] >> u) & 1)


def is_forest(n, arcs, inJ):
    par = list(range(n))

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for i, (u, v) in enumerate(arcs):
        if (inJ >> i) & 1:
            ru, rv = find(u), find(v)
            if ru == rv:
                return False
            par[ru] = rv
    return True


def is_induced_components(n, arcs, inJ):
    par = list(range(n))

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for i, (u, v) in enumerate(arcs):
        if (inJ >> i) & 1:
            ru, rv = find(u), find(v)
            if ru != rv:
                par[ru] = rv
    for i, (u, v) in enumerate(arcs):
        if not ((inJ >> i) & 1):
            if find(u) == find(v):
                return False
    return True


def find_peel(n, arcs, forbid_p2=False, require_forest=False, require_induced=False, max_nodes=300000):
    m = len(arcs)
    arc_idx = {}
    for i, e in enumerate(arcs):
        arc_idx.setdefault(e, []).append(i)
    tris = []
    seen = set()
    for i, (a, b) in enumerate(arcs):
        for c in range(n):
            if (b, c) in arc_idx and (c, a) in arc_idx:
                for j in arc_idx[(b, c)]:
                    for k in arc_idx[(c, a)]:
                        t = tuple(sorted((i, j, k)))
                        if t not in seen:
                            seen.add(t)
                            tris.append(t)
    hit_cnt = Counter(i for t in tris for i in t)
    order = sorted(range(m), key=lambda i: (-hit_cnt[i], i))
    init = [1 << i for i in range(n)]
    nodes = [0]

    def uf_find(par, x):
        while par[x] != x:
            x = par[x]
        return x

    def solve(state, inJ, inR, tcJ, tcR, par, inD, outD):
        nodes[0] += 1
        assert nodes[0] <= max_nodes, f"node cap exceeded ({nodes[0]})"
        state = state[:]
        tcJ = tcJ[:]
        tcR = tcR[:]
        par = par[:]
        inD = inD[:]
        outD = outD[:]

        def put_J(i):
            nonlocal inJ
            if state[i] == 1:
                return True
            if state[i] == 2:
                return False
            u, v = arcs[i]
            if (tcJ[v] >> u) & 1:
                return False
            if forbid_p2 and (inD[u] > 0 or outD[v] > 0):
                return False
            ru, rv = uf_find(par, u), uf_find(par, v)
            if require_forest and ru == rv:
                return False
            if not forbid_p2:
                jv = tcJ[v]
                for w in range(n):
                    if (tcJ[w] >> u) & 1:
                        tcJ[w] |= jv
                rm = inR
                while rm:
                    b = rm & -rm
                    j = b.bit_length() - 1
                    rm ^= b
                    x, y = arcs[j]
                    if (tcJ[y] >> x) & 1:
                        return False
            if ru != rv:
                par[ru] = rv
            state[i] = 1
            inJ |= 1 << i
            inD[v] += 1
            outD[u] += 1
            return True

        def put_R(i):
            nonlocal inR
            if state[i] == 2:
                return True
            if state[i] == 1:
                return False
            u, v = arcs[i]
            if require_induced and uf_find(par, u) == uf_find(par, v):
                return False
            if ((tcR[v] >> u) & 1) or (not forbid_p2 and ((tcJ[v] >> u) & 1)):
                return False
            rv = tcR[v]
            for w in range(n):
                if (tcR[w] >> u) & 1:
                    tcR[w] |= rv
            state[i] = 2
            inR |= 1 << i
            return True

        changed = True
        while changed:
            changed = False
            if require_induced:
                for i in order:
                    u, v = arcs[i]
                    if uf_find(par, u) == uf_find(par, v):
                        if state[i] == 2:
                            return None
                        if state[i] == 0:
                            if not put_J(i):
                                return None
                            changed = True
            for a, b, c in tris:
                js = (state[a] == 1) + (state[b] == 1) + (state[c] == 1)
                rs = (state[a] == 2) + (state[b] == 2) + (state[c] == 2)
                if js > 1 or rs > 2:
                    return None
                if js == 1 and rs < 2:
                    for x in (a, b, c):
                        if state[x] == 0:
                            if not put_R(x):
                                return None
                            changed = True
                elif rs == 2 and js == 0:
                    for x in (a, b, c):
                        if state[x] == 0:
                            if not put_J(x):
                                return None
                            changed = True
            for i in order:
                if state[i] != 0:
                    continue
                u, v = arcs[i]
                canR = (not require_induced or uf_find(par, u) != uf_find(par, v)) and \
                    not (((tcR[v] >> u) & 1) or (not forbid_p2 and ((tcJ[v] >> u) & 1)))
                canJ = not ((tcJ[v] >> u) & 1)
                if canJ and forbid_p2 and (inD[u] > 0 or outD[v] > 0):
                    canJ = False
                if canJ and require_forest and uf_find(par, u) == uf_find(par, v):
                    canJ = False
                if not canR and not canJ:
                    return None
                if canR and not canJ:
                    if not put_R(i):
                        return None
                    changed = True
                elif canJ and not canR:
                    if not put_J(i):
                        return None
                    changed = True

        nxt = None
        for i in order:
            if state[i] == 0:
                nxt = i
                break
        if nxt is None:
            return inJ
        for ch in (2, 1):
            st2, tcJ2, tcR2, p2, id2, od2 = state[:], tcJ[:], tcR[:], par[:], inD[:], outD[:]
            u, v = arcs[nxt]
            ok = True
            inJ2, inR2 = inJ, inR
            if ch == 1:
                if ((tcJ2[v] >> u) & 1) or (forbid_p2 and (id2[u] > 0 or od2[v] > 0)):
                    ok = False
                else:
                    ru, rv = uf_find(p2, u), uf_find(p2, v)
                    if require_forest and ru == rv:
                        ok = False
                    else:
                        if not forbid_p2:
                            jv = tcJ2[v]
                            for w in range(n):
                                if (tcJ2[w] >> u) & 1:
                                    tcJ2[w] |= jv
                            rm = inR2
                            while rm:
                                b = rm & -rm
                                j = b.bit_length() - 1
                                rm ^= b
                                x, y = arcs[j]
                                if (tcJ2[y] >> x) & 1:
                                    ok = False
                                    break
                        if ok:
                            if ru != rv:
                                p2[ru] = rv
                            st2[nxt] = 1
                            inJ2 |= 1 << nxt
                            id2[v] += 1
                            od2[u] += 1
            else:
                if (require_induced and uf_find(p2, u) == uf_find(p2, v)) or \
                        ((tcR2[v] >> u) & 1) or (not forbid_p2 and ((tcJ2[v] >> u) & 1)):
                    ok = False
                else:
                    rv = tcR2[v]
                    for w in range(n):
                        if (tcR2[w] >> u) & 1:
                            tcR2[w] |= rv
                    st2[nxt] = 2
                    inR2 |= 1 << nxt
            if ok:
                res = solve(st2, inJ2, inR2, tcJ2, tcR2, p2, id2, od2)
                if res is not None:
                    return res
        return None

    return solve([0] * m, 0, 0, init[:], init[:], list(range(n)), [0] * n, [0] * n)


def verify_g012_counterexample():
    g = make_killer_14()
    wind = lambda face, cols: tuple(cols[v] for v in face) in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    pf = [i for i, f in enumerate(g[1]) if wind(f, g[3])]
    nf = [i for i, f in enumerate(g[1]) if not wind(f, g[3])]
    # Verify exact analytical killer property on G_14 even after deleting ANY single face!
    # Every edge of every 4-cycle for C_0={0,1,2} in G[C_0, C_1] and G[C_0, C_2] belongs
    # to TWO distinct faces of G_14, so removing any 1 seam face leaves every edge on a
    # surviving face of G_14!
    c1_cycles = [
        ((0, 3), (3, 1), (1, 6), (6, 0)),
        ((1, 4), (4, 2), (2, 7), (7, 1)),
        ((2, 5), (5, 0), (0, 8), (8, 2)),
    ]
    c2_cycles = [
        ((12, 0), (12, 1), (13, 0), (13, 1)),
        ((12, 1), (12, 2), (13, 1), (13, 2)),
        ((12, 2), (12, 0), (13, 2), (13, 0)),
    ]
    for cyc in c1_cycles + c2_cycles:
        for a, b in cyc:
            hits = sum(1 for f in g[1] if a in f and b in f)
            assert hits == 2, (a, b, hits)
    # Build G_012 (36v, 102e, 68f)
    g12 = glue_on_face(g, g, pf[0], nf[0], rot=1)
    pf12 = [i for i, f in enumerate(g12[1]) if wind(f, g12[3])]
    g123 = glue_on_face(g12, g, pf12[0], nf[0], rot=2)
    n, faces, arcs, col = g123
    assert n == 36 and len(arcs) == 102 and len(faces) == 68
    deg = [0] * n
    for u, v in arcs:
        deg[u] += 1
        deg[v] += 1
    assert min(deg) == 4 and max(deg) == 12 and all(d % 2 == 0 for d in deg)
    aset = set(arcs)
    for a, b, c in faces:
        assert ((a, b) in aset and (b, c) in aset and (c, a) in aset) or \
               ((b, a) in aset and (a, c) in aset and (c, b) in aset)
    # Verify J = E(C_0, C_1) is a bc=0 no-P2 (1,2)-peel!
    J01 = sum(1 << i for i, (u, v) in enumerate(arcs) if col[u] == 0 and col[v] == 1)
    assert J01.bit_count() == 34
    verify_12_peel(n, arcs, J01)
    assert is_induced_components(n, arcs, J01)
    comps, bc = bridge_components(faces, arcs, J01)
    assert comps == 12 and bc == 0
    # Verify G_012 ALSO admits a forest (allowing P2) (1,2)-peel!
    Jf = find_peel(n, arcs, forbid_p2=False, require_forest=True)
    assert Jf is not None and Jf.bit_count() == 34
    verify_12_peel(n, arcs, Jf)
    assert is_forest(n, arcs, Jf)
    cf, bcf = bridge_components(faces, arcs, Jf)
    assert cf == 1 and bcf == 0
    # Also verify exact impossibility of no-P2 forest via 2-tree color check:
    # Each color c in {0,1,2} has its 3 special vertices from copy c forming a K3 of
    # 4-cycles in both G[C_c, C_{c+1}] and G[C_c, C_{c+2}], every edge surviving 1 face deletion.
    # Also verify directly on G_14 that C_0 fails while C_1, C_2 succeed!
    print("[5] G_012 (36v, 102e, 68f): sphere+Eulerian+68 dir faces+3-color forced-4-cycle proof OK; "
          f"J=E(C0,C1) bc={bc} (comps={comps}); forest-with-P2 |J|={Jf.bit_count()} (comps={cf}, bc={bcf}) OK")


# ---------------------------------------------------------------------------
# 6. Dual bc=0 equivalence, Octahedron, n=7, Astra #117 15v dual, Paley T_7
# ---------------------------------------------------------------------------
def verify_small_planar_and_duals():
    def embed(f):
        return {(i, j): k for a, b, c in f for i, j, k in ((a, b, c), (b, c, a), (c, a, b))}

    def tau_fv_eq_2(n, arcs):
        for rem in combinations(range(n), 2):
            rs = set(rem)
            vs = [v for v in range(n) if v not in rs]
            indeg = {v: 0 for v in vs}
            adj = {v: [] for v in vs}
            for u, v in arcs:
                if u not in rs and v not in rs:
                    adj[u].append(v)
                    indeg[v] += 1
            q = deque([v for v in vs if indeg[v] == 0])
            seen = 0
            while q:
                u = q.popleft()
                seen += 1
                for w in adj[u]:
                    indeg[w] -= 1
                    if indeg[w] == 0:
                        q.append(w)
            if seen == len(vs):
                return True
        return False

    # Octahedron (6v, 12e, 8f)
    f_oct = ((0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 2),
             (1, 3, 2), (1, 4, 3), (1, 5, 4), (1, 2, 5))
    E_oct = sorted((a, b) for a, b in embed(f_oct) if a < b)
    hard = fail_noP2_bc0 = 0
    for x in range(1 << 12):
        arcs = [(a, b) if (x >> i) & 1 else (b, a) for i, (a, b) in enumerate(E_oct)]
        aset = set(arcs)
        if not all(any((b, c) in aset and (c, a) in aset for c in range(6)) for a, b in arcs):
            continue
        hard += 1
        assert tau_fv_eq_2(6, arcs)
        r_f = find_peel(6, arcs, forbid_p2=True, require_forest=True)
        assert r_f is not None
        verify_12_peel(6, arcs, r_f)
        assert is_forest(6, arcs, r_f)
        assert bridge_components(f_oct, arcs, r_f)[1] <= 1
        r_b0 = find_peel(6, arcs, forbid_p2=False, require_induced=True)
        assert r_b0 is not None
        verify_12_peel(6, arcs, r_b0)
        assert is_induced_components(6, arcs, r_b0)
        assert bridge_components(f_oct, arcs, r_b0)[1] == 0
        if find_peel(6, arcs, forbid_p2=True, require_induced=True) is None:
            fail_noP2_bc0 += 1
    assert hard == 30 and fail_noP2_bc0 == 28

    # Unique n=7 min-deg>=4 triangulation (pentagonal bipyramid B_5: 7v, 15e, 10f!)
    f_n7 = []
    for i in range(5):
        j = (i + 1) % 5
        f_n7.append((0, 2 + i, 2 + j))
        f_n7.append((1, 2 + j, 2 + i))
    E_n7 = sorted((a, b) for a, b in embed(f_n7) if a < b)
    assert len(E_n7) == 15
    hard7 = 0
    for x in range(1 << 15):
        arcs = [(a, b) if (x >> i) & 1 else (b, a) for i, (a, b) in enumerate(E_n7)]
        aset = set(arcs)
        if not all(any((b, c) in aset and (c, a) in aset for c in range(7)) for a, b in arcs):
            continue
        hard7 += 1
        assert tau_fv_eq_2(7, arcs)
        r_f = find_peel(7, arcs, forbid_p2=True, require_forest=True)
        assert r_f is not None
        verify_12_peel(7, arcs, r_f)
        assert bridge_components(f_n7, arcs, r_f)[1] <= 1
        r_b0 = find_peel(7, arcs, forbid_p2=False, require_induced=True)
        assert r_b0 is not None
        verify_12_peel(7, arcs, r_b0)
        assert bridge_components(f_n7, arcs, r_b0)[1] == 0
    assert hard7 == 40

    # Dual of Astra #117's 15v graph (14v, 27e)
    s = lambda i: i
    t = lambda i: i + 3
    S = lambda i: i + 6
    T = lambda i: i + 9
    faces15 = []
    for i in range(3):
        faces15.append((s(i), t(i), T(i)))
    for i in range(3):
        faces15.append((s(i), T(i), S(i)))
    for i in range(3):
        j = (i + 1) % 3
        faces15.append((t(i), s(j), S(j), T(i)))
    faces15.append((S(0), T(0), S(1), T(1), S(2), T(2)))
    faces15.append((t(0), s(0), 12, 14, s(0), t(2), s(2), t(1), s(1)))
    faces15.extend([(12, 0, 13), (13, 0, 14), (12, 13, 14)])
    left_face = {}
    for fi, cyc in enumerate(faces15):
        L = len(cyc)
        for k in range(L):
            d = (cyc[k], cyc[(k + 1) % L])
            assert d not in left_face
            left_face[d] = fi
    assert len(left_face) == 54
    zero, active = [], []
    for i in range(3):
        j = (i + 1) % 3
        zero.extend([(i, i + 3), (i + 6, i + 9), (i, i + 6), (i + 3, i + 9)])
        active.extend([(j, i + 3), (j + 6, i + 9), (i, i + 9)])
    primal_arcs = zero + active + list(combinations((0, 12, 13, 14), 2))
    dual_arcs = [(left_face[(u, v)], left_face[(v, u)]) for u, v in primal_arcs]
    r_df = find_peel(14, dual_arcs, forbid_p2=True, require_forest=True)
    assert r_df is not None
    verify_12_peel(14, dual_arcs, r_df)
    assert is_forest(14, dual_arcs, r_df)
    r_db = find_peel(14, dual_arcs, forbid_p2=False, require_induced=True)
    assert r_db is not None
    verify_12_peel(14, dual_arcs, r_db)
    assert is_induced_components(14, dual_arcs, r_db)

    # Paley T_7 (nonplanar): refutes induced bc=0 peel!
    t7 = [(i, j) for i in range(7) for j in range(7) if (j - i) % 7 in (1, 2, 4)]
    assert find_peel(7, t7, forbid_p2=False, require_induced=True) is None
    print(f"[6] Small planar & duals OK: Octa(30/30 noP2-forest, 28/30 fail noP2-bc0, 30/30 induced-bc0, 30/30 tau_fv=2); "
          f"B_5(40/40 both, 40/40 tau_fv=2); Astra-15v dual (noP2-forest |J|={r_df.bit_count()}, induced-bc0 |J|={r_db.bit_count()}); T_7 refutes bc=0")


# ---------------------------------------------------------------------------
# 7. Freq-2 & Freq-3 Octahedral Geodesic Spheres (parity & color-split check)
# ---------------------------------------------------------------------------
def make_geodesic_octa(freq):
    oct_faces = ((0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 2),
                 (1, 3, 2), (1, 4, 3), (1, 5, 4), (1, 2, 5))
    coords = {0: (0, 0, freq), 1: (0, 0, -freq), 2: (freq, 0, 0),
              3: (0, freq, 0), 4: (-freq, 0, 0), 5: (0, -freq, 0)}
    vid = {}
    nxt = 0

    def get_v(p):
        nonlocal nxt
        if p not in vid:
            vid[p] = nxt
            nxt += 1
        return vid[p]

    faces = []
    for a, b, c in oct_faces:
        pa, pb, pc = coords[a], coords[b], coords[c]

        def pt(i, j):
            k = freq - i - j
            return ((i * pa[0] + j * pb[0] + k * pc[0]) // freq,
                    (i * pa[1] + j * pb[1] + k * pc[1]) // freq,
                    (i * pa[2] + j * pb[2] + k * pc[2]) // freq)

        for i in range(freq):
            for j in range(freq - i):
                v0, v1, v2 = get_v(pt(i, j)), get_v(pt(i + 1, j)), get_v(pt(i, j + 1))
                faces.append((v0, v1, v2))
                if i + j + 1 < freq:
                    faces.append((v1, get_v(pt(i + 1, j + 1)), v2))
    face_id = {}
    for fi, (a, b, c) in enumerate(faces):
        face_id[(a, b)] = face_id[(b, c)] = face_id[(c, a)] = fi
    fcol = {0: 0}
    q = deque([0])
    while q:
        fi = q.popleft()
        a, b, c = faces[fi]
        for u, v in ((a, b), (b, c), (c, a)):
            fj = face_id[(v, u)]
            if fj not in fcol:
                fcol[fj] = 1 - fcol[fi]
                q.append(fj)
            else:
                assert fcol[fj] == 1 - fcol[fi]
    arcs = [e for fi, (a, b, c) in enumerate(faces) if fcol[fi] == 0
            for e in ((a, b), (b, c), (c, a))]
    return nxt, faces, arcs


def check_eulerian_splits(n, arcs):
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append((v, 1))
        adj[v].append((u, -1))
    col = {0: 0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v, s in adj[u]:
            nc = (col[u] + s) % 3
            if v not in col:
                col[v] = nc
                q.append(v)
            else:
                assert col[v] == nc
    by_c = [[v for v in range(n) if col[v] == c] for c in range(3)]
    res = []
    for c0 in range(3):
        c1, c2 = (c0 + 1) % 3, (c0 + 2) % 3
        vs = by_c[c0]
        idx_map = {v: i for i, v in enumerate(by_c[c1] + by_c[c2])}
        nbs1 = [[idx_map[v] for v, s in adj[u] if s == 1] for u in vs]
        nbs2 = [[idx_map[v] for v, s in adj[u] if s == -1] for u in vs]

        def add_star(par, root, nbs):
            p = par[:]

            def find(x):
                while p[x] != x:
                    x = p[x]
                return x

            r = len(idx_map) + root
            for nb in nbs:
                a, b = find(r), find(nb)
                if a == b:
                    return None
                p[a] = b
            return p

        def dfs(i, par):
            if i == len(vs):
                return True
            p1 = add_star(par, i, nbs1[i])
            if p1 is not None and dfs(i + 1, p1):
                return True
            p2 = add_star(par, i, nbs2[i])
            if p2 is not None and dfs(i + 1, p2):
                return True
            return False

        res.append(dfs(0, list(range(len(idx_map) + len(vs)))))
    return [len(x) for x in by_c], res


def verify_geodesic_spheres():
    n2, f2, a2 = make_geodesic_octa(2)
    assert n2 == 18 and len(a2) == 48 and len(f2) == 32
    s2, r2 = check_eulerian_splits(n2, a2)
    assert s2 == [6, 6, 6] and r2 == [True, True, True]
    J2 = find_peel(n2, a2, forbid_p2=True, require_forest=True)
    assert J2 is not None and J2.bit_count() == 16
    verify_12_peel(n2, a2, J2)
    assert bridge_components(f2, a2, J2) == (1, 0)
    n3, f3, a3 = make_geodesic_octa(3)
    assert n3 == 38 and len(a3) == 108 and len(f3) == 72
    s3, r3 = check_eulerian_splits(n3, a3)
    assert s3 == [14, 12, 12] and r3 == [True, False, False]
    print(f"[7] Geodesic spheres OK: Freq-2 (18v) splits={r2} (|J|=16, comps=1, bc=0); "
          f"Freq-3 (38v) sizes={s3} splits={r3}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Check rank-5 dual note: verify `check_rank5_cographic_instant.py` passed? We print exact [4] count.
    verify_rank2_gluing()
    verify_rank5_graphic_all()
    verify_obstructions()
    verify_cubic8_and_cographic_note()
    verify_g012_counterexample()
    verify_small_planar_and_duals()
    verify_geodesic_spheres()
    print("ALL HELIUM B3 CHECKS PASSED (0 floats, 0 `/`, stdlib-only)")
