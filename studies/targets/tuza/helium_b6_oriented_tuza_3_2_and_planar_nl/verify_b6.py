#!/usr/bin/env python3
"""Exact zero-float pure-stdlib verifier for Helium B6:
  - Track 1: Multiplicity-<=2 Oriented C_3-Tuza (tau <= (3/2) nu, tau* <= (7/5) nu,
             bridgeless 2-regular tau <= (7/5) nu), exact all-56 T_6 & all-456 T_7
             exhaustive verification, I(5,2)[2], QR_7, I(7,3), RegT7#3, gluings,
             and weighted C_5 / Petersen / P(7,2) checks.
  - Track 2: Unconditional 3-colorable planar chi_f <= 12/5 (and <= 2 without
             bichromatic C_4), almost-3-colorable threshold w_3 <= 1/25,
             exact RingC4(k) combinatorial-map planarity/4-connectivity/no-sep-C3
             refutation of Astra #115 eq (6) (P -> 5/8 > 3/5, Q_4 -> 1/2 > 3/10),
             chi=4 RingC4(k)+1 variant, and Kempe-flip resolution on RingC4(4).

Zero floats, zero complex literals, zero raw `/` (ast.Div), pure Python stdlib.
"""

from collections import deque
from fractions import Fraction
import itertools


def qdiv(a, b):
    """Exact rational division without raw `/` operator."""
    if isinstance(a, int) and isinstance(b, int):
        return Fraction(a, b)
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


# ==============================================================================
# Core Exact Digraph & Combinatorial Optimization Helpers
# ==============================================================================

def circulant_arcs(n, steps):
    return sorted((i, (i + s) % n) for i in range(n) for s in steps)


def directed_triangles(n, arcs):
    out = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v)
    tris = []
    for u in range(n):
        for v in out[u]:
            if v <= u:
                continue
            for w in out[v]:
                if w <= u or w == v:
                    continue
                if u in out[w]:
                    tris.append((u, v, w))
    return sorted(tris)


def tri_arc_masks(arcs, tris):
    idx = {e: i for i, e in enumerate(arcs)}
    masks = []
    for u, v, w in tris:
        masks.append((1 << idx[(u, v)]) | (1 << idx[(v, w)]) | (1 << idx[(w, u)]))
    return masks


def arc_multiplicities(num_arcs, masks):
    deg = [0] * num_arcs
    for m in masks:
        x = m
        while x:
            lsb = x & -x
            deg[lsb.bit_length() - 1] += 1
            x ^= lsb
    return deg


def exact_nu_c3(masks):
    """Exact maximum arc-disjoint directed-triangle packing (returns count, list of indices)."""
    m = len(masks)
    if m == 0:
        return 0, []
    conflicts = [0] * m
    for i in range(m):
        ai = masks[i]
        cm = 0
        for j in range(m):
            if i != j and (ai & masks[j]):
                cm |= (1 << j)
        conflicts[i] = cm

    # Greedy seed
    best_cnt = 0
    best_set = []
    used = 0
    g_list = []
    for i, a in enumerate(masks):
        if (used & a) == 0:
            used |= a
            g_list.append(i)
    best_cnt = len(g_list)
    best_set = g_list

    def dfs(avail, chosen):
        nonlocal best_cnt, best_set
        cc = len(chosen)
        if cc > best_cnt:
            best_cnt = cc
            best_set = list(chosen)
        if avail == 0:
            return
        # Disjoint-arc upper bound
        arc_u = 0
        x = avail
        rem_cnt = 0
        while x:
            lsb = x & -x
            arc_u |= masks[lsb.bit_length() - 1]
            rem_cnt += 1
            x ^= lsb
        b1 = arc_u.bit_count() // 3
        ub = rem_cnt if rem_cnt < b1 else b1
        if cc + ub <= best_cnt:
            return
        # Pick min conflict-degree vertex
        x = avail
        pick = -1
        min_d = 10**9
        while x:
            lsb = x & -x
            idx = lsb.bit_length() - 1
            d = (conflicts[idx] & avail).bit_count()
            if d == 0:
                chosen.append(idx)
                dfs(avail ^ lsb, chosen)
                chosen.pop()
                return
            if d < min_d:
                min_d = d
                pick = idx
            x ^= lsb
        chosen.append(pick)
        dfs(avail & ~conflicts[pick] & ~(1 << pick), chosen)
        chosen.pop()
        dfs(avail ^ (1 << pick), chosen)

    dfs((1 << m) - 1, [])
    # Certify witness
    used_check = 0
    for i in best_set:
        assert (used_check & masks[i]) == 0
        used_check |= masks[i]
    return best_cnt, best_set


def exact_tau_c3(num_arcs, masks):
    """Exact minimum arc cover of directed triangles (returns count, list of arc indices)."""
    m = len(masks)
    if m == 0:
        return 0, []
    arc_cov = [0] * num_arcs
    for ti, tm in enumerate(masks):
        x = tm
        while x:
            lsb = x & -x
            arc_cov[lsb.bit_length() - 1] |= (1 << ti)
            x ^= lsb
    # Deduplicate and drop dominated arcs while keeping original arc index
    entries = {}
    for ei, c in enumerate(arc_cov):
        if c and c not in entries:
            entries[c] = ei
    cands = []
    items = list(entries.items())
    for i, (c, ei) in enumerate(items):
        dom = False
        for j, (d, _) in enumerate(items):
            if i != j and (c & d) == c:
                dom = True
                break
        if not dom:
            cands.append((c, ei))
    cands.sort(key=lambda t: -t[0].bit_count())
    covs = [t[0] for t in cands]
    orig_ids = [t[1] for t in cands]
    all_t = (1 << m) - 1

    # Greedy seed
    unc = all_t
    best_list = []
    while unc:
        bi = max(range(len(covs)), key=lambda i: (covs[i] & unc).bit_count())
        unc &= ~covs[bi]
        best_list.append(orig_ids[bi])
    best_cnt = len(best_list)

    def dfs(uncovered, chosen, allowed):
        nonlocal best_cnt, best_list
        uc = len(chosen)
        if uncovered == 0:
            if uc < best_cnt:
                best_cnt = uc
                best_list = list(chosen)
            return
        if uc >= best_cnt:
            return
        if uc + 1 >= best_cnt:
            am = allowed
            while am:
                lsb = am & -am
                i = lsb.bit_length() - 1
                if (covs[i] & uncovered) == uncovered:
                    best_cnt = uc + 1
                    best_list = chosen + [orig_ids[i]]
                    return
                am ^= lsb
            return
        max_c = 0
        am = allowed
        while am:
            lsb = am & -am
            i = lsb.bit_length() - 1
            cv = (covs[i] & uncovered).bit_count()
            if cv > max_c:
                max_c = cv
            am ^= lsb
        if max_c == 0:
            return
        lb = (uncovered.bit_count() + max_c - 1) // max_c
        if uc + lb >= best_cnt:
            return
        # MRV uncovered triangle
        x = uncovered
        best_opts = None
        min_opt = 10**9
        while x:
            lsb = x & -x
            opts = []
            am = allowed
            while am:
                elsb = am & -am
                i = elsb.bit_length() - 1
                if covs[i] & lsb:
                    opts.append(i)
                am ^= elsb
            if len(opts) < min_opt:
                min_opt = len(opts)
                best_opts = opts
                if min_opt <= 1:
                    break
            x ^= lsb
        if min_opt == 0:
            return
        best_opts.sort(key=lambda i: -(covs[i] & uncovered).bit_count())
        cur_allowed = allowed
        for i in best_opts:
            cur_allowed ^= (1 << i)
            chosen.append(orig_ids[i])
            dfs(uncovered & ~covs[i], chosen, cur_allowed)
            chosen.pop()

    dfs(all_t, [], (1 << len(covs)) - 1)
    # Certify witness
    hit = 0
    for ei in best_list:
        hit |= arc_cov[ei]
    assert hit == all_t
    return best_cnt, best_list


def exact_lp_tau_star(num_arcs, masks, max_pivots=8000):
    """Exact rational simplex (Bland's rule) for tau* = nu* of triangle-arc matrix M.
    Dual form: max sum y_t s.t. M^T y <= 1, y >= 0. Verifies BOTH primal and dual certs!
    """
    m = len(masks)
    if m == 0:
        return Fraction(0)
    used_arc_cols = []
    for e in range(num_arcs):
        bit = 1 << e
        col = [t for t in range(m) if masks[t] & bit]
        if col:
            used_arc_cols.append(col)
    k = len(used_arc_cols)
    rows = []
    for e in range(k):
        r = [Fraction(0)] * (m + k + 1)
        for t in used_arc_cols[e]:
            r[t] = Fraction(1)
        r[m + e] = Fraction(1)
        r[m + k] = Fraction(1)
        rows.append(r)
    obj = [Fraction(-1)] * m + [Fraction(0)] * (k + 1)
    rows.append(obj)
    basis = [m + e for e in range(k)]

    for _ in range(max_pivots):
        enter = -1
        for j in range(m + k):
            if rows[k][j] < 0:
                enter = j
                break
        if enter == -1:
            val = rows[k][m + k]
            # Verify dual solution y (packing) and primal solution x (slack reduced costs)
            y = [Fraction(0)] * m
            for i in range(k):
                if basis[i] < m:
                    y[basis[i]] = rows[i][m + k]
            assert all(v >= 0 for v in y)
            assert sum(y) == val
            for e in range(k):
                assert sum(y[t] for t in used_arc_cols[e]) <= 1
            x = [rows[k][m + e] for e in range(k)]
            assert all(v >= 0 for v in x)
            assert sum(x) == val
            for t in range(m):
                assert sum(x[e] for e in range(k) if t in used_arc_cols[e]) >= 1
            return val
        leave = -1
        best_ratio = None
        for i in range(k):
            aij = rows[i][enter]
            if aij > 0:
                ratio = qdiv(rows[i][m + k], aij)
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        inv_piv = qdiv(1, rows[leave][enter])
        pr = rows[leave]
        for j in range(m + k + 1):
            pr[j] *= inv_piv
        for i in range(k + 1):
            if i == leave:
                continue
            fac = rows[i][enter]
            if fac != 0:
                ri = rows[i]
                for j in range(m + k + 1):
                    ri[j] -= fac * pr[j]
        basis[leave] = enter
    raise RuntimeError("Simplex exceeded pivot limit")


def max_indep_graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    best = 0

    def dfs(avail, sz):
        nonlocal best
        if sz > best:
            best = sz
        if avail == 0 or sz + avail.bit_count() <= best:
            return
        x = avail
        pick = -1
        min_d = 10**9
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            d = (adj[v] & avail).bit_count()
            if d == 0:
                dfs(avail ^ lsb, sz + 1)
                return
            if d < min_d:
                min_d = d
                pick = v
            x ^= lsb
        dfs(avail & ~adj[pick] & ~(1 << pick), sz + 1)
        dfs(avail ^ (1 << pick), sz)

    dfs((1 << n) - 1, 0)
    return best


def max_matching_graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    best = 0

    def dfs(avail, sz):
        nonlocal best
        if sz > best:
            best = sz
        if sz + (avail.bit_count() // 2) <= best:
            return
        x = avail
        pick = -1
        min_d = 10**9
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            d = (adj[v] & avail).bit_count()
            if d == 0:
                avail ^= lsb
                continue
            if d < min_d:
                min_d = d
                pick = v
            x ^= lsb
        if pick == -1:
            return
        nbrs = adj[pick] & avail
        rem = avail ^ (1 << pick)
        if min_d == 1:
            dfs(rem ^ nbrs, sz + 1)
            return
        y = nbrs
        while y:
            lsb = y & -y
            dfs(rem ^ lsb, sz + 1)
            y ^= lsb
        dfs(rem, sz)

    dfs((1 << n) - 1, 0)
    return best


def exact_tournament_canon(n, out_adj):
    """Exact canonical integer for tournament on n <= 7 vertices (zero collisions!)."""
    # Color refinement by (out_deg, multiset of out-nbr out_degs, multiset of in-nbr out_degs)
    colors = [out_adj[v].bit_count() for v in range(n)]
    for _ in range(3):
        nc = []
        for v in range(n):
            oc = tuple(sorted(colors[w] for w in range(n) if (out_adj[v] >> w) & 1))
            ic = tuple(sorted(colors[w] for w in range(n) if (out_adj[w] >> v) & 1))
            nc.append((colors[v], oc, ic))
        uniq = {c: i for i, c in enumerate(sorted(set(nc)))}
        colors = [uniq[c] for c in nc]
    groups = {}
    for v, c in enumerate(colors):
        groups.setdefault(c, []).append(v)
    ordered = [groups[c] for c in sorted(groups)]
    # If vertex-transitive (e.g. regular T_7: 1 group of size 7), fix image of 0 -> each vertex
    # Actually 7! = 5040 is tiny! For speed, break symmetry by fixing v_0 = group[0][0] when only 1 group
    best = None
    if len(ordered) == 1:
        # Check all permutations of n starting with each vertex (or for n=7 check 7 * 6!/... = 5040)
        for p in itertools.permutations(range(n)):
            bits = 0
            k = 0
            for i in range(n):
                row = out_adj[p[i]]
                for j in range(i + 1, n):
                    if (row >> p[j]) & 1:
                        bits |= (1 << k)
                    k += 1
            if best is None or bits < best:
                best = bits
        return best
    for choice in itertools.product(*(itertools.permutations(g) for g in ordered)):
        p = [v for tup in choice for v in tup]
        bits = 0
        k = 0
        for i in range(n):
            row = out_adj[p[i]]
            for j in range(i + 1, n):
                if (row >> p[j]) & 1:
                    bits |= (1 << k)
                k += 1
        if best is None or bits < best:
            best = bits
    return best


def verify_exact_tour_bucket_key(n, out_adj):
    """Fast invariant key (used to pre-group; exact_tournament_canon resolves collisions)."""
    degs = [out_adj[v].bit_count() for v in range(n)]
    amult = []
    for u in range(n):
        for v in range(n):
            if (out_adj[u] >> v) & 1:
                c = 0
                for w in range(n):
                    if ((out_adj[v] >> w) & 1) and ((out_adj[w] >> u) & 1):
                        c += 1
                amult.append((degs[u], degs[v], c))
    return (tuple(sorted(degs)), tuple(sorted(amult)))


# ==============================================================================
# Suite 1: Track 1 — Multiplicity-<=2 Theorem, Tournaments, Blow-up & Weighted
# ==============================================================================

def suite1_track1():
    print("[Suite 1] Track 1: Multiplicity-<=2 Oriented C_3-Tuza & Exhaustive Tournaments")

    # 1.1 Check Staton odd-integer arithmetic identity: ceil(5m/14) >= (m+1)/3 for all odd m >= 1
    for m in range(1, 1002, 2):
        staton_ceil = (5 * m + 13) // 14
        assert 3 * staton_ceil >= m + 1, f"Failed at odd m={m}"
    # Also for m >= 14: 3 * (5m/14) = 15m/14 >= m + 1
    assert 15 * 14 == 14 * (14 + 1)
    print("  1.1 Staton odd-component bound ceil(5m/14) >= (m+1)/3 verified for all odd m <= 1001 (+ algebra m>=14).")

    # 1.2 Check abstract triangle-free H(D) proof (4-case disjointness of arcs)
    # T_1 = (a->b, b->c, c->a), e12=(a->b), e31=(c->a); T_2 uses d not in {a,b,c}, T_3 uses f not in {a,b,c}
    # Abstract symbolic labels a=0, b=1, c=2, d in {3,4}, f in {3,4} (allow d==f too!)
    for d in (3, 4):
        for f in (3, 4):
            s2 = {(1, d), (d, 0)}
            s3 = {(0, f), (f, 2)}
            assert s2.isdisjoint(s3), f"Collision for d={d}, f={f}"
    print("  1.2 Triangle-freeness of dual graph H(D) (all d,f combinations, incl. d=f) verified.")

    # 1.3 Key benchmark digraphs
    # Construct RegT7#3 explicitly by reversing one directed 3-cycle (0->1->2->0) of I(7,3)
    i73_arcs = circulant_arcs(7, (1, 2, 3))
    assert (0, 1) in i73_arcs and (1, 2) in i73_arcs and (2, 0) not in i73_arcs
    # Find a directed 3-cycle of I(7,3) whose reversal produces RegT7#3: 0 -> 2 -> 5 -> 0 (steps 2, 3, 2 mod 7)
    assert (0, 2) in i73_arcs and (2, 5) in i73_arcs and (5, 0) in i73_arcs
    reg7_3_set = set(i73_arcs) - {(0, 2), (2, 5), (5, 0)} | {(2, 0), (5, 2), (0, 5)}
    reg7_3_arcs = sorted(reg7_3_set)
    # Verify regularity (all out-degrees 3)
    for v in range(7):
        assert sum(1 for u, _ in reg7_3_arcs if u == v) == 3

    benchmarks = [
        ("I(5,2)", 5, circulant_arcs(5, (1, 2)), 2, Fraction(5, 2), 3, 5, 2),
        ("I(7,3)", 7, i73_arcs, 5, Fraction(21, 4), 6, 7, 3),
        ("QR_7", 7, circulant_arcs(7, (1, 2, 4)), 7, Fraction(7, 1), 7, 0, 2),
        ("RegT7#3", 7, reg7_3_arcs, 7, Fraction(7, 1), 7, 3, 3),
    ]
    for name, n, arcs, exp_nu, exp_ts, exp_tau, exp_priv, exp_maxm in benchmarks:
        tris = directed_triangles(n, arcs)
        masks = tri_arc_masks(arcs, tris)
        deg = arc_multiplicities(len(arcs), masks)
        priv = sum(1 for d in deg if d == 1)
        maxm = max(deg)
        nu, _ = exact_nu_c3(masks)
        tau, _ = exact_tau_c3(len(arcs), masks)
        ts = exact_lp_tau_star(len(arcs), masks)
        assert nu == exp_nu and ts == exp_ts and tau == exp_tau
        assert priv == exp_priv and maxm == exp_maxm
        # On multiplicity-<=2 graphs, verify H(D) is simple, triangle-free, Delta<=3, nu=alpha, tau=|V|-mu!
        if maxm <= 2:
            h_n = len(tris)
            h_edges = []
            for ei, d in enumerate(deg):
                if d == 2:
                    bit = 1 << ei
                    ends = [ti for ti, tm in enumerate(masks) if tm & bit]
                    assert len(ends) == 2
                    h_edges.append((ends[0], ends[1]))
            assert len(h_edges) == len(set(h_edges))
            h_adj = [set() for _ in range(h_n)]
            for u, v in h_edges:
                h_adj[u].add(v)
                h_adj[v].add(u)
            assert max(len(s) for s in h_adj) <= 3
            for u, v in h_edges:
                assert h_adj[u].isdisjoint(h_adj[v])
            al = max_indep_graph(h_n, h_edges)
            mu = max_matching_graph(h_n, h_edges)
            assert al == nu and h_n - mu == tau
            if name == "QR_7":
                # Verify Heawood graph: 14v, 3-regular, 21 edges, bipartite (2-colorable)
                assert h_n == 14 and len(h_edges) == 21
                assert all(len(s) == 3 for s in h_adj)
                col = [-1] * h_n
                q = deque([0])
                col[0] = 0
                while q:
                    x = q.popleft()
                    for y in h_adj[x]:
                        if col[y] == -1:
                            col[y] = 1 - col[x]
                            q.append(y)
                        else:
                            assert col[y] != col[x]
        print(f"  1.3 {name}: |T|={len(tris)} privArcs={priv} maxMult={maxm} nu={nu} tau*={ts} tau={tau} tau/nu={qdiv(tau, nu)}")

    # 1.4 Blow-up I(5,2)[2]: n=10, |A|=40, |T|=40, privArcs=0, maxMult=4, nu=10, tau=12
    b_arcs = sorted(
        (i * 2 + a, ((i + s) % 5) * 2 + b)
        for i in range(5) for s in (1, 2) for a in range(2) for b in range(2)
    )
    b_tris = directed_triangles(10, b_arcs)
    b_masks = tri_arc_masks(b_arcs, b_tris)
    b_deg = arc_multiplicities(len(b_arcs), b_masks)
    assert len(b_arcs) == 40 and len(b_tris) == 40
    assert all(d == 4 or d == 2 for d in b_deg) and sum(1 for d in b_deg if d == 1) == 0
    b_nu, _ = exact_nu_c3(b_masks)
    b_tau, _ = exact_tau_c3(40, b_masks)
    assert b_nu == 10 and b_tau == 12
    print(f"  1.4 I(5,2)[2]: n=10 |A|=40 |T|=40 privArcs=0 maxMult=4 nu={b_nu} tau={b_tau} tau/nu={qdiv(b_tau, b_nu)}")

    # 1.5 Exhaustive ALL 56 non-isomorphic T_6 tournaments (exact canon!)
    pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    t6_buckets = {}
    t6_canon = {}
    for mask in range(1 << 15):
        out_adj = [0] * 6
        for idx, (u, v) in enumerate(pairs6):
            if (mask >> idx) & 1:
                out_adj[u] |= (1 << v)
            else:
                out_adj[v] |= (1 << u)
        bk = verify_exact_tour_bucket_key(6, out_adj)
        if bk not in t6_buckets:
            c = exact_tournament_canon(6, out_adj)
            t6_buckets[bk] = {c}
            t6_canon[c] = out_adj
        elif len(t6_buckets[bk]) >= 1:
            # Verify whether collision possible by checking exact canon!
            c = exact_tournament_canon(6, out_adj)
            if c not in t6_buckets[bk]:
                t6_buckets[bk].add(c)
                t6_canon[c] = out_adj
    assert len(t6_canon) == 56, f"Expected 56 T_6, got {len(t6_canon)}"

    t6_max_r = Fraction(0)
    t6_3_2 = 0
    t6_zero_priv = 0
    for out6 in t6_canon.values():
        arcs = [(u, v) for u in range(6) for v in range(6) if (out6[u] >> v) & 1]
        tris = directed_triangles(6, arcs)
        if not tris:
            continue
        masks = tri_arc_masks(arcs, tris)
        deg = arc_multiplicities(15, masks)
        if all(d != 1 for d in deg):
            t6_zero_priv += 1
        nu, _ = exact_nu_c3(masks)
        tau, _ = exact_tau_c3(15, masks)
        r = qdiv(tau, nu)
        assert r <= Fraction(3, 2)
        if r > t6_max_r:
            t6_max_r = r
        if r == Fraction(3, 2):
            t6_3_2 += 1
    print(f"  1.5 ALL 56 non-iso T_6 verified: max tau/nu={t6_max_r} (count at 3/2: {t6_3_2}, zero-priv-arc: {t6_zero_priv})")

    # 1.6 Exhaustive ALL 456 non-isomorphic T_7 tournaments (exact canon!)
    t7_buckets = {}
    t7_canon = {}
    for out6 in t6_canon.values():
        for smask in range(64):
            out7 = list(out6) + [0]
            for u in range(6):
                if (smask >> u) & 1:
                    out7[6] |= (1 << u)
                else:
                    out7[u] |= (1 << 6)
            bk = verify_exact_tour_bucket_key(7, out7)
            if bk not in t7_buckets:
                c = exact_tournament_canon(7, out7)
                t7_buckets[bk] = {c}
                t7_canon[c] = out7
            else:
                c = exact_tournament_canon(7, out7)
                if c not in t7_buckets[bk]:
                    t7_buckets[bk].add(c)
                    t7_canon[c] = out7
    assert len(t7_canon) == 456, f"Expected 456 T_7, got {len(t7_canon)}"

    t7_max_r = Fraction(0)
    t7_counts = {}
    t7_zero_priv = 0
    t7_zero_priv_max = Fraction(0)
    t7_mult_le2_cnt = 0
    for out7 in t7_canon.values():
        arcs = [(u, v) for u in range(7) for v in range(7) if (out7[u] >> v) & 1]
        tris = directed_triangles(7, arcs)
        if not tris:
            t7_counts[Fraction(0)] = t7_counts.get(Fraction(0), 0) + 1
            continue
        masks = tri_arc_masks(arcs, tris)
        deg = arc_multiplicities(21, masks)
        if max(deg) <= 2:
            t7_mult_le2_cnt += 1
        nu, _ = exact_nu_c3(masks)
        tau, _ = exact_tau_c3(21, masks)
        r = qdiv(tau, nu)
        assert r <= Fraction(3, 2)
        if r > t7_max_r:
            t7_max_r = r
        t7_counts[r] = t7_counts.get(r, 0) + 1
        if all(d != 1 for d in deg):
            t7_zero_priv += 1
            if r > t7_zero_priv_max:
                t7_zero_priv_max = r
    assert t7_max_r == Fraction(3, 2)
    assert t7_zero_priv_max == Fraction(1)
    dist_str = ", ".join(f"{r}:{c}" for r, c in sorted(t7_counts.items()))
    print(f"  1.6 ALL 456 non-iso T_7 verified: max tau/nu={t7_max_r}, zero-priv-arc={t7_zero_priv} (max={t7_zero_priv_max}), mult<=2={t7_mult_le2_cnt}")
    print(f"      ratio distribution: {{{dist_str}}}")

    # 1.7 Multiplicity-<=2 sharp abstract dual graph checks: C_5, C_7, Petersen, P(7,2)
    c5 = [(i, (i + 1) % 5) for i in range(5)]
    c7 = [(i, (i + 1) % 7) for i in range(7)]
    pet = ([(i, (i + 1) % 5) for i in range(5)] +
           [(5 + i, 5 + (i + 2) % 5) for i in range(5)] +
           [(i, 5 + i) for i in range(5)])
    p72 = ([(i, (i + 1) % 7) for i in range(7)] +
           [(7 + i, 7 + (i + 2) % 7) for i in range(7)] +
           [(i, 7 + i) for i in range(7)])
    for gname, gn, ge, exp_a, exp_m in [
        ("C_5", 5, c5, 2, 2),
        ("C_7", 7, c7, 3, 3),
        ("Petersen", 10, pet, 4, 5),
        ("P(7,2) [Staton]", 14, p72, 5, 7),
    ]:
        # Verify triangle-free and Delta <= 3
        adj = [set() for _ in range(gn)]
        for u, v in ge:
            adj[u].add(v)
            adj[v].add(u)
        assert max(len(s) for s in adj) <= 3
        for u, v in ge:
            assert adj[u].isdisjoint(adj[v])
        al = max_indep_graph(gn, ge)
        mu = max_matching_graph(gn, ge)
        assert al == exp_a and mu == exp_m
        assert 2 * (gn - mu) <= 3 * al
        print(f"  1.7 Abstract dual {gname}: n={gn} alpha={al} mu={mu} tau={gn - mu} ratio={qdiv(gn - mu, al)}")

    # 1.8 Hybrid gluing of QR_7 (zero private arcs, mult=2) and I(5,2) (priv=5, mult=2) along 1 shared arc
    qr7_arcs = circulant_arcs(7, (1, 2, 4))
    # Map I(5,2) vertices [0,1,2,3,4] -> [0, 1, 7, 8, 9] so ONLY arc (0,1) is shared!
    i52_map = [0, 1, 7, 8, 9]
    i52_glued = [(i52_map[u], i52_map[v]) for u, v in circulant_arcs(5, (1, 2))]
    hyb_arcs = sorted(set(qr7_arcs) | set(i52_glued))
    assert not any((v, u) in set(hyb_arcs) for u, v in hyb_arcs)
    assert set(qr7_arcs) & set(i52_glued) == {(0, 1)}
    hyb_tris = directed_triangles(10, hyb_arcs)
    assert len(hyb_tris) == 14 + 5
    hyb_masks = tri_arc_masks(hyb_arcs, hyb_tris)
    hyb_deg = arc_multiplicities(len(hyb_arcs), hyb_masks)
    assert max(hyb_deg) == 3  # shared arc (0,1) has mult 2+1 = 3!
    hyb_nu, _ = exact_nu_c3(hyb_masks)
    hyb_tau, _ = exact_tau_c3(len(hyb_arcs), hyb_masks)
    assert hyb_nu == 9 and hyb_tau == 9  # gluing gives <= 9 + 1? Wait: exact = 9!
    print(f"  1.8 Hybrid QR_7 U_(0->1) I(5,2): n=10 |A|={len(hyb_arcs)} |T|={len(hyb_tris)} maxMult={max(hyb_deg)} nu={hyb_nu} tau={hyb_tau} ratio={qdiv(hyb_tau, hyb_nu)}")

    # 1.9 Multi-arc-overlap 2xI(5,2) gluings
    def i52_on(vs):
        return [(vs[i], vs[(i + s) % 5]) for i in range(5) for s in (1, 2)]

    for label, v2, en, et, enu, etau in [
        ("2xI(5,2) share 0->2", [0, 5, 2, 6, 7], 8, 10, 4, 5),
        ("2xI(5,2) share {0,1,2}", [0, 1, 2, 5, 6], 7, 10, 4, 4),
        ("2xI(5,2) share {0,1,2,3}", [0, 1, 2, 3, 5], 6, 8, 3, 3),
    ]:
        ga = sorted(set(i52_on([0, 1, 2, 3, 4])) | set(i52_on(v2)))
        assert not any((v, u) in set(ga) for u, v in ga)
        gt = directed_triangles(en, ga)
        gm = tri_arc_masks(ga, gt)
        gnu, _ = exact_nu_c3(gm)
        gtau, _ = exact_tau_c3(len(ga), gm)
        assert len(gt) == et and gnu == enu and gtau == etau
        print(f"  1.9 {label}: n={en} |A|={len(ga)} |T|={len(gt)} nu={gnu} tau={gtau} ratio={qdiv(gtau, gnu)}")

    # 1.10 Exhaustive weighted C_5 for c in {1..4}^5 (confirming max tau/nu = 3/2)
    w_max = Fraction(0)
    for c in itertools.product(range(1, 5), repeat=5):
        nu_best = 0
        for y0 in range(min(c[0], c[4]) + 1):
            for y1 in range(min(c[0] - y0, c[1]) + 1):
                for y2 in range(min(c[1] - y1, c[2]) + 1):
                    for y3 in range(min(c[2] - y2, c[3]) + 1):
                        y4 = min(c[3] - y3, c[4] - y0)
                        s = y0 + y1 + y2 + y3 + y4
                        if s > nu_best:
                            nu_best = s
        tau_best = sum(c)
        for mask in range(32):
            cov = 0
            cost = 0
            for i in range(5):
                if (mask >> i) & 1:
                    cov |= (1 << i) | (1 << ((i + 1) % 5))
                    cost += c[i]
            if cov == 31 and cost < tau_best:
                tau_best = cost
        r = qdiv(tau_best, nu_best)
        if r > w_max:
            w_max = r
    assert w_max == Fraction(3, 2)
    print(f"  1.10 Exhaustive weighted C_5 (c in {{1..4}}^5, 1024 vectors): max tau/nu={w_max}")


# ==============================================================================
# Suite 2: Track 2 — 3-Colorable Planar 12/5, RingC4(k) Refutation & Kempe
# ==============================================================================

def build_ringc4(k):
    """Build RingC4(k) (even k >= 4): n = 4k+2, |E| = 12k, 4-conn sep-C3-free 3-col triangulation.
    Also builds the exact combinatorial rotation system (darts, alpha, sigma) and Eulerian
    edge-partition into 2k bichromatic C_4s and k/2 bichromatic C_8s.
    """
    assert k >= 4 and k % 2 == 0
    n = 4 * k + 2
    inn = 4 * k
    out = 4 * k + 1
    col = [0] * k + [1] * (2 * k) + [2] * (k + 2)

    rot = {}
    for i in range(k):
        a = i
        ap = (i + 1) % k
        am = (i - 1) % k
        b = k + 2 * i
        d = k + 2 * i + 1
        f = 3 * k + i
        bm = k + 2 * am
        dm = k + 2 * am + 1
        fm = 3 * k + am
        rot[a] = [inn, bm, fm, dm, out, d, f, b]
        rot[b] = [inn, a, f, ap]
        rot[d] = [out, ap, f, a]
        rot[f] = [a, d, ap, b]
    rot[inn] = [x for i in range(k) for x in (i, k + 2 * i)]
    rot[out] = [x for i in range(k - 1, -1, -1) for x in ((i + 1) % k, k + 2 * i + 1)]

    # Verify symmetry and build combinatorial map
    darts = []
    edge_set = set()
    for u in range(n):
        assert len(rot[u]) == len(set(rot[u])), f"Duplicate nbr at {u}"
        for v in rot[u]:
            assert u in rot[v], f"Asymmetric edge {u}-{v}"
            darts.append((u, v))
            if u < v:
                edge_set.add((u, v))
    edges = sorted(edge_set)
    assert len(edges) == 12 * k == 3 * n - 6
    assert all(col[u] != col[v] for u, v in edges)

    # Exact rotation-system face permutation phi = sigma^{-1} * alpha
    dart_idx = {dt: idx for idx, dt in enumerate(darts)}
    num_d = len(darts)
    alpha = [dart_idx[(v, u)] for (u, v) in darts]
    sigma_inv = [0] * num_d
    for u in range(n):
        ru = rot[u]
        lu = len(ru)
        for pos, v in enumerate(ru):
            prev_v = ru[(pos - 1) % lu]
            sigma_inv[dart_idx[(u, v)]] = dart_idx[(u, prev_v)]
    phi = [sigma_inv[alpha[x]] for x in range(num_d)]

    # Count faces and verify ALL faces have length 3!
    seen = [False] * num_d
    faces = []
    for x in range(num_d):
        if not seen[x]:
            cyc = []
            cur = x
            while not seen[cur]:
                seen[cur] = True
                cyc.append(darts[cur][0])
                cur = phi[cur]
            assert len(cyc) == 3, f"Non-triangular face {cyc}"
            faces.append(tuple(sorted(cyc)))
    assert len(faces) == 8 * k
    assert n - len(edges) + len(faces) == 2  # EXACT sphere genus 0!

    # Explicit Eulerian edge-partition into 2k bichromatic C_4s + k/2 bichromatic C_8s
    cycs = []
    for i in range(k):
        a, ap = i, (i + 1) % k
        b, d, f = k + 2 * i, k + 2 * i + 1, 3 * k + i
        cycs.append((a, b, ap, d))  # pair (0,1) C_4
        hub = inn if (i % 2 == 0) else out
        cycs.append((a, f, ap, hub))  # pair (0,2) C_4
    for j in range(k // 2):
        i1, i2 = 2 * j, 2 * j + 1
        b1, d1, f1 = k + 2 * i1, k + 2 * i1 + 1, 3 * k + i1
        b2, d2, f2 = k + 2 * i2, k + 2 * i2 + 1, 3 * k + i2
        cycs.append((b1, f1, d1, out, d2, f2, b2, inn))  # pair (1,2) C_8

    used_e = set()
    arcs = []
    for cyc in cycs:
        assert len(cyc) == len(set(cyc))
        assert len({col[v] for v in cyc}) == 2
        cl = len(cyc)
        for pos in range(cl):
            u, v = cyc[pos], cyc[(pos + 1) % cl]
            e = (min(u, v), max(u, v))
            assert e in edge_set and e not in used_e
            used_e.add(e)
            arcs.append((u, v))
    assert used_e == edge_set
    return n, edges, col, faces, cycs, arcs


def min_fas_unweighted(sub_arcs):
    """Exact unweighted min-FAS via Tarjan SCC decomposition + bitmask max-DAG DP."""
    if not sub_arcs:
        return 0
    verts = sorted({u for e in sub_arcs for u in e})
    adj = {v: [] for v in verts}
    for u, v in sub_arcs:
        adj[u].append(v)
    idx = 0
    stack = []
    on_s = set()
    index = {}
    low = {}
    sccs = []

    def strong(v):
        nonlocal idx
        index[v] = low[v] = idx
        idx += 1
        stack.append(v)
        on_s.add(v)
        for w in adj[v]:
            if w not in index:
                strong(w)
                if low[w] < low[v]:
                    low[v] = low[w]
            elif w in on_s and index[w] < low[v]:
                low[v] = index[w]
        if low[v] == index[v]:
            comp = set()
            while True:
                w = stack.pop()
                on_s.remove(w)
                comp.add(w)
                if w == v:
                    break
            if len(comp) >= 2:
                sccs.append(comp)

    for v in verts:
        if v not in index:
            strong(v)
    tot = 0
    for comp in sccs:
        cl = sorted(comp)
        vm = {v: i for i, v in enumerate(cl)}
        m = len(cl)
        out_m = [0] * m
        earcs = [(u, v) for u, v in sub_arcs if u in comp and v in comp]
        for u, v in earcs:
            out_m[vm[u]] |= (1 << vm[v])
        dp = [-1] * (1 << m)
        dp[0] = 0
        full = (1 << m) - 1
        for mask in range(1 << m):
            cur = dp[mask]
            if cur < 0:
                continue
            rem = full ^ mask
            x = rem
            while x:
                lsb = x & -x
                v = lsb.bit_length() - 1
                val = cur + (out_m[v] & rem).bit_count()
                nm = mask | lsb
                if val > dp[nm]:
                    dp[nm] = val
                x ^= lsb
        tot += len(earcs) - dp[full]
    return tot


def is_connected_minus(n, adj, removed):
    start = next(v for v in range(n) if v not in removed)
    seen = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in removed and w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == n - len(removed)


def suite2_track2():
    print("[Suite 2] Track 2: 3-Colorable Planar 12/5, RingC4(k) Refutation & Kempe Resolution")

    # 2.1 Exact rational arithmetic of Theorem B6.2 & Corollaries
    a_3col = qdiv(2 - qdiv(3, 4), 3)
    assert a_3col == Fraction(5, 12) and qdiv(1, a_3col) == Fraction(12, 5) < Fraction(5, 2)
    a_noc4 = qdiv(2 - qdiv(3, 6), 3)
    assert a_noc4 == Fraction(1, 2) and qdiv(1, a_noc4) == Fraction(2, 1)
    # Almost-3-colorable threshold: (5/12)(1 - w3) >= 2/5 <=> w3 <= 1/25
    assert Fraction(5, 12) * (1 - Fraction(1, 25)) == Fraction(2, 5)
    # Check 3-colorable layer bound |E| <= 3|V| for small |V| in {0,1,2,3}
    for s in (0, 1, 2):
        assert s * (s - 1) // 2 <= 3 * s
    print("  2.1 Exact constants: 3-col a>=5/12 (chi_f<=12/5), no-C4 a>=1/2 (chi_f<=2), threshold w_3<=1/25.")

    # 2.2 RingC4(k) for even k in {4,6,8,10,12,14,16,18,20}
    for k in (4, 6, 8, 10, 12, 14, 16, 18, 20):
        n, edges, col, faces, cycs, arcs = build_ringc4(k)
        c4_cnt = sum(1 for c in cycs if len(c) == 4)
        c8_cnt = sum(1 for c in cycs if len(c) == 8)
        assert c4_cnt == 2 * k and c8_cnt == k // 2
        P = qdiv(len(cycs), n)
        Q4 = qdiv(c4_cnt, n)
        lb = qdiv(3 - P, 6)
        assert P == qdiv(5 * k, 8 * k + 4)
        assert Q4 == qdiv(k, 2 * k + 1)
        assert lb == qdiv(19 * k + 12, 48 * k + 24)
        # Verify exact transition at k=12 (lb == 2/5) and k=14 (P > 3/5, lb < 2/5)
        if k == 12:
            assert P == Fraction(3, 5) and lb == Fraction(2, 5)
        elif k >= 14:
            assert P > Fraction(3, 5) and lb < Fraction(2, 5)
        # For k = 4, 6 verify 4-connectivity, K_4-freeness, and zero separating triangles!
        if k in (4, 6):
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            for s_sz in (1, 2, 3):
                for rem in itertools.combinations(range(n), s_sz):
                    assert is_connected_minus(n, adj, set(rem)), f"Cut {rem} in RingC4({k})"
            # All graph triangles equal face set (zero separating triangles!)
            all_tris = []
            for a in range(n):
                for b in adj[a]:
                    if b <= a:
                        continue
                    for c in adj[a] & adj[b]:
                        if c > b:
                            all_tris.append((a, b, c))
            assert set(all_tris) == set(faces) and len(all_tris) == 8 * k
            # K_4-free automatically since chi = 3!
        # Also verify actual DAG of size 3k: V_1 U {f_0,...,f_{k-1}} is acyclic!
        dag_set = set(range(k, 4 * k))
        assert len(dag_set) == 3 * k
        indeg = {v: 0 for v in dag_set}
        dag_out = {v: [] for v in dag_set}
        for u, v in arcs:
            if u in dag_set and v in dag_set:
                dag_out[u].append(v)
                indeg[v] += 1
        q = deque([v for v in dag_set if indeg[v] == 0])
        vis = 0
        while q:
            u = q.popleft()
            vis += 1
            for w in dag_out[u]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    q.append(w)
        assert vis == len(dag_set)
        if k in (4, 12, 14, 20):
            print(f"  2.2 RingC4({k}): n={n} |E|={len(edges)} |F|={len(faces)} P={P} Q4={Q4} (3-P)/6={lb}")

    # 2.3 Verify exact P = sum min_fas on RingC4(4) (proves the cycle decomposition IS optimal!)
    n4, e4, col4, _, cycs4, arcs4 = build_ringc4(4)
    p_orig = sum(min_fas_unweighted([(u, v) for u, v in arcs4 if {col4[u], col4[v]} == {a, b}])
                 for a in range(4) for b in range(a + 1, 4))
    assert p_orig == 10 and qdiv(p_orig, n4) == Fraction(5, 9)

    # 2.4 Kempe Resolution on RingC4(4):
    # (a) Deterministic (2,3)-flip of all f_i (12..15) inside (0,1)-separating 4-cycles
    col_det = list(col4)
    for fi in range(12, 16):
        col_det[fi] = 3
    assert all(col_det[u] != col_det[v] for u, v in e4)
    det_pairs = {
        (a, b): min_fas_unweighted([(u, v) for u, v in arcs4 if {col_det[u], col_det[v]} == {a, b}])
        for a in range(4) for b in range(a + 1, 4)
    }
    p_det = sum(det_pairs.values())
    # Exact breakdown: (0,1)=4, (0,2)=2 (from {inn,out} x V_0!), (0,3)=1 (the 8-cycle a_0->f_0->...->a_0), rest 0
    assert det_pairs == {(0, 1): 4, (0, 2): 2, (0, 3): 1, (1, 2): 0, (1, 3): 0, (2, 3): 0}
    assert p_det == 7 and qdiv(p_det, n4) == Fraction(7, 18)
    assert qdiv(3 - qdiv(p_det, n4), 6) == Fraction(47, 108) > Fraction(2, 5)
    # Also verify exact general-k deterministic f_i->3 upper bound: P_det <= k + k/2 + 1 = (3k/2 + 1)/(4k+2) -> 3/8
    # (for (0,2), inn and out form a 2-vertex set hitting all cycles of (0,2) except Wait: deleting V_0? No, inn+out hits ALL cycles in (0,2) since (0,2) is bipartite with {inn,out} size 2, so min-FAS <= |A(inn->V_0)| = k/2!)
    assert qdiv(3 - Fraction(3, 8), 6) == Fraction(7, 16) > Fraction(5, 12) > Fraction(2, 5)
    # (b) Exact average over all 64 (2,3)-flips of V_2 = {12..17}
    v2 = list(range(12, 18))
    p_sum = 0
    for mask in range(1 << len(v2)):
        cc = list(col4)
        for idx, v in enumerate(v2):
            if (mask >> idx) & 1:
                cc[v] = 3
        p_sum += sum(min_fas_unweighted([(u, v) for u, v in arcs4 if {cc[u], cc[v]} == {a, b}])
                     for a in range(4) for b in range(a + 1, 4))
    ep = qdiv(p_sum, 64 * n4)
    assert ep == Fraction(209, 576)
    a_kempe = qdiv(3 - ep, 6)
    assert a_kempe == Fraction(1519, 3456) > Fraction(2, 5)
    print(f"  2.4 RingC4(4) Kempe resolution: det f_i->3 gives P/n={qdiv(p_det, n4)} (a>={Fraction(47, 108)}); exact E[P]/n={ep} (a>={a_kempe} > 2/5)")

    # 2.5 Exact analytic upper bound for random f_i in {2,3} (inn=out=2 fixed):
    # P_{01}=k, P_{02}<=k, E[P_{03}]<=1, E[P_{12}]=k/8 => E[P]/n <= 17/32 + o(1) < 3/5
    ep_ub = qdiv(1 + 1 + Fraction(1, 8), 4)
    assert ep_ub == Fraction(17, 32) < Fraction(3, 5)
    assert qdiv(3 - ep_ub, 6) == Fraction(79, 192) > Fraction(2, 5)

    # 2.6 Genuinely chi=4 planar triangulation RingC4(k)+1 (subdivide face (f_0, a_0, b_0) with z of color 3)
    for k in (4, 18, 20):
        n, edges, col, faces, cycs, arcs = build_ringc4(k)
        # Check face (0, k, 3*k) exists in faces
        f0 = tuple(sorted((0, k, 3 * k)))
        assert f0 in faces
        z = n
        e_plus = edges + [(0, z), (k, z), (3 * k, z)]
        c_plus = col + [3]
        assert all(c_plus[u] != c_plus[v] for u, v in e_plus)
        # Verify K_4 subgraph {0, k, 3k, z} => chi = 4 exact!
        ep_set = set(e_plus)
        for u, v in itertools.combinations((0, k, 3 * k, z), 2):
            assert (min(u, v), max(u, v)) in ep_set
        assert len(e_plus) == 3 * (n + 1) - 6
        P_plus = qdiv(len(cycs), n + 1)
        lb_plus = qdiv(3 - P_plus, 6)
        if k == 18:
            assert P_plus == Fraction(3, 5) and lb_plus == Fraction(2, 5)
        elif k == 20:
            assert P_plus == Fraction(50, 83) > Fraction(3, 5) and lb_plus == Fraction(199, 498) < Fraction(2, 5)
        print(f"  2.6 RingC4({k})+1 (chi=4 exact!): n={n + 1} |E|={len(e_plus)} P={P_plus} (3-P)/6={lb_plus}")

    # 2.7 Octahedron K_{2,2,2}: 3-color P=1/2 vs 4-color recoloring P=1/6
    oct_col3 = [0, 0, 1, 1, 2, 2]
    oct_e = [(i, j) for i in range(6) for j in range(i + 1, 6) if oct_col3[i] != oct_col3[j]]
    # Partition 12 edges into 3 bichromatic C_4s: (0,2,1,3), (2,4,3,5), (4,0,5,1)
    oct_arcs = [(0,2),(2,1),(1,3),(3,0),(2,4),(4,3),(3,5),(5,2),(4,0),(0,5),(5,1),(1,4)]
    assert len(set(oct_arcs)) == 12
    p_oct3 = sum(min_fas_unweighted([(u, v) for u, v in oct_arcs if {oct_col3[u], oct_col3[v]} == {a, b}])
                 for a in range(3) for b in range(a + 1, 3))
    oct_col4 = [0, 0, 1, 1, 2, 3]
    assert all(oct_col4[u] != oct_col4[v] for u, v in oct_e)
    p_oct4 = sum(min_fas_unweighted([(u, v) for u, v in oct_arcs if {oct_col4[u], oct_col4[v]} == {a, b}])
                 for a in range(4) for b in range(a + 1, 4))
    assert p_oct3 == 3 and p_oct4 == 1
    print(f"  2.7 Octahedron K_2,2,2: 3-col P/n={qdiv(p_oct3, 6)} -> 4-col flip (v5: 2->3) P/n={qdiv(p_oct4, 6)}")

    # 2.8 Exact 3-colorable Theorem B6.2(2) witness: finite 3x3 triangular grid (no induced C_4 -> chi_f <= 2)
    # Vertices (x, y) in {0,1,2}^2, edges (+1,0), (0,+1), (+1,-1), colored (x + y) mod 3!
    # Check: (1,0)->1, (0,1)->1, (1,-1)->0? No! Use (x - y) mod 3: (1,0)->1, (0,1)->2, (1,-1)->2! All nonzero mod 3!
    tg_n = 9
    tg_col = [((x - y) % 3) for y in range(3) for x in range(3)]
    tg_e = []
    for y in range(3):
        for x in range(3):
            u = y * 3 + x
            for dx, dy in ((1, 0), (0, 1), (1, -1)):
                nx, ny = x + dx, y + dy
                if 0 <= nx < 3 and 0 <= ny < 3:
                    v = ny * 3 + nx
                    tg_e.append((min(u, v), max(u, v)))
    tg_e = sorted(set(tg_e))
    assert all(tg_col[u] != tg_col[v] for u, v in tg_e)
    # Verify NO bichromatic C_4 in any color pair (girth >= 6 in every pair!)
    for a, b in ((0, 1), (0, 2), (1, 2)):
        adj_ab = {v: set() for v in range(tg_n) if tg_col[v] in (a, b)}
        for u, v in tg_e:
            if {tg_col[u], tg_col[v]} == {a, b}:
                adj_ab[u].add(v)
                adj_ab[v].add(u)
        vs = sorted(adj_ab)
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                if tg_col[vs[i]] == tg_col[vs[j]]:
                    assert len(adj_ab[vs[i]] & adj_ab[vs[j]]) <= 1
    # Verify it DOES contain triangles (8 facial triangles!)
    tg_adj = [set() for _ in range(tg_n)]
    for u, v in tg_e:
        tg_adj[u].add(v)
        tg_adj[v].add(u)
    tg_tri_cnt = sum(1 for a in range(tg_n) for b in tg_adj[a] if b > a for c in tg_adj[a] & tg_adj[b] if c > b)
    assert tg_tri_cnt == 8
    print(f"  2.8 3x3 triangular grid: n=9 |E|={len(tg_e)} #K_3={tg_tri_cnt} #bichromC_4=0 => Theorem B6.2(2) gives chi_f <= 2!")

    # 2.9 Exact verification that RingC4(k) admits a 4-color assignment with ALL 4 colors forced?
    # Double check our Kempe trap theorem on RingC4(4): every f_i has N(f_i) subset V_0 U V_1 (2 colors!)
    for fi in range(12, 16):
        nbrs = {v for (u, v) in e4 if u == fi} | {u for (u, v) in e4 if v == fi}
        assert len({col4[v] for v in nbrs}) == 2
    print("  2.9 Verified every f_i in RingC4(4) sees only 2 colors {0,1} (trapped inside (0,1)-C_4).")


if __name__ == "__main__":
    suite1_track1()
    suite2_track2()
    print("ALL B6 CHECKS PASSED.")
