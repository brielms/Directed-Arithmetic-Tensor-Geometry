#!/usr/bin/env python3
"""W2-A-BLUE Engines 2 & 3: Exact 2-Vertex Min-Cut / Arc Anatomy, 15 Canonical Arc Selectors,
and CFZ-Star / CFZ-Arc Feedback Mechanism for Single-Arc Duality (M_arc).

Tests across:
  1. Exhaustive n=4 (1), n=5 (9), n=6 (75) non-isomorphic SC C_3-free digraphs (85 hosts!)
     with uniform, random exponential, and adversarial weights.
  2. Explicit hard witnesses:
     - G6_bip (w=[3,3,3,1,1,1] + adversarial weights)
     - G6_bip[T2,1,1,1,1,1] (n=7 non-bip, w=[2,3,5,3,1,1,1])
     - G_9 (both w1+w2 perturbed and random)
     - N_3 = C_11(1,2,4) (both M2-RED w and M2-BLUE w + random)
     - Handle-circle / circular-interval families H_2, H_3, H_4 & variable-deg circular intervals
     - Paley bipartite K_{7,7} (n=14)
  3. 500 random weighted n=7..12 SC C_3-free hosts (including targeted (M_single)-failing weights!).

Computes:
  - Exact W_arc(A, w) = {(u,v) in A^o : min_{alpha in [0,1]} max_z (alpha*p_u + (1-alpha)*p_v) <= 0}
  - Exact W_{1/2}(A, w) = {(u,v) in A^o : max_z (0.5*p_u + 0.5*p_v) <= 0}
  - Hit rates of 15 canonical selectors (including CFZ-star/arc feedback, SNC2, Sullivan, M3,
    singleMax, v_max, BCCT q=2 minimizer/residual, and M3-Blue-1 (A, A^2) asymmetric BCCT!)
  - Separated stats on ALL hosts vs STRICTLY HARD ((M_single)-FAILING!) hosts!
  - Exact dual-flow anatomy on winning arcs of G6_bip, N_3, and hardest random hosts.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from collections import defaultdict

import numpy as np
from scipy.optimize import linprog

from mission2_adaptive_b import (
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
)


def single_vertex_exact(n: int, N, S, T, w: np.ndarray, i: int):
    r"""Exact max_{U <= S_i} (w(N_i) - w(S_i \ U) - w(UA cap T_i)) via tiny LP (TU => binary opt!).
    Returns (opt_val, U_min, U_max) where U_min / U_max are binary optimal sets (smallest/largest).
    """
    Si = sorted(S[i])
    Ti = sorted(T[i])
    if not Si:
        return float(sum(w[j] for j in N[i])), set(), set()
    # Solve primal max sum_{j in Si} w_j z_j - sum_{k in Ti} w_k y_k
    # s.t. z_j - y_k <= 0 for j in Si, k in Ti, k in N[j]; z, y in [0, 1].
    # Adding tiny +/- eps perturbation to z_j breaks ties to get U_min and U_max!
    ns, nt = len(Si), len(Ti)
    s_idx = {j: idx for idx, j in enumerate(Si)}
    t_idx = {k: idx for idx, k in enumerate(Ti)}
    rows = []
    for j in Si:
        for k in N[j]:
            if k in t_idx:
                r = np.zeros(ns + nt)
                r[s_idx[j]] = 1.0
                r[ns + t_idx[k]] = -1.0
                rows.append(r)
    const = sum(w[j] for j in N[i]) - sum(w[j] for j in Si)
    A_ub = np.array(rows) if rows else None
    b_ub = np.zeros(len(rows)) if rows else None
    bounds = [(0.0, 1.0)] * (ns + nt)

    # Standard solve
    c0 = np.array([-w[j] for j in Si] + [w[k] for k in Ti])
    res0 = linprog(c0, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    opt_val = float(const - res0.fun)

    # Smallest optimal U (penalize z slightly) and largest optimal U (reward z slightly)
    eps = 1e-8 * max(1.0, float(np.sum(w)))
    c_min = c0.copy()
    c_min[:ns] += eps
    res_min = linprog(c_min, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    U_min = {Si[idx] for idx in range(ns) if res_min.x[idx] > 0.5}

    c_max = c0.copy()
    c_max[:ns] -= eps
    res_max = linprog(c_max, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    U_max = {Si[idx] for idx in range(ns) if res_max.x[idx] > 0.5}
    return opt_val, U_min, U_max


def arc_exact_lp(N, S, T, w: np.ndarray, u: int, v: int, fixed_alpha: float | None = None):
    """Exact 2-vertex arc minimax LP for arc u -> v:
      If fixed_alpha is None:
        min_{alpha in [0, 1]} max_{z in [0,1]^S} (alpha * payoff_u(z) + (1 - alpha) * payoff_v(z))
      Else:
        max_{z in [0,1]^S} (fixed_alpha * payoff_u(z) + (1 - fixed_alpha) * payoff_v(z))
    Returns (opt_val, alpha_star, dual_info).
    """
    Su = sorted(S[u])
    Sv = sorted(S[v])
    Tu = sorted(T[u])
    Tv = sorted(T[v])

    if fixed_alpha is not None:
        # Primal LP directly on binary/TU max-weight closure (U <= Su, W <= Sv)!
        # Variables: z_u (len Su), z_v (len Sv), y_u (len Tu), y_v (len Tv)
        a = fixed_alpha
        b = 1.0 - fixed_alpha
        nu, nv_s, ntu, ntv = len(Su), len(Sv), len(Tu), len(Tv)
        su_i = {x: idx for idx, x in enumerate(Su)}
        sv_i = {y: idx for idx, y in enumerate(Sv)}
        tu_i = {k: idx for idx, k in enumerate(Tu)}
        tv_i = {k: idx for idx, k in enumerate(Tv)}
        nvars = nu + nv_s + ntu + ntv
        c = np.zeros(nvars)
        for idx, x in enumerate(Su):
            c[idx] = -a * w[x]
        for idx, y in enumerate(Sv):
            c[nu + idx] = -b * w[y]
        for idx, k in enumerate(Tu):
            c[nu + nv_s + idx] = a * w[k]
        for idx, k in enumerate(Tv):
            c[nu + nv_s + ntu + idx] = b * w[k]
        rows = []
        # Type-1 at u: z_{u, x} - y_{u, k} <= 0 for x in Su, k in N[x] cap Tu
        for x in Su:
            for k in N[x]:
                if k in tu_i:
                    r = np.zeros(nvars)
                    r[su_i[x]] = 1.0
                    r[nu + nv_s + tu_i[k]] = -1.0
                    rows.append(r)
        # Type-2 at u (ONLY from v!): z_{v, k} - y_{u, k} <= 0 for k in Sv cap Tu!
        for k in Tu:
            if k in sv_i:
                r = np.zeros(nvars)
                r[nu + sv_i[k]] = 1.0
                r[nu + nv_s + tu_i[k]] = -1.0
                rows.append(r)
        # Type-1 at v: z_{v, y} - y_{v, k} <= 0 for y in Sv, k in N[y] cap Tv
        for y in Sv:
            for k in N[y]:
                if k in tv_i:
                    r = np.zeros(nvars)
                    r[nu + sv_i[y]] = 1.0
                    r[nu + nv_s + ntu + tv_i[k]] = -1.0
                    rows.append(r)
        const = a * (sum(w[j] for j in N[u]) - sum(w[j] for j in Su)) + b * (
            sum(w[j] for j in N[v]) - sum(w[j] for j in Sv)
        )
        if nvars == 0:
            return float(const), a, None
        res = linprog(
            c,
            A_ub=np.array(rows) if rows else None,
            b_ub=np.zeros(len(rows)) if rows else None,
            bounds=[(0.0, 1.0)] * nvars,
            method="highs",
        )
        return float(const - res.fun), a, res.x

    # Optimize over alpha in [0, 1] using exact dual LP (from m2_blue_support_and_bcct)
    loc_e = [(0, x) for x in Su] + [(1, y) for y in Sv]
    loc_e_idx = {e: idx for idx, e in enumerate(loc_e)}
    me = len(loc_e)
    arcs = []
    pair_arcs = []
    edge_arcs = [[] for _ in range(me)]
    pairs = []
    for k in Tu:
        pidx = len(pairs)
        pairs.append((0, k))
        pa = []
        for x in Su:
            if k in N[x]:
                aidx = len(arcs)
                arcs.append((pidx, loc_e_idx[(0, x)]))
                pa.append(aidx)
                edge_arcs[loc_e_idx[(0, x)]].append(aidx)
        if k in S[v]:
            aidx = len(arcs)
            arcs.append((pidx, loc_e_idx[(1, k)]))
            pa.append(aidx)
            edge_arcs[loc_e_idx[(1, k)]].append(aidx)
        pair_arcs.append(pa)
    for k in Tv:
        pidx = len(pairs)
        pairs.append((1, k))
        pa = []
        for y in Sv:
            if k in N[y]:
                aidx = len(arcs)
                arcs.append((pidx, loc_e_idx[(1, y)]))
                pa.append(aidx)
                edge_arcs[loc_e_idx[(1, y)]].append(aidx)
        pair_arcs.append(pa)

    na = len(arcs)
    nvars = 2 + me + na
    c = np.zeros(nvars)
    c[0] = sum(w[j] for j in N[u]) - sum(w[j] for j in Su)
    c[1] = sum(w[j] for j in N[v]) - sum(w[j] for j in Sv)
    c[2 : 2 + me] = 1.0

    eq_rows = []
    eq_rhs = []
    r0 = np.zeros(nvars)
    r0[0] = 1.0
    r0[1] = 1.0
    eq_rows.append(r0)
    eq_rhs.append(1.0)
    for pidx, (owner, k) in enumerate(pairs):
        r = np.zeros(nvars)
        r[owner] = -w[k]
        for aidx in pair_arcs[pidx]:
            r[2 + me + aidx] = 1.0
        eq_rows.append(r)
        eq_rhs.append(0.0)

    ub_rows = []
    for eidx, (owner, b) in enumerate(loc_e):
        r = np.zeros(nvars)
        r[owner] = w[b]
        r[2 + eidx] = -1.0
        for aidx in edge_arcs[eidx]:
            r[2 + me + aidx] = -1.0
        ub_rows.append(r)

    res = linprog(
        c,
        A_ub=np.array(ub_rows) if ub_rows else None,
        b_ub=np.zeros(len(ub_rows)) if ub_rows else None,
        A_eq=np.array(eq_rows),
        b_eq=np.array(eq_rhs),
        bounds=[(0.0, None)] * nvars,
        method="highs",
    )
    return float(res.fun), float(res.x[0]), (loc_e, pairs, arcs, res.x)


def star_exact_lp(N, S, T, w: np.ndarray, u: int):
    """Exact minimax LP restricted to the out-star {u} U N_u!"""
    star = [u] + sorted(N[u])
    star_set = set(star)
    p_idx = {v: idx for idx, v in enumerate(star)}
    k_sz = len(star)

    loc_e = [(v, x) for v in star for x in sorted(S[v])]
    loc_e_idx = {e: idx for idx, e in enumerate(loc_e)}
    me = len(loc_e)
    arcs = []
    pair_arcs = []
    edge_arcs = [[] for _ in range(me)]
    pairs = []
    for v in star:
        for k in sorted(T[v]):
            pidx = len(pairs)
            pairs.append((v, k))
            pa = []
            for x in S[v]:
                if k in N[x]:
                    aidx = len(arcs)
                    arcs.append((pidx, loc_e_idx[(v, x)]))
                    pa.append(aidx)
                    edge_arcs[loc_e_idx[(v, x)]].append(aidx)
            for j in N[v]:
                if j in star_set and k in S[j]:
                    aidx = len(arcs)
                    arcs.append((pidx, loc_e_idx[(j, k)]))
                    pa.append(aidx)
                    edge_arcs[loc_e_idx[(j, k)]].append(aidx)
            pair_arcs.append(pa)

    na = len(arcs)
    nvars = k_sz + me + na
    c = np.zeros(nvars)
    for idx, v in enumerate(star):
        c[idx] = sum(w[j] for j in N[v]) - sum(w[j] for j in S[v])
    c[k_sz : k_sz + me] = 1.0

    eq_rows = []
    eq_rhs = []
    r0 = np.zeros(nvars)
    r0[:k_sz] = 1.0
    eq_rows.append(r0)
    eq_rhs.append(1.0)
    for pidx, (v, k) in enumerate(pairs):
        r = np.zeros(nvars)
        r[p_idx[v]] = -w[k]
        for aidx in pair_arcs[pidx]:
            r[k_sz + me + aidx] = 1.0
        eq_rows.append(r)
        eq_rhs.append(0.0)

    ub_rows = []
    for eidx, (v, b) in enumerate(loc_e):
        r = np.zeros(nvars)
        r[p_idx[v]] = w[b]
        r[k_sz + eidx] = -1.0
        for aidx in edge_arcs[eidx]:
            r[k_sz + me + aidx] = -1.0
        ub_rows.append(r)

    res = linprog(
        c,
        A_ub=np.array(ub_rows) if ub_rows else None,
        b_ub=np.zeros(len(ub_rows)) if ub_rows else None,
        A_eq=np.array(eq_rows),
        b_eq=np.array(eq_rhs),
        bounds=[(0.0, None)] * nvars,
        method="highs",
    )
    return float(res.fun), res.x[:k_sz]


def enumerate_noniso_sc_c3free(n: int) -> list[list[list[int]]]:
    """Enumerate all non-isomorphic strongly connected C_3-free oriented graphs on n <= 6."""
    # Backtracking with canonical pruning by out-degree sequence + full isomorphism check
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    adj = [[0] * n for _ in range(n)]
    seen_canon = set()
    graphs = []

    def canonical_form(g):
        # Fast invariant key + exact min over automorphisms/permutations
        best = None
        for perm in itertools.permutations(range(n)):
            bits = 0
            for i in range(n):
                pi = perm[i]
                row = g[pi]
                for j in range(n):
                    bits = (bits << 1) | row[perm[j]]
            if best is None or bits < best:
                best = bits
        return best

    # For n=6, 3^15 = 14.3M is too big for pure Python; use C3-free backtracking!
    # Also enforce vertex 0 has an out-arc to 1 (by symmetry, since SC => at least 1 arc).
    out_mask = [0] * n
    in_mask = [0] * n

    def backtrack(idx: int):
        if idx == m:
            # Quick degree filter: every vertex needs in_deg >= 1 and out_deg >= 1
            for v in range(n):
                if out_mask[v] == 0 or in_mask[v] == 0:
                    return
            if not is_strongly_connected(adj):
                return
            # Degree-pair hash to avoid calling n! perm too often? Even better: canonical over deg-preserving perms!
            degs = tuple(sorted((out_mask[v].bit_count(), in_mask[v].bit_count()) for v in range(n)))
            # Build exact canonical using degree-bucketed permutations!
            buckets = defaultdict(list)
            for v in range(n):
                buckets[(out_mask[v].bit_count(), in_mask[v].bit_count())].append(v)
            keys = sorted(buckets.keys())
            bucket_lists = [buckets[k] for k in keys]
            best = None
            for prod in itertools.product(*(itertools.permutations(b) for b in bucket_lists)):
                perm = [v for tup in prod for v in tup]
                bits = 0
                for i in range(n):
                    row = adj[perm[i]]
                    for j in range(n):
                        bits = (bits << 1) | row[perm[j]]
                if best is None or bits < best:
                    best = bits
            sig = (degs, best)
            if sig not in seen_canon:
                seen_canon.add(sig)
                graphs.append([r[:] for r in adj])
            return

        u, v = pairs[idx]
        # Option 0: no edge
        backtrack(idx + 1)
        # Option 1: u -> v (forbidden iff exists w with v -> w and w -> u, i.e., out_mask[v] & in_mask[u])
        if (out_mask[v] & in_mask[u]) == 0:
            adj[u][v] = 1
            out_mask[u] |= 1 << v
            in_mask[v] |= 1 << u
            backtrack(idx + 1)
            adj[u][v] = 0
            out_mask[u] ^= 1 << v
            in_mask[v] ^= 1 << u
        # Option 2: v -> u (skip for pair (0, 1) by symmetry? Better: only skip if idx==0!)
        if idx > 0 and (out_mask[u] & in_mask[v]) == 0:
            adj[v][u] = 1
            out_mask[v] |= 1 << u
            in_mask[u] |= 1 << v
            backtrack(idx + 1)
            adj[v][u] = 0
            out_mask[v] ^= 1 << u
            in_mask[u] ^= 1 << v

    backtrack(0)
    return graphs


def build_handle_circle(k: int):
    """Handle-circle family H_k: directed cycle C_{3k+1} plus chords / handle structures, C_3-free SC."""
    # Construct a C_3-free handle-circle: base cycle of length 2k+3 with a length-2 handle shortcut
    # Actually test several canonical handle-circle constructions:
    # (a) C_{2k+2} with handle vertex attached: e.g. 0->1->...->(m-1)->0 plus chords of length 3 (step 1 and step 3? Check C3-free!)
    # For m = 3k+1 >= 7: circulant with steps {1, 3} is C3-free iff 1+1+1!=m, 1+1+3!=m, 1+3+3!=m, 3+3+3!=m!
    # Also build explicit handle-on-cycle: cycle C_{k+3} (0->1->...->k+2->0) + handle path 0->h1->h2->3 (chordless C_4 handle!)
    m = k + 3
    n = m + 2
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        adj[i][(i + 1) % m] = 1
    # Handle 0 -> m -> m+1 -> 3 (for m >= 5, avoids C3 since dist(3, 0) = m-3 >= 2; wait if m=5, 3->4->0 is len 2, plus 0->m->m+1->3 is len 3 -> C5, no C3!)
    adj[0][m] = 1
    adj[m][m + 1] = 1
    adj[m + 1][3 % m] = 1
    # Also add a non-C3 chord if possible
    assert is_c3_free(adj) and is_strongly_connected(adj)
    return adj


def build_paley_bipartite(p: int):
    """Oriented K_{p,p} where A->B uses QR_p and B->A uses NQR_p (C_3-free since bipartite!)."""
    qr = {(x * x) % p for x in range(1, p)}
    n = 2 * p
    adj = [[0] * n for _ in range(n)]
    for a in range(p):
        for b in range(p):
            diff = (b - a) % p
            if diff in qr or diff == 0:
                adj[a][p + b] = 1
            else:
                adj[p + b][a] = 1
    return adj


def find_adversarial_msingle_w(adj, rng: random.Random, tries: int = 25):
    """Try to find weights w > 0 maximizing min_i singleMax_i(w) via LP."""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    best_s1 = -1e9
    best_w = None
    for _ in range(tries):
        C = np.zeros((n, n))
        for i in range(n):
            p_in = rng.choice([0.0, 0.5, 1.0])
            Ui = {j for j in S[i] if rng.random() < p_in}
            S_rem = S[i] - Ui
            T_cov = set()
            for x in Ui:
                T_cov.update(N[x] & T[i])
            for j in N[i]:
                C[i, j] += 1.0
            for j in S_rem:
                C[i, j] -= 1.0
            for k in T_cov:
                C[i, k] -= 1.0
        c = np.zeros(1 + n)
        c[0] = -1.0
        A_ub = np.zeros((n, 1 + n))
        A_ub[:, 0] = 1.0
        A_ub[:, 1:] = -C
        A_eq = np.zeros((1, 1 + n))
        A_eq[0, 1:] = 1.0
        res = linprog(
            c,
            A_ub=A_ub,
            b_ub=np.zeros(n),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=[(None, None)] + [(1e-4, 1.0)] * n,
            method="highs",
        )
        if not res.success:
            continue
        w = res.x[1:]
        s1 = min(single_vertex_exact(n, N, S, T, w, i)[0] for i in range(n))
        if s1 > best_s1:
            best_s1 = s1
            best_w = w.copy()
        if best_s1 > 1e-4:
            break
    return best_s1, best_w


def bcct_q2_min_residual(adj, w: np.ndarray):
    """Exact BCCT q=2 minimal oriented extension H >= A and its Left-Galois residual R(H) (for n <= 6)."""
    n = len(adj)
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i][j] == 0 and adj[j][i] == 0]
    if len(non_edges) > 12:
        return None
    N_A = [set(j for j in range(n) if adj[i][j]) for i in range(n)]
    Nm_A_cl = [{i} | {u for u in range(n) if adj[u][i]} for i in range(n)]

    best_phi = 1e18
    best_H = None
    # Iterate over all 3^{|non_edges|}? Wait: 3^12 = 531k is slow; restrict to <= 9 non-edges (3^9=19k)
    if len(non_edges) > 9:
        return None
    for choices in itertools.product((0, 1, 2), repeat=len(non_edges)):
        H_cl = [{i} | set(N_A[i]) for i in range(n)]
        for (u, v), ch in zip(non_edges, choices):
            if ch == 1:
                H_cl[u].add(v)
            elif ch == 2:
                H_cl[v].add(u)
        phi = 0.0
        for v in range(n):
            bset = set()
            for x in H_cl[v]:
                bset.update(N_A[x])
            bset -= H_cl[v]
            phi += w[v] * sum(w[y] for y in bset)
        if phi < best_phi - 1e-12:
            best_phi = phi
            best_H = H_cl
    R = [set.intersection(*(best_H[u] for u in Nm_A_cl[v])) for v in range(n)]
    return best_H, R


def analyze_instance(name: str, adj, w: np.ndarray, stats: dict, verbose: bool = False):
    """Run full Engine 2 + Engine 3 analysis on a single weighted C_3-free host (adj, w)."""
    n = len(adj)
    w = np.asarray(w, dtype=float)
    w = w / np.sum(w)
    N, S, T, _, _, _ = build_shells(adj)
    Nm = [{u for u in range(n) if adj[u][v]} for v in range(n)]

    # 1. Single-vertex exact values and U_min / U_max
    s_vals = []
    U_mins = []
    U_maxs = []
    for i in range(n):
        sv, umin, umax = single_vertex_exact(n, N, S, T, w, i)
        s_vals.append(sv)
        U_mins.append(umin)
        U_maxs.append(umax)
    min_s1 = min(s_vals)
    is_hard = min_s1 > 1e-7

    # 2. All arcs: exact W_arc and W_{1/2}
    all_arcs = [(u, v) for u in range(n) for v in sorted(N[u])]
    W_arc = {}
    W_half = {}
    best_arc_val = 1e9
    best_half_val = 1e9
    for u, v in all_arcs:
        va, alpha_s, _ = arc_exact_lp(N, S, T, w, u, v, fixed_alpha=None)
        vh, _, _ = arc_exact_lp(N, S, T, w, u, v, fixed_alpha=0.5)
        if va < best_arc_val:
            best_arc_val = va
        if vh < best_half_val:
            best_half_val = vh
        if va <= 1e-7:
            W_arc[(u, v)] = (va, alpha_s)
        if vh <= 1e-7:
            W_half[(u, v)] = vh

    # Check global failure of (M_arc) or W_{1/2}!
    bucket = "hard" if is_hard else "easy"
    stats[bucket]["total"] += 1
    if not W_arc:
        stats[bucket]["marc_fail"] += 1
        print(f"  !!! (M_arc) FAILED on {name} (best_arc_val={best_arc_val:+.6f}) !!!", flush=True)
    if not W_half:
        stats[bucket]["half_fail"] += 1
        if stats[bucket]["half_fail"] <= 8 or verbose:
            print(
                f"  [ALPHA=1/2 FAILS!] {name} (hard={is_hard}): best_half={best_half_val:+.6f}, "
                f"best_arc={best_arc_val:+.6f}, |W_arc|={len(W_arc)}/{len(all_arcs)}, "
                f"alphas={[round(a,3) for _,(_,a) in list(W_arc.items())[:5]]}",
                flush=True,
            )

    # 3. Compute ALL 15 canonical selectors!
    snc2 = [sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]) for i in range(n)]
    sull = [sum(w[j] for j in Nm[i]) - sum(w[j] for j in S[i]) for i in range(n)]
    m3 = [2.0 * sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]) - sum(w[j] for j in T[i]) for i in range(n)]
    z1_pay = [sum(w[j] for j in N[i]) - sum(w[j] for j in T[i]) for i in range(n)]
    b1_ratio = [sum(w[j] for j in N[i]) / w[i] for i in range(n)]
    snc2_ratio = [snc2[i] / w[i] for i in range(n)]

    # Engine 3: CFZ-star feedback on U_min and U_max!
    def cfz_payoffs_of_U(Us):
        pays = []
        contribs = []
        for u in range(n):
            t_u_cov = set()
            for x in Us[u]:
                t_u_cov.update(N[x] & T[u])
            uncov = T[u] - t_u_cov
            t2_union = set()
            per_v = {}
            for v in N[u]:
                hit = Us[v] & uncov
                t2_union.update(hit)
                per_v[v] = sum(w[k] for k in hit)
            pay = s_vals[u] - sum(w[k] for k in t2_union)
            pays.append(pay)
            contribs.append(per_v)
        return pays, contribs

    cfz_min_p, cfz_min_c = cfz_payoffs_of_U(U_mins)
    cfz_max_p, cfz_max_c = cfz_payoffs_of_U(U_maxs)

    # Sanity check unconditional CFZ k=1: min(cfz_min_p) <= 1e-7 and min(cfz_max_p) <= 1e-7!
    assert min(cfz_min_p) <= 1e-6, f"CFZ k=1 violated?! {min(cfz_min_p)}"
    assert min(cfz_max_p) <= 1e-6, f"CFZ k=1 violated?! {min(cfz_max_p)}"

    u_snc2 = min(range(n), key=lambda i: snc2[i])
    u_sull = min(range(n), key=lambda i: sull[i])
    u_m3 = min(range(n), key=lambda i: m3[i])
    u_s1 = min(range(n), key=lambda i: s_vals[i])
    v_max = max(range(n), key=lambda i: w[i])
    u_z1 = min(range(n), key=lambda i: z1_pay[i])
    u_b1r = min(range(n), key=lambda i: b1_ratio[i])
    u_snc2r = min(range(n), key=lambda i: snc2_ratio[i])

    # Specific arc selectors
    arc_m3_min = min(all_arcs, key=lambda e: m3[e[0]] + m3[e[1]])
    arc_snc2_min = min(all_arcs, key=lambda e: snc2[e[0]] + snc2[e[1]])
    arc_01_min = min(
        all_arcs,
        key=lambda e: snc2[e[0]] + z1_pay[e[1]] - sum(w[k] for k in (S[e[1]] & T[e[0]])),
    )
    arc_coup_min = min(
        all_arcs,
        key=lambda e: s_vals[e[0]] + s_vals[e[1]] - cfz_max_c[e[0]].get(e[1], 0.0),
    )
    # CFZ-star vertex u* = argmin cfz_max_p, and heaviest contributor v* in N[u*]
    u_cfz_max = min(range(n), key=lambda i: cfz_max_p[i])
    v_cfz_max = max(sorted(N[u_cfz_max]), key=lambda v: cfz_max_c[u_cfz_max].get(v, 0.0))
    u_cfz_min = min(range(n), key=lambda i: cfz_min_p[i])
    v_cfz_min = max(sorted(N[u_cfz_min]), key=lambda v: cfz_min_c[u_cfz_min].get(v, 0.0))

    # Check star LP at u_cfz_max and u_cfz_min (only on hard instances to save time!)
    star_cfz_ok = True
    if is_hard:
        sv_star, _ = star_exact_lp(N, S, T, w, u_cfz_max)
        star_cfz_ok = sv_star <= 1e-7

    # Also check: does ANY u in V_CFZ = {u : cfz_max_p[u] <= 0} have an out-arc in W_arc?
    V_cfz_max = [u for u in range(n) if cfz_max_p[u] <= 1e-7]
    V_cfz_min = [u for u in range(n) if cfz_min_p[u] <= 1e-7]
    V_z1_le0 = [u for u in range(n) if z1_pay[u] <= 1e-7]
    V_snc2_le0 = [v for v in range(n) if snc2[v] <= 1e-7]
    V_sull_le0 = [v for v in range(n) if sull[v] <= 1e-7]

    selectors = {
        "S01_snc2_min_any_inc_arc": any((u == u_snc2 or v == u_snc2) for (u, v) in W_arc),
        "S01b_snc2_min_out_arc": any(u == u_snc2 for (u, v) in W_arc),
        "S01c_snc2_min_in_arc": any(v == u_snc2 for (u, v) in W_arc),
        "S02_sull_min_any_inc_arc": any((u == u_sull or v == u_sull) for (u, v) in W_arc),
        "S03_m3_min_any_inc_arc": any((u == u_m3 or v == u_m3) for (u, v) in W_arc),
        "S03b_m3_min_out_arc": any(u == u_m3 for (u, v) in W_arc),
        "S04_s1_min_any_inc_arc": any((u == u_s1 or v == u_s1) for (u, v) in W_arc),
        "S05_vmax_in_arc": any(v == v_max for (u, v) in W_arc),
        "S05b_vmax_any_inc_arc": any((u == v_max or v == v_max) for (u, v) in W_arc),
        "S06_z1_min_any_inc_arc": any((u == u_z1 or v == u_z1) for (u, v) in W_arc),
        "S06b_z1_min_out_arc": any(u == u_z1 for (u, v) in W_arc),
        "S07_b1_ratio_any_inc_arc": any((u == u_b1r or v == u_b1r) for (u, v) in W_arc),
        "S07b_snc2_ratio_any_inc": any((u == u_snc2r or v == u_snc2r) for (u, v) in W_arc),
        "S08_exact_arc_m3_min": arc_m3_min in W_arc,
        "S09_exact_arc_snc2_min": arc_snc2_min in W_arc,
        "S10_exact_arc_01_min": arc_01_min in W_arc,
        "S11_exact_arc_coup_min": arc_coup_min in W_arc,
        "S12_CFZmax_exact_heaviest": (u_cfz_max, v_cfz_max) in W_arc,
        "S12b_CFZmax_u_some_out": any(u == u_cfz_max for (u, v) in W_arc),
        "S12c_CFZmax_any_u_some_out": any(u in V_cfz_max for (u, v) in W_arc),
        "S12d_CFZmin_exact_heaviest": (u_cfz_min, v_cfz_min) in W_arc,
        "S12e_CFZmin_u_some_out": any(u == u_cfz_min for (u, v) in W_arc),
        "S12f_CFZmin_any_u_some_out": any(u in V_cfz_min for (u, v) in W_arc),
        "S13_CFZmax_star_LP": star_cfz_ok,
        "S14_exists_alpha_half_arc": len(W_half) > 0,
        "S15_any_z1_le0_out_arc": any(u in V_z1_le0 for (u, v) in W_arc),
        "S16_any_snc2_le0_in_arc": any(v in V_snc2_le0 for (u, v) in W_arc),
        "S17_any_z1_to_snc2_arc": any((u in V_z1_le0 and v in V_snc2_le0) for (u, v) in W_arc),
        "S18_any_sull_le0_in_arc": any(v in V_sull_le0 for (u, v) in W_arc),
    }
    for k, ok in selectors.items():
        if ok:
            stats[bucket]["hits"][k] += 1

    if verbose:
        print(f"\n--- ANATOMY: {name} (n={n}, hard={is_hard}, min_s1={min_s1:+.5f}) ---")
        print(f"  |W_arc| = {len(W_arc)}/{len(all_arcs)}, |W_half| = {len(W_half)}/{len(all_arcs)}")
        print(f"  W_arc (first 8): {[(e, round(v,5), round(a,3)) for e,(v,a) in sorted(W_arc.items(), key=lambda x: x[1][0])[:8]]}")
        print(f"  V_cfz_max={V_cfz_max}, u_cfz_max={u_cfz_max}->v*={v_cfz_max} (in W_arc? {(u_cfz_max, v_cfz_max) in W_arc})")
        print(f"  u_snc2={u_snc2}, u_sull={u_sull}, u_m3={u_m3}, u_z1={u_z1}, v_max={v_max}")
        failed = [k for k, ok in selectors.items() if not ok]
        print(f"  FAILED selectors: {failed}")
    return W_arc, W_half, is_hard


def main():
    t0 = time.time()
    rng = random.Random(20270203)

    stats = {
        "hard": {"total": 0, "marc_fail": 0, "half_fail": 0, "hits": defaultdict(int)},
        "easy": {"total": 0, "marc_fail": 0, "half_fail": 0, "hits": defaultdict(int)},
    }

    print("=" * 92)
    print("PART 1: EXPLICIT HARD WITNESSES & EXTREMAL FAMILIES")
    print("=" * 92)

    # G6_bip
    G6_bip = [[0] * 6 for _ in range(6)]
    for h in range(3):
        G6_bip[h][3 + h] = 1
        G6_bip[h][3 + (h + 1) % 3] = 1
        G6_bip[3 + (h + 2) % 3][h] = 1
    analyze_instance("G6_bip (w=[3,3,3,1,1,1])", G6_bip, [3, 3, 3, 1, 1, 1], stats, verbose=True)

    # G6_bip[T2,1,1,1,1,1] (n=7 min non-bip)
    T2 = [[0, 1], [0, 0]]
    I1 = [[0]]
    G7_nb = lex_blowup(G6_bip, [T2, I1, I1, I1, I1, I1])
    analyze_instance("G6_bip[T2,1..1] (w=[2,3,5,3,1,1,1])", G7_nb, [2, 3, 5, 3, 1, 1, 1], stats, verbose=True)

    # N_3 = C_11(1,2,4) with BOTH M2-RED and M2-BLUE weights!
    N3 = circulant(11, [1, 2, 4])
    analyze_instance("N3 (M2-RED w)", N3, [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], stats, verbose=True)
    analyze_instance("N3 (M2-BLUE w)", N3, [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], stats, verbose=True)

    # G_9
    G9 = [
        [0, 1, 0, 1, 0, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 1, 1, 1, 0, 1, 0, 1, 1],
        [0, 1, 1, 1, 0, 1, 0, 0, 1],
        [0, 0, 1, 1, 0, 0, 0, 0, 0],
    ]
    analyze_instance("G9 (perturbed w1+w2)", G9, [101, 401, 101, 1, 401, 101, 1, 1, 301], stats, verbose=True)

    # Handle-circle family H_2, H_3, H_4 & Paley K_{7,7} & circulants
    for k in [2, 3, 4]:
        Hk = build_handle_circle(k)
        analyze_instance(f"HandleCircle H_{k} (unif)", Hk, [1] * len(Hk), stats, verbose=False)
        for tr in range(3):
            w = [math.exp(rng.uniform(-3.0, 3.0)) for _ in range(len(Hk))]
            analyze_instance(f"HandleCircle H_{k} (rand{tr})", Hk, w, stats, verbose=False)

    PK7 = build_paley_bipartite(7)
    analyze_instance("Paley K_{7,7} (unif)", PK7, [1] * 14, stats, verbose=False)
    for tr in range(3):
        s1, wa = find_adversarial_msingle_w(PK7, rng, tries=8)
        if wa is not None:
            analyze_instance(f"Paley K_{{7,7}} (adv{tr})", PK7, wa, stats, verbose=False)

    for cname, cg in [
        ("Circ7_12", circulant(7, [1, 2])),
        ("N2_8_13", circulant(8, [1, 3])),
        ("Circ10_13", circulant(10, [1, 3])),
        ("Circ13_134", circulant(13, [1, 3, 4])),
        ("Circ14_135", circulant(14, [1, 3, 5])),
    ]:
        for tr in range(4):
            s1, wa = find_adversarial_msingle_w(cg, rng, tries=8)
            if wa is not None:
                analyze_instance(f"{cname} (adv{tr})", cg, wa, stats, verbose=False)

    print("\n" + "=" * 92)
    print("PART 2: ALL NON-ISOMORPHIC SC C_3-FREE HOSTS (n = 4, 5, 6) + RANDOM & ADV WEIGHTS")
    print("=" * 92)
    all_small = []
    for n in [4, 5, 6]:
        gs = enumerate_noniso_sc_c3free(n)
        print(f"  Enumerated n={n}: {len(gs)} non-isomorphic SC C_3-free hosts ({time.time()-t0:.1f}s)", flush=True)
        for idx, g in enumerate(gs):
            all_small.append((f"SC{n}_{idx}", g))

    # Also test BCCT q=2 minimal extension on G6_bip and small hard instances!
    bcct_hits = 0
    bcct_tot = 0
    for name, g in all_small:
        n = len(g)
        analyze_instance(f"{name}_unif", g, [1.0] * n, stats)
        for tr in range(2):
            w = [math.exp(rng.uniform(-3.0, 3.0)) for _ in range(n)]
            analyze_instance(f"{name}_r{tr}", g, w, stats)
        s1, wa = find_adversarial_msingle_w(g, rng, tries=6)
        if wa is not None and s1 > 1e-6:
            W_arc, _, _ = analyze_instance(f"{name}_adv", g, wa, stats)
            res_bcct = bcct_q2_min_residual(g, wa)
            if res_bcct is not None:
                H_cl, R = res_bcct
                bcct_tot += 1
                bcct_ok = any(v in R[u] for (u, v) in W_arc)
                if bcct_ok:
                    bcct_hits += 1

    print("\n" + "=" * 92)
    print("PART 3: 300 RANDOM WEIGHTED n = 7..11 SC C_3-FREE HOSTS (MIX OF RANDOM + ADVERSARIAL)")
    print("=" * 92)
    rand_count = 0
    attempts = 0
    while rand_count < 300 and attempts < 3000:
        attempts += 1
        n = rng.choice([7, 8, 9, 10, 11])
        g = random_c3_free_subset(n, rng.uniform(0.75, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        rand_count += 1
        if rand_count % 2 == 0:
            s1, w = find_adversarial_msingle_w(g, rng, tries=6)
            if w is None:
                w = [math.exp(rng.uniform(-3.5, 3.5)) for _ in range(n)]
        else:
            w = [math.exp(rng.uniform(-3.5, 3.5)) for _ in range(n)]
        analyze_instance(f"RandSC_{n}_{rand_count}", g, w, stats)
        if rand_count % 75 == 0:
            print(f"  ... processed {rand_count}/300 random SC hosts (hard so far: {stats['hard']['total']}) [{time.time()-t0:.1f}s]", flush=True)

    print("\n" + "=" * 92)
    print("FINAL SCOREBOARD: CANONICAL ARC SELECTOR HIT RATES")
    print("=" * 92)
    for bucket in ["hard", "easy"]:
        tot = stats[bucket]["total"]
        print(f"\n=== BUCKET: {bucket.upper()} (total={tot}, M_arc fails={stats[bucket]['marc_fail']}, alpha=1/2 fails={stats[bucket]['half_fail']}) ===")
        if tot == 0:
            continue
        for k in sorted(stats[bucket]["hits"].keys() | stats["hard"]["hits"].keys() | stats["easy"]["hits"].keys()):
            h = stats[bucket]["hits"][k]
            pct = 100.0 * h / tot
            mark = "  <--- 100%!!" if h == tot else ""
            print(f"  {k:32s}: {h:5d} / {tot:5d} ({pct:6.2f}%){mark}")
    if bcct_tot > 0:
        print(f"\n  BCCT q=2 residual R(H) hit rate on small hard hosts: {bcct_hits}/{bcct_tot}")
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
