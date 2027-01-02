#!/usr/bin/env python3
"""M2-BLUE: Exact Rational Dual (p*, f*, u*) Certificate Table (26+ C_3-free instances),
Minimum Dual-Support Analyzer, and Tournament RespectsCuts vs Universal Coupled CFZ Comparison!
"""

from __future__ import annotations

import itertools
import math
import random
import time
from fractions import Fraction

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
from m2_blue_probe1 import min_single_max, solve_dual_detailed
from m2_blue_probe2 import eval_fixed_p_max_z
from m2_blue_univ_hunter import solve_univ_dual_p


def exact_rational_dual_cert(adj, w_frac: list[Fraction]):
    """Find an EXACT Fraction dual certificate (p, f, u) with:
      - p_i >= 0, sum p_i = 1
      - f_{ik, e} >= 0, sum_{e in Gamma_{ik}} f_{ik, e} = p_i * w_k
      - u_e = max(0, p_a * w_b - sum_{(i,k): e in Gamma_{ik}} f_{ik, e})
      - dual_obj = sum_i p_i (w(N_i) - w(S_i)) + sum_e u_e <= 0 !
    Returns (dual_obj_frac, p_frac, f1_frac, f2_frac, u_tot_frac, supp_info) verified in EXACT arithmetic!
    """
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    w_arr = np.array([float(x) for x in w_frac])

    da = solve_dual_detailed(adj, w_arr, "all")
    assert da is not None

    # Snap p to exact Fractions (trying small denominators first!)
    def try_cert_from_p(p_f: list[Fraction]):
        # Given exact p_f, solve exact flow LP for f (floating point) then snap f proportionally!
        # Wait: even simpler! Solve flow LP with p FIXED to p_f, then snap f_ik proportionally so
        # sum_{e in Gamma_{ik}} f_{ik, e} == p_f[i] * w_frac[k] EXACTLY!
        arcs = []
        pair_to_arcs = [[] for _ in range(len(T_pairs))]
        edge_to_arcs = [[] for _ in range(m)]
        for pidx, (i, k) in enumerate(T_pairs):
            if p_f[i] == 0:
                continue
            for e in Gamma[(i, k)]:
                a, b = S_edges[e]
                atype = 1 if a == i else 2
                aidx = len(arcs)
                arcs.append((pidx, e, atype))
                pair_to_arcs[pidx].append(aidx)
                edge_to_arcs[e].append(aidx)
        na = len(arcs)
        nv = m + na
        if nv == 0:
            obj = sum((p_f[i] * (sum((w_frac[j] for j in N[i]), Fraction(0)) - sum((w_frac[j] for j in S[i]), Fraction(0))) for i in range(n)), Fraction(0))
            return obj, Fraction(0), Fraction(0), Fraction(0)

        p_fl = np.array([float(x) for x in p_f])
        c = np.zeros(nv)
        c[:m] = 1.0
        eq_rows = []
        eq_rhs = []
        for pidx, (i, k) in enumerate(T_pairs):
            if p_f[i] == 0:
                continue
            r = np.zeros(nv)
            for aidx in pair_to_arcs[pidx]:
                r[m + aidx] = 1.0
            eq_rows.append(r)
            eq_rhs.append(float(p_f[i] * w_frac[k]))
        ub_rows = []
        ub_rhs = []
        for e, (a, b) in enumerate(S_edges):
            r = np.zeros(nv)
            r[e] = -1.0
            for aidx in edge_to_arcs[e]:
                r[m + aidx] = -1.0
            ub_rows.append(r)
            ub_rhs.append(-float(p_f[a] * w_frac[b]))

        res = linprog(c, A_ub=np.array(ub_rows) if ub_rows else None,
                      b_ub=np.array(ub_rhs) if ub_rhs else None,
                      A_eq=np.array(eq_rows) if eq_rows else None,
                      b_eq=np.array(eq_rhs) if eq_rhs else None,
                      bounds=[(0.0, None)] * nv, method="highs")
        if not res.success:
            return None
        f_fl = res.x[m:]

        # Snap f_fl to exact Fractions with EXACT row sum = p_f[i] * w_frac[k]
        for max_den in [60, 1000, 100000, 10**9]:
            f_frac = [Fraction(0)] * na
            for pidx, (i, k) in enumerate(T_pairs):
                if p_f[i] == 0:
                    continue
                target = p_f[i] * w_frac[k]
                aidxs = pair_to_arcs[pidx]
                # Snap all except largest nonzero arc, set last to remainder!
                vals = [max(0.0, float(f_fl[a])) for a in aidxs]
                lead = max(range(len(aidxs)), key=lambda idx: vals[idx])
                rem = target
                for idx, a in enumerate(aidxs):
                    if idx == lead:
                        continue
                    frac_v = Fraction(vals[idx]).limit_denominator(max_den)
                    if frac_v > rem:
                        frac_v = rem
                    f_frac[a] = frac_v
                    rem -= frac_v
                f_frac[aidxs[lead]] = rem
                assert all(f_frac[a] >= 0 for a in aidxs)
                assert sum((f_frac[a] for a in aidxs), Fraction(0)) == target

            # Compute exact dual objective!
            base = sum((p_f[i] * (sum((w_frac[j] for j in N[i]), Fraction(0)) - sum((w_frac[j] for j in S[i]), Fraction(0))) for i in range(n)), Fraction(0))
            u_tot = Fraction(0)
            for e, (a, b) in enumerate(S_edges):
                inflow = sum((f_frac[aidx] for aidx in edge_to_arcs[e]), Fraction(0))
                rem_u = p_f[a] * w_frac[b] - inflow
                if rem_u > 0:
                    u_tot += rem_u
            obj = base + u_tot
            if obj <= 0:
                f1 = sum((f_frac[a] for a in range(na) if arcs[a][2] == 1), Fraction(0))
                f2 = sum((f_frac[a] for a in range(na) if arcs[a][2] == 2), Fraction(0))
                return obj, f1, f2, u_tot
        return None

    # Try snapping p with increasing denominators
    p_fl = da["p"]
    for den in [12, 60, 360, 5040, 100000, 10**8]:
        nz = [i for i in range(n) if p_fl[i] > 1e-8]
        lead = max(nz, key=lambda i: p_fl[i])
        p_f = [Fraction(0)] * n
        rem = Fraction(1)
        ok = True
        for i in nz:
            if i == lead:
                continue
            v = Fraction(float(p_fl[i])).limit_denominator(den)
            if v < 0 or v > rem:
                ok = False
                break
            p_f[i] = v
            rem -= v
        if not ok or rem < 0:
            continue
        p_f[lead] = rem
        assert sum(p_f, Fraction(0)) == 1
        out = try_cert_from_p(p_f)
        if out is not None:
            obj, f1, f2, u_tot = out
            supp = [(i, p_f[i]) for i in range(n) if p_f[i] > 0]
            return obj, p_f, f1, f2, u_tot, supp
    raise RuntimeError("Failed to find exact rational dual certificate!")


def find_min_support_size(adj, w: np.ndarray, max_k: int = 3):
    """Find minimum support size k <= max_k of a probability distribution p beating all z."""
    n = len(adj)
    # k = 1: check min_single_max
    N, S, T, _, _, _ = build_shells(adj)
    ms, vals = min_single_max(n, N, S, T, w)
    if ms <= 1e-7:
        best_i = int(np.argmin(vals))
        return 1, [best_i], ms
    # k = 2: test every pair (u, v) with an arc u -> v (since independent sets can't beat min_single_max!)
    if max_k >= 2:
        for u in range(n):
            for v in range(n):
                if u == v or (adj[u][v] == 0 and adj[v][u] == 0):
                    continue
                if u > v:
                    continue
                # Optimize p_u in [0, 1], p_v = 1 - p_u via restricted dual LP!
                # Quick grid + ternary search over alpha in [0, 1]
                best_pair = 1e9
                for a in [0.05, 0.15, 0.25, 0.35, 0.5, 0.65, 0.75, 0.85, 0.95]:
                    p = np.zeros(n)
                    p[u] = a
                    p[v] = 1.0 - a
                    val = eval_fixed_p_max_z(adj, w, p)
                    if val < best_pair:
                        best_pair = val
                    if val <= 1e-7:
                        return 2, [u, v], val
    return None, None, None


def main():
    t0 = time.time()
    rng = random.Random(20270114)

    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    t2 = [[0, 1], [0, 0]]
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1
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

    def norm_frac(ints):
        s = sum(ints)
        return [Fraction(x, s) for x in ints]

    cases = [
        ("C4_unit", c4, norm_frac([1, 1, 1, 1])),
        ("C4_asym", c4, norm_frac([1, 2, 4, 8])),
        ("C5_asym", c5, norm_frac([1, 2, 3, 5, 7])),
        ("Circ7_unit", c7, norm_frac([1] * 7)),
        ("Circ7_asym", c7, norm_frac([1, 3, 2, 5, 1, 4, 2])),
        ("N2_unit", n2, norm_frac([1] * 8)),
        ("N2_asym", n2, norm_frac([1, 2, 3, 1, 4, 2, 5, 2])),
        ("N3_unit", n3, norm_frac([1] * 11)),
        ("N3_t1fail", n3, norm_frac([46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85])),
        ("C4[T2]_unit", lex_blowup(c4, [t2, t2, t2, t2]), norm_frac([1] * 8)),
        ("C4[T2]_asym", lex_blowup(c4, [t2, t2, t2, t2]), norm_frac([1, 3, 2, 4, 1, 5, 2, 3])),
        ("Obs6_unit", g6_obs, norm_frac([1] * 6)),
        ("Obs6_asym", g6_obs, norm_frac([3, 1, 4, 2, 1, 5])),
        ("G9_t2fail", G9, norm_frac([101, 401, 1, 101, 501, 101, 1, 1, 201])),
    ]
    for k in range(14):
        n = rng.choice([6, 7, 8, 9, 10, 11, 12])
        g = random_c3_free_subset(n, rng.uniform(0.8, 1.0), rng)
        while not is_strongly_connected(g):
            g = random_c3_free_subset(n, rng.uniform(0.8, 1.0), rng)
        w_ints = [rng.randint(1, 20) for _ in range(n)]
        cases.append((f"randSC_n{n}_{k:02d}", g, norm_frac(w_ints)))

    print("=" * 100, flush=True)
    print(f"EXACT RATIONAL (Fraction) DUAL CERTIFICATES ON {len(cases)} DIVERSE C_3-FREE DIGRAPHS", flush=True)
    print("=" * 100, flush=True)
    print(f"  {'Case':16s} | {'n':>2s} | {'Exact dual <= 0':>18s} | {'f1':>8s} | {'f2':>8s} | {'u_tot':>8s} | {'supp(p*) (exact Fraction)'}", flush=True)
    for name, g, wf in cases:
        obj, pf, f1, f2, ut, supp = exact_rational_dual_cert(g, wf)
        assert obj <= 0
        supp_str = ", ".join(f"{i}:{v}" for i, v in supp)
        # Check if arc exists inside supp when |supp| >= 2
        arcs_in = sum(1 for i, _ in supp for j, _ in supp if g[i][j])
        print(f"  {name:16s} | {len(g):2d} | {float(obj):+10.5f} (<=0!) | {float(f1):8.4f} | {float(f2):8.4f} | {float(ut):8.4f} | [{len(supp)}v, {arcs_in}a] {supp_str[:40]}", flush=True)

    print("\n" + "=" * 100, flush=True)
    print("PART 2: MINIMUM SUPPORT SIZE CHECK ON N3_t1fail & G9 & OBSTRUCTION6 RESPECTSCUTS COMPARISON", flush=True)
    print("=" * 100, flush=True)
    w_n3 = np.array([46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], float)
    w_n3 /= w_n3.sum()
    k_n3, s_n3, v_n3 = find_min_support_size(n3, w_n3)
    print(f"  N3_t1fail: min support size = {k_n3}, support = {s_n3}, val = {v_n3:+.6f}, arc_in_supp = {n3[s_n3[0]][s_n3[1]] or n3[s_n3[1]][s_n3[0]]}", flush=True)

    # Check RespectsCuts(obs6, w_obs6, p) vs Universal Coupled CFZ(obs6^op, w_obs6, p)!
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    obs6_op = obs6.T.copy()
    w_obs6 = np.array([14, 9, 4, 3, 11, 4], float) / 45.0

    # Check if EVERY RespectsCuts cut (U -> H in obs6 with w(L(U,H)) < w(U)) holds for p_univ of obs6^op!
    tv, p_univ_op, _ = solve_univ_dual_p(obs6_op, w_obs6, force_A_le_B=False)
    tv2, p_univ, _ = solve_univ_dual_p(obs6, w_obs6, force_A_le_B=False)
    print(f"  obs6^op p_univ = {np.round(p_univ_op, 4)} (mu={tv:+.6f})")
    print(f"  obs6    p_univ = {np.round(p_univ, 4)} (mu={tv2:+.6f})")

    def check_respects_cuts(T_mat, w_vec, p_vec):
        n = T_mat.shape[0]
        viols = 0
        max_viol = -1e9
        for maskU in range(1, 1 << n):
            U = [i for i in range(n) if (maskU >> i) & 1]
            for maskH in range(1, 1 << n):
                if maskU & maskH:
                    continue
                H = [i for i in range(n) if (maskH >> i) & 1]
                if not all(T_mat[u, h] == 1 for u in U for h in H):
                    continue
                # returnLink(U, H) = {v : exists h in H, h->v and exists u in U, v->u}
                L = [v for v in range(n) if any(T_mat[h, v] == 1 for h in H) and any(T_mat[v, u] == 1 for u in U)]
                if sum(w_vec[v] for v in L) < sum(w_vec[u] for u in U) - 1e-9:
                    diff = sum(p_vec[h] for h in H) - sum(p_vec[v] for v in L)
                    if diff > max_viol:
                        max_viol = diff
                    if diff > 1e-7:
                        viols += 1
        return viols, max_viol

    v1, mv1 = check_respects_cuts(obs6 - np.eye(6, dtype=int), w_obs6, p_univ_op)
    v2, mv2 = check_respects_cuts(obs6 - np.eye(6, dtype=int), w_obs6, p_univ)
    print(f"  Does p_univ(obs6^op) satisfy RespectsCuts(obs6, w_obs6)? viols={v1}, max_diff={mv1:+.6f}", flush=True)
    print(f"  Does p_univ(obs6)    satisfy RespectsCuts(obs6, w_obs6)? viols={v2}, max_diff={mv2:+.6f}", flush=True)
    print(f"Done in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
