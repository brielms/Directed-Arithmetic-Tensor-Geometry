#!/usr/bin/env python3
"""W2-A-BLUE: Stress-test the 100%-surviving (M_arc) selectors & alpha=1/2 duality
across 100+ genuinely HARD ((M_single)-FAILING!) weighted C_3-free digraphs!

Also checks:
  - Does alpha = 1/2 EVER fail while variable alpha succeeds?
  - Does S12c (CFZ_max u -> some v), S12 (CFZ_max u* -> heaviest v*), S13 (star LP at u*),
    S15 (some u with w(N_u)<=w(T_u) has out-arc in W_arc),
    S16 (some v with w(N_v)<=w(S_v) has in-arc in W_arc),
    S17 (some arc u->v with w(N_u)<=w(T_u) AND w(N_v)<=w(S_v) in W_arc)
    hold 100% on hard instances, or which ones break?
  - Inspects the EXACT dual flow structure on winning arcs!
"""

from __future__ import annotations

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
from w2_a_blue_marc_anatomy import (
    arc_exact_lp,
    build_paley_bipartite,
    single_vertex_exact,
    star_exact_lp,
)


def find_many_msingle_weights(adj, rng: random.Random, target: int = 8, max_tries: int = 60):
    """Find multiple distinct weight vectors w > 0 where min_i singleMax_i(w) > 0."""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    found = []
    for tr in range(max_tries):
        if len(found) >= target:
            break
        C = np.zeros((n, n))
        for i in range(n):
            p_in = rng.choice([0.0, 0.0, 0.3, 0.5, 0.7, 1.0, 1.0])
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
        # Add tiny random noise to objective to diversify weight vectors
        c = np.zeros(1 + n)
        c[0] = -1.0
        for i in range(n):
            c[1 + i] = rng.uniform(-1e-3, 1e-3)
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
            bounds=[(None, None)] + [(1e-5, 1.0)] * n,
            method="highs",
        )
        if not res.success:
            continue
        w = res.x[1:]
        s1 = min(single_vertex_exact(n, N, S, T, w, i)[0] for i in range(n))
        if s1 > 1e-5:
            # Check distinctness
            if all(np.linalg.norm(w - prev) > 0.03 for prev in found):
                found.append(w.copy())
    return found


def build_oriented_kmm(m: int, d_H: int, rng: random.Random):
    """Build regular oriented K_{m, m} with H->L outdeg d_H and L->H outdeg m - d_H (cyclic)."""
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for h in range(m):
        for off in range(d_H):
            adj[h][m + (h + off) % m] = 1
        for off in range(d_H, m):
            adj[m + (h + off) % m][h] = 1
    return adj


def test_hard_instance(name: str, adj, w: np.ndarray, hits: dict, totals: dict):
    n = len(adj)
    w = np.asarray(w, float)
    w /= w.sum()
    N, S, T, _, _, _ = build_shells(adj)
    Nm = [{u for u in range(n) if adj[u][v]} for v in range(n)]

    s_vals, U_mins, U_maxs = [], [], []
    for i in range(n):
        sv, umin, umax = single_vertex_exact(n, N, S, T, w, i)
        s_vals.append(sv)
        U_mins.append(umin)
        U_maxs.append(umax)
    min_s1 = min(s_vals)
    if min_s1 <= 1e-6:
        return False

    totals["n"] += 1
    all_arcs = [(u, v) for u in range(n) for v in sorted(N[u])]
    W_arc = {}
    W_half = {}
    best_arc_v, best_half_v = 1e9, 1e9
    for u, v in all_arcs:
        va, astar, _ = arc_exact_lp(N, S, T, w, u, v, fixed_alpha=None)
        vh, _, _ = arc_exact_lp(N, S, T, w, u, v, fixed_alpha=0.5)
        best_arc_v = min(best_arc_v, va)
        best_half_v = min(best_half_v, vh)
        if va <= 1e-7:
            W_arc[(u, v)] = (va, astar)
        if vh <= 1e-7:
            W_half[(u, v)] = vh

    if not W_arc:
        print(f"!!! (M_arc) COUNTEREXAMPLE ON {name}: best_arc={best_arc_v:+.6f} !!!", flush=True)
    if not W_half:
        print(
            f"  [ALPHA=1/2 FAILS!] {name}: best_half={best_half_v:+.6f}, best_arc={best_arc_v:+.6f}, "
            f"|W_arc|={len(W_arc)}, alphas={[round(a,3) for _,(_,a) in list(W_arc.items())[:5]]}",
            flush=True,
        )

    snc2 = [sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]) for i in range(n)]
    sull = [sum(w[j] for j in Nm[i]) - sum(w[j] for j in S[i]) for i in range(n)]
    m3 = [2.0 * sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]) - sum(w[j] for j in T[i]) for i in range(n)]
    z1_pay = [sum(w[j] for j in N[i]) - sum(w[j] for j in T[i]) for i in range(n)]

    def cfz_payoffs(Us):
        pays, contribs = [], []
        for u in range(n):
            t_u_cov = set()
            for x in Us[u]:
                t_u_cov.update(N[x] & T[u])
            uncov = T[u] - t_u_cov
            t2_u = set()
            pv = {}
            for v in N[u]:
                hit = Us[v] & uncov
                t2_u.update(hit)
                pv[v] = sum(w[k] for k in hit)
            pays.append(s_vals[u] - sum(w[k] for k in t2_u))
            contribs.append(pv)
        return pays, contribs

    cfz_max_p, cfz_max_c = cfz_payoffs(U_maxs)
    cfz_min_p, cfz_min_c = cfz_payoffs(U_mins)
    V_cfz_max = [u for u in range(n) if cfz_max_p[u] <= 1e-7]
    V_cfz_min = [u for u in range(n) if cfz_min_p[u] <= 1e-7]
    u_cfz_max = min(range(n), key=lambda i: cfz_max_p[i])
    v_cfz_max = max(sorted(N[u_cfz_max]), key=lambda v: cfz_max_c[u_cfz_max].get(v, 0.0))
    u_cfz_min = min(range(n), key=lambda i: cfz_min_p[i])
    v_cfz_min = max(sorted(N[u_cfz_min]), key=lambda v: cfz_min_c[u_cfz_min].get(v, 0.0))

    u_snc2 = min(range(n), key=lambda i: snc2[i])
    u_sull = min(range(n), key=lambda i: sull[i])
    u_m3 = min(range(n), key=lambda i: m3[i])
    u_z1 = min(range(n), key=lambda i: z1_pay[i])
    V_z1_le0 = [u for u in range(n) if z1_pay[u] <= 1e-7]
    V_snc2_le0 = [v for v in range(n) if snc2[v] <= 1e-7]

    # Check star LP at u_cfz_max and at EVERY u in V_cfz_max!
    star_u_max_ok = star_exact_lp(N, S, T, w, u_cfz_max)[0] <= 1e-7
    star_any_ok = star_u_max_ok or any(star_exact_lp(N, S, T, w, u)[0] <= 1e-7 for u in V_cfz_max)

    # Check NECESSARY CONDITIONS on all arcs:
    # For each (u, v): A_{u->v}(U_v^* cap T_u) <= 0 AND B_{u->v}(empty) <= 0
    # And check if EVERY u->v satisfying BOTH necessary conditions is in W_arc?
    checks = {
        "M_arc_holds": len(W_arc) > 0,
        "alpha_half_holds": len(W_half) > 0,
        "CFZmax_exact_heaviest_in_Warc": (u_cfz_max, v_cfz_max) in W_arc,
        "CFZmax_exact_heaviest_in_Whalf": (u_cfz_max, v_cfz_max) in W_half,
        "CFZmax_u_some_out_Warc": any(u == u_cfz_max for (u, v) in W_arc),
        "CFZmax_any_u_some_out_Warc": any(u in V_cfz_max for (u, v) in W_arc),
        "CFZmax_any_u_some_out_Whalf": any(u in V_cfz_max for (u, v) in W_half),
        "CFZmin_exact_heaviest_in_Warc": (u_cfz_min, v_cfz_min) in W_arc,
        "CFZmin_u_some_out_Warc": any(u == u_cfz_min for (u, v) in W_arc),
        "CFZmin_any_u_some_out_Warc": any(u in V_cfz_min for (u, v) in W_arc),
        "CFZmax_star_at_u_star": star_u_max_ok,
        "CFZmax_star_at_some_u": star_any_ok,
        "u_z1_min_out_arc_Warc": any(u == u_z1 for (u, v) in W_arc),
        "v_snc2_min_in_arc_Warc": any(v == u_snc2 for (u, v) in W_arc),
        "v_sull_min_inc_arc_Warc": any(u == u_sull or v == u_sull for (u, v) in W_arc),
        "v_m3_min_in_arc_Warc": any(v == u_m3 for (u, v) in W_arc),
        "any_z1_le0_out_arc_Warc": any(u in V_z1_le0 for (u, v) in W_arc),
        "any_snc2_le0_in_arc_Warc": any(v in V_snc2_le0 for (u, v) in W_arc),
        "any_z1_to_snc2_Warc": any((u in V_z1_le0 and v in V_snc2_le0) for (u, v) in W_arc),
        "any_z1_to_snc2_Whalf": any((u in V_z1_le0 and v in V_snc2_le0) for (u, v) in W_half),
    }
    for k, ok in checks.items():
        if ok:
            hits[k] += 1
        elif k in (
            "alpha_half_holds",
            "CFZmax_any_u_some_out_Warc",
            "CFZmax_star_at_some_u",
            "any_z1_to_snc2_Warc",
            "CFZmax_exact_heaviest_in_Warc",
            "u_z1_min_out_arc_Warc",
            "v_snc2_min_in_arc_Warc",
        ):
            print(f"    [MISS {k}] on {name} (n={n}, min_s1={min_s1:+.5f}, |W_arc|={len(W_arc)}, |W_half|={len(W_half)})", flush=True)
    return True


def main():
    t0 = time.time()
    rng = random.Random(20270205)
    hits = defaultdict(int)
    totals = {"n": 0}

    # Build a rich library of graphs known to fail (M_single) for many weights!
    G6_bip = build_oriented_kmm(3, 2, rng)
    T2 = [[0, 1], [0, 0]]
    I1 = [[0]]
    I2 = [[0, 0], [0, 0]]
    C4 = circulant(4, [1])
    hosts = [
        ("G6_bip", G6_bip),
        ("K44_d3", build_oriented_kmm(4, 3, rng)),
        ("K55_d3", build_oriented_kmm(5, 3, rng)),
        ("K55_d4", build_oriented_kmm(5, 4, rng)),
        ("K66_d4", build_oriented_kmm(6, 4, rng)),
        ("Paley_K77", build_paley_bipartite(7)),
        ("G6_T2", lex_blowup(G6_bip, [T2, I1, I1, I1, I1, I1])),
        ("G6_T2T2", lex_blowup(G6_bip, [T2, T2, I1, I1, I1, I1])),
        ("G6_C4", lex_blowup(G6_bip, [C4, I1, I1, I1, I1, I1])),
        ("N3_11_124", circulant(11, [1, 2, 4])),
        ("Circ13_134", circulant(13, [1, 3, 4])),
        ("Circ14_135", circulant(14, [1, 3, 5])),
        ("Circ15_1248", circulant(15, [1, 2, 4, 8])),
        ("Circ16_1357", circulant(16, [1, 3, 5, 7])),
    ]
    # Also add 15 random dense SC C_3-free graphs on n=8..13 that admit (M_single)-failing weights!
    rand_added = 0
    for tries in range(300):
        if rand_added >= 15:
            break
        n = rng.choice([8, 9, 10, 11, 12])
        g = random_c3_free_subset(n, rng.uniform(0.85, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        ws = find_many_msingle_weights(g, rng, target=1, max_tries=15)
        if ws:
            rand_added += 1
            hosts.append((f"RandHard_{n}_{rand_added}", g))

    print(f"Testing {len(hosts)} hard-capable C_3-free hosts (including {rand_added} random dense SC)...", flush=True)
    for hname, adj in hosts:
        ws = find_many_msingle_weights(adj, rng, target=6, max_tries=45)
        # Also include uniform if applicable
        if hname == "G6_bip":
            ws.insert(0, np.array([3, 3, 3, 1, 1, 1], float))
        elif hname == "N3_11_124":
            ws.insert(0, np.array([4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], float))
            ws.insert(1, np.array([46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], float))
        cnt = 0
        for idx, w in enumerate(ws):
            if test_hard_instance(f"{hname}_w{idx}", adj, w, hits, totals):
                cnt += 1
        print(f"  {hname:16s} (n={len(adj):2d}): tested {cnt} distinct hard (M_single)-failing weights (cum={totals['n']}) [{time.time()-t0:.1f}s]", flush=True)

    tot = totals["n"]
    print("\n" + "=" * 92)
    print(f"HARD-ONLY SCOREBOARD ({tot} DISTINCT (M_single)-FAILING INSTANCES)")
    print("=" * 92)
    for k in sorted(hits.keys()):
        h = hits[k]
        mark = "  <--- 100%!!" if h == tot else ""
        print(f"  {k:34s}: {h:4d} / {tot:4d} ({100.0*h/tot:6.2f}%){mark}")
    print(f"Total runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
