#!/usr/bin/env python3
"""W3-M2 Deep Frontiers Attack:
  1. Frontier 1 (Girth >= 5/6 (M_single) & (M_4vertex)):
       - Test non-contiguous directed-girth-6 bipartite circulants Bip_m(fwd, bwd)
       - Test 4-regular girth-5 circulants (n <= 23) with fast LP ascent
       - Evolutionary girth >= 5 graph-space hunter maximizing min_i single_max(i; w) & positive-vertex count!
       - Also check C_4-free surgery from G6_bip / G8_marc / H_2 / N_3!
  2. Frontier 2 ((M_cyc) on Non-Hamiltonian SC C_3-free & Girth >= 5 hosts + (M_chordless_cyc)):
       - Heavy assault on Fig8_G8_G8, Fig8_H2_H2 (all gluing choices!), Fig8_C5_C5, Fig8_G6_H2,
         extreme asymmetric K_{a,b} (K_{5,2}, K_{6,2}, K_{6,3}, K_{7,3}, K_{7,4}),
         non-Hamiltonian random SC C_3-free digraphs (n=8..13)!
       - Deep 80-restart assault on (M_chordless_cyc) on G8_marc, H_2, H_2_alt, N_3!
  3. Frontier 3 (Unweighted (M_Euler_support) minimum n check at n = 7, 8):
       - Exhaustive check on G6_bip blowups (n=7, 8), evolutionary search on n=7, 8 unweighted SC C_3-free!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w3_m2_euler_crucible import (
    build_g6_bip,
    build_g8_marc,
    build_g9_canon,
    build_handle_circle,
    build_shells,
    circulant,
    directed_girth,
    is_c3_free,
    is_strongly_connected,
    solve_euler_support_given_w,
    solve_full_M_given_w,
    test_euler_bound_fixed_w,
    test_euler_bound_opt_w,
)
from w3_m2_high_girth import (
    FastSubsetEngine,
    build_asym_bip,
    build_figure8,
    enumerate_simple_cycles,
    has_hamilton_cycle,
    hunt_family_break,
    is_chordless_cycle,
    maximal_vertex_sets,
)


def build_bip_circ(m: int, fwd: list[int], bwd: list[int]) -> list[list[int]]:
    """2m-vertex bipartite circulant: A = 0..m-1, B = m..2m-1.
    i -> m + (i+s)%m for s in fwd;  m+j -> (j+t)%m for t in bwd.
    """
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in fwd:
            adj[i][m + (i + s) % m] = 1
        for t in bwd:
            adj[m + i][(i + t) % m] = 1
    return adj


def fast_msingle_score(adj: list[list[int]], rng: random.Random, restarts: int = 12) -> tuple[float, np.ndarray | None, int]:
    """Fast LP alternating ascent for max_{w >= 1e-4, sum w = 1} min_i single_max(i; w).
    Also returns max number of vertices simultaneously > 0!
    """
    n = len(adj)
    eng = FastSubsetEngine(adj)
    singles = [(i,) for i in range(n)]
    bv, bw, _ = hunt_family_break(eng, singles, "arb", rng, restarts=restarts, max_iters=18, time_budget=1.5)
    # Count positive vertices at bw
    pos_cnt = 0
    if bw is not None:
        pos_cnt = sum(1 for i in range(n) if eng.eval_subset((i,), bw)[0] > 1e-6)
    return bv, bw, pos_cnt


def fast_2choice_msingle_lp(adj: list[list[int]], rng: random.Random, trials: int = 40) -> tuple[float, np.ndarray | None]:
    """Ultra-fast test of 2-choice (M_single): each vertex picks either U_i = empty (pay S_i)
    or U_i = S_i (pay T_i). Given a binary choice vector b in {0,1}^n, testing if exists w > 0
    with w(N_i) > w(S_i if b_i==0 else T_i) is a SINGLE tiny n-variable LP!
    Also tests Hall-minimum U_i choices!
    """
    n = len(adj)
    N, S, T, _, _, _, _, _ = build_shells(adj)
    best_t = -1e9
    best_w = None
    # Precompute candidate row vectors for each vertex i: U=empty, U=S_i, plus random U_i
    cand_rows = [[] for _ in range(n)]
    for i in range(n):
        # U = empty
        r0 = np.zeros(n)
        for j in N[i]:
            r0[j] += 1.0
        for j in S[i]:
            r0[j] -= 1.0
        cand_rows[i].append(r0)
        # U = S_i
        r1 = np.zeros(n)
        for j in N[i]:
            r1[j] += 1.0
        for k in T[i]:
            r1[k] -= 1.0
        cand_rows[i].append(r1)
        # Also sample subsets U_i of S_i with small |S_i \ U_i| + |U_i A^o cap T_i|
        Si_list = sorted(S[i])
        if 1 <= len(Si_list) <= 6:
            for mask in range(1, (1 << len(Si_list)) - 1):
                U = {Si_list[b] for b in range(len(Si_list)) if (mask >> b) & 1}
                rem = S[i] - U
                hit = {k for u in U for k in N[u]} & T[i]
                if len(rem) + len(hit) <= len(N[i]) + 1:
                    ru = np.zeros(n)
                    for j in N[i]:
                        ru[j] += 1.0
                    for j in rem:
                        ru[j] -= 1.0
                    for k in hit:
                        ru[k] -= 1.0
                    cand_rows[i].append(ru)
    # Random choices + greedy coordinate improvement on choice vector!
    for tr in range(trials):
        choice = [rng.randrange(len(cand_rows[i])) for i in range(n)]
        # Solve LP for this choice
        C = np.array([cand_rows[i][choice[i]] for i in range(n)])
        A_ub = np.zeros((n, 1 + n))
        A_ub[:, 0] = 1.0
        A_ub[:, 1:] = -C
        c = np.zeros(1 + n)
        c[0] = -1.0
        A_eq = np.zeros((1, 1 + n))
        A_eq[0, 1:] = 1.0
        res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                      bounds=[(None, None)] + [(1e-4, 1.0)] * n, method="highs")
        if res.success and float(res.x[0]) > best_t:
            best_t = float(res.x[0])
            best_w = res.x[1:].copy()
            if best_t > 1e-6:
                return best_t, best_w
    return best_t, best_w


def mutate_girth5(adj: list[list[int]], min_girth: int, rng: random.Random) -> list[list[int]] | None:
    """Mutate a girth >= min_girth SC digraph by deleting 1-2 arcs and adding 1-3 valid arcs."""
    n = len(adj)
    g = [row[:] for row in adj]
    arcs = [(u, v) for u in range(n) for v in range(n) if g[u][v]]
    rng.shuffle(arcs)
    # Try removing 1 or 2 arcs preserving SC
    removed = 0
    for u, v in arcs:
        if removed >= rng.choice([1, 2]):
            break
        g[u][v] = 0
        if is_strongly_connected(g):
            removed += 1
        else:
            g[u][v] = 1
    # Try adding 1..3 arcs preserving girth >= min_girth
    non_arcs = [(u, v) for u in range(n) for v in range(n) if u != v and not g[u][v] and not g[v][u]]
    rng.shuffle(non_arcs)
    added = 0
    target_add = rng.choice([1, 2, 3])
    for u, v in non_arcs:
        if added >= target_add:
            break
        if g[v][u]:
            continue
        dist = [-1] * n
        dist[v] = 0
        q = [v]
        for x in q:
            if dist[x] >= min_girth - 2:
                continue
            for y in range(n):
                if g[x][y] and dist[y] == -1:
                    dist[y] = dist[x] + 1
                    q.append(y)
        if dist[u] == -1:
            g[u][v] = 1
            added += 1
    if is_strongly_connected(g) and directed_girth(g) >= min_girth:
        return g
    return None


def shell_hall_metric(adj: list[list[int]]) -> tuple[int, int, float]:
    """Compute how many vertices have min_U (|S_i \\ U| + |U A^o cap T_i|) < |N_i| (strict deficiency!),
    how many have <= |N_i|, and average (|N_i| - min_cost_i)."""
    n = len(adj)
    N, S, T, _, _, _, _, _ = build_shells(adj)
    n_strict = 0
    n_tight = 0
    tot_diff = 0.0
    for i in range(n):
        Si_list = sorted(S[i])
        best_cost = min(len(S[i]), len(T[i]))
        if len(Si_list) <= 8:
            for mask in range(1, (1 << len(Si_list)) - 1):
                U = {Si_list[b] for b in range(len(Si_list)) if (mask >> b) & 1}
                cost = (len(S[i]) - len(U)) + len({k for u in U for k in N[u]} & T[i])
                if cost < best_cost:
                    best_cost = cost
        diff = len(N[i]) - best_cost
        tot_diff += diff
        if diff > 0:
            n_strict += 1
        if diff >= 0:
            n_tight += 1
    return n_strict, n_tight, tot_diff / n


def build_handle_r2_alt1() -> list[list[int]]:
    m = 7
    n = 9
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in (1, 2):
            adj[i][(i + s) % m] = 1
    u, v = 7, 8
    adj[u][v] = 1
    for x in [0, 2]:
        adj[x][u] = 1
    for x in [3, 4]:
        adj[u][x] = 1
    for x in [0, 6]:
        adj[x][v] = 1
    for x in [1, 3]:
        adj[v][x] = 1
    return adj


def main():
    t0 = time.time()
    rng = random.Random(2027010206)
    print("=" * 80)
    print("W3-M2 DEEP FRONTIERS: GIRTH >= 5 LOOPHOLES, NON-HAM (M_cyc), & UNW (M_Euler_supp)")
    print("=" * 80, flush=True)

    # ------------------------------------------------------------------
    # FRONTIER 1B (FAST): Evolutionary Girth >= 5 Graph-Space Hunter for (M_single)!
    # ------------------------------------------------------------------
    print("\n[1B] FAST EVOLUTIONARY GIRTH >= 5 GRAPH-SPACE HUNTER (MAXIMIZING HALL DEFICIENCY & (M_single)):")
    g5_m1_breakers = []
    for n_ev in [9, 10, 11, 12, 14, 16]:
        pop = []
        for _ in range(16):
            adj = [[0] * n_ev for _ in range(n_ev)]
            for i in range(n_ev):
                adj[i][(i + 1) % n_ev] = 1
            pairs = [(u, v) for u in range(n_ev) for v in range(n_ev) if u != v and not adj[u][v] and not adj[v][u]]
            rng.shuffle(pairs)
            for u, v in pairs:
                if adj[v][u]:
                    continue
                dist = [-1] * n_ev
                dist[v] = 0
                q = [v]
                for x in q:
                    if dist[x] >= 3:
                        continue
                    for y in range(n_ev):
                        if adj[x][y] and dist[y] == -1:
                            dist[y] = dist[x] + 1
                            q.append(y)
                if dist[u] == -1:
                    adj[u][v] = 1
            ns, nt, avgd = shell_hall_metric(adj)
            pop.append((ns * 3.0 + avgd * 2.0 + nt * 0.2, ns, nt, avgd, adj))

        for gen in range(25):
            pop.sort(key=lambda x: x[0], reverse=True)
            elites = pop[:6]
            children = []
            for _, _, _, _, parent in elites:
                for _ in range(4):
                    ch = mutate_girth5(parent, 5, rng)
                    if ch is None:
                        continue
                    ns, nt, avgd = shell_hall_metric(ch)
                    score = ns * 3.0 + avgd * 2.0 + nt * 0.2
                    if ns >= 3:
                        v2c, w2c = fast_2choice_msingle_lp(ch, rng, trials=10)
                        if v2c > 1e-6:
                            print(
                                f"  *** EVOL FOUND GIRTH-{directed_girth(ch)} (M_single) BREAK AT n={n_ev} gen={gen}: "
                                f"v2c={v2c:+.6f}, ns={ns}, avgd={avgd:+.2f}!! ***",
                                flush=True,
                            )
                            g5_m1_breakers.append((f"EvolG5_n{n_ev}_g{gen}", ch, directed_girth(ch), w2c))
                            break
                    children.append((score, ns, nt, avgd, ch))
                if any(b[0].startswith(f"EvolG5_n{n_ev}") for b in g5_m1_breakers):
                    break
            if any(b[0].startswith(f"EvolG5_n{n_ev}") for b in g5_m1_breakers):
                break
            pop = elites + children
        pop.sort(key=lambda x: x[0], reverse=True)
        # Test top 3 distinct graphs with full fast_msingle_score!
        best_v_ev = -1e9
        best_p_ev = 0
        for rank in range(min(3, len(pop))):
            cand = pop[rank]
            v_top, w_top, p_top = fast_msingle_score(cand[4], rng, restarts=10)
            if v_top > best_v_ev:
                best_v_ev = v_top
                best_p_ev = p_top
            if v_top > 1e-6:
                print(f"  *** TOP-{rank} EVOL BROKE (M_single) AT n={n_ev}: v={v_top:+.6f}!! ***", flush=True)
                g5_m1_breakers.append((f"EvolG5_n{n_ev}_top{rank}", cand[4], directed_girth(cand[4]), w_top))
                break
        top = pop[0]
        print(
            f"  Evol n={n_ev:2d}: best hall_def strict={top[1]:2d}, tight={top[2]:2d}, avg={top[3]:+.2f} | "
            f"M_single LP={best_v_ev:+.6f} (pos={best_p_ev}/{n_ev})",
            flush=True,
        )

    # Escalate any girth-5 (M_single) breakers to (M_arc) -> (M_3vertex) -> (M_4vertex)!!
    for name, adj, g, w0 in g5_m1_breakers[:5]:
        n = len(adj)
        eng = FastSubsetEngine(adj)
        arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
        v2, w2, _ = hunt_family_break(eng, arcs, "arb", rng, restarts=18, max_iters=25, time_budget=4.0)
        print(f"  ESCALATE {name} (n={n}, g={g}): M_arc = {v2:+.6f}", flush=True)
        if v2 > 1e-6:
            tris = list(itertools.combinations(range(n), 3))
            v3, w3, _ = hunt_family_break(eng, tris, "arb", rng, restarts=18, max_iters=28, time_budget=5.0)
            print(f"    -> M_3vertex = {v3:+.6f}", flush=True)
            if v3 > 1e-6:
                quads = list(itertools.combinations(range(n), 4))
                v4, w4, _ = hunt_family_break(eng, quads, "arb", rng, restarts=22, max_iters=32, time_budget=8.0)
                print(f"    -> M_4vertex = {v4:+.6f}!!", flush=True)

    # ------------------------------------------------------------------
    # FRONTIER 2: HEAVY ASSAULT ON (M_cyc) (NON-HAMILTONIAN) & (M_chordless_cyc)!
    # ------------------------------------------------------------------
    print("\n[2A] HEAVY NON-HAMILTONIAN ASSAULT ON (M_cyc) (TRYING TO FORCE FIGURE-8 / MULTI-CYCLE SUPPORT):")
    nonham_hosts: list[tuple[str, list[list[int]]]] = []
    # Extreme asymmetric bipartite K_{a, b} (a >> b)
    for (a, b) in [(5, 2), (6, 2), (6, 3), (7, 3), (7, 4), (8, 3)]:
        for k in range(2):
            nonham_hosts.append((f"K_{a}_{b}_{k}", build_asym_bip(a, b, rng)))
    # Figure-8s of hard hosts: G8_marc + G8_marc (various cut vertices), H_2 + G6_bip, C_5 + C_5
    g8 = build_g8_marc()
    h2 = build_handle_circle(2)
    g6 = build_g6_bip()
    c5 = circulant(5, [1])
    nonham_hosts.append(("Fig8_C5_C5", build_figure8(c5, c5, 0, 0)))
    nonham_hosts.append(("Fig8_G6_H2_00", build_figure8(g6, h2, 0, 0)))
    nonham_hosts.append(("Fig8_G6_H2_37", build_figure8(g6, h2, 3, 7)))
    nonham_hosts.append(("Fig8_G8_G8_00", build_figure8(g8, g8, 0, 0)))
    nonham_hosts.append(("Fig8_G8_G8_45", build_figure8(g8, g8, 4, 5)))
    nonham_hosts.append(("Fig8_H2_H2_78", build_figure8(h2, h2, 7, 8)))

    mcyc_breaks = []
    for name, adj in nonham_hosts:
        n = len(adj)
        ham = has_hamilton_cycle(adj) if n <= 16 else None
        if ham is not None:
            continue
        cycles = enumerate_simple_cycles(adj, max_cycles=4000)
        if len(cycles) >= 4000:
            print(f"  {name:16s} (n={n:2d}): >4000 cycles (skipping full enum)", flush=True)
            continue
        vsets = maximal_vertex_sets([frozenset(c) for c in cycles])
        eng = FastSubsetEngine(adj)
        bv, bw, bQ = hunt_family_break(eng, vsets, "arb", rng, restarts=20, max_iters=28, time_budget=4.5)
        st = "BROKEN (MULTI-CYCLE!!)" if bv > 1e-5 else "survives"
        print(
            f"  {name:16s} (n={n:2d}, #c={len(cycles):4d}, #max={len(vsets):3d}, maxL={max(len(x) for x in vsets):2d}): "
            f"M_cyc = {bv:+.6f} | {st}",
            flush=True,
        )
        if bv > 1e-5:
            ves, _, _, _, _ = solve_euler_support_given_w(adj, bw)
            vm, _, pm = solve_full_M_given_w(adj, bw)
            print(f"      --> FULL (M)={vm:+.6f}, Euler_supp={ves:+.6f}, |supp(p*)|={int(np.sum(pm>1e-5))}!", flush=True)
            mcyc_breaks.append({"name": name, "n": n, "val": bv, "w": bw.tolist(), "adj": adj})

    print("\n[2B] DEEP 60-RESTART ASSAULT ON (M_chordless_cyc) ON G8_marc, H_2, H_2_alt, N_3:")
    for name, adj in [
        ("G8_marc", g8),
        ("H_2", h2),
        ("H_2_alt1", build_handle_r2_alt1()),
        ("N_3=C11(1,2,4)", circulant(11, [1, 2, 4])),
    ]:
        cycles = enumerate_simple_cycles(adj, max_cycles=5000)
        ch = [c for c in cycles if is_chordless_cycle(adj, c)]
        vsets_ch = maximal_vertex_sets([frozenset(c) for c in ch])
        eng = FastSubsetEngine(adj)
        bv, bw, bQ = hunt_family_break(eng, vsets_ch, "arb", rng, restarts=60, max_iters=35, time_budget=10.0)
        print(
            f"  {name:16s} (#ch={len(ch):3d}, #max_ch={len(vsets_ch):3d}): max min_ch = {bv:+.6f}"
            + (" *** BROKEN!! ***" if bv > 1e-5 else " | survives"),
            flush=True,
        )

    # ------------------------------------------------------------------
    # FRONTIER 3: Unweighted (M_Euler_support) minimum n check at n = 7, 8!
    # ------------------------------------------------------------------
    print("\n[3] UNWEIGHTED (M_Euler_support) PROBE ON n = 7, 8 (BLOWUPS OF G6_bip & RANDOM SC C_3-FREE):")
    # All non-trivial independent-set blowups of G6_bip with sum(mults) in {7, 8, 9}
    def ind_blowup(base, mults):
        I1 = [[0]]
        def I(k):
            return [[0] * k for _ in range(k)]
        offsets, tot = [], 0
        for m in mults:
            offsets.append(tot)
            tot += m
        out = [[0] * tot for _ in range(tot)]
        for i in range(len(base)):
            for j in range(len(base)):
                if base[i][j]:
                    for a in range(mults[i]):
                        for b in range(mults[j]):
                            out[offsets[i] + a][offsets[j] + b] = 1
        return out

    for target_n in [7, 8, 9]:
        best_es = -1e9
        best_eb = -1e9
        best_m = None
        for m0 in range(1, 4):
            for m1 in range(1, 4):
                for m2 in range(1, 4):
                    for m3 in range(1, 4):
                        for m4 in range(1, 4):
                            m5 = target_n - (m0 + m1 + m2 + m3 + m4)
                            if 1 <= m5 <= 3:
                                mults = [m0, m1, m2, m3, m4, m5]
                                g_b = ind_blowup(g6, mults)
                                w_u = np.ones(target_n) / target_n
                                mu, _, _ = test_euler_bound_fixed_w(g_b, w_u)
                                ves, _, _, _, _ = solve_euler_support_given_w(g_b, w_u)
                                if mu > best_eb:
                                    best_eb = mu
                                if ves > best_es:
                                    best_es = ves
                                    best_m = mults
        print(
            f"  G6_bip unw blowups n={target_n}: max_EB={best_eb:+.6f} | max_ES={best_es:+.6f} at mults={best_m}",
            flush=True,
        )

    # Also test 300 random SC C_3-free graphs on n=7 and n=8 (unweighted!) for (M_Euler_support)
    for nr in [7, 8]:
        max_es = -1e9
        max_eb = -1e9
        cnt_eb = 0
        cnt_es = 0
        for _ in range(300):
            # random SC C_3-free
            adj = [[0] * nr for _ in range(nr)]
            pairs = [(u, v) for u in range(nr) for v in range(nr) if u != v]
            rng.shuffle(pairs)
            dens = rng.choice([0.45, 0.7, 1.0])
            for u, v in pairs:
                if adj[v][u] or rng.random() > dens:
                    continue
                if not any(adj[v][k] and adj[k][u] for k in range(nr)):
                    adj[u][v] = 1
            if not is_strongly_connected(adj):
                continue
            w_u = np.ones(nr) / nr
            mu, _, _ = test_euler_bound_fixed_w(adj, w_u)
            if mu > max_eb:
                max_eb = mu
            if mu > 1e-7:
                cnt_eb += 1
                ves, _, _, _, _ = solve_euler_support_given_w(adj, w_u)
                if ves > max_es:
                    max_es = ves
                if ves > 1e-7:
                    cnt_es += 1
                    print(f"    *** UNW (M_Euler_support) BREAK AT n={nr}: V_es={ves:+.6f}, adj={adj} ***", flush=True)
        print(
            f"  Random unw SC C_3-free n={nr}: EB_breaks={cnt_eb} (max={max_eb:+.6f}), ES_breaks={cnt_es} (max={max_es:+.6f})",
            flush=True,
        )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "w3_m2_frontiers_results.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "g5_m1_breakers": [(n, g, w.tolist() if w is not None else None, a) for n, a, g, w in g5_m1_breakers],
                "mcyc_breaks": mcyc_breaks,
            },
            f,
            indent=2,
        )
    print(f"\nDone in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
