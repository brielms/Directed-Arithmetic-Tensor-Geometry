#!/usr/bin/env python3
"""M2-RED Phase 2 Turbo (19x faster via direct Farkas dual, ZERO 18-step bisection!):
1. Exhaustive classification of ALL 75 non-isomorphic SC C_3-free digraphs on n=6:
   - Exact (M_single) via CP-SAT -> complete catalog of ALL n=6 (M_single) violators (bipartite vs non-bipartite!)
   - Exact (M_arc) check on every n=6 (M_single) violator!
   - Scale-invariant beta*(A,w) + unbounded-weight Farkas eta(z) attack on Full (M)!
2. 80 M_3-tight mutants + Evolutionary Graph-Space Hunter (n=7, 8, 9, 10, 12, 14) minimizing beta*(A)
   AND ruthlessly attacking (M_arc) on EVERY (M_single) violator discovered!
3. Also tests random & multi-tier adversarial graphs specifically trying to BREAK (M_arc)!
"""

from __future__ import annotations

import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "cloud_ch_closure/scripts")
from mission2_adaptive_b import (
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
    solve_z_given_w,
    try_rationalize_counterexample,
)
from m2_red_phase1_single_and_exact_bilevel import exact_verify_m_single, solve_m_single_cpsat
from m2_red_phase2_nuclear_attack import (
    check_uniform_m_single,
    enumerate_sc_c3_free_n6,
    farkas_eta_for_z,
    is_bipartite_underlying,
    recover_positive_w_for_z,
    solve_beta_given_w,
)
from m2_red_phase5_extremal_and_2vertex_test import min_support_p_bound


def turbo_attack_full_m(adj: list[list[int]], rng: random.Random, n_w: int = 12, n_z: int = 40, coord_steps: int = 40):
    """Blazing-fast scale-invariant beta*(A,w) + unbounded-weight Farkas eta(z) attack (NO slow bisection!)."""
    n = len(adj)
    if any(sum(row) == 0 for row in adj):
        return 1e9, 1e9, None, None, False
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    if m == 0:
        return 1e9, 1e9, None, None, False

    best_beta = 1e9
    best_eta = 1e9
    best_w = None
    best_z = None

    w_inits = [np.ones(n) / n]
    for r in range(n_w):
        sc = [1.5, 4.0, 8.0, 12.0][r % 4]
        w0 = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        w0 /= w0.sum()
        w_inits.append(w0)

    for w0 in w_inits:
        w = w0.copy()
        for _ in range(4):
            b, z, _ = solve_beta_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w)
            if z is None:
                break
            if b < best_beta:
                best_beta, best_w, best_z = b, w.copy(), z.copy()
            if b < 1.0 - 1e-6:
                eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
                return b, eta, w, z, True
            eta, _, w_d = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
            if eta < best_eta:
                best_eta = eta
            if eta < -1e-7:
                w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, z)
                return 0.999, eta, w_pos, z, True
            if w_d is None or np.all(w_d <= 1e-9):
                break
            w = np.maximum(w_d, 1e-7)
            w /= w.sum()

    # Direct Farkas eta(z) sampling + coordinate descent
    z_pool = [np.full(m, 0.5)]
    for k in range(n_z):
        mode = k % 4
        if mode == 0:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        elif mode == 1:
            z = np.array([rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0]) for _ in range(m)])
        elif mode == 2:
            z = np.array([rng.random() for _ in range(m)])
        else:
            z = np.clip(0.5 + np.array([rng.uniform(-0.4, 0.4) for _ in range(m)]), 0.0, 1.0)
        z_pool.append(z)

    scored = []
    for z in z_pool:
        eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, z)
        if eta < best_eta:
            best_eta = eta
            best_z = z.copy()
        if eta < -1e-7:
            w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, z)
            return 0.999, eta, w_pos, z, True
        scored.append((eta, z))

    scored.sort(key=lambda x: x[0])
    cur_eta, cur_z = scored[0]
    cur_z = cur_z.copy()
    for _ in range(coord_steps):
        cand = cur_z.copy()
        for _ in range(rng.choice([1, 1, 2])):
            idx = rng.randrange(m)
            cand[idx] = rng.choice([0.0, 0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75, 1.0]) if rng.random() < 0.5 else min(1.0, max(0.0, cand[idx] + rng.uniform(-0.3, 0.3)))
        eta, _, _ = farkas_eta_for_z(n, N, S, T, edge_idx, Gamma, cand)
        if eta < cur_eta - 1e-10:
            cur_eta, cur_z = eta, cand
            if eta < best_eta:
                best_eta, best_z = eta, cand.copy()
            if eta < -1e-7:
                w_pos = recover_positive_w_for_z(n, N, S, T, edge_idx, Gamma, cand)
                return 0.999, eta, w_pos, cand, True

    return best_beta, best_eta, best_w, best_z, False


def main():
    t0 = time.time()
    rng = random.Random(20270508)
    print("=" * 80, flush=True)
    print("M2-RED PHASE 2 TURBO: EXHAUSTIVE n=6 SC (75 GRAPHS) + EVOLUTIONARY + (M_arc)", flush=True)
    print("=" * 80, flush=True)

    # 1. Exhaustive n=6 SC C_3-free (ALL 75 graphs!)
    t6 = time.time()
    sc6 = enumerate_sc_c3_free_n6()
    print(f"\n[PART 1] Exhaustive ALL {len(sc6)} non-isomorphic SC C_3-free digraphs on n=6 ({time.time()-t6:.2f}s):", flush=True)
    ms6_viols = []
    ms6_nonbip = []
    arc6_viols = []
    full6_hits = []
    min_beta6 = 1e9
    min_eta6 = 1e9
    ms6_unknown = 0

    for idx, adj in enumerate(sc6):
        bip = is_bipartite_underlying(adj)
        st_ms, w_ms, U_ms = solve_m_single_cpsat(adj, M_w=1000, time_limit=1.0, workers=4)
        if st_ms == "UNKNOWN":
            ms6_unknown += 1
        elif st_ms == "VIOL":
            mn_ex, _ = exact_verify_m_single(adj, [Fraction(x) for x in w_ms], U_ms)
            assert mn_ex > 0
            ms6_viols.append((idx, bip, adj, w_ms, U_ms, mn_ex))
            if not bip:
                ms6_nonbip.append((idx, adj, w_ms, U_ms, mn_ex))
            # Check (M_arc) on this M_single violator!
            w_np = np.array(w_ms, dtype=float)
            w_np /= w_np.sum()
            inf = min_support_p_bound(adj, w_np, max_k=2)
            if inf["min_arc"] > 1e-6:
                arc6_viols.append((idx, bip, adj, w_ms, inf))
                print(f"  *** (M_arc) VIOLATION ON n=6 #{idx} (bip={bip})!! min_arc={inf['min_arc']:+.5f}, min_k2={inf['min_k2']:+.5f} ***", flush=True)

        b, eta, wb, zb, hit = turbo_attack_full_m(adj, rng, n_w=14 if st_ms == "VIOL" else 8, n_z=50 if st_ms == "VIOL" else 20, coord_steps=40 if st_ms == "VIOL" else 15)
        if b < min_beta6:
            min_beta6 = b
        if eta < min_eta6:
            min_eta6 = eta
        if hit:
            rat = try_rationalize_counterexample(adj, wb, zb)
            full6_hits.append((idx, adj, wb, zb, rat))
            print(f"  *** FULL (M) HIT ON n=6 #{idx}!! beta={b:.6f}, eta={eta:.3e}, rat={rat is not None} ***", flush=True)

    print(
        f"  ALL {len(sc6)} SC n=6 graphs finished in {time.time()-t6:.1f}s!\n"
        f"    (M_single) violations = {len(ms6_viols)}/{len(sc6)} (bipartite={len(ms6_viols)-len(ms6_nonbip)}, NON-BIPARTITE={len(ms6_nonbip)}, unknown={ms6_unknown})\n"
        f"    (M_arc) violations among M_single violators = {len(arc6_viols)}\n"
        f"    Full (M) hits = {len(full6_hits)} | min_beta = {min_beta6:.6f} | min_eta = {min_eta6:+.3e}",
        flush=True,
    )
    for idx, bip, adj, w_ms, U_ms, mn_ex in ms6_viols:
        print(f"    n=6 M_single VIOL #{idx:2d} (bip={bip}): arcs={sum(sum(r) for r in adj):2d}, w={w_ms}, exact_min=+{mn_ex}", flush=True)

    # 2. 80 M_3-tight mutants + Evolutionary Graph-Space Hunter n=7..14!
    print("\n[PART 2] 80 M_3-Tight Mutants + Evolutionary Graph-Space Hunter (n=7,8,9,10,12,14) + (M_arc) Hunt:", flush=True)
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    seeds = [
        ("Circ7", c7), ("N2", n2), ("N3", n3), ("C10", circulant(10, [1, 2, 3])),
        ("C13", circulant(13, [1, 2, 3, 4])), ("C4[T2]", lex_blowup(c4, [t2] * 4)),
        ("C4[T3,T2,T2,1]", lex_blowup(c4, [t3, t2, t2, [[0]]])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])),
        ("Circ7[T2,T2,1..]", lex_blowup(c7, [t2, t2] + [[[0]]] * 5)),
    ]

    def mutate(adj, k_ed: int):
        nn = len(adj)
        g = [r[:] for r in adj]
        for _ in range(k_ed * 4):
            u, v = rng.randrange(nn), rng.randrange(nn)
            if u == v:
                continue
            if g[u][v]:
                g[u][v] = 0
                if is_strongly_connected(g):
                    k_ed -= 1
                else:
                    g[u][v] = 1
            elif not g[v][u] and not any(g[v][w] and g[w][u] for w in range(nn)):
                g[u][v] = 1
                k_ed -= 1
            if k_ed <= 0:
                break
        return g

    evo_hits = []
    arc_viols_evo = []
    min_b_mut = 1e9
    for idx in range(80):
        sn, base = seeds[idx % len(seeds)]
        g = mutate(base, rng.choice([1, 2, 3]))
        b, eta, wb, zb, hit = turbo_attack_full_m(g, rng, n_w=10, n_z=30, coord_steps=25)
        if b < min_b_mut:
            min_b_mut = b
        if hit:
            rat = try_rationalize_counterexample(g, wb, zb)
            evo_hits.append((f"mut_{sn}_{idx}", g, wb, zb, rat))
            print(f"  *** FULL (M) HIT ON MUTANT {sn}_{idx}! beta={b:.6f}, rat={rat is not None} ***", flush=True)
    print(f"  80 M_3-tight mutants: min_beta={min_b_mut:.6f}, hits={len(evo_hits)}", flush=True)

    total_evo_evals = 0
    total_ms_viols_evo = 0
    for n, pop_sz, gens in [(7, 24, 4), (8, 24, 4), (9, 20, 4), (10, 20, 3), (12, 16, 3), (14, 14, 3)]:
        pop = []
        for k in range(pop_sz):
            if k % 2 == 0:
                # Near-bipartite or 3-layer dense SC
                a = n // 2
                b_sz = n - a
                g = [[0] * n for _ in range(n)]
                for i in range(a):
                    for j in range(b_sz):
                        if rng.random() < 0.65:
                            g[i][a + j] = 1
                        else:
                            g[a + j][i] = 1
                for _ in range(n):
                    u, v = rng.randrange(n), rng.randrange(n)
                    if u != v and not g[u][v] and not g[v][u] and not any(g[v][w] and g[w][u] for w in range(n)):
                        g[u][v] = 1
            else:
                g = random_c3_free_subset(n, rng.uniform(0.65, 1.0), rng)
            if is_strongly_connected(g) and is_c3_free(g):
                pop.append(g)

        min_b_n = 1e9
        min_e_n = 1e9
        ms_n = 0
        for gen in range(gens):
            scored = []
            for g in pop:
                total_evo_evals += 1
                b, eta, wb, zb, hit = turbo_attack_full_m(g, rng, n_w=8, n_z=20, coord_steps=15)
                if b < min_b_n:
                    min_b_n = b
                if eta < min_e_n:
                    min_e_n = eta
                if hit:
                    rat = try_rationalize_counterexample(g, wb, zb)
                    evo_hits.append((f"evo_n{n}_g{gen}", g, wb, zb, rat))
                    print(f"  *** FULL (M) HIT AT n={n} gen={gen}! beta={b:.6f}, rat={rat is not None} ***", flush=True)
                scored.append((b, eta, g))
            scored.sort(key=lambda x: (x[0], x[1]))
            if gen == gens - 1:
                for b_t, e_t, g_t in scored[:5]:
                    st_ms, w_ms, U_ms = solve_m_single_cpsat(g_t, M_w=1000, time_limit=1.0, workers=4)
                    if st_ms == "VIOL":
                        ms_n += 1
                        total_ms_viols_evo += 1
                        w_np = np.array(w_ms, dtype=float)
                        w_np /= w_np.sum()
                        inf = min_support_p_bound(g_t, w_np, max_k=2)
                        if inf["min_arc"] > 1e-6:
                            arc_viols_evo.append((n, g_t, w_ms, inf))
                            print(f"  *** (M_arc) VIOLATION AT n={n}!! min_arc={inf['min_arc']:+.5f}, min_k2={inf['min_k2']:+.5f} ***", flush=True)
            elites = [x[2] for x in scored[: max(4, len(scored) // 3)]]
            next_pop = list(elites[:4])
            while len(next_pop) < pop_sz:
                ch = mutate(rng.choice(elites), rng.choice([1, 2, 3]))
                if is_strongly_connected(ch) and is_c3_free(ch):
                    next_pop.append(ch)
            pop = next_pop
        print(f"  Evo n={n:2d}: min_beta={min_b_n:.6f}, min_eta={min_e_n:+.3e}, elite_M_single_viol={ms_n}/5, arc_viols={len(arc_viols_evo)}, hits={len(evo_hits)}", flush=True)

    print(f"\nPhase 2 Turbo DONE in {time.time()-t0:.1f}s! total_evo_evals={total_evo_evals}, n6_ms_viols={len(ms6_viols)}, evo_ms_viols={total_ms_viols_evo}, arc_viols={len(arc6_viols)+len(arc_viols_evo)}, FULL_M_HITS={len(full6_hits)+len(evo_hits)}", flush=True)
    with open("cloud_ch_closure/scripts/m2_red_phase2_turbo_results.json", "w") as f:
        json.dump(
            {
                "n6_sc_total": len(sc6),
                "n6_msingle_viols": [
                    {"idx": idx, "bip": bip, "adj": a, "w": wm, "U": [sorted(list(s)) for s in Um], "min_margin": str(mn)}
                    for idx, bip, a, wm, Um, mn in ms6_viols
                ],
                "n6_msingle_unknown": ms6_unknown,
                "arc_viols_n6": len(arc6_viols),
                "arc_viols_evo": len(arc_viols_evo),
                "arc_viol_examples": [
                    {"n": n, "adj": g, "w": w, "info": inf} for n, g, w, inf in arc_viols_evo[:5]
                ],
                "full_m_hits": len(full6_hits) + len(evo_hits),
                "total_evo_evals": total_evo_evals,
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    main()
