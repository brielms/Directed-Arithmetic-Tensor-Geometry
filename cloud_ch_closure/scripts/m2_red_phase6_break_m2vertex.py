#!/usr/bin/env python3
"""M2-RED Phase 6: Adversarial Weight Optimization Attack on (M_arc) and (M_2vertex)!

Can we construct an EXACT RATIONAL counterexample (A, w) where:
  - (M_arc) FAILS: for EVERY directed arc (u -> v), max_z min(payoff_u(z; w), payoff_v(z; w)) > 0!
  - (M_2vertex) FAILS: for EVERY pair {u, v} <= V, max_z min(payoff_u(z; w), payoff_v(z; w)) > 0!
  - (M_kvertex) FAILS for k = 3?!

Uses evolutionary / hill-climbing optimization over log-weights w on:
  G6_bip (n=6), Bip_K44 (n=8), Bip_K55 (n=10), Paley_K77 (n=14),
  N_2 = C_8(1,3), N_3 = C_11(1,2,4), Circ_7(1,2), 3-layer/4-layer dense graphs, and G6_bip blowups!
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
from mission2_adaptive_b import build_shells, circulant, is_c3_free, is_strongly_connected, lex_blowup, solve_z_given_w
from m2_red_phase1_single_and_exact_bilevel import build_g6_bipartite, build_oriented_bipartite_circ
from m2_red_phase5_extremal_and_2vertex_test import build_paley_bipartite, solve_subset_max_payoff


def eval_min_k2_and_arc(adj, w: np.ndarray, shells, arcs, pairs):
    """Evaluate exact min_k1, min_arc, min_k2 for (adj, w). Short-circuit if min_k1 <= 0? No, return smooth value!"""
    n = len(adj)
    v1 = min(solve_subset_max_payoff(adj, w, [i], shells) for i in range(n))
    va = min(solve_subset_max_payoff(adj, w, [u, v], shells) for (u, v) in arcs)
    v2 = min(solve_subset_max_payoff(adj, w, [u, v], shells) for (u, v) in pairs)
    return v1, va, v2


def optimize_w_for_k2(name: str, adj, rng: random.Random, steps: int = 80):
    n = len(adj)
    shells = build_shells(adj)
    arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]

    # Fast initial pool of 25 diverse weight vectors (evaluated on arcs first!)
    best_arc = -1e9
    best_w_arc = None
    best_k2 = -1e9
    best_w_k2 = None

    cands = [np.ones(n) / n]
    for r in range(30):
        sc = [1.0, 2.5, 5.0][r % 3]
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        w /= w.sum()
        cands.append(w)

    # Evaluate arcs on all cands, keep top 2 to hill-climb!
    scored = []
    for w in cands:
        va = min(solve_subset_max_payoff(adj, w, [u, v], shells) for (u, v) in arcs)
        if va > best_arc:
            best_arc = va
            best_w_arc = w.copy()
        scored.append((va, w))
    scored.sort(key=lambda x: -x[0])

    # Hill-climb on BOTH min_arc and min_k2!
    for _, w0 in scored[:2]:
        cur_w = w0.copy()
        cur_va = min(solve_subset_max_payoff(adj, cur_w, [u, v], shells) for (u, v) in arcs)
        step_sz = 0.8
        for s in range(steps):
            cand_w = cur_w.copy()
            k_chg = rng.choice([1, 2, n])
            if k_chg == n:
                cand_w *= np.exp(np.array([rng.uniform(-step_sz, step_sz) for _ in range(n)]))
            else:
                for _ in range(k_chg):
                    idx = rng.randrange(n)
                    cand_w[idx] *= math.exp(rng.uniform(-step_sz, step_sz))
            cand_w /= cand_w.sum()
            va = min(solve_subset_max_payoff(adj, cand_w, [u, v], shells) for (u, v) in arcs)
            if va > cur_va + 1e-8:
                cur_va = va
                cur_w = cand_w
                if va > best_arc:
                    best_arc = va
                    best_w_arc = cand_w.copy()
            if s % 25 == 24:
                step_sz *= 0.55

    # Now hill-climb specifically on min_k2 starting from best_w_arc!
    cur_w = best_w_arc.copy()
    cur_v2 = min(solve_subset_max_payoff(adj, cur_w, [u, v], shells) for (u, v) in pairs)
    best_k2 = cur_v2
    best_w_k2 = cur_w.copy()
    step_sz = 0.7
    for s in range(steps):
        cand_w = cur_w.copy()
        k_chg = rng.choice([1, 2, n])
        if k_chg == n:
            cand_w *= np.exp(np.array([rng.uniform(-step_sz, step_sz) for _ in range(n)]))
        else:
            for _ in range(k_chg):
                idx = rng.randrange(n)
                cand_w[idx] *= math.exp(rng.uniform(-step_sz, step_sz))
        cand_w /= cand_w.sum()
        v2 = min(solve_subset_max_payoff(adj, cand_w, [u, v], shells) for (u, v) in pairs)
        if v2 > cur_v2 + 1e-8:
            cur_v2 = v2
            cur_w = cand_w
            if v2 > best_k2:
                best_k2 = v2
                best_w_k2 = cand_w.copy()
        if s % 25 == 24:
            step_sz *= 0.55

    # Also check full (M) at best_w_k2!
    N, S, T, S_edges, edge_idx, Gamma = shells
    mu_full, _, p_full = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, best_w_k2)
    supp_p = sum(1 for x in p_full if x > 1e-5) if p_full is not None else -1
    print(
        f"  {name:18s} (n={n:2d}): max_min_arc={best_arc:+.5f} | max_min_k2={best_k2:+.5f} | "
        f"full_M mu={mu_full:+.5f} (|supp(p*)|={supp_p})",
        flush=True,
    )
    return best_arc, best_w_arc, best_k2, best_w_k2, mu_full


def main():
    t0 = time.time()
    rng = random.Random(20270506)
    print("=" * 80, flush=True)
    print("M2-RED PHASE 6: ADVERSARIAL WEIGHT OPTIMIZATION ON (M_arc) & (M_2vertex)!", flush=True)
    print("=" * 80, flush=True)

    g6 = build_g6_bipartite()
    k44 = build_oriented_bipartite_circ(4, 4, [0, 1, 2])
    k55_3 = build_oriented_bipartite_circ(5, 5, [0, 1, 2])
    k55_4 = build_oriented_bipartite_circ(5, 5, [0, 1, 2, 3])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    c10 = circulant(10, [1, 2, 3])
    c10_s = circulant(10, [2, 3])
    t2 = [[0, 1], [0, 0]]
    i1 = [[0]]

    # Also a 3-cycle-free 4-partite / 5-partite graph!
    c5 = circulant(5, [1])
    c5_t2 = lex_blowup(c5, [t2, t2, i1, i1, i1])

    targets = [
        ("G6_bip", g6),
        ("Bip_K44_d3", k44),
        ("Bip_K55_d3", k55_3),
        ("Bip_K55_d4", k55_4),
        ("Circ7(1,2)", c7),
        ("N2=C8(1,3)", n2),
        ("N3=C11(1,2,4)", n3),
        ("C10(1,2,3)", c10),
        ("C10_shift(2,3)", c10_s),
        ("C5[T2,T2,1,1,1]", c5_t2),
        ("G6bip[T2..]", lex_blowup(g6, [t2, t2, t2, i1, i1, i1])),
    ]

    results = []
    for name, adj in targets:
        ba, wa, bk2, wk2, mf = optimize_w_for_k2(name, adj, rng, steps=60)
        results.append({
            "name": name,
            "n": len(adj),
            "adj": adj,
            "max_min_arc": ba,
            "w_arc": [float(x) for x in wa],
            "max_min_k2": bk2,
            "w_k2": [float(x) for x in wk2],
            "full_m_mu": mf,
        })
        if bk2 > 1e-5:
            # Check k=3 too!
            n = len(adj)
            shells = build_shells(adj)
            if n <= 11:
                v3 = min(
                    solve_subset_max_payoff(adj, wk2, list(tri), shells)
                    for tri in itertools.combinations(range(n), 3)
                )
                print(f"    >>> {name} BREAKS (M_2vertex) (min_k2={bk2:+.5f})! min_k3={v3:+.5f} <<<", flush=True)
                results[-1]["min_k3"] = v3

    with open("cloud_ch_closure/scripts/m2_red_phase6_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nPhase 6 DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
