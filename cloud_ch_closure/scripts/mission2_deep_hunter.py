#!/usr/bin/env python3
"""Mission 2 Round 2: Ruthless Non-Convex Hunter & Dual-Flow Anatomist for Eq. (12) Statement (M).

1. Exhaustive test over ALL n=5 C_3-free graphs (including non-SC, 774 graphs) & huge n=6..14 pool
   using:
   (a) Direct half-integral & rational z-search: sample/evolve z in [0, 1]^S and test exact LP
       f(z) = max_{w in Delta} min_i (C(z) w)_i > 0!
   (b) Coordinate ascent / simulated annealing directly on f(z) (avoids alternating-LP local traps!).
   (c) Targeted attack on graphs close to CH(3) boundary (N_d, Circ_{3d+1}, asymmetric blowups,
       4-layer dense graphs, non-SC graphs with sinks/sources, and near-minimal M_3 graphs).
2. Dual-separator & flow anatomy: extract exact rational (p*, f*) for tight instances to see
   whether p* has a universal closed-form or structural characterization!
"""

from __future__ import annotations

import json
import math
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from mission2_adaptive_b import (
    build_shells,
    circulant,
    enumerate_c3_free_n,
    exact_verify_payoff,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
    solve_w_given_z,
    solve_z_given_w,
    try_rationalize_counterexample,
)


def max_w_margin_for_z(n: int, N, S, T, edge_idx, Gamma, z: np.ndarray, eps_w: float = 1e-6):
    """Exact max_{w >= eps_w, sum w = 1} min_i payoff_i(z; w)."""
    return solve_w_given_z(n, N, S, T, None, edge_idx, Gamma, z, eps_w=eps_w)


def global_z_attack(adj, rng: random.Random, n_samples: int = 80, sa_steps: int = 60):
    """Try to find ANY z in [0, 1]^S such that C(z) w > 0 is feasible for some w > 0!"""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    if m == 0:
        return -1e9, None, None

    best_t = -1e9
    best_z = None
    best_w = None

    # Test structured z patterns first:
    # - z = 1/2 (gives M_3 w / 2)
    # - random continuous z in [0, 1]^m
    # - random {0, 1/2, 1}^m, {0, 1/3, 2/3, 1}^m, {0, 1/4, 1/2, 3/4, 1}^m
    # - asymmetric: z_{ij} = 1 if i < j else 0.5, etc.
    init_zs = [np.full(m, 0.5)]
    for k in range(n_samples):
        mode = k % 5
        if mode == 0:
            z = np.array([rng.random() for _ in range(m)])
        elif mode == 1:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        elif mode == 2:
            z = np.array([rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0]) for _ in range(m)])
        elif mode == 3:
            # Perturbation around 1/2! (Crucial: near z = 1/2 where M_3 is tight!)
            z = np.clip(0.5 + np.array([rng.uniform(-0.35, 0.35) for _ in range(m)]), 0.0, 1.0)
        else:
            # Sparse high values
            z = np.array([rng.random() ** 2 for _ in range(m)])
        init_zs.append(z)

    # Evaluate all initial z's, keep top 3 for coordinate ascent + alternating LP
    scored = []
    for z in init_zs:
        t, w = max_w_margin_for_z(n, N, S, T, edge_idx, Gamma, z, eps_w=1e-6)
        if t is None:
            continue
        if t > best_t:
            best_t, best_z, best_w = t, z.copy(), w.copy()
        if t > 1e-6:
            return best_t, best_w, best_z
        scored.append((t, z, w))

    scored.sort(key=lambda x: -x[0])
    # Refine top 3 with coordinate / block perturbation + alternating LP
    for _, z0, w0 in scored[:3]:
        cur_z = z0.copy()
        cur_w = w0.copy()
        cur_t = max_w_margin_for_z(n, N, S, T, edge_idx, Gamma, cur_z, eps_w=1e-6)[0]
        # 1) Alternating LP
        for _ in range(8):
            tz, zn, _ = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, cur_w)
            if tz is None:
                break
            if tz > best_t:
                best_t, best_w, best_z = tz, cur_w.copy(), zn.copy()
            if tz > 1e-6:
                return best_t, best_w, best_z
            tw, wn = max_w_margin_for_z(n, N, S, T, edge_idx, Gamma, zn, eps_w=1e-6)
            if tw is None:
                break
            if tw > best_t:
                best_t, best_w, best_z = tw, wn.copy(), zn.copy()
            if tw > 1e-6:
                return best_t, best_w, best_z
            if tw <= cur_t + 1e-9:
                break
            cur_t, cur_z, cur_w = tw, zn, wn

        # 2) Direct non-convex hill-climbing on z (changing 1..3 coordinates at a time!)
        for step in range(sa_steps):
            cand_z = cur_z.copy()
            num_chg = rng.choice([1, 1, 2, 3])
            for _ in range(num_chg):
                idx = rng.randrange(m)
                if rng.random() < 0.5:
                    cand_z[idx] = rng.choice([0.0, 0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75, 1.0])
                else:
                    cand_z[idx] = min(1.0, max(0.0, cand_z[idx] + rng.uniform(-0.3, 0.3)))
            tw, wn = max_w_margin_for_z(n, N, S, T, edge_idx, Gamma, cand_z, eps_w=1e-6)
            if tw is not None and tw > cur_t + 1e-10:
                cur_t, cur_z, cur_w = tw, cand_z, wn
                if tw > best_t:
                    best_t, best_w, best_z = tw, wn.copy(), cand_z.copy()
                if tw > 1e-6:
                    return best_t, best_w, best_z

    return best_t, best_w, best_z


def build_targeted_hard_graphs(rng: random.Random):
    """Construct adversarial C_3-free graphs close to the CH(3) threshold:
    - Oriented blowups of C_4, C_5, Circ_7, N_2, N_3 with asymmetric edges & transitive fibers
    - 4-layer dense graphs with shortcuts (max C_3-free on 4 layers)
    - Modified circulants (adding/removing arcs near M_3 = 0)
    - Random maximal C_3-free with high minimum outdegree!
    """
    graphs = []
    # 1. C_4 / C_5 / Circ_7 / N_2 with single arc edits and blowups
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    p3 = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]

    # Asymmetric blowups of C_5 and Circ_7 with internal edges
    graphs.append(("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])))
    graphs.append(("C5[T3,T2,1,1,1]", lex_blowup(c5, [t3, t2, [[0]], [[0]], [[0]]])))
    graphs.append(("C4[T3,T2,T2,1]", lex_blowup(c4, [t3, t2, t2, [[0]]])))
    graphs.append(("C4[P3,T2,1,1]", lex_blowup(c4, [p3, t2, [[0]], [[0]]])))
    graphs.append(("Circ7[T2,T2,1..]", lex_blowup(c7, [t2, t2] + [[[0]]] * 5)))
    graphs.append(("N2[T2,1..]", lex_blowup(n2, [t2] + [[[0]]] * 7)))

    # 2. C_7(1,2) + transitive extensions / partial blowups with random extra C_3-free arcs!
    for idx in range(25):
        base = lex_blowup(c7, [t2, [[0]], t2, [[0]], [[0]], [[0]], [[0]]]) if idx % 2 == 0 else lex_blowup(c4, [t3, t2, t2, t2])
        # Randomly flip/delete/add arcs keeping C_3-free
        nn = len(base)
        g = [row[:] for row in base]
        for _ in range(8):
            u, v = rng.randrange(nn), rng.randrange(nn)
            if u == v:
                continue
            if g[u][v]:
                g[u][v] = 0
            elif not g[v][u] and not any(g[v][w] and g[w][u] for w in range(nn)):
                g[u][v] = 1
        assert is_c3_free(g)
        graphs.append((f"mut_hard_{idx}", g))

    # 3. 14-vertex dihedral twist & 28-vertex ring? Let's build dense 10..14v graphs with max M_3 min-row!
    # Also test circulants on n=7..16 with ALL C_3-free step sets!
    for n in range(7, 16):
        # Find maximal C_3-free step sets (a subset S of {1..n-1} with S cap (-S) = empty, (S+S) cap (-S) = empty)
        half = list(range(1, (n + 1) // 2))
        for _ in range(30):
            steps = []
            cands = list(range(1, n))
            rng.shuffle(cands)
            for s in cands:
                if (n - s) % n in steps:
                    continue
                # Check s + s' != 0 mod n, s + s' + s'' != 0 mod n
                test = steps + [s]
                ok = True
                for a in test:
                    for b in test:
                        if (n - (a + b) % n) % n in test:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    steps.append(s)
            g = circulant(n, steps)
            if is_c3_free(g):
                graphs.append((f"circ_{n}_{sorted(steps)}", g))
    return graphs


def inspect_dual_anatomy(name: str, adj, w_arr: np.ndarray):
    """Solve Eq. (12) LP and print exact dual separator p*, plus compare with stationary/M_3 dual!"""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    t_val, z_opt, p_opt = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w_arr)
    # Also check M_3 = 3(A-I) - (A^3-I)
    M3 = np.zeros((n, n))
    for i in range(n):
        for j in N[i]:
            M3[i, j] = 2.0
        for j in S[i]:
            M3[i, j] = -1.0
        for k in T[i]:
            M3[i, k] = -1.0
    m3w = M3 @ w_arr
    # Also check if p_opt satisfies p^T C(z_binary) <= 0 for ALL binary z?
    # By minimax, if t_val <= 0, then p_opt achieves max_{z in {0,1}} sum p_i payoff_i(z) = t_val <= 0!
    p_str = [f"{x:.4f}" for x in p_opt] if p_opt is not None else []
    w_str = [f"{x:.4f}" for x in w_arr]
    print(f"  [DUAL ANATOMY] {name:18s}: mu={t_val:+.6f}, min(M3w/2)={0.5*m3w.min():+.6f}")
    print(f"    w  = {w_str}")
    print(f"    p* = {p_str}")
    if p_opt is not None:
        # Check p* . (M3 w) / 2
        print(f"    p*^T (M3 w / 2) = {0.5 * float(p_opt @ m3w):+.6f}, support(p*)={[i for i,v in enumerate(p_opt) if v > 1e-6]}")
    return t_val, p_opt


def main():
    t0 = time.time()
    rng = random.Random(20270102)
    hits = []

    print("=" * 78)
    print("MISSION 2 ROUND 2: NON-CONVEX Z-HUNTER + EXHAUSTIVE n=5 + DUAL ANATOMY")
    print("=" * 78)

    # 1. Exhaustive ALL n=5 (including non-SC! 774 graphs)
    print("\n--- STEP 1: Exhaustive ALL n=5 (774 labeled min_outdeg>=1 C_3-free graphs) ---")
    g5 = enumerate_c3_free_n(5, min_outdeg=1)
    max_t5 = -1e9
    for idx, adj in enumerate(g5):
        t_val, w_opt, z_opt = global_z_attack(adj, rng, n_samples=25, sa_steps=20)
        if t_val > max_t5:
            max_t5 = t_val
        if t_val > 1e-6:
            rat = try_rationalize_counterexample(adj, w_opt, z_opt)
            if rat is not None:
                print(f"  *** HIT AT n=5 (idx={idx})! min_payoff={rat[0]} ***")
                hits.append((f"exh_n5_{idx}", adj, rat))
                break
    print(f"  Exhaustive n=5 (all {len(g5)} graphs): max_mu={max_t5:+.6e}, hits={len(hits)}")

    # 2. Targeted hard graphs near CH(3) boundary
    print("\n--- STEP 2: Targeted Hard & Mutated Graphs Near CH(3) Boundary ---")
    hard = build_targeted_hard_graphs(rng)
    # Deduplicate by adj matrix tuple
    seen = set()
    uniq_hard = []
    for name, adj in hard:
        key = tuple(tuple(r) for r in adj)
        if key not in seen:
            seen.add(key)
            uniq_hard.append((name, adj))
    print(f"  Testing {len(uniq_hard)} unique hard C_3-free graphs with deep non-convex z-search...")
    max_hard = -1e9
    for name, adj in uniq_hard:
        t_val, w_opt, z_opt = global_z_attack(adj, rng, n_samples=100, sa_steps=80)
        if t_val > max_hard:
            max_hard = t_val
        if t_val > 1e-6:
            rat = try_rationalize_counterexample(adj, w_opt, z_opt)
            print(f"  *** HIT ON {name} (n={len(adj)})! t_val={t_val:+.6e}, exact_rat={rat is not None} ***")
            if rat is not None:
                hits.append((name, adj, rat))
                break
    print(f"  Targeted hard sweep complete: max_mu={max_hard:+.6e}, hits={len(hits)}")

    # 3. Also test graphs WITH SINKS (d^+(v) = 0 allowed? Note: if v is a sink, N_v = empty => payoff_v <= 0 ALWAYS!
    #    What if a graph has a SOURCE (d^-(v) = 0)?)
    print("\n--- STEP 3: Random Non-SC & Dense n=6..12 Deep Non-Convex z-Attack ---")
    for n, trials in [(6, 120), (7, 120), (8, 100), (10, 60), (12, 40)]:
        mx = -1e9
        for k in range(trials):
            adj = random_c3_free_subset(n, rng.uniform(0.6, 1.0), rng)
            # Skip if any sink (trivially payoff_i <= 0 at sink)
            if any(sum(row) == 0 for row in adj):
                continue
            t_val, w_opt, z_opt = global_z_attack(adj, rng, n_samples=60, sa_steps=50)
            if t_val > mx:
                mx = t_val
            if t_val > 1e-6:
                rat = try_rationalize_counterexample(adj, w_opt, z_opt)
                print(f"  *** HIT AT n={n} trial={k}! t_val={t_val:+.6e}, exact_rat={rat is not None} ***")
                if rat is not None:
                    hits.append((f"nonconv_n{n}_{k}", adj, rat))
                    break
        print(f"  n={n:2d}: max_mu={mx:+.6e}, hits_so_far={len(hits)}")
        if hits:
            break

    # 4. Dual separator anatomy on diverse asymmetric weighted graphs!
    print("\n--- STEP 4: Dual Separator p* Anatomy ---")
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1
    inspect_dual_anatomy("C5_asym_w", c5, np.array([1.0, 2.0, 3.0, 5.0, 7.0]) / 18.0)
    inspect_dual_anatomy("Circ7_asym_w", c7, np.array([1.0, 3.0, 2.0, 5.0, 1.0, 4.0, 2.0]) / 18.0)
    inspect_dual_anatomy("N2_unit", n2, np.ones(8) / 8.0)
    inspect_dual_anatomy("N2_asym_w", n2, np.array([1.0, 2.0, 3.0, 1.0, 4.0, 2.0, 5.0, 2.0]) / 20.0)
    inspect_dual_anatomy("Obs6_unit", g6_obs, np.ones(6) / 6.0)
    inspect_dual_anatomy("Obs6_asym_w", g6_obs, np.array([3.0, 1.0, 4.0, 2.0, 1.0, 5.0]) / 16.0)

    if hits:
        name, adj, (mn, wf, zf, pays) = hits[0]
        print(f"\n=== EXACT RATIONAL COUNTEREXAMPLE TO STATEMENT (M) ===")
        print(f"  name = {name}, n = {len(adj)}, min_payoff = {mn}")
        print(f"  adj  = {adj}")
        print(f"  w    = {[str(x) for x in wf]}")
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        print(f"  S_edges & z:")
        for idx, e in enumerate(S_edges):
            print(f"    {e}: {zf[idx]}")
        print(f"  payoffs = {[str(x) for x in pays]}")
        with open("cloud_ch_closure/scripts/mission2_counterexample.json", "w") as f:
            json.dump(
                {
                    "name": name,
                    "n": len(adj),
                    "adj": adj,
                    "w": [str(x) for x in wf],
                    "S_edges": S_edges,
                    "z": [str(x) for x in zf],
                    "min_payoff": str(mn),
                    "payoffs": [str(x) for x in pays],
                },
                f,
                indent=2,
            )

    print(f"\nMission 2 Round 2 finished in {time.time() - t0:.1f}s (total hits={len(hits)})")


if __name__ == "__main__":
    main()
