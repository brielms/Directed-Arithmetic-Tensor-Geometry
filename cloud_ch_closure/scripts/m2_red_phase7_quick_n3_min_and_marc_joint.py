#!/usr/bin/env python3
"""M2-RED Phase 7:
1. Exact LP minimization of N_3 = C_11(1,2,4) weights (for Phase 1 U_sets) + spike-weight (M_single) check on N_4, N_5!
2. Test (M_arc) and (M_2vertex) on G14_2orb_m7_neon46, unweighted n=12 G6_bip[I3,I3,I3,1,1,1],
   unweighted n=15 G6_bip[C4,C4,C4,1,1,1], NearBip_5x5_5, AND adversarial 3-tier graphs!
3. Test generalized q=4 Eq. (12) on girth >= 5 graphs RIGHT NOW (fast standalone check!).
"""

from __future__ import annotations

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
from m2_red_phase1_single_and_exact_bilevel import build_dihedral_2orbit, build_g6_bipartite, exact_verify_m_single
from m2_red_phase2_nuclear_attack import build_heawood_oriented, is_girth_ge_5, solve_q4_given_w
from m2_red_phase5_extremal_and_2vertex_test import min_support_p_bound, solve_subset_max_payoff


def minimize_w_for_fixed_U(adj, U_sets):
    """Given fixed U_i subseteq S_i, solve LP: min sum(w) s.t. M(U) w >= 1, w >= 1."""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    M = np.zeros((n, n))
    for i in range(n):
        Ui = set(U_sets[i])
        rem_S = S[i] - Ui
        hit_T = {k for u in Ui for k in N[u]} & T[i]
        for j in N[i]:
            M[i, j] += 1.0
        for j in rem_S:
            M[i, j] -= 1.0
        for k in hit_T:
            M[i, k] -= 1.0
    res = linprog(np.ones(n), A_ub=-M, b_ub=-np.ones(n), bounds=[(1.0, None)] * n, method="highs")
    if not res.success:
        return None
    return res.x


def spike_attack_m_single(name: str, adj, rng: random.Random, trials: int = 80):
    """Test whether a spike weight w_0 = M (plus random/LP-optimized light weights) violates (M_single)!
    For a given weight vector w, single_max(i) is exact bipartite min-cut (solve_subset_max_payoff([i])).
    Even better: given spike vertex 0 (w_0 = 10000), force:
      - if 0 in N_i: U_i = empty (wins by +10000)
      - if 0 in S_i: 0 MUST be in U_i (dodges -10000)
      - if 0 in T_i: NO u in S_i with u->0 can be in U_i (dodges -10000)
    Then randomly choose remaining U_i bits and test LP feasibility M(U) w >= 1, w >= 1!
    """
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    for t in range(trials):
        spike = t % n
        U_sets = []
        for i in range(n):
            if spike in N[i]:
                U_sets.append(set())
            elif spike in S[i]:
                # Put spike in U_i, and randomly include others
                Ui = {spike}
                for u in S[i]:
                    if u != spike and rng.random() < 0.4:
                        Ui.add(u)
                U_sets.append(Ui)
            elif spike in T[i]:
                # Forbid any u in S[i] with spike in N[u]
                allowed = [u for u in S[i] if spike not in N[u]]
                Ui = {u for u in allowed if rng.random() < 0.4}
                U_sets.append(Ui)
            else:
                Ui = {u for u in S[i] if rng.random() < 0.5}
                U_sets.append(Ui)
        w_sol = minimize_w_for_fixed_U(adj, U_sets)
        if w_sol is not None:
            # Rationalize cleanly!
            for mult in [1, 2, 4, 6, 12, 60, 1000]:
                w_int = [max(1, round(float(x) * mult)) for x in w_sol]
                mn, mgs = exact_verify_m_single(adj, [Fraction(x) for x in w_int], U_sets)
                if mn > 0:
                    print(f"  *** SPIKE (M_single) VIOLATION ON {name} (n={n}) at trial {t}!! sum(w)={sum(w_int)}, max(w)={max(w_int)}, min_margin=+{mn} ***", flush=True)
                    return w_int, U_sets, mn
    print(f"  {name:20s} (n={n:2d}): no spike violation in {trials} trials", flush=True)
    return None, None, None


def main():
    t0 = time.time()
    rng = random.Random(20270507)
    print("=" * 80, flush=True)
    print("M2-RED PHASE 7: N_3 MINIMIZATION + N_4/N_5 SPIKE + (M_arc) STRESS + q=4 CRUCIBLE", flush=True)
    print("=" * 80, flush=True)

    # 1. Minimize N_3 weights from Phase 1 U_sets!
    print("\n[PART 1] Minimizing N_3 = C_11(1,2,4) weights + Spike (M_single) Attack on N_4, N_5:", flush=True)
    with open("cloud_ch_closure/scripts/m2_red_phase1_results.json") as f:
        p1 = json.load(f)
    for item in p1["m_single_violators"]:
        if item["name"] == "N3=C11(1,2,4)":
            w_lp = minimize_w_for_fixed_U(item["adj"], item["U"])
            print(f"  N_3 LP-minimized continuous weights (sum={w_lp.sum():.2f}): {[round(float(x), 3) for x in w_lp]}", flush=True)
            for mult in [1, 2, 3, 4, 6, 10, 12]:
                w_int = [max(1, round(float(x) * mult)) for x in w_lp]
                mn, mgs = exact_verify_m_single(item["adj"], [Fraction(x) for x in w_int], [set(u) for u in item["U"]])
                if mn > 0:
                    print(f"  N_3 MINIMIZED EXACT INTEGER WITNESS: sum={sum(w_int)}, max={max(w_int)}, w={w_int}, margins={[int(x) for x in mgs]}", flush=True)
                    break

    n4 = circulant(14, [1, 2, 3, 5])
    n5 = circulant(17, [1, 2, 3, 4, 6])
    c13s = circulant(13, [2, 3, 4])
    spike_attack_m_single("N4=C14(1,2,3,5)", n4, rng, trials=150)
    spike_attack_m_single("N5=C17(1,2,3,4,6)", n5, rng, trials=150)
    spike_attack_m_single("C13_shift(2,3,4)", c13s, rng, trials=150)

    # 2. Check (M_arc) & (M_2vertex) on G14_2orb_m7_neon46, unweighted n=12/n=15, and random multi-tier weights!
    print("\n[PART 2] Testing (M_arc) & (M_2vertex) on Unweighted n=12/n=15 & G14_2orb_m7:", flush=True)
    g6 = build_g6_bipartite()
    i3 = [[0] * 3 for _ in range(3)]
    i1 = [[0]]
    c4 = circulant(4, [1])
    g12 = lex_blowup(g6, [i3, i3, i3, i1, i1, i1])
    g15 = lex_blowup(g6, [c4, c4, c4, i1, i1, i1])
    g14 = build_dihedral_2orbit(7, [5, 6], [1, 3], [3], [2, 4])

    for nm, adj, w_np in [
        ("G12_unif(G6[I3..])", g12, np.ones(12) / 12.0),
        ("G15_unif(G6[C4..])", g15, np.ones(15) / 15.0),
    ]:
        info = min_support_p_bound(adj, w_np, max_k=2)
        print(f"  {nm:22s}: min_k1={info['min_k1']:+.5f} (>0!), min_arc={info['min_arc']:+.5f}, min_k2={info['min_k2']:+.5f}", flush=True)

    # Find G14_2orb_m7 M_single violator weight via spike attack or CP-SAT and check (M_arc)!
    w14, U14, _ = spike_attack_m_single("G14_2orb_m7", g14, rng, trials=200)
    if w14 is not None:
        w14_np = np.array(w14, dtype=float)
        w14_np /= w14_np.sum()
        info14 = min_support_p_bound(g14, w14_np, max_k=2)
        print(f"  G14_2orb_m7_spikeW    : min_k1={info14['min_k1']:+.5f} (>0!), min_arc={info14['min_arc']:+.5f}, min_k2={info14['min_k2']:+.5f}", flush=True)

    # 3. Fast Generalized q=4 Eq. (12) Crucible!
    print("\n[PART 3] Generalized q = 4 Eq. (12) Crucible on Girth >= 5 Digraphs:", flush=True)
    c5 = circulant(5, [1])
    t2 = [[0, 1], [0, 0]]
    q4_graphs = [
        ("C5", c5),
        ("C6", circulant(6, [1])),
        ("C7", circulant(7, [1])),
        ("C9(1,2)", circulant(9, [1, 2])),
        ("C10(1,2)", circulant(10, [1, 2])),
        ("C11(1,3)", circulant(11, [1, 3])),
        ("C13(1,2,3)", circulant(13, [1, 2, 3])),
        ("C14(1,3)", circulant(14, [1, 3])),
        ("C15(1,3,4)", circulant(15, [1, 3, 4])),
        ("C17(1,2,3,4)", circulant(17, [1, 2, 3, 4])),
        ("Heawood14_orient", build_heawood_oriented(rng)),
        ("C5[T2,1,1,1,1]", lex_blowup(c5, [t2, i1, i1, i1, i1])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, i1, i1, i1])),
    ]
    for n4_g in [8, 10, 12]:
        added = 0
        for _ in range(100):
            g = [[0] * n4_g for _ in range(n4_g)]
            pairs = [(u, v) for u in range(n4_g) for v in range(n4_g) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if g[v][u]:
                    continue
                g[u][v] = 1
                if not is_girth_ge_5(g):
                    g[u][v] = 0
            if is_strongly_connected(g):
                q4_graphs.append((f"rand_g5_n{n4_g}_{added}", g))
                added += 1
                if added >= 5:
                    break

    q4_hits = []
    for name, adj in q4_graphs:
        if not is_girth_ge_5(adj):
            continue
        nn = len(adj)
        best_mu4 = -1e9
        for r in range(25):
            if r == 0:
                w0 = np.ones(nn) / nn
            else:
                sc = [1.5, 4.0, 8.0][r % 3]
                w0 = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(nn)])
                w0 /= w0.sum()
            mu4, z4 = solve_q4_given_w(adj, w0)
            if mu4 is not None and mu4 > best_mu4:
                best_mu4 = mu4
            if mu4 is not None and mu4 > 1e-6:
                q4_hits.append((name, mu4))
                print(f"  *** q=4 HIT ON {name}! mu4={mu4:+.6e} ***", flush=True)
                break
        print(f"  q=4 {name:20s} (n={nn:2d}): max_mu4 = {best_mu4:+.4e}", flush=True)

    print(f"\nPhase 7 DONE in {time.time()-t0:.1f}s! q=4 hits = {len(q4_hits)}", flush=True)


if __name__ == "__main__":
    main()
