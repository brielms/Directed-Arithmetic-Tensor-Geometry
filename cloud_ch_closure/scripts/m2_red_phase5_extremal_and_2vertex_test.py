#!/usr/bin/env python3
"""M2-RED Phase 5: Extremal Architectures (Variable Circular-Arc, Paley Bipartite K_{7,7}/K_{11,11},
G6_bip Iterated Blowups, 2D Tori) + Ruthless Attack on (M_2vertex) & (M_arc)!

Tests:
1. Variable-outdegree circular-interval & skip-interval C_3-free graphs (n=8..22).
2. Iterated blowups of G6_bip (G6_bip[T2..], G6_bip[C4..], G6_bip[G6_bip] n=36),
   Paley/Fano oriented bipartite tournaments K_{7,7} (n=14) & K_{11,11} (n=22),
   and 2D torus Cayley graphs Z_4 x Z_4, Z_5 x Z_5, Z_3 x Z_7.
3. ATTACK ON (M_2vertex) and (M_arc):
   Can we REFUTE the 2-vertex dual hypothesis:
       "exists p with |supp(p)| <= 2 (or supported on a single arc u->v) such that max_z p^T payoff(z; w) <= 0"?!
   For fixed (A, w) and pair {u, v}, check min_{alpha in [0,1]} max_z (alpha payoff_u(z) + (1-alpha) payoff_v(z))!
   Note: That is a tiny 1-parameter convex optimization (exact LP in (alpha, dual flow) or 15-step golden-section)!
   Even better: directly minimize over alpha in [0,1] via a SINGLE LP (literally solve_z_given_w restricted to rows {u, v}!!).
   WAIT A SECOND!! For any subset S_sub = {u, v} of size 2:
       min_{supp(p) <= {u, v}} max_z p^T payoff(z; w)  ==  max_{z in [0,1]^S} min(payoff_u(z; w), payoff_v(z; w))!!
   THAT IS A SINGLE TINY LP!!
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
    exact_verify_payoff,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    solve_z_given_w,
    try_rationalize_counterexample,
)
from m2_red_phase1_single_and_exact_bilevel import (
    build_g6_bipartite,
    build_oriented_bipartite_circ,
    exact_verify_m_single,
    solve_m_single_cpsat,
)
from m2_red_phase2_nuclear_attack import (
    check_uniform_m_single,
    deep_attack_full_m,
    solve_beta_given_w,
)


def solve_subset_max_payoff(adj, w: np.ndarray, subset: list[int], shells=None) -> float:
    """Exact max_{z in [0,1]^S} min_{i in subset} payoff_i(z; w) = min_{supp(p) <= subset} max_z p^T payoff(z; w)."""
    n = len(adj)
    if shells is None:
        shells = build_shells(adj)
    N, S, T, S_edges, edge_idx, Gamma = shells

    # Restrict to only variables appearing in rows of subset!
    rel_S = set()
    rel_T = []
    for i in subset:
        for j in S[i]:
            rel_S.add(edge_idx[(i, j)])
        for k in T[i]:
            rel_T.append((i, k))
            for e in Gamma[(i, k)]:
                rel_S.add(e)
    rel_S_list = sorted(rel_S)
    e_map = {e: idx for idx, e in enumerate(rel_S_list)}
    t_map = {pair: idx for idx, pair in enumerate(rel_T)}
    ms = len(rel_S_list)
    mt = len(rel_T)
    nv = 1 + ms + mt

    c = np.zeros(nv)
    c[0] = -1.0  # maximize t

    rows = []
    b_ub = []
    for i in subset:
        row = np.zeros(nv)
        row[0] = 1.0
        for j in S[i]:
            row[1 + e_map[edge_idx[(i, j)]]] = -w[j]
        for k in T[i]:
            row[1 + ms + t_map[(i, k)]] = w[k]
        rows.append(row)
        b_ub.append(sum(w[j] for j in N[i]) - sum(w[j] for j in S[i]))

    for pair in rel_T:
        yi = 1 + ms + t_map[pair]
        for e in Gamma[pair]:
            row = np.zeros(nv)
            row[1 + e_map[e]] = 1.0
            row[yi] = -1.0
            rows.append(row)
            b_ub.append(0.0)

    bounds = [(None, None)] + [(0.0, 1.0)] * (ms + mt)
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    if not res.success:
        return -1e9
    return float(res.x[0])


def min_support_p_bound(adj, w: np.ndarray, max_k: int = 3):
    """Test whether (A, w) admits a dual separator p of support size k = 1, 2, (or single arc u->v), or 3!
    Returns dict with exact min values for k=1, arc, k=2, and (if n<=12) k=3.
    """
    n = len(adj)
    shells = build_shells(adj)
    res = {}

    # k = 1
    v1 = [solve_subset_max_payoff(adj, w, [i], shells) for i in range(n)]
    res["min_k1"] = min(v1)

    # single arc u -> v
    arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
    va = [solve_subset_max_payoff(adj, w, [u, v], shells) for (u, v) in arcs]
    res["min_arc"] = min(va) if va else 1e9

    # all pairs {u, v}
    v2 = [solve_subset_max_payoff(adj, w, [u, v], shells) for u in range(n) for v in range(u + 1, n)]
    res["min_k2"] = min(v2) if v2 else 1e9

    # if k=2 fails (> 1e-6), check k=3 too!
    if res["min_k2"] > 1e-6 and max_k >= 3 and n <= 12:
        v3 = [
            solve_subset_max_payoff(adj, w, [u, v, x], shells)
            for u, v, x in itertools.combinations(range(n), 3)
        ]
        res["min_k3"] = min(v3) if v3 else 1e9
    return res


def build_variable_circular_interval(n: int, degs: list[int]):
    """Vertex i points to (i+1)%n, ..., (i+degs[i])%n."""
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in range(1, degs[i] + 1):
            adj[i][(i + s) % n] = 1
    return adj


def build_paley_bipartite(p: int):
    """Oriented K_{p, p} where h -> l iff (l - h) mod p in {0} U QR_p, else l -> h.
    For p = 7: |QR_7| = 3 -> d_H = 4, d_L = 3 (n = 14).
    For p = 11: |QR_11| = 5 -> d_H = 6, d_L = 5 (n = 22).
    """
    qr = {(x * x) % p for x in range(1, p)} | {0}
    return build_oriented_bipartite_circ(p, p, sorted(qr))


def build_torus_cayley(m1: int, m2: int, steps: list[tuple[int, int]]):
    n = m1 * m2
    adj = [[0] * n for _ in range(n)]
    for a in range(m1):
        for b in range(m2):
            u = a * m2 + b
            for da, db in steps:
                v = ((a + da) % m1) * m2 + ((b + db) % m2)
                adj[u][v] = 1
    return adj


def main():
    t0 = time.time()
    rng = random.Random(20270505)
    print("=" * 80, flush=True)
    print("M2-RED PHASE 5: EXTREMAL ARCHITECTURES + (M_2vertex) / (M_arc) ATTACK!", flush=True)
    print("=" * 80, flush=True)

    # ------------------------------------------------------------------
    # PART 1: Extremal Architectures
    # ------------------------------------------------------------------
    print("\n[PART 1] Extremal Architectures (Variable Circular-Arc, Paley Bipartite, G6_bip Blowups, 2D Tori):", flush=True)
    g6 = build_g6_bipartite()
    c4 = circulant(4, [1])
    t2 = [[0, 1], [0, 0]]
    i1 = [[0]]

    ext_graphs = [
        ("G6bip[T2,T2,T2,1,1,1]", lex_blowup(g6, [t2, t2, t2, i1, i1, i1])),
        ("G6bip[1,1,1,T2,T2,T2]", lex_blowup(g6, [i1, i1, i1, t2, t2, t2])),
        ("G6bip[T2]*6", lex_blowup(g6, [t2] * 6)),
        ("G6bip[C4,C4,C4,1,1,1]", lex_blowup(g6, [c4, c4, c4, i1, i1, i1])),
        ("G6bip[G6bip]", lex_blowup(g6, [g6] * 6)),
        ("Paley_Bip_K7x7", build_paley_bipartite(7)),
        ("Paley_Bip_K11x11", build_paley_bipartite(11)),
    ]

    # Add 2D torus Cayley graphs!
    for m1, m2 in [(4, 4), (5, 5), (3, 7)]:
        added = 0
        for _ in range(80):
            cands = [(a, b) for a in range(m1) for b in range(m2) if not (a == 0 and b == 0)]
            rng.shuffle(cands)
            steps = []
            for s in cands:
                neg = ((-s[0]) % m1, (-s[1]) % m2)
                if neg == s or neg in steps:
                    continue
                test = steps + [s]
                ok = True
                for x in test:
                    for y in test:
                        z = ((-x[0] - y[0]) % m1, (-x[1] - y[1]) % m2)
                        if z in test:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    steps.append(s)
            g = build_torus_cayley(m1, m2, steps)
            if is_c3_free(g) and is_strongly_connected(g):
                ext_graphs.append((f"Torus_{m1}x{m2}_d{len(steps)}_{added}", g))
                added += 1
                if added >= 3:
                    break

    # Add Variable-Outdegree Circular-Interval C_3-free graphs!
    for n_v in [9, 12, 15, 18]:
        added = 0
        for _ in range(200):
            # Variable degrees oscillating between 1 and n_v//2!
            degs = [rng.choice([1, 1, 2, max(2, n_v // 3), max(3, n_v // 2 - 1)]) for _ in range(n_v)]
            g = build_variable_circular_interval(n_v, degs)
            if is_c3_free(g) and is_strongly_connected(g):
                ext_graphs.append((f"VarCirc_n{n_v}_{added}", g))
                added += 1
                if added >= 3:
                    break

    ext_hits = []
    for name, adj in ext_graphs:
        n = len(adj)
        u_v, u_mn, _ = check_uniform_m_single(adj)
        st_ms = "SKIP"
        if n <= 16:
            st_ms, w_ms, U_ms = solve_m_single_cpsat(adj, M_w=1000, time_limit=3.0)
            if st_ms == "VIOL":
                mn_ex, _ = exact_verify_m_single(adj, [Fraction(x) for x in w_ms], U_ms)
                st_ms = f"VIOL(+{mn_ex})"
        if n <= 22:
            b, eta, wb, zb, hit = deep_attack_full_m(adj, rng, budget="medium" if n <= 14 else "fast")
        else:
            # n=25, 36: fast LP across 15 extreme + structured weights
            N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
            b, eta, hit = 1e9, 1e9, False
            for r in range(12):
                w0 = np.ones(n) / n if r == 0 else np.array([math.exp(rng.uniform(-5, 5)) for _ in range(n)])
                w0 /= w0.sum()
                bv, zv, _ = solve_beta_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w0)
                if bv < b:
                    b = bv
                if bv < 1.0 - 1e-6:
                    hit = True
                    wb, zb = w0, zv
                    break
        if hit:
            rat = try_rationalize_counterexample(adj, wb, zb)
            ext_hits.append((name, adj, wb, zb, rat))
            print(f"  *** FULL (M) HIT ON {name}! beta={b:.6f}, rat={rat is not None} ***", flush=True)
        print(f"  {name:24s} (n={n:2d}): unif_ms={u_mn:+2d} | M_single={st_ms:12s} | full_M min_beta={b:.6f} | min_eta={eta:+.2e}", flush=True)

    # ------------------------------------------------------------------
    # PART 2: RUTHLESS ATTACK ON (M_2vertex) AND (M_arc)!!
    # ------------------------------------------------------------------
    print("\n[PART 2] Attacking (M_2vertex) (|supp(p)| <= 2) & (M_arc) (single arc u->v):", flush=True)
    # Test on ALL Phase 1 (M_single) violators + random extreme-weighted bipartite/circulant/3-layer graphs!
    k2_viols = []
    arc_viols = []

    test_cases = []
    # Load Phase 1 violators
    with open("cloud_ch_closure/scripts/m2_red_phase1_results.json") as f:
        p1 = json.load(f)
    for item in p1["m_single_violators"]:
        w_np = np.array(item["w"], dtype=float)
        w_np /= w_np.sum()
        test_cases.append((item["name"] + "_msW", item["adj"], w_np))

    # Also test MANY adversarial weight profiles on G6_bip, Bip_K44, Bip_K55, N_3, Circ7, C8(1,3), 3-layer & random graphs!
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    k44 = build_oriented_bipartite_circ(4, 4, [0, 1, 2])
    k55 = build_oriented_bipartite_circ(5, 5, [0, 1, 2])
    # 3-tier asymmetric bipartite & 3-cycle-free 3-partite? Wait: 3-partite with C_3-free is 4-partite or C_5!
    # Wait: test weights with 3 tiers / geometric / random log-uniform on K33, K44, K55, N3, Circ7, Paley7!
    pal7 = build_paley_bipartite(7)
    for gname, g in [
        ("G6_bip", g6),
        ("Bip_K44", k44),
        ("Bip_K55", k55),
        ("N3", n3),
        ("Circ7", c7),
        ("N2", n2),
        ("Paley7", pal7),
        ("G6bip[T2..]", lex_blowup(g6, [t2, t2, t2, i1, i1, i1])),
    ]:
        nn = len(g)
        for r in range(30):
            scale = [1.5, 4.0, 8.0][r % 3]
            w0 = np.array([math.exp(rng.uniform(-scale, scale)) for _ in range(nn)])
            w0 /= w0.sum()
            test_cases.append((f"{gname}_r{r}", g, w0))

    # Also test random dense C_3-free n=7,8,9,10 with random weights!
    for n_r in [7, 8, 9, 10]:
        for k in range(25):
            # random C3-free SC
            g = [[0] * n_r for _ in range(n_r)]
            pairs = [(u, v) for u in range(n_r) for v in range(n_r) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if not g[v][u] and not any(g[v][x] and g[x][u] for x in range(n_r)):
                    if rng.random() < 0.85:
                        g[u][v] = 1
            if is_strongly_connected(g):
                w0 = np.array([math.exp(rng.uniform(-5.0, 5.0)) for _ in range(n_r)])
                w0 /= w0.sum()
                test_cases.append((f"rand_n{n_r}_{k}", g, w0))

    max_k2_val = -1e9
    max_arc_val = -1e9
    worst_k2 = None
    worst_arc = None
    for name, adj, w_np in test_cases:
        # Fast filter: only check k2 if min_k1 > 0 OR it's a named case!
        shells = build_shells(adj)
        n = len(adj)
        v1 = min(solve_subset_max_payoff(adj, w_np, [i], shells) for i in range(n))
        if v1 <= 1e-6 and "_msW" not in name:
            continue
        info = min_support_p_bound(adj, w_np, max_k=3)
        if info["min_arc"] > max_arc_val:
            max_arc_val = info["min_arc"]
            worst_arc = (name, n, info, w_np)
        if info["min_k2"] > max_k2_val:
            max_k2_val = info["min_k2"]
            worst_k2 = (name, n, info, w_np)
        if info["min_arc"] > 1e-6:
            arc_viols.append((name, adj, w_np, info))
        if info["min_k2"] > 1e-6:
            k2_viols.append((name, adj, w_np, info))
            print(
                f"  *** (M_2vertex) REFUTED ON {name} (n={n})!! min_k1={info['min_k1']:+.5f}, "
                f"min_arc={info['min_arc']:+.5f}, min_k2={info['min_k2']:+.5f}, min_k3={info.get('min_k3', 'N/A')} ***",
                flush=True,
            )

    print(f"\n  Tested {len(test_cases)} weighted instances for (M_arc) & (M_2vertex):", flush=True)
    print(f"    (M_arc) violations (> 1e-6): {len(arc_viols)} | worst_arc = {worst_arc[0] if worst_arc else None} ({max_arc_val:+.6f})", flush=True)
    print(f"    (M_2vertex) violations (> 1e-6): {len(k2_viols)} | worst_k2 = {worst_k2[0] if worst_k2 else None} ({max_k2_val:+.6f})", flush=True)
    if arc_viols and not k2_viols:
        nm, a, wn, inf = arc_viols[0]
        print(f"    First (M_arc) violation: {nm}, info={inf}", flush=True)

    # Save any (M_2vertex) / (M_arc) violations for exact rational verification!
    out = {
        "ext_full_m_hits": len(ext_hits),
        "arc_viols_count": len(arc_viols),
        "k2_viols_count": len(k2_viols),
        "k2_viol_examples": [
            {"name": nm, "n": len(a), "adj": a, "w": [float(x) for x in wn], "info": inf}
            for nm, a, wn, inf in k2_viols[:5]
        ],
        "arc_viol_examples": [
            {"name": nm, "n": len(a), "adj": a, "w": [float(x) for x in wn], "info": inf}
            for nm, a, wn, inf in arc_viols[:5]
        ],
    }
    with open("cloud_ch_closure/scripts/m2_red_phase5_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPhase 5 DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
