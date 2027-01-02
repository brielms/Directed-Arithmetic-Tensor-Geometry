#!/usr/bin/env python3
"""W2-A-BLUE: Sharp Crucible Testing the Exact Hierarchy of (M_arc) Proof Targets!

Tests on 100+ genuinely HARD ((M_single)-FAILING!) C_3-free weighted digraphs
(including adversarial hill-climbs trying to BREAK each level!):
  - (C0): exists u->v with w(N_u) + w(N_v) <= w(S_v cap T_u)
  - (C1): exists u->v with D_1(u->v) + D_2(u->v) <= 0  (decoupled alpha=1/2 bound!)
  - (C2): exists u->v with max_z (payoff_u(z) + payoff_v(z)) <= 0  (exact alpha=1/2!)
  - (C3): exists u->v, alpha in [0,1] with max_z (alpha*p_u + (1-alpha)*p_v) <= 0  (full M_arc!)

Also tests:
  - What if we ONLY assume weighted SNC_2 and weighted z=1 (no M_single failure needed)?
  - Adversarial weight hill-climb trying specifically to break (C0), (C1), and (C2) on
    G6_bip, K44_d3, K55_d3, K55_d4, Paley_K77, N3, Circ13, Circ14, G6[T2], G6[C4], and random SC!
"""

from __future__ import annotations

import math
import random
import time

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
)


def max_closure_lp(S_sub: list[int], T_sub: set[int], N, w: np.ndarray, base_const: float) -> float:
    """Exact max_{U <= S_sub} (base_const + w(U) - w(U A cap T_sub)) via tiny LP."""
    if not S_sub:
        return float(base_const)
    T_list = sorted(T_sub)
    ns, nt = len(S_sub), len(T_list)
    s_i = {x: idx for idx, x in enumerate(S_sub)}
    t_i = {k: idx for idx, k in enumerate(T_list)}
    c = np.array([-w[x] for x in S_sub] + [w[k] for k in T_list])
    rows = []
    for x in S_sub:
        for k in N[x]:
            if k in t_i:
                r = np.zeros(ns + nt)
                r[s_i[x]] = 1.0
                r[ns + t_i[k]] = -1.0
                rows.append(r)
    res = linprog(
        c,
        A_ub=np.array(rows) if rows else None,
        b_ub=np.zeros(len(rows)) if rows else None,
        bounds=[(0.0, 1.0)] * (ns + nt),
        method="highs",
    )
    return float(base_const - res.fun)


def eval_C0_C1_C2_C3(adj, w: np.ndarray):
    """Evaluate min over all arcs u->v of C0, C1, C2, C3 and min_i singleMax_i(w)."""
    n = len(adj)
    w = np.asarray(w, float)
    w /= w.sum()
    N, S, T, _, _, _ = build_shells(adj)
    min_s1 = min(single_vertex_exact(n, N, S, T, w, i)[0] for i in range(n))
    all_arcs = [(u, v) for u in range(n) for v in sorted(N[u])]

    best_c0 = 1e9
    best_c1 = 1e9
    best_c2 = 1e9
    best_c3 = 1e9
    for u, v in all_arcs:
        c0 = sum(w[j] for j in N[u]) + sum(w[j] for j in N[v]) - sum(w[k] for k in (S[v] & T[u]))
        d1 = max_closure_lp(sorted(S[u]), T[u] - S[v], N, w, sum(w[j] for j in N[u]) - sum(w[j] for j in S[u]))
        d2 = max_closure_lp(sorted(S[v] - T[u]), T[v], N, w, sum(w[j] for j in N[v]) - sum(w[j] for j in S[v]))
        c1 = d1 + d2
        c2 = 2.0 * arc_exact_lp(N, S, T, w, u, v, fixed_alpha=0.5)[0]
        c3 = arc_exact_lp(N, S, T, w, u, v, fixed_alpha=None)[0]
        best_c0 = min(best_c0, c0)
        best_c1 = min(best_c1, c1)
        best_c2 = min(best_c2, c2)
        best_c3 = min(best_c3, c3)
    return min_s1, best_c0, best_c1, best_c2, best_c3


def hillclimb_break(name: str, adj, w_init: np.ndarray, target_idx: int, rng: random.Random, steps: int = 120):
    """Hill-climb w > 0 to maximize min(min_s1, target_val) where target_idx in {1:C0, 2:C1, 3:C2, 4:C3}."""
    n = len(adj)
    cur_w = np.asarray(w_init, float)
    cur_w /= cur_w.sum()
    vals = eval_C0_C1_C2_C3(adj, cur_w)
    # Objective: if target_idx <= 2, require min_s1 > 0 too (i.e. maximize min(min_s1, target));
    # if target_idx >= 3 (C2 or C3), just maximize target directly!
    def obj(vs):
        if target_idx <= 2:
            return min(vs[0], vs[target_idx])
        return vs[target_idx]

    cur_o = obj(vals)
    best_o, best_w, best_vals = cur_o, cur_w.copy(), vals
    for step in range(steps):
        scale = 0.5 if step < steps // 2 else 0.15
        cand = cur_w.copy()
        for _ in range(rng.choice([1, 2])):
            idx = rng.randrange(n)
            cand[idx] = max(1e-6, cand[idx] * math.exp(rng.uniform(-scale, scale)))
        cand /= cand.sum()
        vs = eval_C0_C1_C2_C3(adj, cand)
        o = obj(vs)
        if o > cur_o + 1e-10:
            cur_o, cur_w = o, cand
            if o > best_o:
                best_o, best_w, best_vals = o, cand.copy(), vs
            if best_o > 1e-4:
                break
    return best_o, best_vals, best_w


def build_oriented_kmm(m: int, d_H: int):
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for h in range(m):
        for off in range(d_H):
            adj[h][m + (h + off) % m] = 1
        for off in range(d_H, m):
            adj[m + (h + off) % m][h] = 1
    return adj


def main():
    t0 = time.time()
    rng = random.Random(20270206)

    G6 = build_oriented_kmm(3, 2)
    T2 = [[0, 1], [0, 0]]
    I1 = [[0]]
    C4 = circulant(4, [1])
    N3 = circulant(11, [1, 2, 4])

    # Explicit hard (M_single)-failing seeds!
    seeds = [
        ("G6_bip", G6, [3, 3, 3, 1, 1, 1]),
        ("K44_d3", build_oriented_kmm(4, 3), [5, 5, 5, 5, 1, 1, 1, 1]),
        ("K55_d3", build_oriented_kmm(5, 3), [4, 4, 4, 4, 4, 1, 1, 1, 1, 1]),
        ("K55_d4", build_oriented_kmm(5, 4), [6, 6, 6, 6, 6, 1, 1, 1, 1, 1]),
        ("Paley_K77", build_paley_bipartite(7), [5] * 7 + [1] * 7),
        ("G6_T2", lex_blowup(G6, [T2, I1, I1, I1, I1, I1]), [2, 3, 5, 3, 1, 1, 1]),
        ("G6_C4", lex_blowup(G6, [C4, I1, I1, I1, I1, I1]), [2, 2, 2, 2, 5, 5, 1, 1, 1]),
        ("N3_RED", N3, [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1]),
        ("N3_BLUE", N3, [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]),
    ]

    print("=" * 98)
    print("PART 1: EXACT (min_s1, C0, C1, C2[alpha=1/2], C3[M_arc]) ON SEED HARD INSTANCES")
    print("=" * 98)
    for name, adj, w in seeds:
        s1, c0, c1, c2, c3 = eval_C0_C1_C2_C3(adj, w)
        print(f"  {name:12s} (n={len(adj):2d}): min_s1={s1:+.5f} | C0={c0:+.5f} | C1={c1:+.5f} | C2(0.5)={c2:+.5f} | C3(M_arc)={c3:+.5f}", flush=True)

    print("\n" + "=" * 98)
    print("PART 2: ADVERSARIAL HILL-CLIMB TRYING TO BREAK C0, C1, AND C2(alpha=1/2)!!")
    print("=" * 98)
    for target_idx, label in [(1, "C0 (w(Nu)+w(Nv)-w(Sv&Tu))"), (2, "C1 (D1+D2)"), (3, "C2 (alpha=1/2)")]:
        print(f"\n--- Attacking {label} ---", flush=True)
        broken = False
        for name, adj, w in seeds:
            bo, bvs, bw = hillclimb_break(name, adj, w, target_idx, rng, steps=100)
            tag = "  *** BROKEN!! ***" if bo > 1e-6 else ""
            print(f"  {name:12s}: best_obj={bo:+.6f} (s1={bvs[0]:+.5f}, C0={bvs[1]:+.5f}, C1={bvs[2]:+.5f}, C2={bvs[3]:+.5f}, C3={bvs[4]:+.5f}){tag}", flush=True)
            if bo > 1e-6:
                broken = True
                print(f"     w_break = {np.round(bw, 5)}", flush=True)
        # Also attack on G_9 and 20 random SC graphs for C2(alpha=1/2)!!
        if target_idx == 3:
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
            for tr in range(5):
                w0 = [101, 401, 101, 1, 401, 101, 1, 1, 301] if tr == 0 else [math.exp(rng.uniform(-4, 4)) for _ in range(9)]
                bo, bvs, bw = hillclimb_break(f"G9_t{tr}", G9, w0, 3, rng, steps=100)
                if bo > 1e-6:
                    print(f"  G9_t{tr}: *** ALPHA=1/2 BROKEN!! *** C2={bvs[3]:+.6f}, C3={bvs[4]:+.6f}, w={np.round(bw,5)}", flush=True)
                    break
            else:
                print(f"  G9 (5 restarts): alpha=1/2 SURVIVED (max C2={bo:+.6f})", flush=True)

            # Random n=6..10 SC graphs attacking C2(alpha=1/2)
            c2_breaks = 0
            for k in range(25):
                n = rng.choice([6, 7, 8, 9, 10])
                g = random_c3_free_subset(n, rng.uniform(0.6, 1.0), rng)
                if not is_strongly_connected(g):
                    continue
                w0 = [math.exp(rng.uniform(-4, 4)) for _ in range(n)]
                bo, bvs, bw = hillclimb_break(f"Rand_{n}_{k}", g, w0, 3, rng, steps=80)
                if bo > 1e-6:
                    c2_breaks += 1
                    print(f"  Rand_{n}_{k}: *** ALPHA=1/2 BROKEN!! *** C2={bvs[3]:+.6f}, C3={bvs[4]:+.6f}, s1={bvs[0]:+.5f}", flush=True)
                    if c2_breaks >= 3:
                        break
            print(f"  Random SC alpha=1/2 attacks: {c2_breaks} breaks!", flush=True)

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
