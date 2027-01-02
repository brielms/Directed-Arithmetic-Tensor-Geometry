#!/usr/bin/env python3
"""M2-RED Phase 4: Non-Abelian Cayley Crucible (U*X != X*U) + Uniform (M_single) Attack +
N_d Spike-Weight Law + Binary-vs-Fractional Gap Anatomy!

Key theoretical insight discovered in Phase 3:
- On any ABELIAN Cayley graph C_n(X), left-split (U+X) == right-split (X+U), so violating
  uniform-weight (M_single) would imply a shift-invariant binary z violating binary (M) (impossible!).
- On NON-ABELIAN Cayley graphs (D_m, A_4, S_4, Z_7 x| Z_3, Z_5 x| Z_4, Q_8, Dic_3, SL_2(F_3), etc.),
  U * X != X * U!! So non-Abelian Cayley graphs are the #1 prime suspect to break:
    (a) UNIFORM-WEIGHT (M_single) (|X| > mincut(S_1 -> T_1) = |S_1 \\ U| + |(U * X) cap T_1|), AND
    (b) FULL STATEMENT (M) via non-commutative fractional z!

Also tests:
- Fast exact min-cut (M_single) & deep Farkas eta(z) / beta*(A,w) on N_3, N_4, N_5, 14v dihedral twists,
  28v rings of C_8(1,3), and C_4[Circ_7], Circ_7[C_4].
- Exact comparison mu_frac(A,w) vs mu_binary(A,w) vs mu_{z=1/2}(A,w) on key (M_single) violators!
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
from ortools.sat.python import cp_model

sys.path.insert(0, "cloud_ch_closure/scripts")
from mission2_adaptive_b import (
    build_shells,
    circulant,
    exact_verify_payoff,
    is_c3_free,
    is_strongly_connected,
    solve_z_given_w,
    try_rationalize_counterexample,
)
from m2_red_phase1_single_and_exact_bilevel import (
    build_28v_rings_and_blowups,
    build_dihedral_twist_14,
    build_g6_bipartite,
    exact_verify_m_single,
    solve_m_single_cpsat,
)
from m2_red_phase2_nuclear_attack import (
    check_uniform_m_single,
    deep_attack_full_m,
    farkas_eta_for_z,
    solve_beta_given_w,
)


# ==============================================================================
# 1. NON-ABELIAN FINITE GROUP CONSTRUCTORS (Multiplication Tables)
# ==============================================================================

def group_dihedral(m: int):
    """D_m of order 2m: elements (r, a) with r in {0,1}, a in Z_m.
    (0,a)*(0,b)=(0,a+b), (0,a)*(1,b)=(1,a+b), (1,a)*(0,b)=(1,a-b), (1,a)*(1,b)=(0,a-b).
    """
    elems = [(r, a) for r in (0, 1) for a in range(m)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 2 * m
    mul = [[0] * n for _ in range(n)]
    for i, (r1, a1) in enumerate(elems):
        for j, (r2, a2) in enumerate(elems):
            if r1 == 0:
                prod = (r2, (a1 + a2) % m)
            else:
                prod = (1 - r2, (a1 - a2) % m)
            mul[i][j] = idx[prod]
    return f"D_{m}(n={n})", mul


def group_semidirect_zp_zq(p: int, q: int, alpha: int):
    """Semidirect product Z_p x| Z_q of order p*q with alpha^q = 1 mod p, alpha != 1.
    (a, b) * (c, d) = ((a + alpha^b * c) % p, (b + d) % q).
    """
    elems = [(a, b) for b in range(q) for a in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = p * q
    mul = [[0] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(elems):
        pw = pow(alpha, b1, p)
        for j, (a2, b2) in enumerate(elems):
            mul[i][j] = idx[((a1 + pw * a2) % p, (b1 + b2) % q)]
    return f"Z{p}x|Z{q}(n={n})", mul


def group_perm(elems: list[tuple[int, ...]], name: str):
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, p1 in enumerate(elems):
        for j, p2 in enumerate(elems):
            prod = tuple(p1[p2[k]] for k in range(len(p1)))
            mul[i][j] = idx[prod]
    return f"{name}(n={n})", mul


def build_a4():
    elems = []
    for p in itertools.permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        if inv % 2 == 0:
            elems.append(p)
    # Put identity first
    id_p = (0, 1, 2, 3)
    elems.remove(id_p)
    elems = [id_p] + elems
    return group_perm(elems, "A4")


def build_s4():
    elems = list(itertools.permutations(range(4)))
    id_p = (0, 1, 2, 3)
    elems.remove(id_p)
    elems = [id_p] + elems
    return group_perm(elems, "S4")


def build_sl2_f3():
    """SL_2(F_3) of order 24 (non-Abelian!)."""
    elems = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if (a * d - b * c) % 3 == 1:
                        elems.append((a, b, c, d))
    id_m = (1, 0, 0, 1)
    elems.remove(id_m)
    elems = [id_m] + elems
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (a1, b1, c1, d1) in enumerate(elems):
        for j, (a2, b2, c2, d2) in enumerate(elems):
            prod = (
                (a1 * a2 + b1 * c2) % 3,
                (a1 * b2 + b1 * d2) % 3,
                (c1 * a2 + d1 * c2) % 3,
                (c1 * b2 + d1 * d2) % 3,
            )
            mul[i][j] = idx[prod]
    return f"SL2_F3(n={n})", mul


def build_dic(m: int):
    """Dicyclic group Dic_m of order 4m (m=2 is Q_8, m=3 is Dic_3 order 12, m=4 is Q_16)."""
    # <a, x | a^{2m}=1, x^2=a^m, x a x^{-1} = a^{-1}>
    # Elements (r, k) = a^k x^r with r in {0,1}, k in {0..2m-1}
    # (0,k1)*(0,k2) = (0, (k1+k2)%(2m))
    # (0,k1)*(1,k2) = (1, (k1+k2)%(2m))
    # (1,k1)*(0,k2) = a^{k1} x a^{k2} = a^{k1 - k2} x = (1, (k1-k2)%(2m))
    # (1,k1)*(1,k2) = a^{k1} x a^{k2} x = a^{k1 - k2 + m} = (0, (k1-k2+m)%(2m))
    elems = [(r, k) for r in (0, 1) for k in range(2 * m)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 4 * m
    mul = [[0] * n for _ in range(n)]
    for i, (r1, k1) in enumerate(elems):
        for j, (r2, k2) in enumerate(elems):
            if r1 == 0:
                prod = (r2, (k1 + k2) % (2 * m))
            elif r2 == 0:
                prod = (1, (k1 - k2) % (2 * m))
            else:
                prod = (0, (k1 - k2 + m) % (2 * m))
            mul[i][j] = idx[prod]
    return f"Dic_{m}(n={n})", mul


def group_inverses(mul):
    n = len(mul)
    inv = [0] * n
    for i in range(n):
        for j in range(n):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return inv


def random_c3_free_gen_set(mul, inv, rng: random.Random, right_cayley: bool = True):
    """Build a random maximal C_3-free generating set X (0 not in X, X cap X^{-1} = empty, X^2 cap X^{-1} = empty).
    Note: for RIGHT Cayley graph (g -> g * x), C_3-free <=> 0 not in X, X^2, X^3 (same for left!).
    """
    n = len(mul)
    cands = [g for g in range(1, n) if inv[g] != g]  # involutions can't be in C_3-free X (g*g=1 is C_2!)
    rng.shuffle(cands)
    X = []
    X_set = set()
    for g in cands:
        if inv[g] in X_set:
            continue
        # Check if adding g creates a 3-cycle: x*y*z = 0 with x,y,z in X U {g}
        test = X + [g]
        ok = True
        # Fast check: check g*g*g == 0, g*g*x == 0, g*x*y == 0, x*g*y == 0 (all cyclic shifts of g*x*y == 0!)
        for x in test:
            gx = mul[g][x]
            if gx == 0:
                ok = False
                break
            for y in test:
                if mul[gx][y] == 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            X.append(g)
            X_set.add(g)
    return X


def cayley_fast_uniform_msingle_check(mul, X: list[int]):
    """In right Cayley graph g -> g*x:
    N_1 = X, S_1 = (X*X) \\ (X U {0}), T_1 = (S_1 * X) \\ (S_1 U X U {0}).
    By vertex-transitivity, uniform-weight (M_single) fails iff |X| > max_matching(S_1 -> T_1)!
    Returns (violates, margin, |X|, |S_1|, |T_1|, max_match, S_1, T_1).
    """
    X_set = set(X)
    S1 = {mul[a][b] for a in X for b in X} - X_set - {0}
    T1 = {mul[s][a] for s in S1 for a in X} - S1 - X_set - {0}
    # Bipartite edges s -> s*a in T1 (RIGHT multiplication: U*X!)
    adj_ST = {s: {mul[s][a] for a in X if mul[s][a] in T1} for s in S1}
    match_T = {}

    def dfs(u, vis):
        for k in adj_ST[u]:
            if k not in vis:
                vis.add(k)
                if k not in match_T or dfs(match_T[k], vis):
                    match_T[k] = u
                    return True
        return False

    mm = 0
    for s in S1:
        if dfs(s, set()):
            mm += 1
    margin = len(X) - mm
    return (margin > 0), margin, len(X), len(S1), len(T1), mm, S1, T1


def cayley_to_adj(mul, X: list[int]):
    n = len(mul)
    adj = [[0] * n for _ in range(n)]
    for g in range(n):
        for x in X:
            adj[g][mul[g][x]] = 1
    return adj


def solve_binary_m_given_w(adj: list[list[int]], w_int: list[int], time_limit: float = 5.0):
    """Exact max_{z in {0,1}^S} min_i payoff_i(z; w_int) via CP-SAT!"""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}
    W = sum(w_int)

    model = cp_model.CpModel()
    z = [model.new_bool_var(f"z_{e}") for e in range(m)]
    y = [model.new_bool_var(f"y_{t}") for t in range(nt)]
    obj = model.new_int_var(-2 * W, 2 * W, "obj")
    for ti, pair in enumerate(T_pairs):
        model.add_max_equality(y[ti], [z[e] for e in Gamma[pair]])
    for i in range(n):
        expr = (
            sum(w_int[j] for j in N[i])
            - sum(w_int[j] for j in S[i])
            + sum(w_int[j] * z[edge_idx[(i, j)]] for j in S[i])
            - sum(w_int[k] * y[t_idx[(i, k)]] for k in T[i])
        )
        model.add(obj <= expr)
    model.maximize(obj)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    st = solver.solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return solver.status_name(st), solver.value(obj) / float(W)
    return solver.status_name(st), None


def main():
    t0 = time.time()
    rng = random.Random(20270504)
    print("=" * 80, flush=True)
    print("M2-RED PHASE 4: NON-ABELIAN CAYLEY CRUCIBLE + N_d SPIKE LAW + GAP ANATOMY", flush=True)
    print("=" * 80, flush=True)

    # ------------------------------------------------------------------
    # PART 1: Non-Abelian Cayley Groups -> Uniform (M_single) & Full (M)!
    # ------------------------------------------------------------------
    print("\n[PART 1] Non-Abelian Cayley Crucible (testing U*X != X*U for uniform M_single & full M):", flush=True)
    groups = [
        group_dihedral(5),
        group_dihedral(6),
        group_dihedral(7),
        group_dihedral(8),
        group_dihedral(9),
        group_dihedral(10),
        build_dic(2),  # Q_8 (n=8)
        build_dic(3),  # Dic_3 (n=12)
        build_dic(4),  # Q_16 (n=16)
        build_a4(),    # A_4 (n=12)
        group_semidirect_zp_zq(7, 3, 2),   # Z_7 x| Z_3 (n=21)
        group_semidirect_zp_zq(5, 4, 2),   # Z_5 x| Z_4 (n=20)
        group_semidirect_zp_zq(13, 3, 3),  # Z_13 x| Z_3 (n=39)
        build_s4(),    # S_4 (n=24)
        build_sl2_f3(), # SL_2(F_3) (n=24)
    ]

    unif_cayley_hits = []
    full_m_cayley_hits = []
    ms_cayley_viols = []

    for gname, mul in groups:
        n = len(mul)
        inv = group_inverses(mul)
        seen_X = set()
        max_margin = -999
        best_X_for_full = []
        trials = 400 if n <= 24 else 200
        for _ in range(trials):
            X = random_c3_free_gen_set(mul, inv, rng)
            if not X:
                continue
            key = tuple(sorted(X))
            if key in seen_X:
                continue
            seen_X.add(key)
            viol, mg, lx, ls, lt, mm, S1, T1 = cayley_fast_uniform_msingle_check(mul, X)
            if mg > max_margin:
                max_margin = mg
            if viol:
                adj = cayley_to_adj(mul, X)
                assert is_c3_free(adj)
                unif_cayley_hits.append((gname, X, mg, lx, ls, lt, mm, adj))
                print(
                    f"  *** UNIFORM-WEIGHT (M_single) COUNTEREXAMPLE IN {gname}!! |X|={lx}, |S|={ls}, |T|={lt}, max_match={mm}, margin=+{mg} ***",
                    flush=True,
                )
            # Also track tightest (highest margin, highest |X|) for full (M) attack!
            best_X_for_full.append((mg, lx, X))

        # Test top 4 distinct generating sets on full (M) (uniform + extreme asymmetric weights!)
        best_X_for_full.sort(key=lambda x: (-x[0], -x[1]))
        min_b_g = 1e9
        min_e_g = 1e9
        ms_g = 0
        for mg, lx, X in best_X_for_full[:4]:
            adj = cayley_to_adj(mul, X)
            if not is_strongly_connected(adj):
                continue
            if n <= 24:
                # Check weighted M_single briefly on smaller groups
                if n <= 16:
                    st_ms, w_ms, U_ms = solve_m_single_cpsat(adj, M_w=500, time_limit=1.5)
                    if st_ms == "VIOL":
                        ms_g += 1
                        ms_cayley_viols.append((gname, X, adj, w_ms))
                b, eta, wb, zb, hit = deep_attack_full_m(adj, rng, budget="medium" if n <= 16 else "fast")
                if b < min_b_g:
                    min_b_g = b
                if eta < min_e_g:
                    min_e_g = eta
                if hit:
                    rat = try_rationalize_counterexample(adj, wb, zb)
                    print(f"  *** FULL (M) HIT ON {gname} X={X}! beta={b:.6f}, eta={eta:.3e}, rat={rat is not None} ***", flush=True)
                    full_m_cayley_hits.append((gname, X, adj, wb, zb, rat))
            else:
                # n=39: fast LP at uniform + 10 extreme weights
                N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
                for r in range(10):
                    w0 = np.ones(n) / n if r == 0 else np.array([math.exp(rng.uniform(-5, 5)) for _ in range(n)])
                    w0 /= w0.sum()
                    b, z, _ = solve_beta_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w0)
                    if b < min_b_g:
                        min_b_g = b
                    if b < 1.0 - 1e-6:
                        full_m_cayley_hits.append((gname, X, adj, w0, z, None))
                        print(f"  *** FULL (M) HIT ON {gname}! beta={b:.6f} ***", flush=True)

        print(
            f"  {gname:18s}: uniq_X={len(seen_X):3d} | max_unif_ms_margin={max_margin:+2d} | "
            f"weighted_ms_viol={ms_g} | full_M min_beta={min_b_g:.5f} | min_eta={min_e_g:+.2e}",
            flush=True,
        )

    # ------------------------------------------------------------------
    # PART 2: N_d (d=2,3,4,5), 14v Dihedral Twists, 28v Rings Deep Attack!
    # ------------------------------------------------------------------
    print("\n[PART 2] Deep Scale-Invariant Attack + (M_single) Check on N_d, 14v Dihedral Twists, 28v Rings:", flush=True)
    special = []
    for d in [2, 3, 4, 5]:
        steps = list(range(1, d)) + [d + 1]
        special.append((f"N_{d}=C{3*d+2}", circulant(3 * d + 2, steps)))
    special.extend(build_dihedral_twist_14()[:6])
    special.extend(build_28v_rings_and_blowups()[:6])

    special_hits = []
    for name, adj in special:
        n = len(adj)
        u_v, u_mn, _ = check_uniform_m_single(adj)
        st_ms = "SKIP"
        if n <= 17:
            st_ms, w_ms, U_ms = solve_m_single_cpsat(adj, M_w=1000, time_limit=5.0)
            if st_ms == "VIOL":
                mn_ex, _ = exact_verify_m_single(adj, [Fraction(x) for x in w_ms], U_ms)
                st_ms = f"VIOL(+{mn_ex})"
        b, eta, wb, zb, hit = deep_attack_full_m(adj, rng, budget="medium" if n <= 17 else "fast")
        if hit:
            rat = try_rationalize_counterexample(adj, wb, zb)
            special_hits.append((name, adj, wb, zb, rat))
            print(f"  *** FULL (M) HIT ON {name}! beta={b:.6f}, eta={eta:.3e}, rat={rat is not None} ***", flush=True)
        print(
            f"  {name:26s} (n={n:2d}): unif_ms={u_mn:+2d} | M_single={st_ms:12s} | full_M min_beta={b:.6f} | min_eta={eta:+.3e}",
            flush=True,
        )

    # ------------------------------------------------------------------
    # PART 3: Binary vs z=1/2 vs Fractional Gap Anatomy on Key Violators!
    # ------------------------------------------------------------------
    print("\n[PART 3] Exact Comparison mu_binary vs mu_{1/2} vs mu_frac on Key (M_single) Violators:", flush=True)
    with open("cloud_ch_closure/scripts/m2_red_phase1_results.json") as f:
        p1 = json.load(f)
    for item in p1["m_single_violators"]:
        name = item["name"]
        if name not in ("Bip_K33_sym", "Bip_K44_d3", "NearBip_4x4_0", "NearBip_5x5_5", "N3=C11(1,2,4)", "G6bip[T2,1..]"):
            continue
        adj = item["adj"]
        n = item["n"]
        w_int = item["w"]
        W = float(sum(w_int))
        w_np = np.array(w_int, dtype=float) / W
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        mu_frac, z_opt, p_opt = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w_np)
        # z = 0, z = 1/2, z = 1
        mu_0 = min(float(sum(w_np[j] for j in N[i]) - sum(w_np[j] for j in S[i])) for i in range(n))
        mu_half = min(
            float(sum(w_np[j] for j in N[i]) - 0.5 * sum(w_np[j] for j in S[i]) - 0.5 * sum(w_np[k] for k in T[i]))
            for i in range(n)
        )
        mu_1 = min(float(sum(w_np[j] for j in N[i]) - sum(w_np[k] for k in T[i])) for i in range(n))
        st_b, mu_bin = solve_binary_m_given_w(adj, w_int, time_limit=5.0)
        # Distinct values in z_opt (rounded)
        z_vals = sorted({round(float(x), 3) for x in z_opt})
        print(
            f"  {name:16s} (n={n:2d}): mu_0={mu_0:+.4f}, mu_1/2={mu_half:+.4f}, mu_1={mu_1:+.4f} | "
            f"mu_bin={mu_bin:+.4f}({st_b}) | mu_frac={mu_frac:+.4f} | gap(frac-bin)={mu_frac-mu_bin:+.4f} | z_levels={z_vals[:6]}",
            flush=True,
        )

    print(f"\nPhase 4 DONE in {time.time()-t0:.1f}s!", flush=True)
    print(f"  Uniform-weight Cayley (M_single) violators: {len(unif_cayley_hits)}", flush=True)
    print(f"  Weighted non-Abelian Cayley (M_single) violators: {len(ms_cayley_viols)}", flush=True)
    print(f"  Full (M) hits (Cayley + Special): {len(full_m_cayley_hits) + len(special_hits)}", flush=True)


if __name__ == "__main__":
    main()
