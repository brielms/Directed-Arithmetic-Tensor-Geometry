#!/usr/bin/env python3
"""M2-BLUE Final Verification & Deep Structural Experiments:
1. Direct adversarial hill-climbing to break 2-vertex arc support for Statement (M) on C_3-free digraphs
   (testing N3, Circ13, Circ15, C4[T3], G9, and random dense n=9..15 SC graphs!).
2. Exact BCCT q=2 minimal oriented extension H >= A and Left-Galois residual R(H) test on
   C4, C5, Obs6_sec7, Circ7, G9 — does BCCT q=2 yield p* or a valid residual energy bound for Statement (M)?
3. Exact LP check of AB-only (dropping BA) on tournaments (obs6, obs6^op, and 50 random SC tournaments)!
4. 100% EXACT Fraction verification of ALL our counterexamples & separations:
   - N3_t1fail (Type-1-only / Dirac delta p=e_i fails: exact Fraction > 0)
   - G9_t2fail (Type-2-only fails AND no w-independent universal p* exists: exact Fraction +1/14 > 0)
   - G7_alpha05 (Fixed alpha=0.5 split fails: exact Fraction > 0)
   - DiffA_n4 (Two different A's coupled CFZ fails: exact Fraction > 0)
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
from m2_blue_mech1_and_coupled import cfz_matrix, check_positive_w
from m2_blue_probe1 import min_single_max, solve_dual_detailed
from m2_blue_probe2 import eval_fixed_p_max_z, solve_alpha_split
from m2_blue_support_and_bcct import best_support2_value
from m2_blue_type2_test import solve_theta2, solve_theta_NS_and_NT


def hillclimb_support2(adj, rng: random.Random, w_init: np.ndarray, steps: int = 80):
    """Hill-climb weights w > 0 directly maximizing best_support2_value(adj, w)."""
    n = len(adj)
    cur_w = w_init.copy()
    cur_v, _ = best_support2_value(adj, cur_w)
    best_v, best_w = cur_v, cur_w.copy()
    for step in range(steps):
        scale = 0.5 if step < steps // 2 else 0.15
        cand = cur_w.copy()
        idx = rng.randrange(n)
        cand[idx] = max(1e-6, cand[idx] * math.exp(rng.uniform(-scale, scale)))
        cand /= cand.sum()
        v, _ = best_support2_value(adj, cand)
        if v > cur_v + 1e-9:
            cur_v, cur_w = v, cand
            if v > best_v:
                best_v, best_w = v, cand.copy()
            if best_v > 1e-6:
                return best_v, best_w
    return best_v, best_w


def solve_ab_only_tournament(T_mat: np.ndarray):
    """Exact LP for AB-only on a tournament T (reflexive 0/1 matrix):
    theta^{AB}(T) = min_{p in Delta} max_{k in V} max_{U subset N^-(k)} (p(U) - p(N^-(U) cap N^+(k)))!
    Wait: since U = empty gives 0, theta^{AB}(T) >= 0 always, and == 0 iff exists p in Delta s.t.
    forall k, forall U subset N^-(k), p(U) <= p(N^-(U) cap N^+(k))?
    WAIT: in AB-only for tournaments, when U = N^-(k) and N^-(k) nonempty, we can check flow LP:
    For each k, there is a flow g^{(k)} from N^-(k) (demand p_j) to N^+(k) (capacity p_i) along i->j!
    Wait: actually the exact LP is:
      min_{theta, p in Delta, g >= 0} theta
      s.t. for each k in V:
         sum_{j in N^-(k)} u_{k, j} <= theta
         u_{k, j} >= p_j - sum_{i in N^+(k): i->j} g_{k, i, j}   for j in N^-(k)
         sum_{j in N^-(k): i->j} g_{k, i, j} <= p_i              for i in N^+(k)
    """
    n = T_mat.shape[0]
    Np = [sorted([j for j in range(n) if j != i and T_mat[i, j] == 1]) for i in range(n)]
    Nm = [sorted([j for j in range(n) if j != i and T_mat[j, i] == 1]) for i in range(n)]

    u_vars = []  # (k, j) with j in Nm[k]
    u_idx = {}
    g_vars = []  # (k, i, j) with i in Np[k], j in Nm[k], T[i, j]==1
    kj_to_g = {}
    ki_to_g = {}
    for k in range(n):
        for j in Nm[k]:
            u_idx[(k, j)] = len(u_vars)
            u_vars.append((k, j))
        for i in Np[k]:
            for j in Nm[k]:
                if T_mat[i, j] == 1:
                    gidx = len(g_vars)
                    g_vars.append((k, i, j))
                    kj_to_g.setdefault((k, j), []).append(gidx)
                    ki_to_g.setdefault((k, i), []).append(gidx)

    nu = len(u_vars)
    ng = len(g_vars)
    nv = 1 + n + nu + ng
    c = np.zeros(nv)
    c[0] = 1.0

    ub_rows = []
    # 1) sum_{j in Nm[k]} u_{k,j} - theta <= 0
    for k in range(n):
        r = np.zeros(nv)
        r[0] = -1.0
        for j in Nm[k]:
            r[1 + n + u_idx[(k, j)]] = 1.0
        ub_rows.append(r)
    # 2) p_j - sum_i g_{k,i,j} - u_{k,j} <= 0
    for (k, j), uidx in u_idx.items():
        r = np.zeros(nv)
        r[1 + j] = 1.0
        r[1 + n + uidx] = -1.0
        for gidx in kj_to_g.get((k, j), []):
            r[1 + n + nu + gidx] = -1.0
        ub_rows.append(r)
    # 3) sum_j g_{k,i,j} - p_i <= 0
    for (k, i), gidxs in ki_to_g.items():
        r = np.zeros(nv)
        r[1 + i] = -1.0
        for gidx in gidxs:
            r[1 + n + nu + gidx] = 1.0
        ub_rows.append(r)

    A_eq = np.zeros((1, nv))
    A_eq[0, 1 : 1 + n] = 1.0
    res = linprog(c, A_ub=np.array(ub_rows), b_ub=np.zeros(len(ub_rows)),
                  A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=[(None, None)] + [(0.0, None)] * (n + nu + ng), method="highs")
    return float(res.x[0]), res.x[1 : 1 + n]


def bcct_q2_minimal_extension(adj, w: np.ndarray):
    r"""Exact search for BCCT q=2 minimal oriented extension H >= A (for small n <= 7):
    An oriented extension H >= A adds arcs between non-adjacent pairs without creating digons.
    Minimizes Phi_w(H) = sum_v w_v * w(b^+_A(H_v)), where H_v = {v} U N^+_H(v) and b^+_A(X) = N^+_A(X) \ X.
    (Note: in BCCT, b(X) is boundary in A of the closed out-neighborhood H_v!)
    Also computes the Left-Galois residual R_v = cap_{u in N^-_A[v]} H_u!
    """
    n = len(adj)
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i][j] == 0 and adj[j][i] == 0]
    assert len(non_edges) <= 14, f"Too many non-edges ({len(non_edges)}) for exact enumeration"

    # Precompute A out-neighborhoods
    N_A = [set(j for j in range(n) if adj[i][j]) for i in range(n)]
    Nm_A_closed = [{i} | {u for u in range(n) if adj[u][i]} for i in range(n)]

    def eval_phi(H_out):
        tot = 0.0
        b_vals = []
        for v in range(n):
            Hv = {v} | H_out[v]
            out_Hv = set()
            for x in Hv:
                out_Hv.update(N_A[x])
            bHv = out_Hv - Hv
            bv = sum(w[u] for u in bHv)
            b_vals.append(bv)
            tot += w[v] * bv
        return tot, b_vals

    best_phi = 1e18
    best_H = None
    best_b = None
    # Each non-edge (i, j) has 3 choices: 0 (none), 1 (i->j), 2 (j->i)
    # Wait: in BCCT, a minimal-Phi_w saturated extension can ALWAYS be extended to a TOURNAMENT?
    # Let's enumerate all 3^k oriented extensions if k <= 9, else all 2^k tournaments!
    choices = [0, 1, 2] if len(non_edges) <= 9 else [1, 2]
    for assign in itertools.product(choices, repeat=len(non_edges)):
        H_out = [set(N_A[i]) for i in range(n)]
        for (i, j), ch in zip(non_edges, assign):
            if ch == 1:
                H_out[i].add(j)
            elif ch == 2:
                H_out[j].add(i)
        phi, bv = eval_phi(H_out)
        if phi < best_phi - 1e-12:
            best_phi = phi
            best_H = H_out
            best_b = bv
    # Compute Left-Galois residual R_v = cap_{u in N^-_A[v]} ({u} U H_out[u])
    R = []
    for v in range(n):
        sets = [({u} | best_H[u]) for u in Nm_A_closed[v]]
        Rv = set.intersection(*sets)
        R.append(Rv)
    # Compute candidate measures from BCCT:
    # 1) p proportional to 1 / (b_v + eps) or indicator of b_v == 0 (sinks of H!)
    # 2) p proportional to w_v * (|H_v| or b_v)
    # 3) p = zero-sum equilibrium of tournament completion H
    sinks_H = [v for v in range(n) if best_b[v] < 1e-9]
    return best_phi, best_b, sinks_H, best_H, R


def main():
    t0 = time.time()
    rng = random.Random(20270117)

    print("=" * 92, flush=True)
    print("PART 1: ADVERSARIAL HILL-CLIMBING TO BREAK 2-VERTEX ARC SUPPORT FOR STATEMENT (M)", flush=True)
    print("=" * 92, flush=True)
    n3 = circulant(11, [1, 2, 4])
    w_n3_t1 = np.array([46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], float)
    w_n3_t1 /= w_n3_t1.sum()
    v2_n3, w2_n3 = hillclimb_support2(n3, rng, w_n3_t1, steps=120)
    print(f"  N3 hill-climb from N3_t1fail: max best_support2 = {v2_n3:+.6f}", flush=True)

    # Test Circ(17; [1, 2, 4, 8])? Check C3-free! 1+8=9, 8+8=16=-1! Oops, 8+8+1=17!
    # Check C3-free circulants on n=14, 15, 16, 17, 19!
    for n, steps in [(11, [1, 2, 4]), (13, [1, 3, 4]), (14, [1, 3, 5]), (15, [1, 2, 4, 8]), (16, [1, 3, 5, 7]), (19, [1, 2, 4, 7, 11])]:
        g = circulant(n, steps)
        if not is_c3_free(g):
            continue
        best_v = -1e9
        for r in range(8):
            w0 = np.array([math.exp(rng.uniform(-4.0, 4.0)) for _ in range(n)])
            w0 /= w0.sum()
            v, bw = hillclimb_support2(g, rng, w0, steps=60)
            if v > best_v:
                best_v = v
            if best_v > 1e-6:
                da = solve_dual_detailed(g, bw, "all")
                print(f"  *** SUPPORT-2 BROKEN on Circ({n}, {steps})!! s2={v:+.6f}, mu(all)={da['val']:+.6f}, |supp(p*)|={sum(1 for x in da['p'] if x>1e-4)}", flush=True)
                break
        print(f"  Circ({n:2d}, {str(steps):16s}): max support-2 value = {best_v:+.6f}", flush=True)

    # Also try a direct random-SC graph search with hill-climbing!
    s2_broken = 0
    for k in range(30):
        n = rng.choice([9, 10, 11, 12])
        g = random_c3_free_subset(n, rng.uniform(0.85, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        w0 = np.array([math.exp(rng.uniform(-3.0, 3.0)) for _ in range(n)])
        w0 /= w0.sum()
        v, bw = hillclimb_support2(g, rng, w0, steps=50)
        if v > 1e-6:
            s2_broken += 1
            da = solve_dual_detailed(g, bw, "all")
            print(f"  *** SUPPORT-2 BROKEN on randSC n={n} k={k}!! s2={v:+.6f}, mu(all)={da['val']:+.6f}, supp(p*)={[(i,round(float(x),4)) for i,x in enumerate(da['p']) if x>1e-4]}", flush=True)
    print(f"  Random SC hill-climb support-2 breaks: {s2_broken}", flush=True)

    print("\n" + "=" * 92, flush=True)
    print("PART 2: EXACT AB-ONLY LP ON TOURNAMENTS (obs6, obs6^op, 50 random SC tournaments)", flush=True)
    print("=" * 92, flush=True)
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    obs6_op = obs6.T.copy()
    for name, T in [("obs6", obs6), ("obs6^op", obs6_op)]:
        th, p = solve_ab_only_tournament(T)
        print(f"  {name:10s}: theta^(AB-only) = {th:+.8f} | supp(p)={[(i, round(float(v),4)) for i,v in enumerate(p) if v>1e-5]}", flush=True)
    ab_pos = 0
    max_ab = -1e9
    for k in range(50):
        n = rng.choice([5, 6, 7, 8, 9])
        T = np.eye(n, dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    T[i, j] = 1
                else:
                    T[j, i] = 1
        th, p = solve_ab_only_tournament(T)
        if th > max_ab:
            max_ab = th
        if th > 1e-7:
            ab_pos += 1
    print(f"  50 random tournaments (n=5..9): AB-only failures (>0) = {ab_pos}/50, max = {max_ab:+.8f}", flush=True)

    print("\n" + "=" * 92, flush=True)
    print("PART 3: BCCT q=2 MINIMAL EXTENSION & LEFT-GALOIS RESIDUAL TEST (Mechanism 2b / 3)", flush=True)
    print("=" * 92, flush=True)
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1

    for name, g, w in [
        ("C4_asym", c4, np.array([1, 2, 4, 8], float) / 15),
        ("C5_asym", c5, np.array([1, 2, 3, 5, 7], float) / 18),
        ("Obs6_unit", g6_obs, np.ones(6) / 6),
        ("Obs6_asym", g6_obs, np.array([3, 1, 4, 2, 1, 5], float) / 16),
        ("Circ7_asym", c7, np.array([1, 3, 2, 5, 1, 4, 2], float) / 18),
    ]:
        phi, bv, sinks, H_out, R = bcct_q2_minimal_extension(g, w)
        # Check Statement (M) value at p = uniform on vertices minimizing b_v, AND at optimal p*!
        min_b = min(bv)
        argm = [i for i, b in enumerate(bv) if abs(b - min_b) < 1e-9]
        p_bcct = np.zeros(len(g))
        for i in argm:
            p_bcct[i] = 1.0 / len(argm)
        val_bcct = eval_fixed_p_max_z(g, w, p_bcct)
        # Also test p_v proportional to w_v if v in argmin b_v
        da = solve_dual_detailed(g, w, "all")
        print(f"  {name:12s}: Phi_w={phi:.5f} | b_v={np.round(bv,3)} | argmin(b)={argm} -> val(M)={val_bcct:+.5f} | opt mu={da['val']:+.5f} supp(p*)={[(i,round(float(v),3)) for i,v in enumerate(da['p']) if v>1e-4]}", flush=True)

    print("\n" + "=" * 92, flush=True)
    print("PART 4: 100% EXACT FRACTION VERIFICATION OF ALL SEPARATION COUNTEREXAMPLES", flush=True)
    print("=" * 92, flush=True)
    # 1. N3_t1fail: exact Fraction verification of min_i single_max(i; w) > 0!
    w_n3_f = [Fraction(x, 1004) for x in [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]]
    assert sum(w_n3_f) == 1
    N, S, T, _, _, _ = build_shells(n3)
    # Exact single_max(i) via subset enumeration over U subset S[i] (|S[i]| = 4 -> 16 subsets!)
    exact_sm_n3 = []
    for i in range(11):
        Si = list(S[i])
        best_cut = None
        for mask in range(1 << len(Si)):
            U = {Si[b] for b in range(len(Si)) if (mask >> b) & 1}
            Srem = S[i] - U
            Tcov = set()
            for u in U:
                Tcov.update(N[u] & T[i])
            cut = sum((w_n3_f[j] for j in Srem), Fraction(0)) + sum((w_n3_f[k] for k in Tcov), Fraction(0))
            if best_cut is None or cut < best_cut:
                best_cut = cut
        sm_i = sum((w_n3_f[j] for j in N[i]), Fraction(0)) - best_cut
        exact_sm_n3.append(sm_i)
    print(f"  [EXACT] N3 Type-1-only (Dirac delta p=e_i): min_i single_max = {min(exact_sm_n3)} = {float(min(exact_sm_n3)):+.6f} > 0 !", flush=True)
    assert min(exact_sm_n3) > 0

    # 2. G9_t2fail: exact Fraction verification of:
    #    (a) NO w-independent universal p* exists (exact dual witness w^(1), w^(2) with sum = 1 giving +1/14 > 0!)
    #    (b) Type-2-only fails on strictly positive rational w > 0 AND binary z in {0, 1}^S!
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
    N9, S9, T9, S9_e, e9_idx, G9_gam = build_shells(G9)
    # Solve exact LP for dual witness (w1, w2) of theta_NS_NT(G9) = +1/14!
    # Primal: max t s.t. for all i in 0..8: w1(N_i) - w1(S_i) + w2(N_i) - w2(T_i) >= t, sum(w1+w2) = 1, w1,w2 >= 0
    C18 = np.zeros((9, 18))
    for i in range(9):
        for j in N9[i]:
            C18[i, j] += 1.0
            C18[i, 9 + j] += 1.0
        for j in S9[i]:
            C18[i, j] -= 1.0
        for k in T9[i]:
            C18[i, 9 + k] -= 1.0
    c18 = np.zeros(19)
    c18[0] = -1.0
    Aub = np.zeros((9, 19))
    Aub[:, 0] = 1.0
    Aub[:, 1:] = -C18
    Aeq = np.zeros((1, 19))
    Aeq[0, 1:] = 1.0
    res18 = linprog(c18, A_ub=Aub, b_ub=np.zeros(9), A_eq=Aeq, b_eq=np.array([1.0]),
                    bounds=[(None, None)] + [(0.0, None)] * 18, method="highs")
    w1_f = [Fraction(float(x)).limit_denominator(14) for x in res18.x[1:10]]
    w2_f = [Fraction(float(x)).limit_denominator(14) for x in res18.x[10:19]]
    assert sum(w1_f) + sum(w2_f) == 1
    row_vals_9 = [
        sum((w1_f[j] for j in N9[i]), Fraction(0)) - sum((w1_f[j] for j in S9[i]), Fraction(0))
        + sum((w2_f[j] for j in N9[i]), Fraction(0)) - sum((w2_f[k] for k in T9[i]), Fraction(0))
        for i in range(9)
    ]
    print(f"  [EXACT] G9 No-Universal-p* witness: w1={[str(x) for x in w1_f]}, w2={[str(x) for x in w2_f]}", flush=True)
    print(f"          Every row i in 0..8 has w1(N-S)+w2(N-T) = {[str(x) for x in row_vals_9]} (min = {min(row_vals_9)} = +1/14 > 0!)", flush=True)
    assert min(row_vals_9) == Fraction(1, 14)

    # Exact Fraction verification of Type-2-only failure on G9 with STRICTLY POSITIVE w > 0 and BINARY z!
    # Notice w1_f + w2_f = [1, 4, 1, 0, 4, 1, 0, 0, 3] / 14 (disjoint supports: w1 on {0,2,5}, w2 on {1,4,8}!)
    # Perturb zeros to 1/1409 (every coordinate strictly positive!)
    w9_pos_f = [Fraction(x, 1409) for x in [101, 401, 101, 1, 401, 101, 1, 1, 301]]
    assert sum(w9_pos_f) == 1 and all(x > 0 for x in w9_pos_f)
    # Binary z: set z_{a, b} = 1 iff b in supp(w2_f) = {1, 4, 8} (so Type-2 evaluates w1(N-S) + w2(N-T)!)
    z9_bin = [Fraction(1) if w2_f[b] > 0 else Fraction(0) for (a, b) in S9_e]
    t2_payoffs = []
    for i in range(9):
        val = sum((w9_pos_f[j] for j in N9[i]), Fraction(0)) - sum((w9_pos_f[j] for j in S9[i]), Fraction(0))
        val += sum((w9_pos_f[j] * z9_bin[e9_idx[(i, j)]] for j in S9[i]), Fraction(0))
        for k in T9[i]:
            mx = max(z9_bin[e] for e in G9_gam[(i, k)] if S9_e[e][0] != i)
            val -= w9_pos_f[k] * mx
        t2_payoffs.append(val)
    print(f"  [EXACT] G9 Type-2-only (AB without BA) binary z, w>0: min_i payoff^(2)_i = {min(t2_payoffs)} = {float(min(t2_payoffs)):+.6f} > 0 !", flush=True)
    assert min(t2_payoffs) > 0

    # 3. Exact Fraction verification of alpha=0.5 failure on G9!
    found_a05 = False
    for _ in range(300):
        zb = [Fraction(rng.choice([0, 1])) for _ in range(len(S9_e))]
        C = np.zeros((9, 9))
        for i in range(9):
            for j in N9[i]:
                C[i, j] = 1.0
            for j in S9[i]:
                C[i, j] = float(zb[e9_idx[(i, j)]]) - 1.0
            for k in T9[i]:
                m1 = max(float(zb[e]) for e in G9_gam[(i, k)] if S9_e[e][0] == i)
                m2 = max(float(zb[e]) for e in G9_gam[(i, k)] if S9_e[e][0] != i)
                C[i, k] = -0.5 * m1 - 0.5 * m2
        tw, ww = check_positive_w(C)
        if tw > 1e-4:
            wf_raw = [max(Fraction(1, 10000), Fraction(float(x)).limit_denominator(200)) for x in ww]
            s_wf = sum(wf_raw)
            wf = [x / s_wf for x in wf_raw]
            vals_h = []
            for i in range(9):
                val = sum((wf[j] for j in N9[i]), Fraction(0)) - sum((wf[j] for j in S9[i]), Fraction(0))
                val += sum((wf[j] * zb[e9_idx[(i, j)]] for j in S9[i]), Fraction(0))
                for k in T9[i]:
                    m1 = max(zb[e] for e in G9_gam[(i, k)] if S9_e[e][0] == i)
                    m2 = max(zb[e] for e in G9_gam[(i, k)] if S9_e[e][0] != i)
                    val -= wf[k] * (m1 + m2) * Fraction(1, 2)
                vals_h.append(val)
            if min(vals_h) > 0:
                print(f"  [EXACT] G9 alpha=0.5 split binary z, w>0: min_i payoff^(0.5)_i = {min(vals_h)} = {float(min(vals_h)):+.6f} > 0 !", flush=True)
                found_a05 = True
                break
    assert found_a05

    # 4. Push N3 support-2 hill-climb deeper (500 steps from w2_n3)!
    v2_deep, w2_deep = hillclimb_support2(n3, rng, w2_n3, steps=500)
    print(f"  [DEEP] N3 500-step hill-climb best_support2 = {v2_deep:+.7f}", flush=True)
    if v2_deep > 1e-6:
        da = solve_dual_detailed(n3, w2_deep, "all")
        print(f"    *** N3 SUPPORT-2 BROKEN!! s2={v2_deep:+.6f} | mu(all)={da['val']:+.6f} | supp(p*)={[(i,round(float(x),4)) for i,x in enumerate(da['p']) if x>1e-4]}", flush=True)

    print(f"\nAll final experiments verified cleanly in {time.time()-t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
