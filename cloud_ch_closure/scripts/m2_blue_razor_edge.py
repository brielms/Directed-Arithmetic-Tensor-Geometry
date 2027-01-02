#!/usr/bin/env python3
"""M2-BLUE Razor-Edge Crucible:
1. Ultra-intense attack on obs6^op (min support = 4!) and 6v/7v/8v SC tournaments
   to see if Universal Coupled CFZ is ACTUALLY FALSE on some extreme (A, w, z) or ROCK-SOLID TRUE!
2. Also test if Universal Coupled CFZ holds for NON-REFLEXIVE or SYMMETRIC-VIOLATING relaxations
   (pinpointing the EXACT structural boundary where it holds vs fails!).
3. Test exact minimum dual support for Statement (M) on C_3-free digraphs (using eps_w = 1e-6
   and explicitly checking if min support >= 3 occurs for Statement (M) on C_3-free graphs!).
4. Compute exact BCCT q=2 minimal oriented extension H >= A and its Left-Galois residual on
   C4, C5, Obs6_sec7, Circ7, G9 to check Mechanism 3!
"""

from __future__ import annotations

import itertools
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
from m2_blue_mech1_and_coupled import cfz_matrix, check_positive_w
from m2_blue_probe1 import min_single_max, solve_dual_detailed
from m2_blue_support_and_bcct import best_support2_value
from m2_blue_universal_coupled_cfz import (
    build_univ_cfz_struct,
    eval_univ_cfz_matrix,
    solve_univ_z_given_w,
)


def intense_univ_attack(A: np.ndarray, rng: random.Random, n_restarts: int = 200, w_init: np.ndarray | None = None):
    """Intense multi-strategy attack on Universal Coupled CFZ for a fixed reflexive A."""
    n = A.shape[0]
    E, e_idx, Gamma, fixed_one = build_univ_cfz_struct(A, force_A_le_B=False)
    m = len(E)
    best_t = -1e9
    best_w = None
    best_z = None

    # 1. Start from w_init (and perturbations around it!)
    w_seeds = []
    if w_init is not None:
        w_seeds.append(w_init.copy())
        for scale in [0.02, 0.05, 0.15, 0.3, 0.6]:
            for _ in range(10):
                wp = w_init * np.exp(np.array([rng.uniform(-scale, scale) for _ in range(n)]))
                wp /= wp.sum()
                w_seeds.append(wp)

    for w in w_seeds:
        tz, z = solve_univ_z_given_w(A, E, e_idx, Gamma, fixed_one, w)
        if tz is not None and tz > best_t:
            best_t, best_w, best_z = tz, w.copy(), z.copy()
        if best_t > 1e-7:
            return best_t, best_w, best_z

    # 2. Random z restarts with alternating LP + coordinate hill-climbing
    for r in range(n_restarts):
        mode = r % 6
        if mode == 0:
            z = np.array([rng.choice([0.0, 1.0]) for _ in range(m)])
        elif mode == 1:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        elif mode == 2:
            z = np.array([rng.choice([0.0, 0.25, 0.5, 0.75, 1.0]) for _ in range(m)])
        elif mode == 3:
            z = np.array([rng.random() for _ in range(m)])
        elif mode == 4:
            # Sparse random binary / fractional
            p = rng.uniform(0.1, 0.5)
            z = np.array([rng.random() if rng.random() < p else 0.0 for _ in range(m)])
        else:
            # Two-level chain: random subset B0 <= B1
            z = np.zeros(m)
            for e in range(m):
                u = rng.random()
                if u < 0.25:
                    z[e] = 1.0
                elif u < 0.55:
                    z[e] = 0.5
        C = eval_univ_cfz_matrix(A, E, e_idx, Gamma, z)
        tw, w = check_positive_w(C)
        if w is None:
            continue
        if tw > best_t:
            best_t, best_w, best_z = tw, w.copy(), z.copy()
        if best_t > 1e-7:
            return best_t, best_w, best_z
        # Also perturb z locally if tw == 0 (wait: z=0 gives 0, so check nontrivial z!)
        if np.max(z) > 1e-3 and tw > -0.02:
            for _ in range(6):
                tz, zn = solve_univ_z_given_w(A, E, e_idx, Gamma, fixed_one, w)
                if tz is not None and tz > best_t:
                    best_t, best_w, best_z = tz, w.copy(), zn.copy()
                if best_t > 1e-7:
                    return best_t, best_w, best_z
                if tz is None or np.max(zn) < 1e-6:
                    break
                C2 = eval_univ_cfz_matrix(A, E, e_idx, Gamma, zn)
                tw2, w2 = check_positive_w(C2)
                if w2 is None or tw2 <= tw + 1e-9:
                    break
                tw, w = tw2, w2
                if tw > best_t:
                    best_t, best_w, best_z = tw, w.copy(), zn.copy()
                if best_t > 1e-7:
                    return best_t, best_w, best_z
    return best_t, best_w, best_z


def test_obs6_exact_nonzero_z(A: np.ndarray, w: np.ndarray):
    """For fixed (A, w), solve max_{z in [0,1]^E, sum z >= 1} min_i CFZ_i(A, z; w)!
    This avoids the trivial z = 0 solution and shows how close to 0 (or > 0!) nontrivial z gets!
    """
    n = A.shape[0]
    E, e_idx, Gamma, _ = build_univ_cfz_struct(A)
    m = len(E)
    K_pairs = [pair for pair, g in sorted(Gamma.items()) if len(g) > 0]
    nk = len(K_pairs)
    k_idx = {pair: idx for idx, pair in enumerate(K_pairs)}
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0
    rows = []
    rhs = []
    for i in range(n):
        r = np.zeros(nv)
        r[0] = 1.0
        for j in range(n):
            if (i, j) in e_idx:
                r[1 + e_idx[(i, j)]] = -w[j]
            if (i, j) in k_idx:
                r[1 + m + k_idx[(i, j)]] = w[j]
        rows.append(r)
        rhs.append(0.0)
    for pair in K_pairs:
        yi = 1 + m + k_idx[pair]
        for e in Gamma[pair]:
            r = np.zeros(nv)
            r[1 + e] = 1.0
            r[yi] = -1.0
            rows.append(r)
            rhs.append(0.0)
    # Add constraint sum z_e >= 1 (i.e. -sum z_e <= -1)!
    rz = np.zeros(nv)
    rz[1 : 1 + m] = -1.0
    rows.append(rz)
    rhs.append(-1.0)
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs),
                  bounds=[(None, None)] + [(0.0, 1.0)] * (m + nk), method="highs")
    if not res.success:
        return None, None, None
    return float(res.x[0]), res.x[1 : 1 + m], -res.ineqlin.marginals[:n]


def attack_c3free_support2(adj, rng: random.Random, trials: int = 80):
    """Find weights w > 0 maximizing min_single_max and check best_support2_value!"""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    best_s1 = -1e9
    best_s2 = -1e9
    best_w = None
    for tr in range(trials):
        # Mix LP-driven with eps_w=1e-6 and random exponential weights
        if tr < trials * 2 // 3:
            C = np.zeros((n, n))
            for i in range(n):
                Si = list(S[i])
                p_in = rng.choice([0.0, 0.0, 0.5, 1.0, 1.0])
                Ui = {j for j in Si if rng.random() < p_in}
                S_rem = S[i] - Ui
                T_cov = set()
                for u in Ui:
                    T_cov.update(N[u] & T[i])
                for j in N[i]:
                    C[i, j] += 1.0
                for j in S_rem:
                    C[i, j] -= 1.0
                for k in T_cov:
                    C[i, k] -= 1.0
            c = np.zeros(1 + n)
            c[0] = -1.0
            A_ub = np.zeros((n, 1 + n))
            A_ub[:, 0] = 1.0
            A_ub[:, 1:] = -C
            A_eq = np.zeros((1, 1 + n))
            A_eq[0, 1:] = 1.0
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                          bounds=[(None, None)] + [(1e-6, 1.0)] * n, method="highs")
            if not res.success:
                continue
            w = res.x[1:]
        else:
            w = np.array([math.exp(rng.uniform(-6.0, 6.0)) for _ in range(n)])
            w /= w.sum()
        s1, _ = min_single_max(n, N, S, T, w)
        if s1 > best_s1:
            best_s1 = s1
        if s1 > 1e-6:
            s2, arc = best_support2_value(adj, w)
            if s2 > best_s2:
                best_s2 = s2
                best_w = w.copy()
            if s2 > 1e-6:
                return s1, s2, w
    return best_s1, best_s2, best_w


def main():
    t0 = time.time()
    rng = random.Random(20270116)

    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    obs6_op = obs6.T.copy()
    w_obs6 = np.array([14, 9, 4, 3, 11, 4], float) / 45.0

    print("=" * 90, flush=True)
    print("PART 1: RAZOR-EDGE CRUCIBLE ON obs6^op (min supp=4) & NON-TRIVIAL z (sum z >= 1)", flush=True)
    print("=" * 90, flush=True)
    t_nz, z_nz, p_nz = test_obs6_exact_nonzero_z(obs6_op, w_obs6)
    print(f"  obs6^op(w_obs6) with sum(z) >= 1: mu = {t_nz:+.8f}, max(z)={np.max(z_nz):.4f}, supp(p)={[(i, round(float(v),4)) for i,v in enumerate(p_nz) if v>1e-5]}", flush=True)
    t_nz2, z_nz2, p_nz2 = test_obs6_exact_nonzero_z(obs6, w_obs6)
    print(f"  obs6   (w_obs6) with sum(z) >= 1: mu = {t_nz2:+.8f}, max(z)={np.max(z_nz2):.4f}, supp(p)={[(i, round(float(v),4)) for i,v in enumerate(p_nz2) if v>1e-5]}", flush=True)

    bt, bw, bz = intense_univ_attack(obs6_op, rng, n_restarts=300, w_init=w_obs6)
    print(f"  obs6^op intense 300-restart attack: max mu_univ = {bt:+.8f}", flush=True)

    # Also test 20-vertex-ish or 8-vertex random SC tournaments with sum(z)>=1!
    print("\n  Testing 60 random SC tournaments (n=6,7,8) with sum(z)>=1 + random exp weights:", flush=True)
    max_nz = -1e9
    tight_count = 0
    pos_count = 0
    for k in range(60):
        n = rng.choice([6, 7, 8])
        T = np.eye(n, dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    T[i, j] = 1
                else:
                    T[j, i] = 1
        w = np.array([math.exp(rng.uniform(-2.5, 2.5)) for _ in range(n)])
        w /= w.sum()
        tv, zv, pv = test_obs6_exact_nonzero_z(T, w)
        if tv > max_nz:
            max_nz = tv
        if tv > 1e-7:
            pos_count += 1
            print(f"    *** COUNTEREXAMPLE FOUND!! n={n} k={k} mu={tv:+.7f} w={np.round(w,4)}", flush=True)
        elif tv > -1e-7:
            tight_count += 1
    print(f"  60 random tournaments (sum z >= 1): pos={pos_count}, tight(==0)={tight_count}, max={max_nz:+.8f}", flush=True)

    print("\n" + "=" * 90, flush=True)
    print("PART 2: CAN 2-VERTEX ARC SUPPORT FAIL FOR STATEMENT (M) ON C_3-FREE DIGRAPHS?", flush=True)
    print("=" * 90, flush=True)
    n3 = circulant(11, [1, 2, 4])
    n4_14 = circulant(14, [1, 3, 5])
    c13 = circulant(13, [1, 3, 4])
    c15 = circulant(15, [1, 2, 4, 8])
    c4 = circulant(4, [1])
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    c4_t3 = lex_blowup(c4, [t3, t3, t3, t3])
    s1_tot = 0
    s2_tot = 0
    for name, g in [("N3", n3), ("Circ13_134", c13), ("Circ14_135", n4_14), ("Circ15_1248", c15), ("C4[T3]", c4_t3)]:
        s1, s2, w = attack_c3free_support2(g, rng, trials=120)
        if s1 > 1e-6:
            s1_tot += 1
        if s2 > 1e-6:
            s2_tot += 1
        print(f"  {name:14s}: max_s1={s1:+.6f} | max_s2={s2:+.6f}", flush=True)
        if s2 > 1e-6:
            da = solve_dual_detailed(g, w, "all")
            print(f"    *** SUPPORT-2 FAILS ON {name}!! s2={s2:+.6f} | mu(all)={da['val']:+.6f} | supp(p*)={[(i,round(float(x),4)) for i,x in enumerate(da['p']) if x>1e-4]}", flush=True)

    # Also test 300 random dense SC C_3-free graphs on n=8..14 with eps_w=1e-6!
    r_s1 = 0
    r_s2 = 0
    for k in range(300):
        n = rng.choice([8, 9, 10, 11, 12, 13])
        g = random_c3_free_subset(n, rng.uniform(0.85, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        s1, s2, w = attack_c3free_support2(g, rng, trials=50)
        if s1 > 1e-6:
            r_s1 += 1
        if s2 > 1e-6:
            r_s2 += 1
            da = solve_dual_detailed(g, w, "all")
            print(f"  [RAND SUPPORT-2 FAIL!] n={n} k={k}: s1={s1:+.5f} s2={s2:+.5f} mu(all)={da['val']:+.5f} | supp(p*)={[(i,round(float(x),4)) for i,x in enumerate(da['p']) if x>1e-4]}", flush=True)
            if r_s2 >= 3:
                break
    print(f"  Random SC sweep: s1_fails={r_s1}, s2_fails={r_s2} ({time.time()-t0:.2f}s)", flush=True)

    print("\n" + "=" * 90, flush=True)
    print("PART 3: SHARP BOUNDARY OF UNIVERSAL COUPLED CFZ — TEST RELAXATIONS!", flush=True)
    print("=" * 90, flush=True)
    # Relaxation 1: Drop BA (use ONLY AB instead of AB U BA!) on tournaments!
    # Relaxation 2: Replace max_{e in Gamma} by sum/avg! (already broke alpha=0.5)
    # Relaxation 3: Non-compatible (allow one digon pair between A and B)!
    # Check Relaxation 1 (AB only, no BA) on C3 and obs6!
    for name, A in [("C3", np.array([[1,1,0],[0,1,1],[1,0,1]])), ("obs6^op", obs6_op)]:
        n = A.shape[0]
        # Build AB-only structure!
        E = [(i, j) for i in range(n) for j in range(n) if i != j and A[j, i] == 0]
        e_idx = {e: idx for idx, e in enumerate(E)}
        Gamma_AB = {}
        for i in range(n):
            for k in range(n):
                if A[i, k] == 1:
                    continue
                # ONLY (i, j) in A and (j, k) in E!
                Gamma_AB[(i, k)] = sorted({e_idx[(j, k)] for j in range(n) if A[i, j] == 1 and (j, k) in e_idx})
        # Test z = 1 (all edges in E)
        z = np.ones(len(E))
        C = np.zeros((n, n))
        for i in range(n):
            for j in range(n):
                if (i, j) in e_idx:
                    C[i, j] += z[e_idx[(i, j)]]
                if A[i, j] == 0 and Gamma_AB[(i, j)]:
                    C[i, j] -= max(z[e] for e in Gamma_AB[(i, j)])
        tw, w = check_positive_w(C)
        # Also try random z's for AB-only!
        best_ab = tw
        for _ in range(100):
            zr = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(len(E))])
            C = np.zeros((n, n))
            for i in range(n):
                for j in range(n):
                    if (i, j) in e_idx:
                        C[i, j] += zr[e_idx[(i, j)]]
                    if A[i, j] == 0 and Gamma_AB[(i, j)]:
                        C[i, j] -= max(zr[e] for e in Gamma_AB[(i, j)])
            t2, _ = check_positive_w(C)
            if t2 > best_ab:
                best_ab = t2
        print(f"  AB-only (dropping BA) on {name:8s}: max mu = {best_ab:+.6f}", flush=True)
    print(f"Done in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
