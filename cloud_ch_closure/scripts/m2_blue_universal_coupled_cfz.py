#!/usr/bin/env python3
"""M2-BLUE: Ruthless Adversarial Test of the Universal Coupled CFZ Conjecture!

For ANY finite reflexive relation A on V (NO C_3-free assumption! Even non-oriented with digons!)
and weights w > 0, let E_compat(A) = {(i, j) : i != j, A[j, i] == 0}.
For fractional z in [0, 1]^{E_compat(A)} (representing a nested chain of compatible B in B(A)):
  For each (i, k):
    - If A[i, k] == 1: k is ALWAYS in (A B U B A)(i) (since B is reflexive -> A <= AB)!
      Wait: check carefully! Since I <= B and I <= A:
        A <= AB, so k in A(i) => k in (AB U BA)(i) with coefficient 1!
        B <= AB, so (i, k) in E_compat => z_{ik} <= y_{ik}!
        AB: exists j with A[i, j] = 1 and (j, k) in E_compat => z_{jk} <= y_{ik}!
        BA: exists j with (i, j) in E_compat and A[j, k] = 1 => z_{ij} <= y_{ik}!
      And CFZ_i(A, z; w) = w(A(i)) - w_i + sum_{j: (i,j) in E_compat} w_j z_{ij}
                           - w(A(i)) - sum_{k notin A(i)} w_k y_{ik}
                         = -w_i + sum_{j in A(i), (i,j) in E_compat} w_j z_{ij}
                           + sum_{j notin A(i), (i,j) in E_compat} w_j z_{ij}
                           - sum_{k notin A(i)} w_k y_{ik}!
      Wait! Check k = i: A[i, i] = 1 so i in A(i), already covered by -w(A(i))!
      Wait! Let's verify exact equality at ALL binary z in {0, 1}^{E_compat(A)} against cfz_matrix(A, B_z)!

We test:
  (1) General A (arbitrary reflexive, even with digons & C_3's), z in [0,1]^{E_compat(A)}
  (2) Oriented A (no digons, WITH C_3's — e.g., C_3, tournaments T_5, Paley_7, obstruction6!), z in [0,1]^{E_compat(A)}
  (3) Oriented A with A <= B (so z_{ij} = 1 for all (i,j) in A)
  (4) Two DIFFERENT A's: (A0, B0) and (A1, B1) (sanity check: should FAIL!)
"""

from __future__ import annotations

import itertools
import math
import random
import time

import numpy as np
from scipy.optimize import linprog

from m2_blue_mech1_and_coupled import cfz_matrix, check_compat, check_positive_w


def build_univ_cfz_struct(A: np.ndarray, force_A_le_B: bool = False):
    """Build edge list E_compat(A) and Gamma^A_{ik} for k notin A(i)."""
    n = A.shape[0]
    E = []
    e_idx = {}
    for i in range(n):
        for j in range(n):
            if i != j and A[j, i] == 0:
                e_idx[(i, j)] = len(E)
                E.append((i, j))
    # For each i, k with A[i, k] == 0:
    # k is in (AB U BA)(i) iff:
    #   (1) (i, k) in B (since I <= A)  [if (i,k) in E]
    #   (2) exists j != i, j != k with A[i, j] == 1 and (j, k) in B  [Type-2: (j,k) in E]
    #   (3) exists j != i, j != k with (i, j) in B and A[j, k] == 1  [Type-1: (i,j) in E]
    # Note: since A[i, i]=1 and A[k, k]=1, (1) is ALREADY included in (2) with j=i and (3) with j=k!
    Gamma = {}
    for i in range(n):
        for k in range(n):
            if A[i, k] == 1:
                continue
            g = set()
            for j in range(n):
                if A[i, j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A[j, k] == 1:
                    g.add(e_idx[(i, j)])
            Gamma[(i, k)] = sorted(g)
    fixed_one = set()
    if force_A_le_B:
        for (i, j), idx in e_idx.items():
            if A[i, j] == 1:
                fixed_one.add(idx)
    return E, e_idx, Gamma, fixed_one


def eval_univ_cfz_matrix(A: np.ndarray, E, e_idx, Gamma, z: np.ndarray) -> np.ndarray:
    """Matrix C(z) such that (C(z) w)_i = CFZ_i(A, z; w)."""
    n = A.shape[0]
    C = np.zeros((n, n))
    for i in range(n):
        # w(A(i)) - w_i + w_i (from B[i,i]=1) - w(A(i)) = 0 on A(i) from constant terms!
        # Wait: CHECK CAREFULLY!
        # A(i) has weight w(A(i)).
        # B(i) has weight w_i + sum_{j: (i,j) in E} w_j z_{ij}.
        # (AB U BA)(i) ALWAYS contains A(i) (since B is reflexive!), so its weight is:
        #   w(A(i)) + sum_{k: A[i,k]=0} w_k max_{e in Gamma[i,k]} z_e.
        # Subtract w_i:
        #   CFZ_i = w(A(i)) + (w_i + sum_{(i,j) in E} w_j z_{ij}) - (w(A(i)) + sum_{k notin A(i)} w_k y_{ik}) - w_i
        #         = sum_{(i,j) in E} w_j z_{ij} - sum_{k notin A(i)} w_k max_{e in Gamma[i,k]} z_e !!
        # WAIT A SECOND!! CHECK THAT CANCELLATION!!
        # w(A(i)) cancels -w(A(i)), and +w_i cancels -w_i!!
        for j in range(n):
            if (i, j) in e_idx:
                C[i, j] += z[e_idx[(i, j)]]
            if A[i, j] == 0:
                g = Gamma[(i, j)]
                if g:
                    C[i, j] -= max(z[e] for e in g)
    return C


def verify_formula_against_binary(A: np.ndarray, rng: random.Random):
    E, e_idx, Gamma, _ = build_univ_cfz_struct(A)
    n = A.shape[0]
    for _ in range(10):
        z = np.array([rng.choice([0.0, 1.0]) for _ in range(len(E))])
        B = np.eye(n, dtype=int)
        for (i, j), idx in e_idx.items():
            if z[idx] > 0.5:
                B[i, j] = 1
        assert check_compat(A, B)
        M_exact = cfz_matrix(A, B)
        M_form = eval_univ_cfz_matrix(A, E, e_idx, Gamma, z)
        assert np.allclose(M_exact, M_form, atol=1e-12), f"Mismatch!\n{M_exact}\nvs\n{M_form}"


def solve_univ_z_given_w(A: np.ndarray, E, e_idx, Gamma, fixed_one, w: np.ndarray):
    """Exact max_{z in [0,1]^E} min_i CFZ_i(A, z; w)."""
    n = A.shape[0]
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

    bounds = [(None, None)]
    for e in range(m):
        bounds.append((1.0, 1.0) if e in fixed_one else (0.0, 1.0))
    bounds += [(0.0, 1.0)] * nk

    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=bounds, method="highs")
    if not res.success:
        return None, None
    return float(res.x[0]), res.x[1 : 1 + m]


def attack_A(A: np.ndarray, rng: random.Random, force_A_le_B: bool = False, restarts: int = 25):
    """Adversarial attack trying to find w > 0, z in [0,1]^E with min_i CFZ_i(A, z; w) > 0."""
    n = A.shape[0]
    E, e_idx, Gamma, fixed_one = build_univ_cfz_struct(A, force_A_le_B=force_A_le_B)
    m = len(E)
    if m == 0:
        return 0.0, None, None
    best_t = -1e9
    best_w = None
    best_z = None

    for r in range(restarts):
        if r == 0:
            z = np.array([1.0 if e in fixed_one else 0.5 for e in range(m)])
        elif r < restarts // 2:
            z = np.array([1.0 if e in fixed_one else rng.choice([0.0, 0.5, 1.0]) for e in range(m)])
        else:
            z = np.array([1.0 if e in fixed_one else rng.random() for e in range(m)])
        C = eval_univ_cfz_matrix(A, E, e_idx, Gamma, z)
        tw, w = check_positive_w(C)
        if w is None:
            continue
        if tw > best_t:
            best_t, best_w, best_z = tw, w.copy(), z.copy()
        if best_t > 1e-6:
            return best_t, best_w, best_z
        # Alternating LP
        for _ in range(8):
            tz, zn = solve_univ_z_given_w(A, E, e_idx, Gamma, fixed_one, w)
            if tz is None:
                break
            if tz > best_t:
                best_t, best_w, best_z = tz, w.copy(), zn.copy()
            if best_t > 1e-6:
                return best_t, best_w, best_z
            C = eval_univ_cfz_matrix(A, E, e_idx, Gamma, zn)
            tw2, w2 = check_positive_w(C)
            if w2 is None or tw2 <= tw + 1e-9:
                break
            tw, w = tw2, w2
            if tw > best_t:
                best_t, best_w, best_z = tw, w.copy(), zn.copy()
            if best_t > 1e-6:
                return best_t, best_w, best_z
    return best_t, best_w, best_z


def main():
    rng = random.Random(20270112)
    t0 = time.time()

    # Sanity check formula!
    for n in [3, 4, 5]:
        A = np.eye(n, dtype=int)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.4:
                    A[i, j] = 1
        verify_formula_against_binary(A, rng)
    print("Formula verification against binary cfz_matrix: PASSED 100%!", flush=True)

    print("\n" + "=" * 82, flush=True)
    print("TEST 1: STRUCTURED NON-C_3-FREE GRAPHS (C_3, T_5, Paley_7, obstruction6, digons)", flush=True)
    print("=" * 82, flush=True)
    # C_3
    C3 = np.array([[1, 1, 0], [0, 1, 1], [1, 0, 1]], dtype=int)
    # Regular 5-tournament (steps 1, 2 mod 5)
    T5 = np.eye(5, dtype=int)
    for i in range(5):
        T5[i, (i + 1) % 5] = 1
        T5[i, (i + 2) % 5] = 1
    # Paley 7 tournament (steps 1, 2, 4 mod 7)
    P7 = np.eye(7, dtype=int)
    for i in range(7):
        for s in [1, 2, 4]:
            P7[i, (i + s) % 7] = 1
    # Digon + C3 on n=4
    D4 = np.array([
        [1, 1, 1, 0],
        [1, 1, 0, 1],
        [0, 1, 1, 1],
        [1, 0, 0, 1],
    ], dtype=int)
    # 5-cycle + one C3 shortcut
    C5_c3 = np.eye(5, dtype=int)
    for i in range(5):
        C5_c3[i, (i + 1) % 5] = 1
    C5_c3[2, 0] = 1

    for name, A in [("C3", C3), ("T5_reg", T5), ("Paley7", P7), ("Digon4", D4), ("C5+C3", C5_c3)]:
        t_gen, wg, zg = attack_A(A, rng, force_A_le_B=False, restarts=40)
        t_sub, ws, zs = attack_A(A, rng, force_A_le_B=True, restarts=40)
        print(f"  {name:12s}: max mu_univ (free B) = {t_gen:+.6f} | (A<=B) = {t_sub:+.6f}", flush=True)
        if t_gen > 1e-6:
            print(f"     *** COUNTEREXAMPLE (free B) on {name}! w={np.round(wg,4)} z={np.round(zg,3)}", flush=True)
        if t_sub > 1e-6:
            print(f"     *** COUNTEREXAMPLE (A<=B) on {name}! w={np.round(ws,4)} z={np.round(zs,3)}", flush=True)

    print("\n" + "=" * 82, flush=True)
    print("TEST 2: 300 RANDOM GENERAL REFLEXIVE A (WITH C_3's AND DIGONS) & 300 ORIENTED A (n=4..8)", flush=True)
    print("=" * 82, flush=True)
    for mode in ["oriented_with_C3", "arbitrary_with_digons"]:
        hits_free = 0
        hits_sub = 0
        max_free = -1e9
        max_sub = -1e9
        for k in range(300):
            n = rng.choice([4, 5, 6, 7, 8])
            A = np.eye(n, dtype=int)
            p = rng.uniform(0.2, 0.85)
            if mode == "oriented_with_C3":
                for i in range(n):
                    for j in range(i + 1, n):
                        r = rng.random()
                        if r < p / 2:
                            A[i, j] = 1
                        elif r < p:
                            A[j, i] = 1
            else:
                for i in range(n):
                    for j in range(n):
                        if i != j and rng.random() < p:
                            A[i, j] = 1
            tg, wg, zg = attack_A(A, rng, force_A_le_B=False, restarts=15)
            if tg > max_free:
                max_free = tg
            if tg > 1e-6:
                hits_free += 1
                if hits_free <= 3:
                    print(f"  [{mode} FREE HIT #{hits_free}] n={n} k={k} val={tg:+.6f}\n    A=\n{A}\n    w={np.round(wg,4)}", flush=True)
            if mode == "oriented_with_C3":
                ts, ws, zs = attack_A(A, rng, force_A_le_B=True, restarts=15)
                if ts > max_sub:
                    max_sub = ts
                if ts > 1e-6:
                    hits_sub += 1
                    if hits_sub <= 3:
                        print(f"  [{mode} A<=B HIT #{hits_sub}] n={n} k={k} val={ts:+.6f}\n    A=\n{A}\n    w={np.round(ws,4)}", flush=True)
        print(f"  Summary [{mode}]: free hits={hits_free}/300 (max={max_free:+.6f}), A<=B hits={hits_sub}/300 (max={max_sub:+.6f})", flush=True)

    print("\n" + "=" * 82, flush=True)
    print("TEST 3: SANITY CHECK — TWO DIFFERENT A's: (A0, B0) and (A1, B1) (A0 != A1)", flush=True)
    print("=" * 82, flush=True)
    diff_hits = 0
    for k in range(500):
        n = rng.choice([3, 4, 5])
        I = np.eye(n, dtype=int)
        A0, B0, A1, B1 = I.copy(), I.copy(), I.copy(), I.copy()
        for i in range(n):
            for j in range(n):
                if i != j:
                    if rng.random() < 0.45:
                        A0[i, j] = 1
                    if rng.random() < 0.45:
                        A1[i, j] = 1
        for i in range(n):
            for j in range(n):
                if i != j:
                    if A0[j, i] == 0 and rng.random() < 0.5:
                        B0[i, j] = 1
                    if A1[j, i] == 0 and rng.random() < 0.5:
                        B1[i, j] = 1
        M = 0.5 * cfz_matrix(A0, B0) + 0.5 * cfz_matrix(A1, B1)
        val, w = check_positive_w(M)
        if val > 1e-6:
            diff_hits += 1
            if diff_hits == 1:
                print(f"  [DIFF-A HIT!] n={n} val={val:+.6f} w={np.round(w,4)}", flush=True)
    print(f"  Two different A's hits (>0): {diff_hits} / 500 ({time.time()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
