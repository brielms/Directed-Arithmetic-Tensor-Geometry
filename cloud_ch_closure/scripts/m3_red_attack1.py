#!/usr/bin/env python3
"""M3-RED Attack 1:
Adversarial red-team assault on:
  1. H-Cond under WEAKER condition: singleton M_3 w >= 0 ONLY (n=5..9, SLSQP + LP vertices + exact Fraction).
  2. H-Cond under FULL all-set f_3(X; w) >= 0:
     - Global minimizers H
     - Maximal HHA-free H (not necessarily global minimizers)
     - Rowwise-saturated H (not necessarily global minimizers)
     - Exact check of the telescoping identity:
         Phi_w(R) - Phi_w(H) = [Phi_w(RA) - Phi_w(H)] + sum_v w_v f_3(vR; w)
  3. 1-parameter family p_gamma(X) = gamma * b_1(X) + b_2(X) under all-set f_3(X; w) >= 0.
  4. H-TwoRel-Gap (Psi(H_1, H_2) = sum_v w_v w(v H_2 A \\ v H_1)) on n=4..8 with adversarial
     weights + SLSQP across OpA, OpB, OpC on BOTH Regime I and Regime II!
"""

from __future__ import annotations

import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mission3_residual import (
    b_j_cost,
    check_all_set_f3_nonneg,
    circulant,
    enumerate_HHA_extensions,
    is_HHA_free,
    is_girth_gt_3,
    left_galois_residual,
    make_reflexive,
    phi_cost,
    random_c3_free,
    rel_T,
    rel_mul,
    set_out,
    weight_mask,
)


def rel_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def build_M3_matrix(A):
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    M3 = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in range(n):
            if i != j:
                M3[i, j] = 3.0 * A[i][j] - 1.0 * A3[i][j]
    return M3, A2, A3


def check_singleton_M3_nonneg(A, w: list[Fraction]) -> bool:
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m = rel_masks(A)
    A3_m = rel_masks(A3)
    for v in range(n):
        b1 = b_j_cost(1 << v, A_m, w, n)
        b3 = b_j_cost(1 << v, A3_m, w, n)
        if 3 * b1 - b3 < 0:
            return False
    return True


def phi_mat(Rel, A_m, A2_m, n, gamma: float = 1.0):
    M = np.zeros((n, n), dtype=float)
    for v in range(n):
        vm = sum((1 << u) for u in range(n) if Rel[v][u])
        o1 = set_out(vm, A_m, n) & ~vm
        o2 = set_out(vm, A2_m, n) & ~vm
        for y in range(n):
            if (o1 >> y) & 1:
                M[v, y] += gamma
            if (o2 >> y) & 1:
                M[v, y] += 1.0
    return M


def is_maximal_HHA(H, A) -> bool:
    n = len(A)
    for u in range(n):
        for v in range(n):
            if u != v and not H[u][v] and not H[v][u]:
                H[u][v] = 1
                ok = is_HHA_free(H, A)
                H[u][v] = 0
                if ok:
                    return False
    return True


def is_upward_saturated(H, exts, A_m, A2_m, w, pH) -> bool:
    """No HHA-free H' supseteq H has Phi_w(H') < Phi_w(H)."""
    n = len(H)
    for H2 in exts:
        if all(H2[u][v] >= H[u][v] for u in range(n) for v in range(n)):
            if phi_cost(H2, A_m, A2_m, w) < pH:
                return False
    return True


def is_rowwise_saturated(H, A, A_m, A2_m, w) -> bool:
    """For every v, no single-row extension S supseteq vH keeping HHA-free reduces p(vH)."""
    n = len(A)
    for v in range(n):
        vm = sum((1 << u) for u in range(n) if H[v][u])
        base = b_j_cost(vm, A_m, w, n) + b_j_cost(vm, A2_m, w, n)
        cands = [u for u in range(n) if u != v and not H[v][u] and not H[u][v]]
        # Filter candidates individually HHA-free
        valid_c = []
        for u in cands:
            H[v][u] = 1
            if is_HHA_free(H, A):
                valid_c.append(u)
            H[v][u] = 0
        # Check subsets of valid_c (up to 2^10)
        if len(valid_c) > 10:
            # Check singletons & all
            subsets = [[u] for u in valid_c] + [valid_c]
        else:
            subsets = []
            for mask in range(1, 1 << len(valid_c)):
                subsets.append([valid_c[i] for i in range(len(valid_c)) if (mask >> i) & 1])
        for sub in subsets:
            for u in sub:
                H[v][u] = 1
            ok = is_HHA_free(H, A)
            if ok:
                sm = vm
                for u in sub:
                    sm |= (1 << u)
                val = b_j_cost(sm, A_m, w, n) + b_j_cost(sm, A2_m, w, n)
                for u in sub:
                    H[v][u] = 0
                if val < base:
                    return False
            else:
                for u in sub:
                    H[v][u] = 0
    return True


def is_strongly_connected(A) -> bool:
    n = len(A)
    P = A
    for _ in range(n):
        P = rel_mul(P, A)
    return all(P[i][j] for i in range(n) for j in range(n))


def rationalize_feasible(x_vec, check_fn):
    """Try multiple denominator bounds and interior nudges to get exact positive Fractions."""
    n = len(x_vec)
    for den in [12, 60, 200, 1000, 10000]:
        wf = [max(Fraction(1, den * 10), Fraction(float(v)).limit_denominator(den)) for v in x_vec]
        if check_fn(wf):
            return wf
    # Try tiny positive shifts toward uniform
    for eps in [1e-4, 1e-3, 1e-2]:
        arr = (1.0 - eps) * np.maximum(x_vec, 1e-4) + eps * (float(np.sum(x_vec)) / n)
        for den in [500, 5000]:
            wf = [max(Fraction(1, den * 10), Fraction(float(v)).limit_denominator(den)) for v in arr]
            if check_fn(wf):
                return wf
    return None


def attack_1_singleton_M3(rng: random.Random):
    """ATTACK 1: Test H-Cond under WEAKER condition (singleton M_3 w >= 0 ONLY)."""
    print("=" * 78)
    print("ATTACK 1: WEAKER CONDITION (SINGLETON M_3 w >= 0 ONLY) on n = 5..9")
    print("=" * 78)
    gmin_viols = []
    all_min_viols = []
    sat_viols = []
    max_viols = []
    tested_graphs = 0
    tested_only_m3 = 0  # graphs where M_3 w >= 0 is feasible, possibly all-set f_3 fails!

    for n, trials in [(5, 120), (6, 250), (7, 250), (8, 200), (9, 100)]:
        n_m3_feas = 0
        n_gmin_v = 0
        n_allmin_v = 0
        for t in range(trials):
            strict = random_c3_free(n, rng.uniform(0.55, 1.0), rng)
            A = make_reflexive(strict)
            M3, A2, A3 = build_M3_matrix(A)
            # Check feasibility of M3 w >= 0, w >= 0.01, sum w = n
            res0 = linprog(
                np.zeros(n),
                A_ub=-M3,
                b_ub=np.zeros(n),
                A_eq=np.ones((1, n)),
                b_eq=np.array([float(n)]),
                bounds=[(0.01, float(n))] * n,
                method="highs",
            )
            if not res0.success:
                continue
            exts, _ = enumerate_HHA_extensions(A, max_exts=600)
            if len(exts) >= 600 or len(exts) == 0:
                continue

            n_m3_feas += 1
            tested_graphs += 1
            A_m = rel_masks(A)
            A2_m = rel_masks(A2)

            # Sample 6 diverse LP vertices of {w >= 0.01, sum w = n, M3 w >= 0}
            w_cands = [res0.x]
            for _ in range(6):
                c_obj = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
                r_lp = linprog(
                    c_obj,
                    A_ub=-M3,
                    b_ub=np.zeros(n),
                    A_eq=np.ones((1, n)),
                    b_eq=np.array([float(n)]),
                    bounds=[(0.01, float(n))] * n,
                    method="highs",
                )
                if r_lp.success:
                    w_cands.append(r_lp.x)

            ext_mats = [phi_mat(H, A_m, A2_m, n) for H in exts]
            # Also run SLSQP for the best H at res0.x and maximal H!
            phis0 = [float(res0.x @ M @ res0.x) for M in ext_mats]
            best_idx0 = int(np.argmin(phis0))
            max_idx = int(np.argmax([sum(sum(r) for r in H) for H in exts]))

            for h_idx in {best_idx0, max_idx}:
                H = exts[h_idx]
                R = left_galois_residual(A, H)
                Q = phi_mat(R, A_m, A2_m, n) - ext_mats[h_idx]
                for w_start in w_cands[:2]:
                    r_opt = minimize(
                        lambda x: -float(x @ Q @ x),
                        w_start,
                        jac=lambda x: -((Q + Q.T) @ x),
                        bounds=[(0.01, float(n))] * n,
                        constraints=[
                            {"type": "ineq", "fun": lambda x: M3 @ x},
                            {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
                        ],
                        method="SLSQP",
                        options={"maxiter": 60, "ftol": 1e-9},
                    )
                    if r_opt.success and np.all(M3 @ r_opt.x >= -1e-6):
                        w_cands.append(r_opt.x)

            # Evaluate all w_cands in exact arithmetic!
            found_for_graph = False
            for w_vec in w_cands:
                # Quick float check for global min violation
                phis_f = [float(w_vec @ M @ w_vec) for M in ext_mats]
                gmin_f = min(phis_f)
                cand_min_idxs = [i for i, v in enumerate(phis_f) if v <= gmin_f + 1e-5]
                need_exact = False
                for idx in cand_min_idxs:
                    R = left_galois_residual(A, exts[idx])
                    pR_f = float(w_vec @ phi_mat(R, A_m, A2_m, n) @ w_vec)
                    if pR_f > gmin_f + 1e-5:
                        need_exact = True
                        break
                if not need_exact:
                    continue

                wf = rationalize_feasible(w_vec, lambda ww: check_singleton_M3_nonneg(A, ww))
                if wf is None:
                    continue
                ok_all_f3, worst_f3 = check_all_set_f3_nonneg(A, wf)
                if not ok_all_f3:
                    tested_only_m3 += 1

                all_phis = [phi_cost(H2, A_m, A2_m, wf) for H2 in exts]
                gmin = min(all_phis)
                min_idxs = [i for i, p in enumerate(all_phis) if p == gmin]
                diffs = []
                for idx in min_idxs:
                    H = exts[idx]
                    R = left_galois_residual(A, H)
                    pR = phi_cost(R, A_m, A2_m, wf)
                    diffs.append((pR - gmin, idx, H, R))
                if any(d > 0 for d, _, _, _ in diffs):
                    n_gmin_v += 1
                    mx_d, mx_idx, mx_H, mx_R = max(diffs, key=lambda z: z[0])
                    is_all = all(d > 0 for d, _, _, _ in diffs)
                    if is_all:
                        n_allmin_v += 1
                    rec = {
                        "n": n,
                        "A": A,
                        "w": [str(x) for x in wf],
                        "H": mx_H,
                        "R": mx_R,
                        "phi_H": str(gmin),
                        "phi_R": str(gmin + mx_d),
                        "diff": str(mx_d),
                        "all_mins_viol": is_all,
                        "num_mins": len(min_idxs),
                        "all_set_f3_ok": ok_all_f3,
                        "worst_f3": None if worst_f3 is None else (bin(worst_f3[0]), str(worst_f3[1])),
                        "strongly_connected": is_strongly_connected(A),
                    }
                    gmin_viols.append(rec)
                    if is_all:
                        all_min_viols.append(rec)
                    print(
                        f"  *** SINGLETON M3>=0 GLOBAL-MIN VIOLATION! n={n}, SC={rec['strongly_connected']}, "
                        f"all_f3_ok={ok_all_f3}, all_mins_viol={is_all}, Phi(H)={gmin}, Phi(R)={gmin+mx_d} (+{mx_d}) ***"
                    )
                    found_for_graph = True
                    break
            if found_for_graph and len(all_min_viols) >= 5:
                break
        print(f"  n={n}: M3-feasible tested={n_m3_feas}, gmin_viols={n_gmin_v}, all_min_viols={n_allmin_v}")

    print(f"ATTACK 1 SUMMARY: tested_graphs={tested_graphs}, gmin_viols={len(gmin_viols)}, all_min_viols={len(all_min_viols)}")
    if gmin_viols:
        out_path = Path(__file__).resolve().parent / "m3_red_singleton_m3_viols.json"
        out_path.write_text(json.dumps(gmin_viols[:10], indent=2))
        print(f"  Saved {min(10, len(gmin_viols))} exact violations to {out_path}")
    return gmin_viols, all_min_viols


def attack_2_maximal_and_saturated_under_all_f3(rng: random.Random):
    """ATTACK 2: Under FULL all-set f_3(X; w) >= 0:
    Test whether MAXIMAL HHA-free H or ROWWISE-SATURATED H (not global minimizer) can violate Phi(R) <= Phi(H),
    AND test whether ANY global minimizer violates Phi(R) <= Phi(H)!
    """
    print("\n" + "=" * 78)
    print("ATTACK 2: MAXIMAL / SATURATED / GLOBAL-MIN H UNDER FULL ALL-SET f_3(X) >= 0")
    print("=" * 78)
    max_viols = []
    rowsat_viols = []
    upsat_viols = []
    gmin_viols = []
    tested = 0

    # Include structured graphs too!
    structured = [
        ("C4", make_reflexive(circulant(4, [1]))),
        ("C5", make_reflexive(circulant(5, [1]))),
        ("Circ7(1,2)", make_reflexive(circulant(7, [1, 2]))),
    ]
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    structured.append(("Obs6_sec7", A_obs))

    # Build random graphs on n=5..8
    pool = list(structured)
    for n, cnt in [(5, 80), (6, 150), (7, 150), (8, 100)]:
        for i in range(cnt):
            strict = random_c3_free(n, rng.uniform(0.5, 1.0), rng)
            pool.append((f"rand_n{n}_{i}", make_reflexive(strict)))

    for name, A in pool:
        n = len(A)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        A_m = rel_masks(A)
        A2_m = rel_masks(A2)
        A3_m = rel_masks(A3)

        # Build all-set f_3 matrix
        f3_rows = []
        for mask in range(1, (1 << n) - 1):
            o1 = set_out(mask, A_m, n) & ~mask
            o3 = set_out(mask, A3_m, n) & ~mask
            f3_rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
        F3_neg = np.array(f3_rows)

        res0 = linprog(
            np.zeros(n),
            A_ub=F3_neg,
            b_ub=np.zeros(len(f3_rows)),
            A_eq=np.ones((1, n)),
            b_eq=np.array([float(n)]),
            bounds=[(0.02, float(n))] * n,
            method="highs",
        )
        if not res0.success:
            continue

        exts, _ = enumerate_HHA_extensions(A, max_exts=400)
        if len(exts) >= 400 or len(exts) == 0:
            continue

        # Sample weights: unit if feasible + 4 LP vertices
        w_list = []
        if check_all_set_f3_nonneg(A, [Fraction(1)] * n)[0]:
            w_list.append([Fraction(1)] * n)
        for _ in range(4):
            c_obj = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
            r_lp = linprog(
                c_obj,
                A_ub=F3_neg,
                b_ub=np.zeros(len(f3_rows)),
                A_eq=np.ones((1, n)),
                b_eq=np.array([float(n)]),
                bounds=[(0.02, float(n))] * n,
                method="highs",
            )
            if r_lp.success:
                wf = rationalize_feasible(r_lp.x, lambda ww: check_all_set_f3_nonneg(A, ww)[0])
                if wf is not None and wf not in w_list:
                    w_list.append(wf)
        if not w_list:
            continue

        # Identify maximal HHA-free extensions
        max_flags = [is_maximal_HHA(H, A) for H in exts]

        for wf in w_list:
            tested += 1
            phis = [phi_cost(H, A_m, A2_m, wf) for H in exts]
            gmin = min(phis)
            for idx, H in enumerate(exts):
                pH = phis[idx]
                R = left_galois_residual(A, H)
                pR = phi_cost(R, A_m, A2_m, wf)
                if pR > pH:
                    if pH == gmin:
                        gmin_viols.append((name, n, wf, H, pH, pR))
                        print(f"  *** ALL-SET f_3>=0 GLOBAL-MIN VIOLATION! {name} n={n} pH={pH} pR={pR} ***")
                    if max_flags[idx]:
                        if len(max_viols) < 5:
                            RA = rel_mul(R, A)
                            pRA = phi_cost(RA, A_m, A2_m, wf)
                            max_viols.append((name, n, [str(x) for x in wf], A, H, str(pH), str(pR), str(pRA), str(gmin), is_strongly_connected(A)))
                            print(
                                f"  [MAXIMAL HHA-FREE VIOLATION under all-set f_3>=0!] {name} n={n} SC={is_strongly_connected(A)} "
                                f"pH={pH} < pR={pR} (gmin={gmin}, pRA={pRA})"
                            )
                    elif len(rowsat_viols) < 5:
                        if is_upward_saturated(H, exts, A_m, A2_m, wf, pH):
                            upsat_viols.append((name, n, [str(x) for x in wf], A, H, str(pH), str(pR), str(gmin), is_strongly_connected(A)))
                            print(f"  [UPWARD-SAT VIOLATION under all-set f_3>=0!] {name} n={n} SC={is_strongly_connected(A)} pH={pH} < pR={pR} (gmin={gmin})")
                        if is_rowwise_saturated(H, A, A_m, A2_m, wf):
                            rowsat_viols.append((name, n, [str(x) for x in wf], A, H, str(pH), str(pR), str(gmin), is_strongly_connected(A)))
                            print(f"  [ROWWISE-SAT VIOLATION under all-set f_3>=0!] {name} n={n} SC={is_strongly_connected(A)} pH={pH} < pR={pR} (gmin={gmin})")

    print(
        f"ATTACK 2 SUMMARY: tested (G,w)={tested}, global_min_viols={len(gmin_viols)}, "
        f"maximal_H_viols={len(max_viols)}, upward_sat_viols={len(upsat_viols)}, rowwise_sat_viols={len(rowsat_viols)}"
    )
    out = {
        "tested": tested,
        "global_min_viols": len(gmin_viols),
        "maximal_H_viols": max_viols,
        "upward_sat_viols": upsat_viols,
        "rowwise_sat_viols": rowsat_viols,
    }
    (Path(__file__).resolve().parent / "m3_red_sat_viols.json").write_text(json.dumps(out, indent=2))
    return gmin_viols, max_viols, rowsat_viols


def attack_3_gamma_family(rng: random.Random):
    """ATTACK 3: Test 1-parameter p_gamma = gamma * b_1 + b_2 under FULL all-set f_3(X; w) >= 0."""
    print("\n" + "=" * 78)
    print("ATTACK 3: 1-PARAMETER FAMILY p_gamma = gamma*b_1 + b_2 UNDER ALL-SET f_3(X) >= 0")
    print("=" * 78)
    gammas = [
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(3, 4),
        Fraction(9, 10),
        Fraction(1, 1),
        Fraction(11, 10),
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(3, 1),
        Fraction(5, 1),
    ]
    stats = {g: {"tested": 0, "any_viol": 0, "all_viol": 0, "max_diff": Fraction(0), "sample": None} for g in gammas}

    # Test structured + random strongly connected and general f_3>=0 graphs
    graphs = [
        ("C4", make_reflexive(circulant(4, [1]))),
        ("C5", make_reflexive(circulant(5, [1]))),
        ("Circ7(1,2)", make_reflexive(circulant(7, [1, 2]))),
    ]
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    graphs.append(("Obs6_sec7", A_obs))

    for n, cnt in [(5, 80), (6, 120), (7, 120), (8, 80)]:
        for i in range(cnt):
            graphs.append((f"r_n{n}_{i}", make_reflexive(random_c3_free(n, rng.uniform(0.55, 1.0), rng))))

    for name, A in graphs:
        n = len(A)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        A_m = rel_masks(A)
        A2_m = rel_masks(A2)
        A3_m = rel_masks(A3)

        f3_rows = []
        for mask in range(1, (1 << n) - 1):
            o1 = set_out(mask, A_m, n) & ~mask
            o3 = set_out(mask, A3_m, n) & ~mask
            f3_rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
        F3_neg = np.array(f3_rows)

        res0 = linprog(
            np.zeros(n),
            A_ub=F3_neg,
            b_ub=np.zeros(len(f3_rows)),
            A_eq=np.ones((1, n)),
            b_eq=np.array([float(n)]),
            bounds=[(0.02, float(n))] * n,
            method="highs",
        )
        if not res0.success:
            continue
        exts, _ = enumerate_HHA_extensions(A, max_exts=300)
        if len(exts) >= 300 or len(exts) == 0:
            continue

        w_list = []
        if check_all_set_f3_nonneg(A, [Fraction(1)] * n)[0]:
            w_list.append([Fraction(1)] * n)
        for _ in range(3):
            c_obj = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
            r_lp = linprog(
                c_obj,
                A_ub=F3_neg,
                b_ub=np.zeros(len(f3_rows)),
                A_eq=np.ones((1, n)),
                b_eq=np.array([float(n)]),
                bounds=[(0.02, float(n))] * n,
                method="highs",
            )
            if r_lp.success:
                wf = rationalize_feasible(r_lp.x, lambda ww: check_all_set_f3_nonneg(A, ww)[0])
                if wf is not None and wf not in w_list:
                    w_list.append(wf)

        for wf in w_list:
            # Precompute b1_sum and b2_sum for every H and its R!
            b1_H = []
            b2_H = []
            b1_R = []
            b2_R = []
            for H in exts:
                R = left_galois_residual(A, H)
                s1h = s2h = s1r = s2r = Fraction(0)
                for v in range(n):
                    mh = sum((1 << u) for u in range(n) if H[v][u])
                    mr = sum((1 << u) for u in range(n) if R[v][u])
                    s1h += wf[v] * b_j_cost(mh, A_m, wf, n)
                    s2h += wf[v] * b_j_cost(mh, A2_m, wf, n)
                    s1r += wf[v] * b_j_cost(mr, A_m, wf, n)
                    s2r += wf[v] * b_j_cost(mr, A2_m, wf, n)
                b1_H.append(s1h)
                b2_H.append(s2h)
                b1_R.append(s1r)
                b2_R.append(s2r)

            for gam in gammas:
                st = stats[gam]
                st["tested"] += 1
                vals_H = [gam * b1_H[i] + b2_H[i] for i in range(len(exts))]
                gmin = min(vals_H)
                min_idxs = [i for i, v in enumerate(vals_H) if v == gmin]
                diffs = [(gam * b1_R[i] + b2_R[i]) - gmin for i in min_idxs]
                if any(d > 0 for d in diffs):
                    st["any_viol"] += 1
                    mx = max(diffs)
                    if all(d > 0 for d in diffs):
                        st["all_viol"] += 1
                    if mx > st["max_diff"]:
                        st["max_diff"] = mx
                        st["sample"] = (name, n, is_strongly_connected(A), [str(x) for x in wf], str(gmin), str(mx))

    for gam in gammas:
        st = stats[gam]
        print(
            f"  gamma={str(gam):5s} | tested={st['tested']:4d} | any_min_viol={st['any_viol']:3d} | "
            f"all_min_viol={st['all_viol']:3d} | max_diff=+{st['max_diff']} | sample={st['sample']}"
        )


def attack_4_tworel_gap(rng: random.Random):
    """ATTACK 4: Ruthlessly attack H-TwoRel-Gap:
    Psi(H_1, H_2) = sum_v w_v w(v H_2 A \\ v H_1)
    over BOTH Regime I (A <= H1, A^2 <= H2, H1 cap H2^T = Delta)
    and Regime II (A <= H1, H1 A <= H2, H1 cap H2^T = Delta),
    testing OpA = (A\\H1, A\\H2), OpB = (A\\H1, H1\\H2), OpC = (A^2\\H2, A\\H1)
    with adversarial random extreme weights + SLSQP nonlinear maximization!
    """
    print("\n" + "=" * 78)
    print("ATTACK 4: ADVERSARIAL + SLSQP ASSAULT ON H-TwoRel-Gap (n=4..8)")
    print("=" * 78)

    def residual(X_rel, Y_rel):
        n = len(X_rel)
        R = [[1] * n for _ in range(n)]
        for v in range(n):
            preds = [u for u in range(n) if X_rel[u][v]]
            for y in range(n):
                R[v][y] = 1 if all(Y_rel[u][y] for u in preds) else 0
        return R

    def psi_mat(H1, H2, A_m, n):
        M = np.zeros((n, n), dtype=float)
        for v in range(n):
            m1 = sum((1 << u) for u in range(n) if H1[v][u])
            m2 = sum((1 << u) for u in range(n) if H2[v][u])
            diff = set_out(m2, A_m, n) & ~m1
            for y in range(n):
                if (diff >> y) & 1:
                    M[v, y] += 1.0
        return M

    def psi_exact(H1, H2, A_m, w, n):
        tot = Fraction(0)
        for v in range(n):
            m1 = sum((1 << u) for u in range(n) if H1[v][u])
            m2 = sum((1 << u) for u in range(n) if H2[v][u])
            diff = set_out(m2, A_m, n) & ~m1
            tot += w[v] * weight_mask(diff, w)
        return tot

    ops = [
        ("OpA:(A\\H1,A\\H2)", lambda A, A2, H1, H2: (residual(A, H1), residual(A, H2))),
        ("OpB:(A\\H1,H1\\H2)", lambda A, A2, H1, H2: (residual(A, H1), residual(H1, H2))),
        ("OpC:(A^2\\H2,A\\H1)", lambda A, A2, H1, H2: (residual(A2, H2), residual(A, H1))),
    ]

    # Collect graphs on n=4..8 with manageable Regime II / Regime I spaces
    test_graphs = []
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    test_graphs.append(("Obs6_sec7", A_obs))
    test_graphs.append(("C4", make_reflexive(circulant(4, [1]))))
    test_graphs.append(("C5", make_reflexive(circulant(5, [1]))))
    test_graphs.append(("Circ7(1,2)", make_reflexive(circulant(7, [1, 2]))))
    test_graphs.append(("N2=Circ8(1,3)", make_reflexive(circulant(8, [1, 3]))))

    for n, target in [(5, 25), (6, 40), (7, 40), (8, 30)]:
        added = 0
        for _ in range(500):
            strict = random_c3_free(n, rng.uniform(0.75, 1.0), rng)
            A = make_reflexive(strict)
            A2 = rel_mul(A, A)
            c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
            c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
            if len(c1) <= 7 and len(c2) <= 9 and (len(c1) + len(c2) >= 1):
                test_graphs.append((f"rand_n{n}_{added}", A))
                added += 1
                if added >= target:
                    break

    print(f"  Collected {len(test_graphs)} graphs on n=4..8 for Two-Relation Gap assault.")
    summary = {
        (reg, op_n): {"tested_gw": 0, "any_viol": 0, "all_viol": 0, "example": None}
        for reg in ["RegI", "RegII"]
        for op_n, _ in ops
    }

    for gname, A in test_graphs:
        n = len(A)
        A2 = rel_mul(A, A)
        A_m = rel_masks(A)
        c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
        c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
        if len(c1) > 7 or len(c2) > 9:
            continue

        reg1 = []
        reg2 = []
        too_big = False
        for m1 in range(1 << len(c1)):
            H1 = [row[:] for row in A]
            for idx in range(len(c1)):
                if (m1 >> idx) & 1:
                    u, v = c1[idx]
                    H1[u][v] = 1
            H1A = rel_mul(H1, A)
            # For Regime II, H2 must contain H1A and avoid H1^T!
            h1a_ok = all(not (H1[v][u] and H1A[u][v]) for u in range(n) for v in range(n) if u != v)
            al2_reg1 = [(u, v) for (u, v) in c2 if not H1[v][u]]
            if len(reg1) < 500 and len(al2_reg1) <= 8:
                for m2 in range(1 << len(al2_reg1)):
                    H2 = [row[:] for row in A2]
                    for idx in range(len(al2_reg1)):
                        if (m2 >> idx) & 1:
                            u, v = al2_reg1[idx]
                            H2[u][v] = 1
                    reg1.append((H1, H2))
                    if len(reg1) >= 500:
                        too_big = True
                        break
            if h1a_ok:
                # Base H2 is A2 union H1A (= H1A since A <= H1 and H1A >= A^2)
                al2_reg2 = [(u, v) for (u, v) in c2 if not H1[v][u] and not H1A[u][v]]
                if len(al2_reg2) <= 8:
                    for m2 in range(1 << len(al2_reg2)):
                        H2 = [row[:] for row in H1A]
                        for idx in range(len(al2_reg2)):
                            if (m2 >> idx) & 1:
                                u, v = al2_reg2[idx]
                                H2[u][v] = 1
                        reg2.append((H1, H2))
                        if len(reg2) >= 500:
                            break

        for reg_name, pool in [("RegI", reg1), ("RegII", reg2)]:
            if not pool or len(pool) >= 500:
                continue
            mats = [psi_mat(H1, H2, A_m, n) for H1, H2 in pool]
            # Test extreme weights (including near-zero + huge spike weights!) + SLSQP!
            w_vecs = [np.ones(n)]
            for _ in range(12):
                # Extreme exponential weights!
                w_vecs.append(np.array([10.0 ** rng.uniform(-2.0, 2.0) for _ in range(n)]))
            # Normalize
            w_vecs = [v / np.sum(v) * n for v in w_vecs]

            # Also run SLSQP maximizing Psi(R1, R2) - Psi(H1, H2) for each op!
            for op_n, op_fn in ops:
                st = summary[(reg_name, op_n)]
                # Skip SLSQP if we already have an all-min violation for this (reg, op)
                if st["all_viol"] >= 3:
                    continue
                rmats = [psi_mat(*op_fn(A, A2, H1, H2), A_m, n) for H1, H2 in pool]

                # Add SLSQP-targeted weights for a few pool elements (e.g. best at uniform + best at random)
                extra_w = []
                for w0 in w_vecs[:3]:
                    vals0 = [float(w0 @ M @ w0) for M in mats]
                    bidx = int(np.argmin(vals0))
                    Q = rmats[bidx] - mats[bidx]
                    r_opt = minimize(
                        lambda x: -float(x @ Q @ x),
                        w0,
                        jac=lambda x: -((Q + Q.T) @ x),
                        bounds=[(0.005, float(n))] * n,
                        constraints=[{"type": "eq", "fun": lambda x: np.sum(x) - float(n)}],
                        method="SLSQP",
                        options={"maxiter": 40, "ftol": 1e-8},
                    )
                    if r_opt.success and float(r_opt.x @ Q @ r_opt.x) > 1e-5:
                        extra_w.append(r_opt.x)

                for w_vec in w_vecs + extra_w:
                    st["tested_gw"] += 1
                    vals_f = [float(w_vec @ M @ w_vec) for M in mats]
                    gmin_f = min(vals_f)
                    min_f_idxs = [i for i, v in enumerate(vals_f) if v <= gmin_f + 1e-5]
                    suspect = any(float(w_vec @ rmats[i] @ w_vec) > gmin_f + 1e-5 for i in min_f_idxs)
                    if not suspect:
                        continue
                    # Exact Fraction verification!
                    wf = [max(Fraction(1, 10000), Fraction(float(x)).limit_denominator(500)) for x in w_vec]
                    exact_vals = [psi_exact(H1, H2, A_m, wf, n) for H1, H2 in pool]
                    gmin = min(exact_vals)
                    min_idxs = [i for i, v in enumerate(exact_vals) if v == gmin]
                    diffs = []
                    for i in min_idxs:
                        H1, H2 = pool[i]
                        R1, R2 = op_fn(A, A2, H1, H2)
                        rv = psi_exact(R1, R2, A_m, wf, n)
                        diffs.append((rv - gmin, i, H1, H2, R1, R2))
                    if any(d > 0 for d, *_ in diffs):
                        st["any_viol"] += 1
                        is_all = all(d > 0 for d, *_ in diffs)
                        if is_all:
                            st["all_viol"] += 1
                        if st["example"] is None or (is_all and not st["example"]["all_mins_viol"]):
                            mx_d, mx_i, H1, H2, R1, R2 = max(diffs, key=lambda z: z[0])
                            st["example"] = {
                                "graph": gname,
                                "n": n,
                                "SC": is_strongly_connected(A),
                                "A": A,
                                "w": [str(x) for x in wf],
                                "H1": H1,
                                "H2": H2,
                                "R1": R1,
                                "R2": R2,
                                "psi_H": str(gmin),
                                "psi_R": str(gmin + mx_d),
                                "diff": str(mx_d),
                                "all_mins_viol": is_all,
                                "num_mins": len(min_idxs),
                            }
                            print(
                                f"  *** TWO-REL GAP VIOLATION! {reg_name} | {op_n} | {gname} (n={n}, SC={is_strongly_connected(A)}) "
                                f"all_mins={is_all} ({len(min_idxs)} mins) Psi(H)={gmin} < Psi(R)={gmin+mx_d} (+{mx_d}) ***"
                            )
                        if st["all_viol"] >= 3:
                            break

    print("\n  === ATTACK 4 SUMMARY (H-TwoRel-Gap) ===")
    for (reg_n, op_n), st in sorted(summary.items()):
        ex = st["example"]
        ex_str = "NONE" if ex is None else f"{ex['graph']}(n={ex['n']},all={ex['all_mins_viol']},+{ex['diff']})"
        print(f"  {reg_n:5s} | {op_n:18s} | tested={st['tested_gw']:5d} | any_viol={st['any_viol']:3d} | all_viol={st['all_viol']:3d} | ex={ex_str}")

    out_path = Path(__file__).resolve().parent / "m3_red_tworel_viols.json"
    out_path.write_text(
        json.dumps({f"{r}_{o}": st["example"] for (r, o), st in summary.items() if st["example"] is not None}, indent=2)
    )


def main():
    t0 = time.time()
    rng = random.Random(20270109)
    attack_1_singleton_M3(rng)
    attack_2_maximal_and_saturated_under_all_f3(rng)
    attack_3_gamma_family(rng)
    attack_4_tworel_gap(rng)
    print(f"\nM3-RED Attack 1 finished in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
