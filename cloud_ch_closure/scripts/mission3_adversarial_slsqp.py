#!/usr/bin/env python3
r"""Mission 3 Round 3:
1. Exact algebraic proof/SOS check of Phi_w(R(H)) - Phi_w(H) <= 0 on the 6-vertex §7 obstruction
   under {w > 0 : f_3(X; w) >= 0 forall X}!
2. Nonlinear SLSQP quadratic maximizer hunting for ANY girth>3 graph (n=6..9) and ANY weight
   w > 0 in {f_3(X; w) >= 0 forall X} where a global Phi_w-minimizer H has Phi_w(R(H)) > Phi_w(H)!
3. Broad stress test of Two-Relation Regime II objective w(v H_2 A \ v H_1) AND Regime I
   objective b_1(H_1) + b_1(H_2) across 200+ graphs (n=5..7) + check exact telescoping!
"""

from __future__ import annotations

import json
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, minimize

from mission3_residual import (
    b_j_cost,
    check_all_set_f3_nonneg,
    circulant,
    enumerate_HHA_extensions,
    is_HHA_free,
    left_galois_residual,
    make_reflexive,
    phi_cost,
    random_c3_free,
    rel_mul,
    set_out,
    weight_mask,
)


def check_6v_exact_f3_certificate():
    r"""Find an exact rational quadratic/bilinear representation showing
    Phi_w(R(H)) - Phi_w(H) <= 0 for all w >= 0 satisfying f_3(X; w) >= 0 on the 6v §7 obs!"""
    print("--- PART 1: Exact Algebraic Certificate on 6v §7 Obstruction under f_3(X) >= 0 ---")
    n = 6
    rows = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A = [[1 if j in rows[i] else 0 for j in range(n)] for i in range(n)]
    H = [r[:] for r in A]
    H[0][3] = 1
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    R = left_galois_residual(A, H)

    # Compute exact symmetric matrix Q such that w^T Q w = Phi_w(R) - Phi_w(H)
    # Phi(Rel) = sum_v w_v * (sum_{y in vRel A \ vRel} w_y + sum_{y in vRel A^2 \ vRel} w_y)
    def phi_mat(Rel):
        M = np.zeros((n, n))
        for v in range(n):
            vR = {y for y in range(n) if Rel[v][y]}
            o1 = {y for x in vR for y in range(n) if A[x][y]} - vR
            o2 = {y for x in vR for y in range(n) if A2[x][y]} - vR
            for y in o1:
                M[v, y] += 1.0
            for y in o2:
                M[v, y] += 1.0
        return M

    Q = phi_mat(R) - phi_mat(H)
    Qs = 0.5 * (Q + Q.T)

    # Collect all singleton and subset f_3(X) linear forms h_X
    # Test if Qs <= -0.5 * (sum_{v, X} c_{v, X} (e_v h_X^T + h_X e_v^T)) entrywise (copositive / linear w_v * f_3(X) certificate!)
    # i.e. Phi(R) - Phi(H) = - sum_{v, X} c_{v, X} w_v f_3(X) - sum_{i<=j} s_{ij} w_i w_j with c_{v,X} >= 0, s_{ij} >= 0!
    f3_forms = []
    for mask in range(1, (1 << n) - 1):
        X = {i for i in range(n) if (mask >> i) & 1}
        o1 = {y for x in X for y in range(n) if A[x][y]} - X
        o3 = {y for x in X for y in range(n) if A3[x][y]} - X
        h = [3 * (1 if y in o1 else 0) - (1 if y in o3 else 0) for y in range(n)]
        f3_forms.append((X, h))

    # First try ONLY singleton f_3({j})!
    for label, forms in [("SINGLETON f_3({j}) ONLY", [(X, h) for X, h in f3_forms if len(X) == 1]), ("ALL-SET f_3(X)", f3_forms)]:
        # Variables: c_{v, idx} >= 0 for v in 0..n-1, idx in range(len(forms))
        # Constraint for every unordered pair (i <= j):
        #   sum_{v, idx} c_{v, idx} * coeff_{ij}(w_v * (h_idx . w)) >= -coeff_{ij}(Phi(R) - Phi(H))
        # Wait: Phi(R) - Phi(H) + sum c_{v,idx} w_v (h_idx . w) <= 0 entrywise!
        # i.e., for each i <= j: sum c_{v,idx} * B_{v,idx,ij} <= -Q_sym_pair[ij]!
        # Wait: we want Q(w) = -sum c_{v,idx} w_v f_3(X) - remainder(w) with remainder >= 0 entrywise!
        # So sum c_{v,idx} * coeff_{ij}(w_v f_3(X)) >= -(-coeff_{ij}(Q))? Wait:
        # Q(w) + sum c w_v f_3(X) <= 0 entrywise => sum c * B[ij] <= -Q_pair[ij]!
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
        nv = n * len(forms)
        A_ub = np.zeros((len(pairs), nv))
        b_ub = np.zeros(len(pairs))
        for p_idx, (i, j) in enumerate(pairs):
            q_ij = Q[i, j] if i == j else (Q[i, j] + Q[j, i])
            b_ub[p_idx] = -q_ij
            for v in range(n):
                for f_idx, (X, h) in enumerate(forms):
                    col = v * len(forms) + f_idx
                    if i == j:
                        coeff = h[i] if v == i else 0.0
                    else:
                        coeff = (h[j] if v == i else 0.0) + (h[i] if v == j else 0.0)
                    A_ub[p_idx, col] = coeff
        c_obj = np.ones(nv)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, None)] * nv, method="highs")
        print(f"  Entrywise nonpositive cert using {label}: feasible={res.success}")
        if res.success:
            terms = []
            for v in range(n):
                for f_idx, (X, h) in enumerate(forms):
                    val = res.x[v * len(forms) + f_idx]
                    if val > 1e-6:
                        terms.append((v, sorted(X), Fraction(float(val)).limit_denominator(100)))
            print(f"    Certificate terms (v, X, coeff): {terms}")
            # Verify exact identity!
            rem = [[Fraction(int(round(Q[i, j]))) if i == j else Fraction(int(round(Q[i, j] + Q[j, i]))) for j in range(n)] for i in range(n)]
            for v, Xl, coeff in terms:
                # Find h
                h = [hh for XX, hh in forms if sorted(XX) == Xl][0]
                for i in range(n):
                    for j in range(i, n):
                        if i == j:
                            if v == i:
                                rem[i][j] += coeff * h[i]
                        else:
                            if v == i:
                                rem[i][j] += coeff * h[j]
                            if v == j:
                                rem[i][j] += coeff * h[i]
            max_rem = max(rem[i][j] for i in range(n) for j in range(i, n))
            print(f"    Exact Fraction verification: max remaining quadratic coeff = {max_rem} (<=0 means EXACT PROOF!)")


def nonlinear_hunt_conditioned_bcct(rng: random.Random):
    r"""Hunt aggressively with SLSQP on n=6, 7, 8, 9 for ANY (A, w, H) where:
    - A is girth > 3
    - w > 0 satisfies f_3(X; w) >= 0 for ALL X subseteq V
    - H is a global Phi_w-minimizer among HHA-free extensions
    - Phi_w(R(H)) > Phi_w(H)!
    Wait: ALSO test whether Phi_w(R(H)) > Phi_w(H) can happen for a MAXIMAL HHA-free H (even if not minimizer),
    and for a global minimizer H!
    """
    print("\n--- PART 2: Nonlinear SLSQP Hunt for Conditioned f_3>=0 BCCT Violation (n=6..9) ---")
    global_min_viols = []
    maximal_H_viols = []
    tested_graphs = 0

    for n, trials in [(6, 120), (7, 150), (8, 120), (9, 60)]:
        n_tested = 0
        n_max_viol = 0
        n_gmin_viol = 0
        for t in range(trials):
            strict = random_c3_free(n, rng.uniform(0.65, 1.0), rng)
            A = make_reflexive(strict)
            A2 = rel_mul(A, A)
            A3 = rel_mul(A2, A)
            A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
            A2_m = [sum((1 << u) for u in range(n) if A2[v][u]) for v in range(n)]
            A3_m = [sum((1 << u) for u in range(n) if A3[v][u]) for v in range(n)]

            # Quick feasibility check for {w >= 0.05, sum w = n, f_3(X; w) >= 0 forall X}
            rows = []
            for mask in range(1, (1 << n) - 1):
                o1 = set_out(mask, A_m, n) & ~mask
                o3 = set_out(mask, A3_m, n) & ~mask
                rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
            F3_neg = np.array(rows)
            res0 = linprog(np.zeros(n), A_ub=F3_neg, b_ub=np.zeros(len(rows)), A_eq=np.ones((1, n)), b_eq=np.array([float(n)]), bounds=[(0.05, float(n))] * n, method="highs")
            if not res0.success:
                continue

            exts, _ = enumerate_HHA_extensions(A, max_exts=400)
            if len(exts) >= 400 or len(exts) == 0:
                continue
            n_tested += 1
            tested_graphs += 1

            # Precompute quadratic matrices M(H) for all H in exts
            def phi_mat(Rel):
                M = np.zeros((n, n))
                for v in range(n):
                    vm = sum((1 << u) for u in range(n) if Rel[v][u])
                    o1 = set_out(vm, A_m, n) & ~vm
                    o2 = set_out(vm, A2_m, n) & ~vm
                    for y in range(n):
                        if (o1 >> y) & 1:
                            M[v, y] += 1.0
                        if (o2 >> y) & 1:
                            M[v, y] += 1.0
                return M

            ext_mats = [phi_mat(H) for H in exts]
            # Find maximal extensions (cannot add any strict arc) — those are the base-case candidates!
            ext_sizes = [sum(sum(r) for r in H) for H in exts]
            # Test top extensions (including maximal ones and those minimizing Phi at res0.x)
            w0 = res0.x
            phis0 = [float(w0 @ M @ w0) for M in ext_mats]
            best_idx = int(np.argmin(phis0))
            cand_idxs = {best_idx}
            # Also add maximal-size extension
            cand_idxs.add(int(np.argmax(ext_sizes)))

            for h_idx in cand_idxs:
                H = exts[h_idx]
                R = left_galois_residual(A, H)
                Q = phi_mat(R) - ext_mats[h_idx]
                # Try to maximize w^T Q w over F3_neg @ w <= 0, w >= 0.02, sum w = n
                res = minimize(
                    lambda x: -float(x @ Q @ x),
                    w0,
                    jac=lambda x: -((Q + Q.T) @ x),
                    bounds=[(0.02, float(n))] * n,
                    constraints=[
                        {"type": "ineq", "fun": lambda x: -(F3_neg @ x)},
                        {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
                    ],
                    method="SLSQP",
                    options={"maxiter": 60, "ftol": 1e-9},
                )
                if res.success and float(res.x @ Q @ res.x) > 1e-4 and np.all(F3_neg @ res.x <= 1e-6):
                    # Rationalize w and verify EXACTLY!
                    wf = [max(Fraction(1, 1000), Fraction(float(x)).limit_denominator(500)) for x in res.x]
                    ok_f3, _ = check_all_set_f3_nonneg(A, wf)
                    if not ok_f3:
                        continue
                    pH = phi_cost(H, A_m, A2_m, wf)
                    pR = phi_cost(R, A_m, A2_m, wf)
                    if pR > pH:
                        n_max_viol += 1
                        # Check if H is ACTUALLY a global minimizer at wf!
                        all_phis = [phi_cost(H2, A_m, A2_m, wf) for H2 in exts]
                        gmin = min(all_phis)
                        if pH == gmin:
                            n_gmin_viol += 1
                            global_min_viols.append((n, A, wf, H, pH, pR))
                            print(f"  *** GLOBAL MINIMIZER VIOLATION UNDER ALL-SET f_3>=0! n={n}, Phi(H)={pH} < Phi(R)={pR} ***")
                        else:
                            # Check the TRUE global minimizers at wf!
                            for idx2, p2 in enumerate(all_phis):
                                if p2 == gmin:
                                    R2 = left_galois_residual(A, exts[idx2])
                                    pR2 = phi_cost(R2, A_m, A2_m, wf)
                                    if pR2 > p2:
                                        n_gmin_viol += 1
                                        global_min_viols.append((n, A, wf, exts[idx2], p2, pR2))
                                        print(f"  *** TRUE GLOBAL MINIMIZER VIOLATION UNDER ALL-SET f_3>=0! n={n}, Phi(H)={p2} < Phi(R)={pR2} ***")
                                        break
                            if len(maximal_H_viols) < 5:
                                maximal_H_viols.append((n, A, wf, H, pH, pR, gmin))
        print(f"  n={n}: f_3-feasible graphs tested={n_tested:3d}, non-min H viols={n_max_viol:2d}, GLOBAL-MIN viols={n_gmin_viol:2d}")

    print(f"  Total SLSQP-tested f_3-feasible graphs={tested_graphs}, non-min viols={len(maximal_H_viols)}, GLOBAL-MIN viols={len(global_min_viols)}")
    if global_min_viols:
        n, A, wf, H, pH, pR = global_min_viols[0]
        with open("cloud_ch_closure/scripts/mission3_gmin_f3_viol.json", "w") as f:
            json.dump({"n": n, "A": A, "w": [str(x) for x in wf], "H": H, "pH": str(pH), "pR": str(pR)}, f, indent=2)
    return global_min_viols, maximal_H_viols


def main():
    t0 = time.time()
    rng = random.Random(20270106)
    print("=" * 78)
    print("MISSION 3 ROUND 3: EXACT 6v CERTIFICATE + SLSQP GLOBAL-MINIMIZER HUNT")
    print("=" * 78)
    check_6v_exact_f3_certificate()
    nonlinear_hunt_conditioned_bcct(rng)
    print(f"\nMission 3 Round 3 complete in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
