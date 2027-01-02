#!/usr/bin/env python3
"""M3-BLUE Part 2: Deep Dissection of the f_3-Repaired q=3 Residual Charging Mechanism!

1. Exact anatomy of the 6-vertex §7 obstruction (H = A + 03):
   - Defect classification (Case 2b-i, Case 2b-ii, mutual dist-2 collision)
   - Exact rational singleton f_3({j}) certificate and its combinatorial meaning!
2. Systematic test across 150+ girth>3 digraphs (n = 5, 6, 7, 8):
   - At EVERY maximal HHA-free extension H (and at global minimizers H):
     (a) Does an entrywise certificate
           Phi_w(R(H)) - Phi_w(H) + sum_{v, j} c_{v,j} w_v f_3({j}) <= 0  (c >= 0)
         exist?
     (b) Does an all-set entrywise certificate
           Phi_w(R(H)) - Phi_w(H) + sum_{v, X} c_{v,X} w_v f_3(X) <= 0   (c >= 0)
         exist?
     (c) When (a) or (b) fails, can we ACTUALLY find w > 0 with f_3(X; w) >= 0 (all X)
         such that Phi_w(R(H)) > Phi_w(H) (via LP/SLSQP), and is H a global minimizer at that w?!
   - Also check whether ANY f_3({j})>=0 (singleton-only!) vs all-set f_3(X)>=0 separates them!
"""

from __future__ import annotations

import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, minimize


def rel_mul(P, Q):
    n = len(P)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if P[i][k]:
                qk = Q[k]
                oi = out[i]
                for j in range(n):
                    if qk[j]:
                        oi[j] = 1
    return out


def is_HHA_free(H, A):
    n = len(H)
    for i in range(n):
        for j in range(n):
            if i != j and H[i][j] and H[j][i]:
                return False
    H2 = rel_mul(H, H)
    for i in range(n):
        for j in range(n):
            if i != j and H2[i][j] and A[j][i]:
                return False
    return True


def left_residual(A, H):
    n = len(A)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if A[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(H[u][y] for u in preds) else 0
    return R


def to_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def set_out(mask, R_m):
    out = 0
    m = mask
    while m:
        lsb = m & -m
        out |= R_m[lsb.bit_length() - 1]
        m ^= lsb
    return out


def random_c3_free_refl(n, p_keep, rng):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if A[v][u]:
            continue
        if any(A[v][w] and A[w][u] for w in range(n) if w != u and w != v):
            continue
        if rng.random() <= p_keep:
            A[u][v] = 1
    return A


def enumerate_maximal_HHA_extensions(A, max_exts=400):
    n = len(A)
    missing = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
    H = [r[:] for r in A]
    cand = []
    for u, v in missing:
        H[u][v] = 1
        if is_HHA_free(H, A):
            cand.append((u, v))
        H[u][v] = 0

    exts = []

    def bt(idx):
        if len(exts) >= max_exts:
            return
        if idx == len(cand):
            exts.append([r[:] for r in H])
            return
        bt(idx + 1)
        u, v = cand[idx]
        if not H[v][u]:
            H[u][v] = 1
            if is_HHA_free(H, A):
                bt(idx + 1)
            H[u][v] = 0

    bt(0)
    if len(exts) >= max_exts:
        return None, None

    # Filter maximal HHA-free extensions
    max_list = []
    for H0 in exts:
        is_max = True
        for u, v in cand:
            if not H0[u][v] and not H0[v][u]:
                H0[u][v] = 1
                ok = is_HHA_free(H0, A)
                H0[u][v] = 0
                if ok:
                    is_max = False
                    break
        if is_max:
            max_list.append(H0)
    return exts, max_list


def phi_matrix(Rel, A_m, A2_m):
    n = len(Rel)
    M = np.zeros((n, n))
    for v in range(n):
        vm = sum((1 << u) for u in range(n) if Rel[v][u])
        o1 = set_out(vm, A_m) & ~vm
        o2 = set_out(vm, A2_m) & ~vm
        for y in range(n):
            if (o1 >> y) & 1:
                M[v, y] += 1.0
            if (o2 >> y) & 1:
                M[v, y] += 1.0
    return M


def check_f3_cert(Q, A_m, A3_m, singleton_only=True):
    """Check if Q(w) + sum_{v, X} c_{v, X} w_v f_3(X; w) <= 0 entrywise on unordered pairs i <= j."""
    n = len(A_m)
    forms = []
    if singleton_only:
        masks = [1 << j for j in range(n)]
    else:
        masks = list(range(1, (1 << n) - 1))
    for mask in masks:
        o1 = set_out(mask, A_m) & ~mask
        o3 = set_out(mask, A3_m) & ~mask
        h = [3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1) for u in range(n)]
        forms.append((mask, h))

    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    nv = n * len(forms)
    A_ub = np.zeros((len(pairs), nv))
    b_ub = np.zeros(len(pairs))
    for p_idx, (i, j) in enumerate(pairs):
        q_ij = Q[i, j] if i == j else (Q[i, j] + Q[j, i])
        b_ub[p_idx] = -q_ij
        for v in range(n):
            for f_idx, (mask, h) in enumerate(forms):
                col = v * len(forms) + f_idx
                if i == j:
                    coeff = h[i] if v == i else 0.0
                else:
                    coeff = (h[j] if v == i else 0.0) + (h[i] if v == j else 0.0)
                A_ub[p_idx, col] = coeff
    res = linprog(np.ones(nv), A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, None)] * nv, method="highs")
    if not res.success:
        return False, None
    terms = []
    for v in range(n):
        for f_idx, (mask, h) in enumerate(forms):
            val = res.x[v * len(forms) + f_idx]
            if val > 1e-7:
                X = [u for u in range(n) if (mask >> u) & 1]
                terms.append((v, X, Fraction(float(val)).limit_denominator(1000)))
    return True, terms


def analyze_defects(A, H):
    """Classify every positive pair (v, y) in symmetric Q = Phi(R) - Phi(H) and inspect
    Case 2b-i, Case 2b-ii, and mutual dist-2 collisions!"""
    n = len(A)
    A2 = rel_mul(A, A)
    A_m, A2_m = to_masks(A), to_masks(A2)
    R = left_residual(A, H)
    Q = phi_matrix(R, A_m, A2_m) - phi_matrix(H, A_m, A2_m)

    # Positive unordered pairs {i, j} in Q(w) = sum_{i<=j} c_{ij} w_i w_j
    pos_pairs = []
    for i in range(n):
        for j in range(i, n):
            c = Q[i, j] if i == j else (Q[i, j] + Q[j, i])
            if c > 0:
                pos_pairs.append((i, j, int(round(c))))

    # Classify defects in the naive charging map
    defects = {"2b-i": [], "2b-ii": [], "mut_d2": []}
    R_m = to_masks(R)
    H_m = to_masks(H)
    B1R = {(v, y) for v in range(n) for y in range(n) if ((set_out(R_m[v], A_m) & ~R_m[v]) >> y) & 1}
    B2R = {(v, y) for v in range(n) for y in range(n) if ((set_out(R_m[v], A2_m) & ~R_m[v]) >> y) & 1}
    B1H = {(v, y) for v in range(n) for y in range(n) if ((set_out(H_m[v], A_m) & ~H_m[v]) >> y) & 1}
    B2H = {(v, y) for v in range(n) for y in range(n) if ((set_out(H_m[v], A2_m) & ~H_m[v]) >> y) & 1}

    for v, y in sorted(B2R):
        if H[v][y]:  # Case 2
            # Check if (y, v) in B1H or B2H
            in_b1r = (v, y) in B1R
            in_b1h = (y, v) in B1H
            in_b2h = (y, v) in B2H
            need = 2 if in_b1r else 1
            have = (2 if in_b1h else (1 if in_b2h else 0))
            if have < need:
                # Find witnesses u with A(u, v) and not H(u, y)
                wits = [u for u in range(n) if A[u][v] and not H[u][y]]
                if in_b2h:
                    defects["2b-i"].append((v, y, wits, need - have))
                else:
                    defects["2b-ii"].append((v, y, wits, need - have))
        elif H[y][v]:  # Case 1 — check mutual dist-2 collision
            if (y, v) in B2R:
                defects["mut_d2"].append((v, y))
    return Q, pos_pairs, defects


def dissect_6v():
    print("=" * 78)
    print("PART 1: EXACT ANATOMY OF THE 6-VERTEX §7 OBSTRUCTION (H = A + 03)")
    print("=" * 78)
    rows = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    n = 6
    A = [[1 if j in rows[i] else 0 for j in range(n)] for i in range(n)]
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m, A2_m, A3_m = to_masks(A), to_masks(A2), to_masks(A3)
    H = [r[:] for r in A]
    H[0][3] = 1
    R = left_residual(A, H)

    Q, pos_pairs, defects = analyze_defects(A, H)
    print("  Row comparison:")
    for v in range(n):
        vH = [u for u in range(n) if H[v][u]]
        vR = [u for u in range(n) if R[v][u]]
        print(f"    v={v}: vH={vH}, vR={vR}")
    print("  Symmetric quadratic form Phi_w(R) - Phi_w(H) = sum_{i<=j} c_{ij} w_i w_j:")
    for i in range(n):
        for j in range(i, n):
            c = int(round(Q[i, j] if i == j else (Q[i, j] + Q[j, i])))
            if c != 0:
                print(f"    w_{i}*w_{j}: {c:+d}")
    print(f"  Positive pairs in Q: {pos_pairs}")
    print(f"  Charging defects: {defects}")

    print("\n  Singleton f_3({j}) linear forms:")
    for j in range(n):
        o1 = set_out(1 << j, A_m) & ~(1 << j)
        o3 = set_out(1 << j, A3_m) & ~(1 << j)
        terms = []
        for u in range(n):
            coeff = 3 * ((o1 >> u) & 1) - ((o3 >> u) & 1)
            if coeff != 0:
                terms.append(f"{coeff:+d}*w_{u}")
        print(f"    f_3({{{j}}}) = {' '.join(terms)}")

    ok_s, terms_s = check_f3_cert(Q, A_m, A3_m, singleton_only=True)
    print(f"\n  Singleton f_3({{j}}) entrywise cert feasible: {ok_s}")
    if ok_s:
        for v, X, coeff in terms_s:
            print(f"    + ({coeff}) * w_{v} * f_3({X})")
        # Print the exact remaining negative terms!
        rem = {}
        for i in range(n):
            for j in range(i, n):
                rem[(i, j)] = Fraction(int(round(Q[i, j] if i == j else (Q[i, j] + Q[j, i]))))
        for v, X, coeff in terms_s:
            j0 = X[0]
            o1 = set_out(1 << j0, A_m) & ~(1 << j0)
            o3 = set_out(1 << j0, A3_m) & ~(1 << j0)
            for u in range(n):
                h_u = 3 * ((o1 >> u) & 1) - ((o3 >> u) & 1)
                a, b = (v, u) if v <= u else (u, v)
                rem[(a, b)] += coeff * h_u
        print("  Exact residual Q(w) + sum c_{v,j} w_v f_3({j}):")
        for (i, j), val in sorted(rem.items()):
            if val != 0:
                print(f"    w_{i}*w_{j}: {val}")


def sweep_f3_charging():
    print("\n" + "=" * 78)
    print("PART 2: SWEEP ACROSS 150+ GIRTH>3 DIGRAPHS (n = 5, 6, 7, 8)")
    print("=" * 78)
    rng = random.Random(20270109)

    for n, target_graphs in [(5, 40), (6, 50), (7, 45), (8, 25)]:
        t0 = time.time()
        g_tested = 0
        max_H_total = 0
        max_H_already_nonpos = 0
        max_H_singleton_ok = 0
        max_H_allset_ok = 0
        max_H_allset_fail = 0
        max_H_actual_f3_viol = 0
        gmin_actual_f3_viol = 0
        defect_counts = {"2b-i": 0, "2b-ii": 0, "mut_d2": 0}
        fail_examples = []

        for _ in range(target_graphs * 15):
            if g_tested >= target_graphs:
                break
            A = random_c3_free_refl(n, rng.uniform(0.55, 1.0), rng)
            exts, max_exts = enumerate_maximal_HHA_extensions(A, max_exts=300)
            if exts is None or not max_exts:
                continue
            A2 = rel_mul(A, A)
            A3 = rel_mul(A2, A)
            A_m, A2_m, A3_m = to_masks(A), to_masks(A2), to_masks(A3)

            # Check if f_3(X; w) >= 0 (all X) is even feasible for w > 0!
            rows = []
            for mask in range(1, (1 << n) - 1):
                o1 = set_out(mask, A_m) & ~mask
                o3 = set_out(mask, A3_m) & ~mask
                rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
            F3_neg = np.array(rows)
            res_feas = linprog(
                np.zeros(n), A_ub=F3_neg, b_ub=np.zeros(len(rows)),
                A_eq=np.ones((1, n)), b_eq=np.array([float(n)]),
                bounds=[(0.02, float(n))] * n, method="highs"
            )
            f3_feasible = res_feas.success

            g_tested += 1
            ext_mats = [phi_matrix(H0, A_m, A2_m) for H0 in exts]

            for H in max_exts[:8]:  # sample up to 8 maximal HHA-free extensions per graph
                max_H_total += 1
                Q, pos_pairs, defs = analyze_defects(A, H)
                for k in defect_counts:
                    if defs[k]:
                        defect_counts[k] += 1
                if not pos_pairs:
                    max_H_already_nonpos += 1
                    max_H_singleton_ok += 1
                    max_H_allset_ok += 1
                    continue

                ok_s, _ = check_f3_cert(Q, A_m, A3_m, singleton_only=True)
                if ok_s:
                    max_H_singleton_ok += 1
                    max_H_allset_ok += 1
                    continue

                ok_a, _ = check_f3_cert(Q, A_m, A3_m, singleton_only=False)
                if ok_a:
                    max_H_allset_ok += 1
                    continue

                max_H_allset_fail += 1
                # When entrywise cert fails, check if f_3>=0 cone even has a positive w with w^T Q w > 0!
                if f3_feasible:
                    best_val = -1e9
                    best_x = None
                    for restart in range(4):
                        x0 = res_feas.x if restart == 0 else np.clip(res_feas.x + rng.uniform(-0.3, 0.3) * np.random.RandomState(restart + g_tested).randn(n), 0.05, float(n))
                        res = minimize(
                            lambda x: -float(x @ Q @ x),
                            x0,
                            jac=lambda x: -((Q + Q.T) @ x),
                            bounds=[(0.02, float(n))] * n,
                            constraints=[
                                {"type": "ineq", "fun": lambda x: -(F3_neg @ x)},
                                {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
                            ],
                            method="SLSQP",
                            options={"maxiter": 60, "ftol": 1e-9},
                        )
                        if res.success and np.all(F3_neg @ res.x <= 1e-6):
                            v_q = float(res.x @ Q @ res.x)
                            if v_q > best_val:
                                best_val = v_q
                                best_x = res.x
                    if best_val > 1e-4:
                        max_H_actual_f3_viol += 1
                        # Check if H is a global minimizer at best_x!
                        val_H = float(best_x @ phi_matrix(H, A_m, A2_m) @ best_x)
                        min_all = min(float(best_x @ M @ best_x) for M in ext_mats)
                        is_gmin = (val_H <= min_all + 1e-4)
                        if is_gmin:
                            gmin_actual_f3_viol += 1
                        if len(fail_examples) < 2:
                            fail_examples.append((best_val, is_gmin, val_H, min_all, defs, pos_pairs, A, H, best_x))
                elif len(fail_examples) < 1:
                    fail_examples.append(("f3_infeasible_graph", False, 0, 0, defs, pos_pairs, A, H, None))

        print(
            f"  n={n} ({time.time()-t0:.1f}s): graphs={g_tested}, maxH={max_H_total} | "
            f"already<=0: {max_H_already_nonpos}, singleton_cert_OK: {max_H_singleton_ok}, "
            f"allset_cert_OK: {max_H_allset_ok}, allset_cert_FAIL: {max_H_allset_fail} | "
            f"actual_f3>=0_viol(any maxH): {max_H_actual_f3_viol}, (gmin): {gmin_actual_f3_viol}"
        )
        print(f"       defect prevalence in maxH: 2b-i={defect_counts['2b-i']}, 2b-ii={defect_counts['2b-ii']}, mut_d2={defect_counts['mut_d2']}")
        for idx, ex in enumerate(fail_examples):
            val, is_gm, vH, mAll, defs, pp, A0, H0, bx = ex
            print(f"       Example fail #{idx}: max_Q_on_f3={val}, is_gmin={is_gm} (vH={vH:.3f}, minAll={mAll:.3f}), pos_pairs={pp}, defs={defs}")


if __name__ == "__main__":
    dissect_6v()
    sweep_f3_charging()
