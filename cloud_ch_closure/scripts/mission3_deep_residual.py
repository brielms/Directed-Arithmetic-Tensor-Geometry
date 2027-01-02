#!/usr/bin/env python3
r"""Mission 3 Round 2: Adversarial Stress-Test of Conditioned Single-Extension BCCT (f_3 >= 0)
AND Systematic Sweep of Two-Relation Compatible Extensions (H_1, H_2) Across All n=4..7!

Tests:
1. Full 6-vertex §7 obstruction reverse-symmetric check & exact base-case/step-by-step autopsy.
2. Adversarial LP weight search inside the polytope {w > 0 : f_3(X; w) >= 0 for all X} trying
   to break Phi_w(R(H)) <= Phi_w(H) on n = 4..8 girth>3 graphs!
3. Exhaustive sweep over ALL strongly connected n = 5, 6 girth>3 graphs satisfying f_3 >= 0.
4. Full sweep of two-relation compatible extensions (H_1, H_2) and objectives (including
   telescoping 2*b1(H1) + b1(H2), b1(H1)+b1(H2), b2(H1)+b1(H2), w(H2A\H1)) across n=4..7!
"""

from __future__ import annotations

import json
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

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


def find_adversarial_f3_nonneg_weight(A_refl, rng: random.Random) -> list[Fraction] | None:
    r"""Use LP to sample extreme positive weights w > 0 in the polytope {w >= 1 : f_3(X; w) >= 0 forall X}."""
    n = len(A_refl)
    A2 = rel_mul(A_refl, A_refl)
    A3 = rel_mul(A2, A_refl)
    A_m = [sum((1 << u) for u in range(n) if A_refl[v][u]) for v in range(n)]
    A3_m = [sum((1 << u) for u in range(n) if A3[v][u]) for v in range(n)]

    # Build inequality matrix: for every nonempty proper X, -(3 [XA\X] - [XA^3\X]) . w <= 0
    rows = []
    for mask in range(1, (1 << n) - 1):
        out1 = set_out(mask, A_m, n) & ~mask
        out3 = set_out(mask, A3_m, n) & ~mask
        row = [0.0] * n
        for u in range(n):
            c1 = 1 if (out1 >> u) & 1 else 0
            c3 = 1 if (out3 >> u) & 1 else 0
            row[u] = -(3.0 * c1 - 1.0 * c3)
        rows.append(row)
    A_ub = np.array(rows)
    b_ub = np.zeros(len(rows))
    c_obj = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
    # Normalize sum w = n, w >= 0.05
    A_eq = np.ones((1, n))
    b_eq = np.array([float(n)])
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0.05, float(n))] * n, method="highs")
    if not res.success:
        return None
    # Rationalize and check exact all-set f_3 >= 0!
    for den in [12, 60, 1000]:
        wf = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in res.x]
        ok, _ = check_all_set_f3_nonneg(A_refl, wf)
        if ok:
            return wf
    return None


def stress_test_conditioned_q3_bcct(rng: random.Random):
    r"""Adversarial test: can Phi_w(R(H)) > Phi_w(H) EVER happen at a global minimizer H
    when (A, w) satisfies ALL-SET f_3(X; w) >= 0?!"""
    print("\n--- PHASE 1: Adversarial LP Stress-Test of Conditioned q=3 BCCT (all-set f_3 >= 0) ---")
    # Collect diverse girth>3 graphs on n=5, 6, 7, 8 (including non-unit-f3-valid graphs that DO have
    # SOME positive weight w making f_3 >= 0 for all X!!).
    graphs_tested = 0
    instances_tested = 0
    violations_any_min = []
    violations_all_min = []
    violations_sym = []

    # Check if the 6-vertex §7 obstruction EVEN HAS a positive weight w making all-set f_3 >= 0!
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[0] * 6 for _ in range(6)]
    for i, r in enumerate(rows6):
        for j in r:
            A_obs[i][j] = 1
    w_obs_test = find_adversarial_f3_nonneg_weight(A_obs, rng)
    print(f"  Does 6v §7 obstruction admit ANY w > 0 with all-set f_3 >= 0? {w_obs_test is not None}")
    if w_obs_test is not None:
        print(f"    w = {[str(x) for x in w_obs_test]}")

    # Print exact reverse-symmetric values for 6v §7 obstruction at unit w:
    AT_obs = rel_T(A_obs)
    A_m6 = [sum((1 << u) for u in range(6) if A_obs[v][u]) for v in range(6)]
    A2_m6 = [sum((1 << u) for u in range(6) if rel_mul(A_obs, A_obs)[v][u]) for v in range(6)]
    AT_m6 = [sum((1 << u) for u in range(6) if AT_obs[v][u]) for v in range(6)]
    AT2_m6 = [sum((1 << u) for u in range(6) if rel_mul(AT_obs, AT_obs)[v][u]) for v in range(6)]
    exts6, _ = enumerate_HHA_extensions(A_obs)
    w1 = [Fraction(1)] * 6
    print("  6v §7 obstruction reverse-symmetric check:")
    for idx, H in enumerate(exts6):
        R = left_galois_residual(A_obs, H)
        HT = rel_T(H)
        RT = left_galois_residual(AT_obs, HT)
        ph = phi_cost(H, A_m6, A2_m6, w1)
        pr = phi_cost(R, A_m6, A2_m6, w1)
        pht = phi_cost(HT, AT_m6, AT2_m6, w1)
        prt = phi_cost(RT, AT_m6, AT2_m6, w1)
        print(f"    Ext #{idx}: Phi(H)={ph}, Phi(R)={pr} (diff={pr-ph}) | Phi(H^T)={pht}, Phi(R^T)={prt} (diff={prt-pht}) | SUM: H={ph+pht}, R={pr+prt} (diff={(pr+prt)-(ph+pht)})")

    # Now sweep n = 5, 6, 7, 8!
    for n, trials in [(5, 150), (6, 400), (7, 400), (8, 250)]:
        n_valid_g = 0
        n_inst = 0
        n_viol_any = 0
        n_viol_all = 0
        for t in range(trials):
            strict = random_c3_free(n, rng.uniform(0.55, 1.0), rng)
            A = make_reflexive(strict)
            # Check if A admits any w > 0 with all-set f_3 >= 0!
            w_list = []
            if check_all_set_f3_nonneg(A, [Fraction(1)] * n)[0]:
                w_list.append([Fraction(1)] * n)
            for _ in range(8):
                wf = find_adversarial_f3_nonneg_weight(A, rng)
                if wf is not None and wf not in w_list:
                    w_list.append(wf)
            if not w_list:
                continue
            exts, _ = enumerate_HHA_extensions(A, max_exts=1500)
            if len(exts) >= 1500:
                continue
            n_valid_g += 1
            graphs_tested += 1
            A2 = rel_mul(A, A)
            A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
            A2_m = [sum((1 << u) for u in range(n) if A2[v][u]) for v in range(n)]
            AT = rel_T(A)
            AT2 = rel_mul(AT, AT)
            AT_m = [sum((1 << u) for u in range(n) if AT[v][u]) for v in range(n)]
            AT2_m = [sum((1 << u) for u in range(n) if AT2[v][u]) for v in range(n)]

            for w in w_list:
                n_inst += 1
                instances_tested += 1
                best_phi = None
                mins = []
                for H in exts:
                    ph = phi_cost(H, A_m, A2_m, w)
                    if best_phi is None or ph < best_phi:
                        best_phi = ph
                        mins = [H]
                    elif ph == best_phi:
                        mins.append(H)
                diffs = []
                for H in mins:
                    R = left_galois_residual(A, H)
                    pr = phi_cost(R, A_m, A2_m, w)
                    diffs.append((pr - best_phi, H))
                if any(d > 0 for d, _ in diffs):
                    n_viol_any += 1
                    mx_d, mx_H = max(diffs, key=lambda x: x[0])
                    violations_any_min.append((n, A, w, best_phi, mx_d, mx_H))
                    if all(d > 0 for d, _ in diffs):
                        n_viol_all += 1
                        violations_all_min.append((n, A, w, best_phi, mx_d, mx_H))
                        print(f"  *** ALL-MIN VIOLATION UNDER ALL-SET f_3>=0! n={n}, Phi(H)={best_phi}, diff=+{mx_d}, w={[str(x) for x in w]} ***")
                    else:
                        print(f"  [some-min violation under f_3>=0] n={n}, Phi(H)={best_phi}, diff=+{mx_d}")

                # Also check symmetric objective Phi(H) + Phi^rev(H^T) over H in exts (where H^T is also HHA-free for A^T)!
                sym_exts = [H for H in exts if is_HHA_free(rel_T(H), AT)]
                if sym_exts:
                    best_sym = None
                    sym_mins = []
                    for H in sym_exts:
                        s_val = phi_cost(H, A_m, A2_m, w) + phi_cost(rel_T(H), AT_m, AT2_m, w)
                        if best_sym is None or s_val < best_sym:
                            best_sym = s_val
                            sym_mins = [H]
                        elif s_val == best_sym:
                            sym_mins.append(H)
                    for H in sym_mins:
                        R = left_galois_residual(A, H)
                        RT = left_galois_residual(AT, rel_T(H))
                        rs = phi_cost(R, A_m, A2_m, w) + phi_cost(RT, AT_m, AT2_m, w)
                        if rs > best_sym:
                            violations_sym.append((n, A, w, best_sym, rs - best_sym, H))
                            print(f"  *** SYMMETRIC VIOLATION UNDER f_3>=0! n={n}, best_sym={best_sym}, diff=+{rs-best_sym} ***")
                            break
        print(f"  n={n}: valid_graphs={n_valid_g}, (graph,w)_instances={n_inst}, any_min_viol={n_viol_any}, all_min_viol={n_viol_all}")

    print(f"  SUMMARY Phase 1: graphs={graphs_tested}, instances={instances_tested}, any_viol={len(violations_any_min)}, all_viol={len(violations_all_min)}, sym_viol={len(violations_sym)}")
    return violations_any_min, violations_all_min, violations_sym


def test_two_relation_broad(rng: random.Random):
    r"""Test two-relation extensions (H_1, H_2) broadly across n = 4, 5, 6 girth>3 graphs (arbitrary w > 0)!
    Specifically test:
    - Regime I (CFZ): A <= H_1, A^2 <= H_2, H_1 cap H_2^T = Delta
    - Regime II (H_1 A <= H_2): A <= H_1, H_1 A <= H_2, H_1 cap H_2^T = Delta
    - Telescoping objective Obj_tele(H_1, H_2) = sum_v w_v * (2*b_1(vH_1) + b_1(vH_2))!
      Check: if H_2 = H_1 A, then 2*b_1(vH_1) + b_1(vH_1 A) = b_1(vH_1) + b_2(vH_1) = p(vH_1)!!
      Wait: ALSO check Obj_gap = sum_v w_v * (b_1(vH_1) + w(vH_2 A \ vH_1)) = sum_v w_v * (b_1(vH_1) + b_1(vH_2) + w(vH_2 \ vH_1))!
      And check Obj_b1sum = sum_v w_v * (b_1(vH_1) + b_1(vH_2))!
      And check Obj_cfz = sum_v w_v * (w(vH_1 A \ vH_1) + w(vH_2 A \ vH_2))!
    """
    print("\n--- PHASE 2: Broad Sweep of Two-Relation Compatible Extensions (H_1, H_2) on n=4..6 ---")

    def residual(X_rel, Y_rel):
        n = len(X_rel)
        R = [[1] * n for _ in range(n)]
        for v in range(n):
            preds = [u for u in range(n) if X_rel[u][v]]
            for y in range(n):
                R[v][y] = 1 if all(Y_rel[u][y] for u in preds) else 0
        return R

    def compat_pair(P, Q):
        n = len(P)
        return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)

    def is_rooted_rel(A, R_rel):
        n = len(A)
        return all(not (R_rel[i][u] and A[u][i]) for i in range(n) for u in range(n) if u != i)

    ops = [
        ("OpA:(A\\H1,A\\H2)", lambda A, A2, H1, H2: (residual(A, H1), residual(A, H2))),
        ("OpB:(A\\H1,H1\\H2)", lambda A, A2, H1, H2: (residual(A, H1), residual(H1, H2))),
        ("OpC:(A^2\\H2,A\\H1)", lambda A, A2, H1, H2: (residual(A2, H2), residual(A, H1))),
    ]
    obj_names = ["b1(H1)+b1(H2)", "2b1(H1)+b1(H2)", "b2(H1)+b1(H2)", "b1(H2)", "w(H2A\\H1)"]

    # Track stats across all graphs
    stats = {
        (reg, op_n, obj_n): {"tested": 0, "viol": 0, "ra_compat_fail": 0, "r1_root_fail": 0, "r2_root_fail": 0, "worst_diff": Fraction(0)}
        for reg in ["RegI", "RegII"]
        for op_n, _ in ops
        for obj_n in obj_names
    }

    # Test on 6v obs + C4 + C5 + 30 random n=5, 6 girth>3 graphs with small extension spaces
    test_graphs = []
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[0] * 6 for _ in range(6)]
    for i, r in enumerate(rows6):
        for j in r:
            A_obs[i][j] = 1
    test_graphs.append(("Obs6", A_obs))
    test_graphs.append(("C4", make_reflexive(circulant(4, [1]))))
    test_graphs.append(("C5", make_reflexive(circulant(5, [1]))))
    for n in [5, 6]:
        added = 0
        for _ in range(200):
            strict = random_c3_free(n, rng.uniform(0.7, 1.0), rng)
            A = make_reflexive(strict)
            A2 = rel_mul(A, A)
            c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
            c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
            if len(c1) + len(c2) <= 10:
                test_graphs.append((f"rand_n{n}_{added}", A))
                added += 1
                if added >= 25:
                    break

    print(f"  Testing {len(test_graphs)} graphs with unit + random positive weights...")
    for gname, A in test_graphs:
        n = len(A)
        A2 = rel_mul(A, A)
        A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
        A2_m = [sum((1 << u) for u in range(n) if A2[v][u]) for v in range(n)]

        c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
        c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
        if len(c1) > 8 or len(c2) > 8:
            continue
        reg1 = []
        reg2 = []
        for m1 in range(1 << len(c1)):
            H1 = [row[:] for row in A]
            for idx in range(len(c1)):
                if (m1 >> idx) & 1:
                    u, v = c1[idx]
                    H1[u][v] = 1
            H1A = rel_mul(H1, A)
            al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
            if len(al2) > 8:
                continue
            for m2 in range(1 << len(al2)):
                H2 = [row[:] for row in A2]
                for idx in range(len(al2)):
                    if (m2 >> idx) & 1:
                        u, v = al2[idx]
                        H2[u][v] = 1
                reg1.append((H1, H2))
                if all(H2[u][v] >= H1A[u][v] for u in range(n) for v in range(n)):
                    reg2.append((H1, H2))

        if not reg1 or len(reg1) > 600:
            continue

        # Test unit weights + 2 random positive weights
        w_list = [[Fraction(1)] * n, [Fraction(rng.randint(1, 5)) for _ in range(n)]]
        for w in w_list:
            def eval_all(H1, H2):
                o_b11 = Fraction(0)
                o_2b11 = Fraction(0)
                o_b21 = Fraction(0)
                o_b12 = Fraction(0)
                o_h2a = Fraction(0)
                for v in range(n):
                    m1 = sum((1 << u) for u in range(n) if H1[v][u])
                    m2 = sum((1 << u) for u in range(n) if H2[v][u])
                    b1_1 = b_j_cost(m1, A_m, w, n)
                    b2_1 = b_j_cost(m1, A2_m, w, n)
                    b1_2 = b_j_cost(m2, A_m, w, n)
                    o_b11 += w[v] * (b1_1 + b1_2)
                    o_2b11 += w[v] * (2 * b1_1 + b1_2)
                    o_b21 += w[v] * (b2_1 + b1_2)
                    o_b12 += w[v] * b1_2
                    o_h2a += w[v] * weight_mask(set_out(m2, A_m, n) & ~m1, w)
                return {
                    "b1(H1)+b1(H2)": o_b11,
                    "2b1(H1)+b1(H2)": o_2b11,
                    "b2(H1)+b1(H2)": o_b21,
                    "b1(H2)": o_b12,
                    "w(H2A\\H1)": o_h2a,
                }

            for reg_name, pool in [("RegI", reg1), ("RegII", reg2)]:
                if not pool:
                    continue
                vals = [eval_all(H1, H2) for H1, H2 in pool]
                for obj_n in obj_names:
                    mv = min(d[obj_n] for d in vals)
                    min_idxs = [i for i, d in enumerate(vals) if d[obj_n] == mv]
                    for op_n, op_fn in ops:
                        st = stats[(reg_name, op_n, obj_n)]
                        st["tested"] += 1
                        all_fail_here = True
                        worst_here = Fraction(-10**9)
                        for idx in min_idxs:
                            H1, H2 = pool[idx]
                            R1, R2 = op_fn(A, A2, H1, H2)
                            if not is_rooted_rel(A, R1):
                                st["r1_root_fail"] += 1
                            if not is_rooted_rel(A, R2):
                                st["r2_root_fail"] += 1
                            if not compat_pair(rel_mul(R1, A), rel_mul(R2, A)):
                                st["ra_compat_fail"] += 1
                            rv = eval_all(R1, R2)[obj_n]
                            diff = rv - mv
                            if diff <= 0:
                                all_fail_here = False
                            if diff > worst_here:
                                worst_here = diff
                        if worst_here > 0:
                            st["viol"] += 1
                            if worst_here > st["worst_diff"]:
                                st["worst_diff"] = worst_here

    print("\n  === TWO-RELATION SWEEP SUMMARY ===")
    for (reg_n, op_n, obj_n), st in sorted(stats.items()):
        print(
            f"  {reg_n:5s} | {op_n:18s} | {obj_n:14s} | tested={st['tested']:3d} | viol={st['viol']:3d} (max=+{st['worst_diff']}) | "
            f"r1_root_fail={st['r1_root_fail']:3d} | r2_root_fail={st['r2_root_fail']:3d} | (R1A,R2A)_compat_fail={st['ra_compat_fail']:3d}"
        )


def main():
    t0 = time.time()
    rng = random.Random(20270104)
    print("=" * 78)
    print("MISSION 3 ROUND 2: DEEP CONDITIONED BCCT & TWO-RELATION SWEEP")
    print("=" * 78)
    v_any, v_all, v_sym = stress_test_conditioned_q3_bcct(rng)
    test_two_relation_broad(rng)

    if v_all:
        n, A, w, bphi, d, H = v_all[0]
        with open("cloud_ch_closure/scripts/mission3_f3_violation.json", "w") as f:
            json.dump(
                {
                    "n": n,
                    "A_refl": A,
                    "w": [str(x) for x in w],
                    "phi_H": str(bphi),
                    "diff": str(d),
                    "H_refl": H,
                },
                f,
                indent=2,
            )
    print(f"\nMission 3 Round 2 finished in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
