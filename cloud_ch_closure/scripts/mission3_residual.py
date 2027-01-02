#!/usr/bin/env python3
r"""Mission 3 Discovery Script: Overcoming the 6-Vertex 3-Slot Residual Obstruction (§7)
& Generalized Submodular / Two-Relation Extension Charging.

Executes:
1. Exact reproduction & step-by-step BCCT induction autopsy on the 6-vertex §7 obstruction
   (reflexive rows: 012, 123, 234, 34, 45, 015).
2. Exhaustive/random sweep testing conditioned single-extension BCCT for q=3 under:
   - all-set condition f_3(X) >= 0 (for all X subseteq V), unit and arbitrary w > 0;
   - 1-parameter family p_gamma(X) = gamma*b_1(X) + b_2(X);
   - reverse-symmetric Phi(H) + Phi^rev(H^T).
3. Systematic search over compatible two-relation extension pairs (H_1, H_2) and residual
   operators (A\H_1, A\H_2, H_1\H_2, A^2\H_2) testing simultaneous rootedness + Phi(R) <= Phi(H).
"""

from __future__ import annotations

import itertools
import json
import random
import time
from fractions import Fraction


def make_reflexive(strict_adj: list[list[int]]) -> list[list[int]]:
    n = len(strict_adj)
    A = [row[:] for row in strict_adj]
    for i in range(n):
        A[i][i] = 1
    return A


def rel_mul(R1, R2):
    n = len(R1)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if R1[i][k]:
                r2k = R2[k]
                oi = out[i]
                for j in range(n):
                    if r2k[j]:
                        oi[j] = 1
    return out


def rel_T(R):
    n = len(R)
    return [[R[j][i] for j in range(n)] for i in range(n)]


def is_girth_gt_3(A_refl) -> bool:
    r"""No nontrivial closed walk of length 2 or 3."""
    n = len(A_refl)
    A2 = rel_mul(A_refl, A_refl)
    for i in range(n):
        for j in range(n):
            if i != j and A_refl[i][j] and A2[j][i]:
                return False
    return True


def is_HHA_free(H_refl, A_refl) -> bool:
    r"""No nontrivial closed H-H-A walk: (H^2 A) has no off-diag... wait:
    closed H H A walk means u ->_H v ->_H w ->_A u with not all equal!
    Since H, A are reflexive:
    - H has no 2-cycle: u != v, u ->_H v ->_H u (take w = u since u ->_A u!)
    - H^2 cap A^T = Delta: u != w, u ->_H v ->_H w and w ->_A u!
    - Also H cap A^T = Delta (subset of H^2 cap A^T since H reflexive)!
    Wait: check if u ->_H v ->_H w ->_A u with u != v = w is u ->_H v ->_A u, covered by H cap A^T = Delta.
    What if u = v != w? u ->_H w ->_A u, covered by H cap A^T = Delta.
    What if v = w != u? u ->_H v ->_A u, covered.
    What if u = w != v? u ->_H v ->_H u, i.e., H oriented (H cap H^T = Delta)!
    SO: 'no nontrivial closed H H A walk' <=> H cap H^T = Delta AND H^2 cap A^T = Delta!
    Let's verify this matches the 6-vertex §7 obstruction!
    """
    n = len(H_refl)
    # Check H oriented
    for i in range(n):
        for j in range(n):
            if i != j and H_refl[i][j] and H_refl[j][i]:
                return False
    # Check H^2 cap A^T = Delta
    H2 = rel_mul(H_refl, H_refl)
    for i in range(n):
        for j in range(n):
            if i != j and H2[i][j] and A_refl[j][i]:
                return False
    return True


def left_galois_residual(A_refl, H_refl):
    r"""R_v = cap_{u: v in uA} uH (in row format: R[v][y] = all u with A[u][v] have H[u][y])."""
    n = len(A_refl)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if A_refl[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(H_refl[u][y] for u in preds) else 0
    return R


def set_out(X_mask: int, R_masks: list[int], n: int) -> int:
    out = 0
    m = X_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        out |= R_masks[u]
        m ^= lsb
    return out


def weight_mask(mask: int, w: list[Fraction]) -> Fraction:
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        s += w[u]
        m ^= lsb
    return s


def b_j_cost(X_mask: int, A_pow_masks: list[int], w: list[Fraction], n: int) -> Fraction:
    out = set_out(X_mask, A_pow_masks, n)
    return weight_mask(out & ~X_mask, w)


def phi_cost(H_refl, A_masks, A2_masks, w: list[Fraction], gamma: Fraction = Fraction(1)) -> Fraction:
    r"""Phi_{gamma}(H) = sum_v w_v * (gamma * b_1(vH) + b_2(vH))."""
    n = len(H_refl)
    tot = Fraction(0)
    for v in range(n):
        vH = sum((1 << u) for u in range(n) if H_refl[v][u])
        b1 = b_j_cost(vH, A_masks, w, n)
        b2 = b_j_cost(vH, A2_masks, w, n)
        tot += w[v] * (gamma * b1 + b2)
    return tot


def check_all_set_f3_nonneg(A_refl, w: list[Fraction]) -> tuple[bool, tuple[int, Fraction] | None]:
    r"""Check f_3(X) = 3 b_1(X) - b_3(X) >= 0 for ALL X subseteq V."""
    n = len(A_refl)
    A2 = rel_mul(A_refl, A_refl)
    A3 = rel_mul(A2, A_refl)
    A_m = [sum((1 << u) for u in range(n) if A_refl[v][u]) for v in range(n)]
    A3_m = [sum((1 << u) for u in range(n) if A3[v][u]) for v in range(n)]
    worst = None
    for mask in range(1, (1 << n) - 1):
        b1 = b_j_cost(mask, A_m, w, n)
        b3 = b_j_cost(mask, A3_m, w, n)
        f3 = 3 * b1 - b3
        if f3 < 0:
            if worst is None or f3 < worst[1]:
                worst = (mask, f3)
    return (worst is None), worst


def enumerate_HHA_extensions(A_refl, max_exts: int = 5000):
    r"""Enumerate all HHA-free reflexive extensions H supseteq A."""
    n = len(A_refl)
    # Candidate arcs (u, v) not in A that don't violate A^T or A^2^T
    # Actually just add arcs maintaining HHA-freeness via backtracking
    missing = [(u, v) for u in range(n) for v in range(n) if u != v and not A_refl[u][v]]
    H = [row[:] for row in A_refl]
    # Pre-filter missing pairs that are individually valid
    valid_missing = []
    for u, v in missing:
        H[u][v] = 1
        if is_HHA_free(H, A_refl):
            valid_missing.append((u, v))
        H[u][v] = 0

    exts = []

    def bt(idx: int):
        if len(exts) >= max_exts:
            return
        if idx == len(valid_missing):
            exts.append([row[:] for row in H])
            return
        # Option 0: don't add
        bt(idx + 1)
        # Option 1: add (u, v) if still HHA-free
        u, v = valid_missing[idx]
        if not H[v][u]:
            H[u][v] = 1
            if is_HHA_free(H, A_refl):
                bt(idx + 1)
            H[u][v] = 0

    bt(0)
    return exts, valid_missing


def random_c3_free(n: int, p_keep: float, rng: random.Random) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    for u, v in pairs:
        if adj[v][u]:
            continue
        if any(adj[v][w] and adj[w][u] for w in range(n)):
            continue
        if rng.random() <= p_keep:
            adj[u][v] = 1
    return adj


def circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def dissect_6v_obstruction():
    r"""Exact step-by-step autopsy of the 6-vertex §7 obstruction and BCCT induction."""
    print("\n--- PHASE 1: Exact Autopsy of the 6-Vertex §7 Obstruction ---")
    rows = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    n = 6
    A = [[0] * n for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r:
            A[i][j] = 1
    assert is_girth_gt_3(A), "6v obs not girth > 3"
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
    A2_m = [sum((1 << u) for u in range(n) if A2[v][u]) for v in range(n)]
    w = [Fraction(1)] * n

    exts, valid_missing = enumerate_HHA_extensions(A)
    print(f"  Valid individual HHA-free strict additions to A: {valid_missing}")
    print(f"  Total HHA-free extensions H supseteq A: {len(exts)}")

    for idx, H in enumerate(exts):
        added = [(u, v) for u in range(n) for v in range(n) if H[u][v] and not A[u][v]]
        R = left_galois_residual(A, H)
        RA = rel_mul(R, A)
        phi_H = phi_cost(H, A_m, A2_m, w)
        phi_R = phi_cost(R, A_m, A2_m, w)
        phi_RA = phi_cost(RA, A_m, A2_m, w)
        is_RA_HHA = is_HHA_free(RA, A)
        # Check reverse H^T on A^T!
        AT = rel_T(A)
        HT = rel_T(H)
        AT_m = [sum((1 << u) for u in range(n) if AT[v][u]) for v in range(n)]
        AT2 = rel_mul(AT, AT)
        AT2_m = [sum((1 << u) for u in range(n) if AT2[v][u]) for v in range(n)]
        RT = left_galois_residual(AT, HT)
        phi_HT = phi_cost(HT, AT_m, AT2_m, w)
        phi_RT = phi_cost(RT, AT_m, AT2_m, w)
        print(f"  Ext #{idx} (added={added}): Phi(H)={phi_H}, Phi(R)={phi_R}, Phi(RA)={phi_RA}, RA_HHA={is_RA_HHA} | rev: Phi(H^T)={phi_HT}, Phi(R^T)={phi_RT}")
        # Print row-by-row b1, b2 of H and R
        for v in range(n):
            vH = sum((1 << u) for u in range(n) if H[v][u])
            vR = sum((1 << u) for u in range(n) if R[v][u])
            pH = b_j_cost(vH, A_m, w, n) + b_j_cost(vH, A2_m, w, n)
            pR = b_j_cost(vR, A_m, w, n) + b_j_cost(vR, A2_m, w, n)
            print(f"    v={v}: vH={[u for u in range(n) if H[v][u]]} (p={pH}), vR={[u for u in range(n) if R[v][u]]} (p={pR})")

    # Check ALL subsets f_3(X) on 6v obs
    ok_f3, worst = check_all_set_f3_nonneg(A, w)
    print(f"  All-set f_3(X) >= 0 at unit w: {ok_f3}, worst=(mask={bin(worst[0])}, f3={worst[1]})")

    # Check p_gamma for various gamma!
    H_min = exts[1]  # A + 03
    R_min = left_galois_residual(A, H_min)
    print("  1-parameter p_gamma = gamma*b1 + b2 on H = A + 03:")
    for num, den in [(1, 4), (1, 2), (1, 1), (3, 2), (2, 1), (3, 1), (5, 1)]:
        gam = Fraction(num, den)
        pH = phi_cost(H_min, A_m, A2_m, w, gam)
        pR = phi_cost(R_min, A_m, A2_m, w, gam)
        # Also check if H_min is still the global minimizer for this gamma!
        pA = phi_cost(A, A_m, A2_m, w, gam)
        print(f"    gamma={str(gam):4s}: Phi(A)={pA}, Phi(H)={pH}, Phi(R(H))={pR}, diff(R-H)={pR - pH}")

    # Autopsy of BCCT base case on H = A + 03 (which IS MAXIMAL HHA-free!):
    # In q=2, every missing pair (v, y) in H forces y ->_H v (tournament!).
    # Here, inspect ALL unordered pairs {v, y} missing in H = A + 03, and why they are blocked!
    print("  Maximal-extension missing-pair obstruction on H = A + 03:")
    for u in range(n):
        for v in range(u + 1, n):
            if not H_min[u][v] and not H_min[v][u]:
                # Find why u->v and v->u are blocked
                H_uv = [row[:] for row in H_min]; H_uv[u][v] = 1
                H_vu = [row[:] for row in H_min]; H_vu[v][u] = 1
                print(f"    unoriented pair {{{u},{v}}}: add {u}->{v} HHA-free={is_HHA_free(H_uv, A)}, add {v}->{u} HHA-free={is_HHA_free(H_vu, A)}")
    return A


def test_conditioned_q3_bcct(rng: random.Random):
    r"""Phase 2: Test Phi(R) <= Phi(H) when all-set f_3(X) >= 0 holds (unit & arbitrary w > 0)!"""
    print("\n--- PHASE 2: Conditioned Single-Extension BCCT under All-Set f_3(X) >= 0 ---")
    # Build candidate girth->3 graphs that satisfy f_3(X) >= 0 for ALL X!
    # E.g. C_4, C_5, Circ_7(1,2), N_2=Circ_8(1,3), C_4[T_2], plus random girth->3 graphs on n=4..8!
    candidates = [
        ("C4", make_reflexive(circulant(4, [1]))),
        ("C5", make_reflexive(circulant(5, [1]))),
        ("Circ7(1,2)", make_reflexive(circulant(7, [1, 2]))),
        ("N2=Circ8(1,3)", make_reflexive(circulant(8, [1, 3]))),
    ]
    # Also find random n=6, 7, 8 girth->3 graphs satisfying f_3(X) >= 0 at unit weights OR non-unit weights!
    for n, trials in [(5, 100), (6, 400), (7, 500), (8, 300)]:
        found = 0
        for t in range(trials):
            strict = random_c3_free(n, rng.uniform(0.75, 1.0), rng)
            A = make_reflexive(strict)
            w = [Fraction(1)] * n
            ok, _ = check_all_set_f3_nonneg(A, w)
            if ok:
                candidates.append((f"rand_f3ok_n{n}_{found}", A))
                found += 1
                if found >= 15:
                    break
        print(f"  Collected {found} random unit-weight f_3>=0 girth>3 graphs at n={n}")

    # Now for each candidate, check global minimizers H (at unit w AND perturbed w preserving f_3 >= 0)!
    violations = []
    tested_instances = 0
    for name, A in candidates:
        n = len(A)
        A2 = rel_mul(A, A)
        A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
        A2_m = [sum((1 << u) for u in range(n) if A2[v][u]) for v in range(n)]

        exts, valid_m = enumerate_HHA_extensions(A, max_exts=2000)
        if len(exts) >= 2000:
            # Skip full enumeration if too huge; use greedy local minimizers instead
            continue

        # Test unit weights + 5 random positive weights that STILL satisfy all-set f_3 >= 0
        weight_list = [[Fraction(1)] * n]
        for _ in range(25):
            w_cand = [Fraction(rng.randint(1, 7)) for _ in range(n)]
            ok_w, _ = check_all_set_f3_nonneg(A, w_cand)
            if ok_w:
                weight_list.append(w_cand)
                if len(weight_list) >= 6:
                    break

        for w_idx, w in enumerate(weight_list):
            tested_instances += 1
            best_phi = None
            mins = []
            for H in exts:
                ph = phi_cost(H, A_m, A2_m, w)
                if best_phi is None or ph < best_phi:
                    best_phi = ph
                    mins = [H]
                elif ph == best_phi:
                    mins.append(H)
            # Check ALL global minimizers H: does EVERY minimizer satisfy Phi(R) <= Phi(H)? Does AT LEAST ONE?
            any_ok = False
            all_ok = True
            worst_diff = Fraction(0)
            worst_H = None
            for H in mins:
                R = left_galois_residual(A, H)
                pr = phi_cost(R, A_m, A2_m, w)
                if pr <= best_phi:
                    any_ok = True
                else:
                    all_ok = False
                    if pr - best_phi > worst_diff:
                        worst_diff = pr - best_phi
                        worst_H = H
            if not all_ok:
                violations.append((name, n, [str(x) for x in w], best_phi, best_phi + worst_diff, any_ok, A, worst_H))
                print(f"  *** VIOLATION UNDER ALL-SET f_3>=0! {name} (w={[int(x) for x in w]}): Phi(H)={best_phi} < Phi(R)={best_phi + worst_diff}, any_min_ok={any_ok} ***")
                if len(violations) >= 10:
                    break
        if len(violations) >= 10:
            break

    print(f"  Total (graph, f_3>=0 weight) instances exhaustively tested: {tested_instances}, violations: {len(violations)}")
    return violations


def test_two_relation_extensions(A_obs, rng: random.Random):
    r"""Phase 3: Test compatible two-relation extension pairs (H_1, H_2) on the 6-vertex §7 obstruction
    and on small girth->3 digraphs!
    Check:
      - Regime I (CFZ): A <= H_1, A^2 <= H_2, H_1 cap H_2^T = Delta
      - Regime II (H_1 A <= H_2): A <= H_1, A^2 <= H_2, H_1 A <= H_2, H_1 cap H_2^T = Delta
      - Regime III (H_1^2 <= H_2): A <= H_1, H_1^2 <= H_2, H_1 cap H_2^T = Delta
    And test residuals:
      - R1 = A \ H_1, R2 = A \ H_2, R12 = H_1 \ H_2, R21 = A^2 \ H_2
    First check algebraic properties: rootedness & admissibility closure (is (R1 A, R2 A) or similar still in regime?).
    """
    print("\n--- PHASE 3: Compatible Two-Relation Extensions (H_1, H_2) on 6v Obstruction & Small Hosts ---")
    n = len(A_obs)
    A = A_obs
    A2 = rel_mul(A, A)
    A_m = [sum((1 << u) for u in range(n) if A[v][u]) for v in range(n)]
    A2_m = [sum((1 << u) for u in range(n) if A2[v][u]) for v in range(n)]
    w = [Fraction(1)] * n

    def is_rooted_rel(R_rel):
        r"""i not in (R_i \ {i}) A for all i."""
        for i in range(n):
            for u in range(n):
                if u != i and R_rel[i][u] and A[u][i]:
                    return False
        return True

    # Test Regime I: A <= H_1, A^2 <= H_2, H_1 cap H_2^T = Delta!
    # Wait: in Regime I, what are the exact valid pairs (H_1, H_2) on A_obs?
    # Note: H_1 must avoid (A^2)^T, and H_2 must avoid A^T, and H_1 cap H_2^T = Delta!
    cand_h1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
    cand_h2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
    print(f"  6v obs: |cand_h1|={len(cand_h1)} ({cand_h1}), |cand_h2|={len(cand_h2)} ({cand_h2})")

    # Enumerate ALL valid Regime I pairs (H_1, H_2) on 6v obs!
    valid_pairs = []
    for m1 in range(1 << len(cand_h1)):
        H1 = [row[:] for row in A]
        for idx in range(len(cand_h1)):
            if (m1 >> idx) & 1:
                u, v = cand_h1[idx]
                H1[u][v] = 1
        # Allowed h2 additions must not conflict with H1^T
        allowed_h2 = [(u, v) for (u, v) in cand_h2 if not H1[v][u]]
        for m2 in range(1 << len(allowed_h2)):
            H2 = [row[:] for row in A2]
            for idx in range(len(allowed_h2)):
                if (m2 >> idx) & 1:
                    u, v = allowed_h2[idx]
                    H2[u][v] = 1
            valid_pairs.append((H1, H2))

    print(f"  6v obs: Total Regime I compatible pairs (H_1, H_2) = {len(valid_pairs)}")

    # Check which pairs satisfy Regime II (H1 A <= H2) and Regime III (H1^2 <= H2)
    reg2_pairs = []
    reg3_pairs = []
    for H1, H2 in valid_pairs:
        H1A = rel_mul(H1, A)
        if all(H2[u][v] >= H1A[u][v] for u in range(n) for v in range(n)):
            reg2_pairs.append((H1, H2))
            H1_2 = rel_mul(H1, H1)
            if all(H2[u][v] >= H1_2[u][v] for u in range(n) for v in range(n)):
                reg3_pairs.append((H1, H2))
    print(f"  6v obs: Regime II (H1 A <= H2) = {len(reg2_pairs)}, Regime III (H1^2 <= H2) = {len(reg3_pairs)}")

    # Helper to compute residual R(X, Y): R_v = cap_{u: v in u X} u Y
    def residual(X_rel, Y_rel):
        R = [[1] * n for _ in range(n)]
        for v in range(n):
            preds = [u for u in range(n) if X_rel[u][v]]
            for y in range(n):
                R[v][y] = 1 if all(Y_rel[u][y] for u in preds) else 0
        return R

    # Test natural residual maps (H1, H2) -> (R1, R2) and objectives Psi(H1, H2)!
    # Candidate objectives:
    #   Obj 1: sum_v w_v * (b_1(vH1) + b_1(vH2))   [where b_1(X) = w(XA \ X)]
    #   Obj 2: sum_v w_v * (w(vH1 A \ vH1) + w(vH2 A \ vH2))  [same as Obj 1]
    #   Obj 3: sum_v w_v * (w(vH1 A \ vH2) + w(vH2 A \ vH2))
    #   Obj 4: sum_v w_v * (w(vH1 B \ vH1)) where B = A^2 => b_2(vH1)
    #   Obj 5: sum_v w_v * (w(vH2 A \ vH1)) = w(vH2 A) - w(vH1)
    #   Obj 6: CFZ asymmetric energy: sum_v w_v * (w(vH1 A \ vH1) + w(vH1 A^2 \ vH2))
    def eval_objs(H1, H2):
        o1 = Fraction(0)  # b_1(H1) + b_1(H2)
        o2 = Fraction(0)  # b_2(H1) + b_1(H2)
        o3 = Fraction(0)  # b_1(H1) + b_2(H1) (depends only on H1)
        o4 = Fraction(0)  # b_1(H2)
        o5 = Fraction(0)  # w(vH2 A \ vH1)
        o6 = Fraction(0)  # w(vH1 A \ vH1) + w(vH2 A \ vH2) + w(vH2 \ vH1)
        for v in range(n):
            m1 = sum((1 << u) for u in range(n) if H1[v][u])
            m2 = sum((1 << u) for u in range(n) if H2[v][u])
            b1_1 = b_j_cost(m1, A_m, w, n)
            b2_1 = b_j_cost(m1, A2_m, w, n)
            b1_2 = b_j_cost(m2, A_m, w, n)
            o1 += w[v] * (b1_1 + b1_2)
            o2 += w[v] * (b2_1 + b1_2)
            o3 += w[v] * (b1_1 + b2_1)
            o4 += w[v] * b1_2
            o5 += w[v] * weight_mask(set_out(m2, A_m, n) & ~m1, w)
            o6 += w[v] * (b1_1 + b1_2 + weight_mask(m2 & ~m1, w))
        return {"b1(H1)+b1(H2)": o1, "b2(H1)+b1(H2)": o2, "b1(H2)": o4, "w(H2A\\H1)": o5, "b1+b1+gap": o6}

    # Natural residual operators mapping (H1, H2) -> (R1, R2):
    # Op A: R1 = A \ H1, R2 = A \ H2   (Check compatibility: R1 A <= H1, R2 A <= H2; is R1 A cap (R2 A)^T = Delta?!)
    #   WAIT: Check if (R1 A, R2 A) is ALWAYS compatible when (H1, H2) is compatible!
    #   If (u, v) in R1 A and (v, u) in R2 A:
    #     u ->_R1 x ->_A v and v ->_R2 y ->_A u.
    #     Wait: y ->_A u and u ->_R1 x => y ->_H1 x!
    #     And x ->_A v and v ->_R2 y => x ->_H2 y!
    #     Since H1 cap H2^T = Delta, this forces x = y!!
    #     Then x ->_A v and v ->_R2 x => wait: does v ->_R2 x and x ->_A u... wait: y = x, so x ->_A v AND x ->_A u (no contradiction unless u=v!).
    #     WAIT A SECOND! Check that! If x = y, then x ->_A v and x ->_A u, which does NOT force u = v!
    #   What about Op B: R1 = A^2 \ H2, R2 = A \ H1 (SWAPPED!)?
    #     Check compatibility of (R1 A, R2 A^2) or (R1 A, R2 A):
    #     Let's TEST directly across ALL pairs!
    ops = [
        ("OpA: (A\\H1, A\\H2)", lambda H1, H2: (residual(A, H1), residual(A, H2))),
        ("OpB: (A\\H1, H1\\H2)", lambda H1, H2: (residual(A, H1), residual(H1, H2))),
        ("OpC: (A^2\\H2, A\\H1)", lambda H1, H2: (residual(A2, H2), residual(A, H1))),
        ("OpD: (H1\\H2, A\\H2)", lambda H1, H2: (residual(H1, H2), residual(A, H2))),
        ("OpE: (H2\\H2, A\\H2)", lambda H1, H2: (residual(H2, H2), residual(A, H2))),
    ]

    for reg_name, pool in [("Regime I (CFZ)", valid_pairs), ("Regime II (H1 A <= H2)", reg2_pairs), ("Regime III (H1^2 <= H2)", reg3_pairs)]:
        print(f"\n  === Testing {reg_name} ({len(pool)} pairs) on 6v obs ===")
        for op_name, op_fn in ops:
            # Check rootedness of R1 and R2, and whether (R1 A, R2 A) stays compatible!
            r1_rooted = all(is_rooted_rel(op_fn(H1, H2)[0]) for H1, H2 in pool)
            r2_rooted = all(is_rooted_rel(op_fn(H1, H2)[1]) for H1, H2 in pool)
            # Check compatibility of (R1, R2) and (R1 A, R2 A) and (R1 A, R2 A^2)
            def compat_pair(P, Q):
                return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)
            r_compat = all(compat_pair(*op_fn(H1, H2)) for H1, H2 in pool)
            ra_compat = all(compat_pair(rel_mul(op_fn(H1, H2)[0], A), rel_mul(op_fn(H1, H2)[1], A)) for H1, H2 in pool)
            print(f"    {op_name:22s}: R1_root={r1_rooted}, R2_root={r2_rooted}, (R1,R2)_compat={r_compat}, (R1A,R2A)_compat={ra_compat}")
            # For each objective, check at ALL global minimizers (H1, H2) in pool!
            obj_vals = [eval_objs(H1, H2) for H1, H2 in pool]
            for obj_name in obj_vals[0].keys():
                min_v = min(d[obj_name] for d in obj_vals)
                mins_idx = [idx for idx, d in enumerate(obj_vals) if d[obj_name] == min_v]
                diffs = []
                for idx in mins_idx:
                    H1, H2 = pool[idx]
                    R1, R2 = op_fn(H1, H2)
                    r_val = eval_objs(R1, R2)[obj_name]
                    diffs.append(r_val - min_v)
                max_diff = max(diffs)
                min_diff = min(diffs)
                status = "PASS (<=0)" if max_diff <= 0 else f"FAIL (+{max_diff})"
                if max_diff <= 0 or obj_name in ("b1(H1)+b1(H2)", "b1(H2)", "w(H2A\\H1)"):
                    print(f"      obj={obj_name:14s}: min={min_v}, #mins={len(mins_idx)}, R-H in [{min_diff}, {max_diff}] -> {status}")


def main():
    t0 = time.time()
    rng = random.Random(20270101)
    print("=" * 78)
    print("MISSION 3: 6-VERTEX 3-SLOT RESIDUAL OBSTRUCTION & GENERALIZED CHARGING")
    print("=" * 78)
    A_obs = dissect_6v_obstruction()
    violations = test_conditioned_q3_bcct(rng)
    test_two_relation_extensions(A_obs, rng)
    print(f"\nMission 3 Phase 1-3 complete in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
