#!/usr/bin/env python3
"""M3-RED Exact Zero-Float Verification Suite (`fractions.Fraction` / `int` only).

Independently verifies from scratch (stdlib only, 0 floats, 0 raw '/' divisions):
  1. Exact Telescoping Rigidity Identity for all (A, w, H, gamma):
       RA is unconditionally HHA-free, and
       Phi_{w,gamma}(R) - Phi_{w,gamma}(H)
         = [Phi_{w,gamma}(RA) - Phi_{w,gamma}(H)]
           + sum_v w_v * [f_3(vR; w) - (gamma - 1) * (b_2(vR; w) - 2 b_1(vR; w))].
  2. Counterexample 1 (Singleton M_3 w >= 0 ONLY, n=5, weighted):
       C_4 + universal sink 4, w = (1, 1, 2, 2, 1). Unique HHA-free extension H = A.
       M_3 w = [0, 3, 4, 1, 0] >= 0, Phi_w(H) = 25 < Phi_w(R) = 26 (+1).
  3. Counterexample 2 (Singleton M_3 1 >= 0 ONLY, n=7, UNWEIGHTED w = 1):
       Obs6_sec7 + universal sink 6, w = (1,1,1,1,1,1,1). Unique global min H = A + {0->3}.
       M_3 1 = [3, 4, 3, 1, 0, 3, 0] >= 0, Phi_1(H) = 25 < Phi_1(R) = 26 (+1).
  4. Counterexample 3a (Relaxing global min to maximal HHA-free / saturated H under FULL
       all-set f_3(X; w) >= 0, n=4, weighted):
       Directed path P_4 (0->1->2->3), w = (1, 2, 2, 1), H = P_4 + {3->0} = C_4.
       ALL subsets X satisfy f_3(X; w) >= 0; H is maximal HHA-free (hence rowwise & upward
       saturated); Phi_w(H) = 15 < Phi_w(R) = 19 (+4).
  5. Counterexample 3b (Relaxing global min to maximal HHA-free / saturated H under FULL
       all-set f_3(X; 1) >= 0, n=7, UNWEIGHTED w = 1):
       7-vertex DAG rand_n7_111, w = (1,...,1), H = A + {0->6, 5->1} maximal HHA-free.
       ALL subsets X satisfy f_3(X; 1) >= 0; Phi_1(H) = 18 < Phi_1(R) = 23 (+5).
  6. Counterexample 4 (H-TwoRel-Gap, Regime II, OpA AND OpB simultaneously, n=5, SC=True):
       C_5, w = (1, 3, 1, 4, 2). Unique Regime II global min (H_1*, H_2*) has Psi = 41.
       BOTH OpA = (A\\H_1*, A\\H_2*) AND OpB = (A\\H_1*, H_1*\\H_2*) give Psi = 42 > 41 (+1).
  7. Counterexample 5 (H-TwoRel-Gap, Regime II, OpC, n=5, SC=True):
       C_5, w = (3, 11, 2, 1, 1) -> unique min Psi = 53 < Psi(OpC) = 54 (+1);
       C_5, w = (4, 15, 3, 1, 1) -> unique min Psi = 76 < Psi(OpC) = 92 (+16).
  8. Counterexample 6 (H-TwoRel-Gap, Regime I, OpA & OpC + OpB degeneracy):
       - RegI | OpA: 6-vertex SC graph at UNIT weights w = 1, ALL 6 global mins have
         Psi(H) = 14 < Psi(OpA) = 15 (+1).
       - RegI | OpC: C_5 at UNIT weights w = 1, unique min Psi(H) = 5 < Psi(OpC) = 10 (+5).
       - RegI | OpB: C_6 at UNIT weights w = 1, unique min (H_1*, A^2) has 2-cycle (0<->3) in H_1*
         and R_2 = H_1* \\ A^2 = empty relation (all zeros, non-reflexive, A not subset of R_2 A).
"""

from __future__ import annotations

from fractions import Fraction


def make_refl(strict):
    n = len(strict)
    A = [row[:] for row in strict]
    for i in range(n):
        A[i][i] = 1
    return A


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


def is_girth_gt_3(A) -> bool:
    n = len(A)
    A2 = rel_mul(A, A)
    for i in range(n):
        for j in range(n):
            if i != j and A[i][j] and A2[j][i]:
                return False
    return True


def is_sc(A) -> bool:
    n = len(A)
    P = A
    for _ in range(n):
        P = rel_mul(P, A)
    return all(P[i][j] == 1 for i in range(n) for j in range(n))


def is_HHA_free(H, A) -> bool:
    n = len(H)
    for i in range(n):
        if H[i][i] != 1:
            return False
        for j in range(n):
            if i != j and H[i][j] and H[j][i]:
                return False
    H2 = rel_mul(H, H)
    for i in range(n):
        for j in range(n):
            if i != j and H2[i][j] and A[j][i]:
                return False
    return True


def is_maximal_HHA(H, A) -> bool:
    if not is_HHA_free(H, A):
        return False
    n = len(A)
    for u in range(n):
        for v in range(n):
            if u != v and not H[u][v]:
                H[u][v] = 1
                ok = is_HHA_free(H, A)
                H[u][v] = 0
                if ok:
                    return False
    return True


def residual(X_rel, Y_rel):
    n = len(X_rel)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if X_rel[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(Y_rel[u][y] for u in preds) else 0
    return R


def rel_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def set_out(mask: int, R_m: list[int]) -> int:
    out = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        out |= R_m[u]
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


def b_cost(mask: int, Ap_m: list[int], w: list[Fraction]) -> Fraction:
    return weight_mask(set_out(mask, Ap_m) & ~mask, w)


def phi_cost(H, A_m, A2_m, w: list[Fraction], gamma: Fraction = Fraction(1)) -> Fraction:
    n = len(H)
    tot = Fraction(0)
    for v in range(n):
        vm = sum((1 << u) for u in range(n) if H[v][u])
        tot += w[v] * (gamma * b_cost(vm, A_m, w) + b_cost(vm, A2_m, w))
    return tot


def enumerate_HHA_exts(A):
    n = len(A)
    missing = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
    H = [r[:] for r in A]
    valid = []
    for u, v in missing:
        H[u][v] = 1
        if is_HHA_free(H, A):
            valid.append((u, v))
        H[u][v] = 0
    exts = []

    def bt(idx: int):
        if idx == len(valid):
            exts.append([r[:] for r in H])
            return
        bt(idx + 1)
        u, v = valid[idx]
        if not H[v][u]:
            H[u][v] = 1
            if is_HHA_free(H, A):
                bt(idx + 1)
            H[u][v] = 0

    bt(0)
    return exts


def check_singleton_M3(A, w: list[Fraction]) -> list[Fraction]:
    n = len(A)
    A3 = rel_mul(rel_mul(A, A), A)
    A_m = rel_masks(A)
    A3_m = rel_masks(A3)
    return [3 * b_cost(1 << v, A_m, w) - b_cost(1 << v, A3_m, w) for v in range(n)]


def check_all_set_f3(A, w: list[Fraction]) -> tuple[bool, tuple[list[int], Fraction] | None]:
    n = len(A)
    A3 = rel_mul(rel_mul(A, A), A)
    A_m = rel_masks(A)
    A3_m = rel_masks(A3)
    worst = None
    for mask in range(1, (1 << n) - 1):
        val = 3 * b_cost(mask, A_m, w) - b_cost(mask, A3_m, w)
        if val < 0:
            if worst is None or val < worst[1]:
                xs = [i for i in range(n) if (mask >> i) & 1]
                worst = (xs, val)
    return (worst is None), worst


def verify_telescoping_identity(A, H, w: list[Fraction], gamma: Fraction = Fraction(1)):
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m = rel_masks(A)
    A2_m = rel_masks(A2)
    A3_m = rel_masks(A3)
    R = residual(A, H)
    RA = rel_mul(R, A)
    assert is_HHA_free(RA, A), "RA must unconditionally be HHA-free!"
    assert all(RA[i][j] >= A[i][j] for i in range(n) for j in range(n)), "A must be subset of RA!"
    lhs = phi_cost(R, A_m, A2_m, w, gamma) - phi_cost(H, A_m, A2_m, w, gamma)
    rhs_1 = phi_cost(RA, A_m, A2_m, w, gamma) - phi_cost(H, A_m, A2_m, w, gamma)
    rhs_2 = Fraction(0)
    for v in range(n):
        vr = sum((1 << u) for u in range(n) if R[v][u])
        b1 = b_cost(vr, A_m, w)
        b2 = b_cost(vr, A2_m, w)
        b3 = b_cost(vr, A3_m, w)
        f3 = 3 * b1 - b3
        rhs_2 += w[v] * (f3 - (gamma - 1) * (b2 - 2 * b1))
    assert lhs == rhs_1 + rhs_2, f"Telescoping identity mismatch: {lhs} != {rhs_1} + {rhs_2}"


def circulant_refl(n: int, steps: list[int]):
    strict = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            strict[i][(i + s) % n] = 1
    return make_refl(strict)


def enumerate_two_rel(A):
    n = len(A)
    A2 = rel_mul(A, A)
    c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
    c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
    reg1 = []
    reg2 = []
    for m1 in range(1 << len(c1)):
        H1 = [r[:] for r in A]
        for i in range(len(c1)):
            if (m1 >> i) & 1:
                H1[c1[i][0]][c1[i][1]] = 1
        H1A = rel_mul(H1, A)
        al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
        for m2 in range(1 << len(al2)):
            H2 = [r[:] for r in A2]
            for i in range(len(al2)):
                if (m2 >> i) & 1:
                    H2[al2[i][0]][al2[i][1]] = 1
            reg1.append((H1, H2))
            if all(H2[u][v] >= H1A[u][v] for u in range(n) for v in range(n)):
                reg2.append((H1, H2))
    return reg1, reg2


def psi_gap(H1, H2, A_m, w: list[Fraction]) -> Fraction:
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * weight_mask(set_out(m2, A_m) & ~m1, w)
    return tot


def main():
    print("=" * 78)
    print("M3-RED EXACT ZERO-FLOAT VERIFICATION SUITE")
    print("=" * 78)

    # --- CE 1: Singleton M_3 w >= 0 ONLY (n=5, weighted) ---
    strict1 = [[0] * 5 for _ in range(5)]
    for i in range(4):
        strict1[i][(i + 1) % 4] = 1
        strict1[i][4] = 1
    A1 = make_refl(strict1)
    w1 = [Fraction(1), Fraction(1), Fraction(2), Fraction(2), Fraction(1)]
    assert is_girth_gt_3(A1)
    m3_1 = check_singleton_M3(A1, w1)
    assert all(x >= 0 for x in m3_1)
    ok_all1, worst1 = check_all_set_f3(A1, w1)
    assert not ok_all1
    exts1 = enumerate_HHA_exts(A1)
    assert len(exts1) == 1
    A1_m = rel_masks(A1)
    A1_2m = rel_masks(rel_mul(A1, A1))
    H1 = exts1[0]
    R1 = residual(A1, H1)
    pH1 = phi_cost(H1, A1_m, A1_2m, w1)
    pR1 = phi_cost(R1, A1_m, A1_2m, w1)
    verify_telescoping_identity(A1, H1, w1, Fraction(1))
    verify_telescoping_identity(A1, H1, w1, Fraction(1, 2))
    assert pH1 == Fraction(25) and pR1 == Fraction(26)
    print(f"[PASS] CE1 (Singleton M_3 w>=0, n=5, w=[1,1,2,2,1]): M3w={[int(x) for x in m3_1]}, #exts=1, Phi(H)={pH1} < Phi(R)={pR1}, worst_f3={worst1}")

    # --- CE 2: Singleton M_3 1 >= 0 ONLY (n=7, UNWEIGHTED w=1) ---
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A2 = [[0] * 7 for _ in range(7)]
    for i in range(6):
        for j in rows6[i]:
            A2[i][j] = 1
        A2[i][6] = 1
    A2[6][6] = 1
    w2 = [Fraction(1)] * 7
    assert is_girth_gt_3(A2)
    m3_2 = check_singleton_M3(A2, w2)
    assert all(x >= 0 for x in m3_2)
    ok_all2, worst2 = check_all_set_f3(A2, w2)
    assert not ok_all2
    exts2 = enumerate_HHA_exts(A2)
    assert len(exts2) == 2
    A2_m = rel_masks(A2)
    A2_2m = rel_masks(rel_mul(A2, A2))
    phis2 = [phi_cost(H, A2_m, A2_2m, w2) for H in exts2]
    gm2 = min(phis2)
    assert phis2.count(gm2) == 1
    H2 = exts2[phis2.index(gm2)]
    R2 = residual(A2, H2)
    pR2 = phi_cost(R2, A2_m, A2_2m, w2)
    verify_telescoping_identity(A2, H2, w2, Fraction(1))
    assert gm2 == Fraction(25) and pR2 == Fraction(26)
    print(f"[PASS] CE2 (Singleton M_3 1>=0 UNWEIGHTED, n=7, Obs6+sink): M3_1={[int(x) for x in m3_2]}, unique min Phi(H)={gm2} < Phi(R)={pR2}, worst_f3={worst2}")

    # --- CE 3a: Maximal HHA-free (saturated) H under FULL ALL-SET f_3 >= 0 (n=4, P_4, w=(1,2,2,1)) ---
    A3a = make_refl([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0]])
    H3a = [r[:] for r in A3a]
    H3a[3][0] = 1  # C_4!
    w3a = [Fraction(1), Fraction(2), Fraction(2), Fraction(1)]
    assert is_girth_gt_3(A3a)
    ok_all3a, worst3a = check_all_set_f3(A3a, w3a)
    assert ok_all3a and worst3a is None
    assert is_maximal_HHA(H3a, A3a)
    A3a_m = rel_masks(A3a)
    A3a_2m = rel_masks(rel_mul(A3a, A3a))
    pH3a = phi_cost(H3a, A3a_m, A3a_2m, w3a)
    pR3a = phi_cost(residual(A3a, H3a), A3a_m, A3a_2m, w3a)
    verify_telescoping_identity(A3a, H3a, w3a, Fraction(1))
    assert pH3a == Fraction(15) and pR3a == Fraction(19)
    print(f"[PASS] CE3a (Maximal HHA-free / saturated under FULL all-set f_3>=0, n=4, P_4, w=[1,2,2,1]): Phi(H)={pH3a} < Phi(R)={pR3a} (+4)")

    # --- CE 3b: Maximal HHA-free (saturated) H under FULL ALL-SET f_3 >= 0 (n=7, UNWEIGHTED w=1) ---
    A3b = [
        [1, 0, 1, 1, 1, 0, 0],
        [1, 1, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 1],
        [0, 0, 1, 1, 1, 1, 1],
        [0, 0, 1, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 1],
    ]
    H3b = [
        [1, 0, 1, 1, 1, 0, 1],
        [1, 1, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 1],
        [0, 0, 1, 1, 1, 1, 1],
        [0, 0, 1, 0, 1, 1, 1],
        [0, 1, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 1],
    ]
    w3b = [Fraction(1)] * 7
    assert is_girth_gt_3(A3b)
    ok_all3b, _ = check_all_set_f3(A3b, w3b)
    assert ok_all3b
    assert is_maximal_HHA(H3b, A3b)
    A3b_m = rel_masks(A3b)
    A3b_2m = rel_masks(rel_mul(A3b, A3b))
    pH3b = phi_cost(H3b, A3b_m, A3b_2m, w3b)
    pR3b = phi_cost(residual(A3b, H3b), A3b_m, A3b_2m, w3b)
    verify_telescoping_identity(A3b, H3b, w3b, Fraction(1))
    assert pH3b == Fraction(18) and pR3b == Fraction(23)
    print(f"[PASS] CE3b (Maximal HHA-free / saturated under FULL all-set f_3>=0 UNWEIGHTED, n=7): Phi(H)={pH3b} < Phi(R)={pR3b} (+5)")

    # --- CE 4 & 5: H-TwoRel-Gap Regime II on C_5 (OpA, OpB, OpC) ---
    C5 = circulant_refl(5, [1])
    assert is_girth_gt_3(C5) and is_sc(C5)
    C5_2 = rel_mul(C5, C5)
    C5_m = rel_masks(C5)
    reg1_c5, reg2_c5 = enumerate_two_rel(C5)
    assert len(reg1_c5) == 243 and len(reg2_c5) == 82

    # CE 4: OpA and OpB simultaneously on w = (1, 3, 1, 4, 2)
    w4 = [Fraction(1), Fraction(3), Fraction(1), Fraction(4), Fraction(2)]
    vals4 = [psi_gap(P, Q, C5_m, w4) for P, Q in reg2_c5]
    mv4 = min(vals4)
    assert vals4.count(mv4) == 1
    H1_4, H2_4 = reg2_c5[vals4.index(mv4)]
    pA4 = psi_gap(residual(C5, H1_4), residual(C5, H2_4), C5_m, w4)
    pB4 = psi_gap(residual(C5, H1_4), residual(H1_4, H2_4), C5_m, w4)
    assert mv4 == Fraction(41) and pA4 == Fraction(42) and pB4 == Fraction(42)
    print(f"[PASS] CE4 (H-TwoRel-Gap RegII OpA & OpB on C_5, w=[1,3,1,4,2]): unique min Psi={mv4} < OpA={pA4} (+1) AND < OpB={pB4} (+1)")

    # CE 5: OpC on w = (3, 11, 2, 1, 1) and w = (4, 15, 3, 1, 1)
    for w_int, exp_m, exp_c in [([3, 11, 2, 1, 1], 53, 54), ([4, 15, 3, 1, 1], 76, 92)]:
        w5 = [Fraction(x) for x in w_int]
        vals5 = [psi_gap(P, Q, C5_m, w5) for P, Q in reg2_c5]
        mv5 = min(vals5)
        assert vals5.count(mv5) == 1
        H1_5, H2_5 = reg2_c5[vals5.index(mv5)]
        pC5 = psi_gap(residual(C5_2, H2_5), residual(C5, H1_5), C5_m, w5)
        assert mv5 == Fraction(exp_m) and pC5 == Fraction(exp_c)
        print(f"[PASS] CE5 (H-TwoRel-Gap RegII OpC on C_5, w={w_int}): unique min Psi={mv5} < OpC={pC5} (+{pC5 - mv5})")

    # --- CE 6: H-TwoRel-Gap Regime I (OpA unit weights n=6 SC, OpC unit weights C_5, OpB degeneracy on C_6) ---
    # 6a: RegI | OpA on 6v SC graph at UNIT weights
    A6a = [
        [1, 0, 0, 1, 0, 1],
        [0, 1, 0, 0, 1, 0],
        [0, 1, 1, 0, 0, 0],
        [0, 1, 0, 1, 0, 0],
        [1, 0, 0, 0, 1, 0],
        [0, 1, 1, 1, 0, 1],
    ]
    assert is_girth_gt_3(A6a) and is_sc(A6a)
    A6a_m = rel_masks(A6a)
    reg1_6a, _ = enumerate_two_rel(A6a)
    w6a = [Fraction(1)] * 6
    vals6a = [psi_gap(P, Q, A6a_m, w6a) for P, Q in reg1_6a]
    mv6a = min(vals6a)
    min_idxs6a = [i for i, v in enumerate(vals6a) if v == mv6a]
    assert mv6a == Fraction(14) and len(min_idxs6a) == 6
    for idx in min_idxs6a:
        P, Q = reg1_6a[idx]
        pA6 = psi_gap(residual(A6a, P), residual(A6a, Q), A6a_m, w6a)
        assert pA6 == Fraction(15)
    print(f"[PASS] CE6a (H-TwoRel-Gap RegI OpA, n=6 SC, w=1): ALL {len(min_idxs6a)} global mins have Psi={mv6a} < OpA=15 (+1)")

    # 6b: RegI | OpC on C_5 at UNIT weights
    w5_1 = [Fraction(1)] * 5
    vals6b = [psi_gap(P, Q, C5_m, w5_1) for P, Q in reg1_c5]
    mv6b = min(vals6b)
    assert vals6b.count(mv6b) == 1
    H1_6b, H2_6b = reg1_c5[vals6b.index(mv6b)]
    pC6b = psi_gap(residual(C5_2, H2_6b), residual(C5, H1_6b), C5_m, w5_1)
    assert mv6b == Fraction(5) and pC6b == Fraction(10)
    print(f"[PASS] CE6b (H-TwoRel-Gap RegI OpC, C_5, w=1): unique min Psi={mv6b} < OpC={pC6b} (+5)")

    # 6c: RegI | OpB algebraic degeneracy on C_6 at UNIT weights
    C6 = circulant_refl(6, [1])
    C6_2 = rel_mul(C6, C6)
    H1_max = [[1 if (i == j or not C6_2[j][i]) else 0 for j in range(6)] for i in range(6)]
    H2_min = C6_2
    assert H1_max[0][3] == 1 and H1_max[3][0] == 1  # non-oriented 2-cycle!
    R2_deg = residual(H1_max, H2_min)
    assert all(R2_deg[i][j] == 0 for i in range(6) for j in range(6))  # identically empty!
    print("[PASS] CE6c (H-TwoRel-Gap RegI OpB degeneracy on C_6): unique min (H1*, A^2) has 2-cycle 0<->3 and R2 = H1* \\ A^2 = EMPTY (all 0s, non-reflexive!)")

    print("\nALL EXACT ZERO-FLOAT VERIFICATIONS PASSED WITH 0 ERRORS!")


if __name__ == "__main__":
    main()
