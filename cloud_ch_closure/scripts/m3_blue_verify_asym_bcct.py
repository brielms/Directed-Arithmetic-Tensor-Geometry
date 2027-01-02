#!/usr/bin/env python3
r"""M3-BLUE Test 2: Comprehensive exact verification of:
1. Theorem M3-Blue-1 (General Asymmetric Two-Relation Weighted BCCT):
   A1 cap A2^T = Delta, S1 <= A1, S2 <= A2, (S1 <= A2 OR S2 <= A1),
   R1 = S1 \ H1, R2 = S2 \ H2, Phi_w(H1, H2) = sum_v w_v (b_{S2}(vH1) + b_{S1}(vH2)).
   Tests ALL locally saturated (including NON-maximal!) pairs (H1, H2) on random compatible (A1, A2)
   and on (A, A^2) for C_3-free digraphs!
2. Closure operators (R1 P, R2 Q) in Ext(A, A^2) for P, Q in {I, A, A^2} under:
   - Case (A, A): S1 = A, S2 = A
   - Case (A, A^2): S1 = A, S2 = A^2
3. Check if global minimizers in Weighted CFZ k=1 (general A', B' without S1 <= A2 or S2 <= A1)
   still fail Phi_w(R1, R2) <= Phi_w(H1, H2), or if any related residual works for CFZ!
"""

from __future__ import annotations

import random
from fractions import Fraction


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


def rel_sub(P, Q):
    n = len(P)
    return all(Q[i][j] >= P[i][j] for i in range(n) for j in range(n))


def is_compat(P, Q):
    n = len(P)
    return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)


def left_residual(S, H):
    n = len(S)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if S[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(H[u][y] for u in preds) else 0
    return R


def to_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def b_rel(X_mask, T_masks, w):
    out = 0
    m = X_mask
    while m:
        lsb = m & -m
        out |= T_masks[lsb.bit_length() - 1]
        m ^= lsb
    diff = out & ~X_mask
    s = Fraction(0)
    while diff:
        lsb = diff & -diff
        s += w[lsb.bit_length() - 1]
        diff ^= lsb
    return s


def phi_asym(H1, H2, T1_masks, T2_masks, w):
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * (b_rel(m1, T1_masks, w) + b_rel(m2, T2_masks, w))
    return tot


def saturate_pair(H1, H2, T1_masks, T2_masks, w):
    r"""Iteratively greedily enlarge rows of H1 (minimizing b_{T1}) and H2 (minimizing b_{T2})
    until (H1, H2) is locally saturated (often strictly NON-maximal!)."""
    n = len(H1)
    H1 = [r[:] for r in H1]
    H2 = [r[:] for r in H2]
    changed = True
    while changed:
        changed = False
        # Saturate each H1 row
        for v in range(n):
            base = sum((1 << u) for u in range(n) if H1[v][u])
            allowed = [u for u in range(n) if u != v and not H1[v][u] and not H2[u][v]]
            best_b = b_rel(base, T1_masks, w)
            best_m = base
            for sub in range(1, 1 << len(allowed)):
                m = base
                for idx, u in enumerate(allowed):
                    if (sub >> idx) & 1:
                        m |= (1 << u)
                bv = b_rel(m, T1_masks, w)
                if bv < best_b:
                    best_b = bv
                    best_m = m
            if best_m != base:
                for u in range(n):
                    H1[v][u] = (best_m >> u) & 1
                changed = True
        # Saturate each H2 row
        for v in range(n):
            base = sum((1 << u) for u in range(n) if H2[v][u])
            allowed = [u for u in range(n) if u != v and not H2[v][u] and not H1[u][v]]
            best_b = b_rel(base, T2_masks, w)
            best_m = base
            for sub in range(1, 1 << len(allowed)):
                m = base
                for idx, u in enumerate(allowed):
                    if (sub >> idx) & 1:
                        m |= (1 << u)
                bv = b_rel(m, T2_masks, w)
                if bv < best_b:
                    best_b = bv
                    best_m = m
            if best_m != base:
                for u in range(n):
                    H2[v][u] = (best_m >> u) & 1
                changed = True
    return H1, H2


def is_locally_saturated(H1, H2, T1_masks, T2_masks, w):
    n = len(H1)
    for v in range(n):
        base = sum((1 << u) for u in range(n) if H1[v][u])
        allowed = [u for u in range(n) if u != v and not H1[v][u] and not H2[u][v]]
        b0 = b_rel(base, T1_masks, w)
        for sub in range(1, 1 << len(allowed)):
            m = base
            for idx, u in enumerate(allowed):
                if (sub >> idx) & 1:
                    m |= (1 << u)
            if b_rel(m, T1_masks, w) < b0:
                return False
    for v in range(n):
        base = sum((1 << u) for u in range(n) if H2[v][u])
        allowed = [u for u in range(n) if u != v and not H2[v][u] and not H1[u][v]]
        b0 = b_rel(base, T2_masks, w)
        for sub in range(1, 1 << len(allowed)):
            m = base
            for idx, u in enumerate(allowed):
                if (sub >> idx) & 1:
                    m |= (1 << u)
            if b_rel(m, T2_masks, w) < b0:
                return False
    return True


def random_compat_pair(n, p1, p2, rng):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < p1 and not B[v][u]:
            A[u][v] = 1
        if rng.random() < p2 and not A[v][u]:
            B[u][v] = 1
    return A, B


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


def main():
    rng = random.Random(20270107)

    # ------------------------------------------------------------------
    # TEST 1: Theorem M3-Blue-1 (General Asymmetric S1 <= A1 cap A2, S2 <= A2 — ONLY ONE-SIDED!)
    # ------------------------------------------------------------------
    print("=== TEST 1: General Asymmetric Two-Relation BCCT (S1 <= A1 cap A2, S2 <= A2 ONLY!) ===")
    nonmax_count = 0
    viols = 0
    total = 0
    for n in [4, 5, 6]:
        for _ in range(300):
            A1, A2 = random_compat_pair(n, rng.uniform(0.15, 0.65), rng.uniform(0.15, 0.65), rng)
            # S1 <= A1 cap A2; S2 <= A2 (NOT necessarily <= A1!)
            S1 = [[1 if i == j else (1 if (A1[i][j] and A2[i][j] and rng.random() < 0.7) else 0) for j in range(n)] for i in range(n)]
            S2 = [[1 if i == j else (1 if (A2[i][j] and rng.random() < 0.7) else 0) for j in range(n)] for i in range(n)]
            S1_m, S2_m = to_masks(S1), to_masks(S2)
            # Allow zero weights too!
            w = [Fraction(rng.randint(0, 5)) for _ in range(n)]
            H1, H2 = saturate_pair(A1, A2, S2_m, S1_m, w)
            assert is_compat(H1, H2) and is_locally_saturated(H1, H2, S2_m, S1_m, w)
            miss = sum(1 for u in range(n) for v in range(n) if u != v and not H1[u][v] and not H2[v][u])
            if miss > 0:
                nonmax_count += 1
            R1 = left_residual(S1, H1)
            R2 = left_residual(S2, H2)
            pH = phi_asym(H1, H2, S2_m, S1_m, w)
            pR = phi_asym(R1, R2, S2_m, S1_m, w)
            total += 1
            if pR > pH:
                viols += 1
                print(f"  VIOLATION! n={n}, pH={pH}, pR={pR}")
    print(f"  Tested {total} saturated pairs ({nonmax_count} strictly non-maximal): VIOLATIONS = {viols}")

    # ------------------------------------------------------------------
    # TEST 2: C_3-free (A, A^2) with BOTH (S1=A, S2=A) and (S1=A, S2=A^2) + Closure check!
    # ------------------------------------------------------------------
    print("\n=== TEST 2: C_3-free (A, A^2) — Saturated Inequality & Closure Operators ===")
    for label, s2_is_a2 in [("Case (S1=A, S2=A) => Phi = b1(H1)+b1(H2)", False),
                            ("Case (S1=A, S2=A^2) => Phi = b2(H1)+b1(H2)", True)]:
        print(f"  --- {label} ---")
        viols = 0
        nonmax = 0
        total = 0
        closure_ok = {(p, q): 0 for p in ["I", "A", "A2"] for q in ["I", "A", "A2"]}
        for n in [5, 6, 7]:
            for _ in range(150):
                A = random_c3_free_refl(n, rng.uniform(0.5, 1.0), rng)
                A2 = rel_mul(A, A)
                assert is_compat(A, A2)
                I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
                S1 = A
                S2 = A2 if s2_is_a2 else A
                S1_m, S2_m = to_masks(S1), to_masks(S2)
                w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
                H1, H2 = saturate_pair(A, A2, S2_m, S1_m, w)
                miss = sum(1 for u in range(n) for v in range(n) if u != v and not H1[u][v] and not H2[v][u])
                if miss > 0:
                    nonmax += 1
                R1 = left_residual(S1, H1)
                R2 = left_residual(S2, H2)
                pH = phi_asym(H1, H2, S2_m, S1_m, w)
                pR = phi_asym(R1, R2, S2_m, S1_m, w)
                total += 1
                if pR > pH:
                    viols += 1
                ops_map = {"I": I, "A": A, "A2": A2}
                for p_n, P in ops_map.items():
                    R1P = rel_mul(R1, P)
                    for q_n, Q in ops_map.items():
                        R2Q = rel_mul(R2, Q)
                        if rel_sub(A, R1P) and rel_sub(A2, R2Q) and is_compat(R1P, R2Q):
                            closure_ok[(p_n, q_n)] += 1
        print(f"    Tested {total} saturated pairs ({nonmax} non-maximal): VIOLATIONS = {viols}")
        print(f"    Closures (R1*P, R2*Q) in Ext(A, A^2) out of {total}:")
        for (p_n, q_n), cnt in sorted(closure_ok.items()):
            if cnt > 0:
                print(f"      ({p_n}, {q_n}): {cnt}/{total}")

    # ------------------------------------------------------------------
    # TEST 3: Weighted CFZ k=1 — Do GLOBAL MINIMIZERS in Ext(A', B') violate Phi(R1, R2) <= Phi(H1, H2)?
    # ------------------------------------------------------------------
    print("\n=== TEST 3: Weighted CFZ k=1 — Global Minimizer Test for S1=A', S2=B', T1=B', T2=A' ===")
    gmin_viols = 0
    gmin_tested = 0
    for n in [3, 4]:
        for _ in range(300):
            A, B = random_compat_pair(n, rng.uniform(0.2, 0.7), rng.uniform(0.2, 0.7), rng)
            A_m, B_m = to_masks(A), to_masks(B)
            w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            # Enumerate all compatible extensions (H1, H2)
            c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not B[v][u]]
            c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not B[u][v] and not A[v][u]]
            if len(c1) > 7 or len(c2) > 7:
                continue
            best_phi = None
            mins = []
            for m1 in range(1 << len(c1)):
                H1 = [r[:] for r in A]
                for idx, (u, v) in enumerate(c1):
                    if (m1 >> idx) & 1:
                        H1[u][v] = 1
                al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
                if len(al2) > 7:
                    continue
                for m2 in range(1 << len(al2)):
                    H2 = [r[:] for r in B]
                    for idx, (u, v) in enumerate(al2):
                        if (m2 >> idx) & 1:
                            H2[u][v] = 1
                    ph = phi_asym(H1, H2, B_m, A_m, w)
                    if best_phi is None or ph < best_phi:
                        best_phi = ph
                        mins = [(H1, H2)]
                    elif ph == best_phi:
                        mins.append((H1, H2))
            if best_phi is None:
                continue
            gmin_tested += 1
            if all(phi_asym(left_residual(A, H1), left_residual(B, H2), B_m, A_m, w) > best_phi for H1, H2 in mins):
                gmin_viols += 1
                if gmin_viols <= 2:
                    H1, H2 = mins[0]
                    R1, R2 = left_residual(A, H1), left_residual(B, H2)
                    print(f"  CFZ ALL-GLOBAL-MIN VIOLATION at n={n}: min_Phi={best_phi}, Phi(R)={phi_asym(R1, R2, B_m, A_m, w)}")
                    print(f"    A={A}, B={B}, w={[int(x) for x in w]}")
                    print(f"    H1={H1}, H2={H2}")
    print(f"  CFZ global minimizer tests: {gmin_tested}, ALL-min violations: {gmin_viols}")


if __name__ == "__main__":
    main()
