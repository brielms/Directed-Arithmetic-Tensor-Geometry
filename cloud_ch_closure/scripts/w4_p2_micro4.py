#!/usr/bin/env python3
"""5-second microscope #4:
1. Exact exhaustive search for shift-invariant NON-PROJECTED 2-layer compatible (At, Bt) on C_4 x {0, 1}
   dominating M_3(w) = 2 w_{i+1} - w_{i+2} - w_{i+3} for all w >= 0!
2. Test our new Bi-Weighted Multi-Step Asymmetric BCCT theorem (independent p, w and m=3 steps T_1, T_2, T_3)
   on random compatible pairs (A1, A2) and locally saturated extensions.
3. Verify the Oriented Reverse-Covering / Forced -2 Lemma and check CE5 under A_asym <= B1 <= B2.
"""

from fractions import Fraction
import random


# =========================================================================
# 1. EXACT EXHAUSTIVE SEARCH: NON-PROJECTED 2-LAYER SHIFT-INVARIANT LIFT ON C_4
# =========================================================================
def test_exact_2layer_c4():
    print("=== 1. EXHAUSTIVE CHECK: SHIFT-INVARIANT NON-PROJECTED 2-LAYER CFZ LIFT ON C_4 ===")
    # On Z_4 x {0, 1}, shift-invariant (At, Bt) has 2x2x4 entries.
    # Diagonal entries (0,0,0) and (1,1,0) are fixed to 1 in both At and Bt.
    # Let's check with alpha = (1, r) for ANY r > 0!
    # Necessary condition on row a=0 AND row a=1:
    #   c(a, 1) > 0  =>  M[a][0][1] > 0 OR M[a][1][1] > 0!
    # Since M[a][b][k] = At[a][b][k] + Bt[a][b][k] - Ct[a][b][k] <= 1, and M[a][b][k] == 1 iff At==1 and Bt==1!
    # So for row 0: MUST have (At[0][0][1]=Bt[0][0][1]=1) OR (At[0][1][1]=Bt[0][1][1]=1)!
    # And for row 1: MUST have (At[1][0][1]=Bt[1][0][1]=1) OR (At[1][1][1]=Bt[1][1][1]=1)!
    # Moreover, each such (a, b, 1) in At cap Bt IMMEDIATELY forces the reverse (b, a, 3) to have At=0, Bt=0!
    # Let's enumerate ALL shift-invariant compatible pairs satisfying these 2 necessary conditions!
    pairs = [
        ((0, 0, 1), (0, 0, 3)),  # 0
        ((1, 1, 1), (1, 1, 3)),  # 1
        ((0, 1, 1), (1, 0, 3)),  # 2
        ((1, 0, 1), (0, 1, 3)),  # 3
        ((0, 1, 0), (1, 0, 0)),  # 4
        ((0, 1, 2), (1, 0, 2)),  # 5
    ]
    self_dual = [(0, 0, 2), (1, 1, 2)]
    # Valid states (Ap, Bp, Aq, Bq) with not(Ap & Bq) and not(Aq & Bp): 9 states!
    # Index 0..8: note (1, 1, 0, 0) is the ONLY state with Ap=Bp=1!
    pair_states = [
        (ap, bp, aq, bq)
        for ap in (0, 1) for bp in (0, 1) for aq in (0, 1) for bq in (0, 1)
        if not (ap and bq) and not (aq and bp)
    ]
    sd_states = [(0, 0), (1, 0), (0, 1)]  # 3 states

    # For row 0: either pair 0 has (1,1,0,0) OR pair 2 has (1,1,0,0)
    # For row 1: either pair 1 has (1,1,0,0) OR pair 3 has (1,1,0,0)
    # Wait: by symmetry of swapping layers 0 <-> 1, we have ONLY 3 orbit cases for which of {0,2}x{1,3} are (1,1,0,0):
    # Actually let's just filter the first 4 pairs:
    first4 = []
    for s0 in pair_states:
        for s1 in pair_states:
            for s2 in pair_states:
                for s3 in pair_states:
                    row0_ok = (s0[0] == 1 and s0[1] == 1) or (s2[0] == 1 and s2[1] == 1)
                    row1_ok = (s1[0] == 1 and s1[1] == 1) or (s3[0] == 1 and s3[1] == 1)
                    if row0_ok and row1_ok:
                        first4.append((s0, s1, s2, s3))
    print(f"First-4 valid combos: {len(first4)} (out of {9**4})")
    # Total combos = len(first4) * 9 * 9 * 3 * 3 = len(first4) * 729.
    # Let's see how big len(first4) is: 17 * 17 = 289! 289 * 729 = 210,681 -> runs in ~1.5 seconds in Python with bitmasks!

    # Encode 2x2x4 relation as 4 bitmasks (a*2 + b) -> 4-bit mask over Z_4!
    # Wait: even faster, precompute composition on 4-bit masks!
    # Mul(m1, m2) for 4-bit masks on Z_4:
    mul4 = [[0] * 16 for _ in range(16)]
    for m1 in range(16):
        for m2 in range(16):
            r = 0
            for d1 in range(4):
                if (m1 >> d1) & 1:
                    r |= ((m2 << d1) | (m2 >> (4 - d1))) & 15
            mul4[m1][m2] = r

    # Precompute bit contributions of each pair_state for pairs 0..5 and self_dual 0..1
    # Layout: A = [A00, A01, A10, A11], B = [B00, B01, B10, B11]
    def make_ab_tuple(s0, s1, s2, s3, s4, s5, sd0, sd1):
        # base diagonal: A00=1, A11=1, B00=1, B11=1
        a00 = 1 | (s0[0] << 1) | (sd0[0] << 2) | (s0[2] << 3)
        b00 = 1 | (s0[1] << 1) | (sd0[1] << 2) | (s0[3] << 3)
        a11 = 1 | (s1[0] << 1) | (sd1[0] << 2) | (s1[2] << 3)
        b11 = 1 | (s1[1] << 1) | (sd1[1] << 2) | (s1[3] << 3)
        a01 = s4[0] | (s2[0] << 1) | (s5[0] << 2) | (s3[2] << 3)
        b01 = s4[1] | (s2[1] << 1) | (s5[1] << 2) | (s3[3] << 3)
        a10 = s4[2] | (s3[0] << 1) | (s5[2] << 2) | (s2[2] << 3)
        b10 = s4[3] | (s3[1] << 1) | (s5[3] << 2) | (s2[3] << 3)
        return a00, a01, a10, a11, b00, b01, b10, b11

    hits = []
    # Also track ANY hit for z in (0, 1) (not just z = 1/2!)
    # Wait: for M_3 (z = 1/2), condition is: exists r > 0 with:
    #   c(a, 0) >= 0, c(a, 1) > 0, c(a, 1) + 2*c(a, 2) >= 0, c(a, 1) + 2*c(a, 3) >= 0 for a = 0, 1!
    # More generally, for ANY z in (0, 1): c(a, 0) >= 0, c(a, 1) > 0, c(a, 1) + c(a, 2) + c(a, 3) >= 0
    # (Wait: at z, 1 - z > 0 and z > 0, sum is 1, so c(a, 2) >= -(1-z)*g, c(a, 3) >= -z*g => c(a,2)+c(a,3) >= -g >= -c(a,1)
    #  AND c(a, 1) + c(a, 2) > 0 AND c(a, 1) + c(a, 3) > 0!).
    # Let's check the STRICTLY WEAKER condition: exists r > 0 AND gamma_0, gamma_1 > 0 AND z in (0, 1) dominating c4Payoff(z)!
    # For fixed r, row a dominates c4Payoff(z) iff c(a,0)>=0, c(a,1)>0, c(a,2)>-(1-z)c(a,1) and c(a,3)>-z c(a,1) (weak >=)!
    # Eliminating gamma_a > 0: c(a,0)>=0, c(a,1)>0, (1-z)*c(a,1) + c(a,2) >= 0, z*c(a,1) + c(a,3) >= 0!
    # Even simpler: first check z = 1/2 (M_3) exhaustively across ALL 210,681 cases!
    checked = 0
    hits_any_z = []
    for (s0, s1, s2, s3) in first4:
        for s4 in pair_states:
            for s5 in pair_states:
                for sd0 in sd_states:
                    for sd1 in sd_states:
                        checked += 1
                        a00, a01, a10, a11, b00, b01, b10, b11 = make_ab_tuple(s0, s1, s2, s3, s4, s5, sd0, sd1)
                        # C = A*B | B*A
                        c00 = mul4[a00][b00] | mul4[a01][b10] | mul4[b00][a00] | mul4[b01][a10]
                        c01 = mul4[a00][b01] | mul4[a01][b11] | mul4[b00][a01] | mul4[b01][a11]
                        c10 = mul4[a10][b00] | mul4[a11][b10] | mul4[b10][a00] | mul4[b11][a10]
                        c11 = mul4[a10][b01] | mul4[a11][b11] | mul4[b10][a01] | mul4[b11][a11]
                        # M[a][b][k] for k=0,1,2,3 (excluding a==b and k==0)
                        # Quick check: M[0][0][1] + r*M[0][1][1] > 0 AND M[1][0][1] + r*M[1][1][1] > 0
                        m00_1 = ((a00 >> 1) & 1) + ((b00 >> 1) & 1) - ((c00 >> 1) & 1)
                        m01_1 = ((a01 >> 1) & 1) + ((b01 >> 1) & 1) - ((c01 >> 1) & 1)
                        if m00_1 <= 0 and m01_1 <= 0:
                            continue
                        m10_1 = ((a10 >> 1) & 1) + ((b10 >> 1) & 1) - ((c10 >> 1) & 1)
                        m11_1 = ((a11 >> 1) & 1) + ((b11 >> 1) & 1) - ((c11 >> 1) & 1)
                        if m10_1 <= 0 and m11_1 <= 0:
                            continue
                        # Remaining entries
                        m00_0 = 0
                        m01_0 = (a01 & 1) + (b01 & 1) - (c01 & 1)
                        m10_0 = (a10 & 1) + (b10 & 1) - (c10 & 1)
                        m11_0 = 0
                        if m01_0 < 0 or m10_0 < 0:
                            continue  # since r > 0, c(0,0) = r*m01_0 >= 0 and c(1,0) = m10_0 >= 0!
                        m00_2 = ((a00 >> 2) & 1) + ((b00 >> 2) & 1) - ((c00 >> 2) & 1)
                        m01_2 = ((a01 >> 2) & 1) + ((b01 >> 2) & 1) - ((c01 >> 2) & 1)
                        m10_2 = ((a10 >> 2) & 1) + ((b10 >> 2) & 1) - ((c10 >> 2) & 1)
                        m11_2 = ((a11 >> 2) & 1) + ((b11 >> 2) & 1) - ((c11 >> 2) & 1)
                        m00_3 = ((a00 >> 3) & 1) + ((b00 >> 3) & 1) - ((c00 >> 3) & 1)
                        m01_3 = ((a01 >> 3) & 1) + ((b01 >> 3) & 1) - ((c01 >> 3) & 1)
                        m10_3 = ((a10 >> 3) & 1) + ((b10 >> 3) & 1) - ((c10 >> 3) & 1)
                        m11_3 = ((a11 >> 3) & 1) + ((b11 >> 3) & 1) - ((c11 >> 3) & 1)
                        # Check z = 1/2 (M_3): exists r > 0 satisfying 6 linear inequalities
                        cons = [
                            (m00_1, m01_1, True),
                            (m10_1, m11_1, True),
                            (m00_1 + 2 * m00_2, m01_1 + 2 * m01_2, False),
                            (m00_1 + 2 * m00_3, m01_1 + 2 * m01_3, False),
                            (m10_1 + 2 * m10_2, m11_1 + 2 * m11_2, False),
                            (m10_1 + 2 * m10_3, m11_1 + 2 * m11_3, False),
                        ]
                        lo_num, lo_den, slo = 0, 1, True
                        hi_num, hi_den, shi = 10**6, 1, False
                        ok = True
                        for A0, B0, strict in cons:
                            if B0 == 0:
                                if (strict and A0 <= 0) or (not strict and A0 < 0):
                                    ok = False
                                    break
                            elif B0 > 0:
                                # r >= -A0 / B0 (or >)
                                # compare -A0/B0 with lo_num/lo_den
                                lhs = -A0 * lo_den
                                rhs = lo_num * B0
                                if lhs > rhs or (lhs == rhs and strict):
                                    lo_num, lo_den, slo = -A0, B0, strict
                            else:
                                # r <= A0 / (-B0) (or <)
                                nb = -B0
                                lhs = A0 * hi_den
                                rhs = hi_num * nb
                                if lhs < rhs or (lhs == rhs and strict):
                                    hi_num, hi_den, shi = A0, nb, strict
                        if ok:
                            lhs = lo_num * hi_den
                            rhs = hi_num * lo_den
                            if lhs < rhs or (lhs == rhs and not slo and not shi):
                                hits.append((a00, a01, a10, a11, b00, b01, b10, b11, Fraction(lo_num, lo_den), Fraction(hi_num, hi_den)))
                        # Also check ANY z in (0, 1): exists r > 0 with c(a,1)+c(a,2)+c(a,3) >= 0 and c(a,1)+c(a,2)>0 and c(a,1)+c(a,3)>0
                        cons_z = [
                            (m00_1, m01_1, True),
                            (m10_1, m11_1, True),
                            (m00_1 + m00_2 + m00_3, m01_1 + m01_2 + m01_3, False),
                            (m10_1 + m10_2 + m10_3, m11_1 + m11_2 + m11_3, False),
                            (m00_1 + m00_2, m01_1 + m01_2, True),
                            (m00_1 + m00_3, m01_1 + m01_3, True),
                            (m10_1 + m10_2, m11_1 + m11_2, True),
                            (m10_1 + m10_3, m11_1 + m11_3, True),
                        ]
                        lo_n, lo_d, sl = 0, 1, True
                        hi_n, hi_d, sh = 10**6, 1, False
                        okz = True
                        for A0, B0, strict in cons_z:
                            if B0 == 0:
                                if (strict and A0 <= 0) or (not strict and A0 < 0):
                                    okz = False
                                    break
                            elif B0 > 0:
                                if -A0 * lo_d > lo_n * B0 or (-A0 * lo_d == lo_n * B0 and strict):
                                    lo_n, lo_d, sl = -A0, B0, strict
                            else:
                                nb = -B0
                                if A0 * hi_d < hi_n * nb or (A0 * hi_d == hi_n * nb and strict):
                                    hi_n, hi_d, sh = A0, nb, strict
                        if okz and (lo_n * hi_d < hi_n * lo_d or (lo_n * hi_d == hi_n * lo_d and not sl and not sh)):
                            hits_any_z.append((a00, a01, a10, a11, b00, b01, b10, b11))

    print(f"EXHAUSTIVELY checked ALL {checked} shift-invariant compatible 2-layer pairs on C_4 x {{0, 1}}:")
    print(f"  Hits for M_3 (z = 1/2):     {len(hits)}")
    print(f"  Hits for ANY z in (0, 1):   {len(hits_any_z)}")
    for h in hits[:3]:
        print("  SAMPLE M_3 HIT:", h)
    for h in hits_any_z[:3]:
        print("  SAMPLE ANY-z HIT:", h)


# =========================================================================
# 2. VERIFY BI-WEIGHTED MULTI-STEP ASYMMETRIC BCCT (INDEPENDENT p, w & m=3)
# =========================================================================
def test_biweighted_multistep_bcct():
    print("\n=== 2. VERIFY BI-WEIGHTED MULTI-STEP ASYMMETRIC BCCT (INDEPENDENT p, w; m = 3) ===")
    rng = random.Random(202705)
    tests = 0
    for trial in range(40):
        n = 5
        # Build random compatible pair (A1, A2) with A1 <= A2 (so S0 = A1 <= A2 holds!)
        A1 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                c = rng.randrange(3)
                if c == 1:
                    A1[i][j] = 1
                elif c == 2:
                    A1[j][i] = 1
        # A2 >= A1 compatible with A1 (i.e. not A1[v][u])
        A2 = [r[:] for r in A1]
        for i in range(n):
            for j in range(n):
                if i != j and not A1[j][i] and rng.randrange(2) == 0:
                    A2[i][j] = 1
        # Pick 3 arbitrary reflexive subrelations T1, T2, T3 <= A2 (not even nested!)
        Ts = []
        for _ in range(3):
            T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(n):
                    if i != j and A2[i][j] and rng.randrange(2) == 0:
                        T[i][j] = 1
            Ts.append(T)
        # Random independent p >= 0, w >= 0 (including some zeros!), lambdas summing to 1
        p = [Fraction(rng.randint(0, 5)) for _ in range(n)]
        w = [Fraction(rng.randint(0, 5)) for _ in range(n)]
        raw_l = [rng.randint(1, 5) for _ in range(3)]
        sl = sum(raw_l)
        lams = [Fraction(x, sl) for x in raw_l]

        def row_set(F, v):
            return {y for y in range(n) if F[v][y]}

        def b_rel(T, wt, X):
            out = set(X)
            for x in X:
                for y in range(n):
                    if T[x][y]:
                        out.add(y)
            return sum((wt[y] for y in out if y not in X), Fraction(0))

        def left_res(S, H):
            R = [[0] * n for _ in range(n)]
            for v in range(n):
                for y in range(n):
                    if y == v or all(H[u][y] for u in range(n) if S[u][v]):
                        R[v][y] = 1
            return R

        # Find a locally saturated (H1, H2) in Ext(A1, A2) via rowwise descent (strictly lowering g/h)
        H1 = [r[:] for r in A1]
        H2 = [r[:] for r in A2]
        changed = True
        while changed:
            changed = False
            for v in range(n):
                r1 = row_set(H1, v)
                avail = [y for y in range(n) if y not in r1 and not H2[y][v]]
                best_r = r1
                best_v = sum((lams[k] * b_rel(Ts[k], w, r1) for k in range(3)), Fraction(0))
                for mask in range(1, 1 << len(avail)):
                    cand = r1 | {avail[i] for i in range(len(avail)) if (mask >> i) & 1}
                    val = sum((lams[k] * b_rel(Ts[k], w, cand) for k in range(3)), Fraction(0))
                    if val < best_v:
                        best_v = val
                        best_r = cand
                if best_r != r1:
                    for y in best_r:
                        H1[v][y] = 1
                    changed = True
            for v in range(n):
                r2 = row_set(H2, v)
                avail = [y for y in range(n) if y not in r2 and not H1[y][v]]
                best_r = r2
                best_v = b_rel(A1, p, r2)
                for mask in range(1, 1 << len(avail)):
                    cand = r2 | {avail[i] for i in range(len(avail)) if (mask >> i) & 1}
                    val = b_rel(A1, p, cand)
                    if val < best_v:
                        best_v = val
                        best_r = cand
                if best_r != r2:
                    for y in best_r:
                        H2[v][y] = 1
                    changed = True

        # Check Phi_{p, w}(R) <= Phi_{p, w}(H)
        R1 = left_res(A1, H1)
        R2s = [left_res(Ts[k], H2) for k in range(3)]
        phi_H = sum(
            (p[v] * sum((lams[k] * b_rel(Ts[k], w, row_set(H1, v)) for k in range(3)), Fraction(0))
             + w[v] * b_rel(A1, p, row_set(H2, v))
             for v in range(n)),
            Fraction(0),
        )
        phi_R = sum(
            (p[v] * sum((lams[k] * b_rel(Ts[k], w, row_set(R1, v)) for k in range(3)), Fraction(0))
             + w[v] * sum((lams[k] * b_rel(A1, p, row_set(R2s[k], v)) for k in range(3)), Fraction(0))
             for v in range(n)),
            Fraction(0),
        )
        assert phi_R <= phi_H, f"VIOLATION on trial {trial}: {phi_R} > {phi_H}"
        tests += 1
    print(f"  [PASS] {tests}/{tests} random non-nested m=3 Bi-Weighted Asymmetric BCCT instances satisfied Phi_R <= Phi_H!")


# =========================================================================
# 3. CHECK CE5 UNDER A_asym <= B1 <= B2
# =========================================================================
def test_ce5_asym_repair():
    print("\n=== 3. CHECK CE5 WHEN A_asym <= B1 <= B2 ===")
    CE5_A = [
        [1, 0, 1, 0, 0],
        [1, 1, 1, 0, 0],
        [0, 1, 1, 1, 1],
        [0, 1, 1, 1, 0],
        [0, 0, 0, 1, 1],
    ]
    w = [4, 5, 6, 7, 9]
    B1_edges = {(1, 0), (3, 0), (3, 1), (4, 0), (4, 1), (4, 3)} | {(0, 2), (2, 4)}
    B2_edges = B1_edges | {(0, 3), (0, 4), (1, 4)}
    n = 5
    def rel_from(es):
        return [[1 if (i == j or (i, j) in es) else 0 for j in range(n)] for i in range(n)]
    def mul(X, Y):
        return [[1 if any(X[i][j] and Y[j][k] for j in range(n)) else 0 for k in range(n)] for i in range(n)]
    def cfz(A, B):
        C = [[1 if (mul(A, B)[i][j] or mul(B, A)[i][j]) else 0 for j in range(n)] for i in range(n)]
        return [sum(w[j] * (A[i][j] + B[i][j] - C[i][j]) for j in range(n) if j != i) for i in range(n)]
    v1 = cfz(CE5_A, rel_from(B1_edges))
    v2 = cfz(CE5_A, rel_from(B2_edges))
    print("  With B1' = B1 U A_asym:")
    print(f"    cfz(B1') = {v1}")
    print(f"    cfz(B2)  = {v2}")
    print(f"    sum      = {[v1[i] + v2[i] for i in range(n)]}, min = {min(v1[i] + v2[i] for i in range(n))}")


if __name__ == "__main__":
    test_exact_2layer_c4()
    test_biweighted_multistep_bcct()
    test_ce5_asym_repair()
