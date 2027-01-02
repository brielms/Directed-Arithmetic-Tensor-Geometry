#!/usr/bin/env python3
"""5-second microscope #2:
1. Test our new Multi-Step Asymmetric Real-Weighted BCCT theorem and inspect Term 1 vs Term 2 on q=3 hosts.
2. Test whether non-projected 2-layer (At, Bt) on C_4 x {0, 1} can dominate M_3(w) = 2 w_{i+1} - w_{i+2} - w_{i+3}.
"""

from fractions import Fraction
import itertools
import random


def rel_mul(X, Y):
    n = len(X)
    return [[1 if any(X[i][j] and Y[j][k] for j in range(n)) else 0 for k in range(n)] for i in range(n)]


def is_compat(X, Y):
    n = len(X)
    for i in range(n):
        if not X[i][i] or not Y[i][i]:
            return False
        for j in range(n):
            if i != j and X[i][j] and Y[j][i]:
                return False
    return True


def left_res(S, H):
    n = len(S)
    R = [[0] * n for _ in range(n)]
    for v in range(n):
        for y in range(n):
            if y == v or all(H[u][y] for u in range(n) if S[u][v]):
                R[v][y] = 1
    return R


def b_rel(T, w, row_bits):
    n = len(T)
    out = set(row_bits)
    for x in row_bits:
        for y in range(n):
            if T[x][y]:
                out.add(y)
    return sum((w[y] for y in out if y not in row_bits), Fraction(0))


def row_set(F, v):
    return {y for y in range(len(F)) if F[v][y]}


def set_out(T, X):
    n = len(T)
    return {y for x in X for y in range(n) if T[x][y]}


def make_cycle(n):
    return [[1 if (i == j or (j - i) % n == 1) else 0 for j in range(n)] for i in range(n)]


def make_obs6():
    # C_4 blowup: C0={0,1} -> C1={2,3} -> C2={4} -> C3={5} -> C0
    n = 6
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    layers = [[0, 1], [2, 3], [4], [5]]
    for k in range(4):
        for u in layers[k]:
            for v in layers[(k + 1) % 4]:
                A[u][v] = 1
    return A


def make_g6_bip():
    # G6_bip: 6v C_3-free graph from Wave 2/3
    # Let's build a known saturated C_3-free 6v graph: 3-vertex independent sets or check certs
    # Standard G6_bip: C_4 blowup + cross arcs? Let's load G6_bip from w3_m1_blue_certs.json if present!
    import json
    with open("cloud_ch_closure/scripts/w3_m1_blue_certs.json") as f:
        certs = json.load(f)
    return certs["G6_bip_both_fail"]["A"], [Fraction(x) for x in certs["G6_bip_both_fail"]["w"]]


def test_multistep_bcct():
    print("=== 1. MULTI-STEP ASYMMETRIC BCCT ON Ext(A, A^2) ===")
    g6_A, g6_w = make_g6_bip()
    hosts = [
        ("C_4", make_cycle(4), [Fraction(x) for x in [1, 2, 3, 4]]),
        ("C_5", make_cycle(5), [Fraction(x) for x in [1, 3, 1, 4, 2]]),
        ("C_5_unif", make_cycle(5), [Fraction(1)] * 5),
        ("Obs6", make_obs6(), [Fraction(x) for x in [1, 2, 1, 2, 3, 3]]),
        ("G6_bip", g6_A, g6_w),
    ]
    for name, A, w in hosts:
        n = len(A)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        assert is_compat(A, A2), f"{name} not C3-free!"
        # Find global minimizer of Psi(H1, H2) = sum_v w_v (0.5 b_A(v H1) + 0.5 b_{A^2}(v H1) + b_A(v H2))
        # over Ext(A, A^2). Notice free pairs are {(u,v): u!=v, not A[u][v], not A2[v][u]} for H1,
        # and {(u,v): u!=v, not A2[u][v], not A[v][u]} for H2.
        # On C_4 and G6_bip (saturated!), Ext(A, A^2) has ONLY ONE PAIR: (A, A^2)!!
        # Wait! Check how many pairs are in Ext(A, A^2)!
        free1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
        free2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
        print(f"\nHost {name} (n={n}): |free1|={len(free1)}, |free2|={len(free2)}")

        # Enumerate if small, else coordinate descent to exact local/global min
        def psi_val(H1, H2):
            tot = Fraction(0)
            for v in range(n):
                r1 = row_set(H1, v)
                r2 = row_set(H2, v)
                tot += w[v] * (Fraction(1, 2) * b_rel(A, w, r1) + Fraction(1, 2) * b_rel(A2, w, r1) + b_rel(A, w, r2))
            return tot

        def resid_val(H1, H2):
            R1 = left_res(A, H1)
            R21 = left_res(A, H2)
            R22 = left_res(A2, H2)
            tot = Fraction(0)
            for v in range(n):
                s1 = row_set(R1, v)
                s21 = row_set(R21, v)
                s22 = row_set(R22, v)
                tot += w[v] * (
                    Fraction(1, 2) * b_rel(A, w, s1)
                    + Fraction(1, 2) * b_rel(A2, w, s1)
                    + Fraction(1, 2) * b_rel(A, w, s21)
                    + Fraction(1, 2) * b_rel(A, w, s22)
                )
            return tot, R1, R21, R22

        # Exact search on small |free1|+|free2| <= 12, else random starts + greedy rowwise saturation
        best_val = None
        best_pair = None
        if len(free1) + len(free2) <= 12:
            # All compatible subsets
            for m1 in range(1 << len(free1)):
                H1 = [r[:] for r in A]
                for idx, (u, v) in enumerate(free1):
                    if (m1 >> idx) & 1:
                        H1[u][v] = 1
                allowed2 = [(u, v) for (u, v) in free2 if not H1[v][u]]
                for m2 in range(1 << len(allowed2)):
                    H2 = [r[:] for r in A2]
                    for idx, (u, v) in enumerate(allowed2):
                        if (m2 >> idx) & 1:
                            H2[u][v] = 1
                    val = psi_val(H1, H2)
                    if best_val is None or val < best_val:
                        best_val = val
                        best_pair = (H1, H2)
        else:
            # Rowwise coordinate descent to locally saturated pair (which is sufficient for our theorem!)
            H1 = [r[:] for r in A]
            H2 = [r[:] for r in A2]
            changed = True
            while changed:
                changed = False
                for v in range(n):
                    # Try best row for H1[v]
                    cur_r1 = row_set(H1, v)
                    avail = [y for y in range(n) if y not in cur_r1 and not H2[y][v]]
                    best_r = cur_r1
                    best_g = Fraction(1, 2) * b_rel(A, w, cur_r1) + Fraction(1, 2) * b_rel(A2, w, cur_r1)
                    for mask in range(1, 1 << len(avail)):
                        cand = cur_r1 | {avail[i] for i in range(len(avail)) if (mask >> i) & 1}
                        g = Fraction(1, 2) * b_rel(A, w, cand) + Fraction(1, 2) * b_rel(A2, w, cand)
                        if g < best_g:
                            best_g = g
                            best_r = cand
                    if best_r != cur_r1:
                        for y in best_r:
                            H1[v][y] = 1
                        changed = True
                for v in range(n):
                    cur_r2 = row_set(H2, v)
                    avail = [y for y in range(n) if y not in cur_r2 and not H1[y][v]]
                    best_r = cur_r2
                    best_g = b_rel(A, w, cur_r2)
                    for mask in range(1, 1 << len(avail)):
                        cand = cur_r2 | {avail[i] for i in range(len(avail)) if (mask >> i) & 1}
                        g = b_rel(A, w, cand)
                        if g < best_g:
                            best_g = g
                            best_r = cand
                    if best_r != cur_r2:
                        for y in best_r:
                            H2[v][y] = 1
                        changed = True
            best_pair = (H1, H2)
            best_val = psi_val(H1, H2)

        H1, H2 = best_pair
        rval, R1, R21, R22 = resid_val(H1, H2)
        exp_val = psi_val(rel_mul(R1, A), rel_mul(R21, A))
        assert rval <= best_val, f"UNEXPECTED VIOLATION of Multi-Step BCCT on {name}: {rval} > {best_val}"
        # Decompose rval - exp_val = Term1 + Term2
        term1 = Fraction(0)
        term2 = Fraction(0)
        for v in range(n):
            s1 = row_set(R1, v)
            s21 = row_set(R21, v)
            s22 = row_set(R22, v)
            f3_s1 = 3 * b_rel(A, w, s1) - b_rel(A3, w, s1)
            term1 += w[v] * Fraction(1, 2) * f3_s1
            term2 += w[v] * (Fraction(1, 2) * b_rel(A, w, s21) + Fraction(1, 2) * b_rel(A, w, s22) - b_rel(A, w, set_out(A, s21)))
        assert rval - exp_val == term1 + term2
        print(f"  Psi(R)={rval} <= Psi(H)={best_val} <= Psi(RA)={exp_val}")
        print(f"  Term1 (0.5*sum w_v f3(v R1)) = {term1}")
        print(f"  Term2 (H2 residual gap)      = {term2}")
        print(f"  Row sizes: |R1|={[len(row_set(R1,v)) for v in range(n)]}, |R21|={[len(row_set(R21,v)) for v in range(n)]}, |R22|={[len(row_set(R22,v)) for v in range(n)]}")


def test_nonprojected_2layer_c4():
    print("\n=== 2. CHECK NON-PROJECTED 2-LAYER CFZ LIFT ON C_4 ===")
    # On C_4 (n=4), we want At, Bt on ZMod 4 x {0, 1} (8 vertices) compatible (At cap Bt^T = Delta)
    # and alpha(u) >= 0 (say alpha = 1 everywhere, or symmetric across cyclic shift ZMod 4!)
    # Wait: by cyclic symmetry of C_4, check shift-invariant (At, Bt) on ZMod 4 x {0, 1}!
    # A shift-invariant relation on ZMod 4 x {0, 1} is specified by a 2x2 matrix of subsets of ZMod 4:
    # M[a][b] subset of ZMod 4 meaning (i, a) -> (i + d, b) for d in M[a][b].
    # Reflexive means 0 in M[0][0] and 0 in M[1][1].
    # Compatible (At cap Bt^T = Delta) means:
    #   for a,b in {0,1}, d in ZMod 4: (a,b,d) != (a,a,0) => not (d in At[a][b] and (-d)%4 in Bt[b][a]).
    # For a given row a in {0,1}, cfz coefficient of w_{i+k} (k=0,1,2,3) is:
    #   coeff(a, k) = sum_{b in {0,1}} alpha_b * (1_{k in At[a][b]} + 1_{k in Bt[a][b]} - 1_{k in Ct[a][b]})
    #   (minus diagonal term at k=0, b=a, which is 1+1-1=1, Wait: off-diagonal omits (a,0)!)
    # For row a to dominate gamma_a * (2 w_{i+1} - w_{i+2} - w_{i+3}) for ALL w >= 0:
    #   coeff(a, 0) >= 0  (Wait! coeff(a,0) comes ONLY from b != a! If alpha_b > 0, (a,b,0) in At cap Bt gives +1!)
    #   coeff(a, 1) >= 2 * gamma_a > 0
    #   coeff(a, 2) >= -gamma_a
    #   coeff(a, 3) >= -gamma_a
    #   Equivalently: coeff(a, 0) >= 0, coeff(a, 1) > 0, and
    #     coeff(a, 1) + 2*coeff(a, 2) >= 0  AND  coeff(a, 1) + 2*coeff(a, 3) >= 0!
    # Wait: even simpler! Fix alpha_0 = 1, alpha_1 = r > 0 (try r = 1, 2, 1/2, or solve LP over r!).
    # How many shift-invariant reflexive pairs (At, Bt) on ZMod 4 x {0,1}?
    # There are 4*4 - 2 = 14 off-diagonal pairs (a, b, d). Each pair and its reverse (b, a, -d):
    # Wait: pairs of distinct off-diagonal transitions:
    #   Self-dual transitions: (0,0,2), (1,1,2) -> 2 transitions, each has 3 choices (none, At, Bt)
    #   Paired transitions:
    #     (0,0,1) <-> (0,0,3)
    #     (1,1,1) <-> (1,1,3)
    #     (0,1,0) <-> (1,0,0)
    #     (0,1,1) <-> (1,0,3)
    #     (0,1,2) <-> (1,0,2)
    #     (0,1,3) <-> (1,0,1)
    # Total 6 pairs + 2 self-dual! Each transition can be in (At, Bt) subject to compatibility:
    # Actually at each (a,b,d) and its reverse (b,a,-d), the 4 booleans (At_fwd, Bt_fwd, At_rev, Bt_rev)
    # must satisfy: not(At_fwd & Bt_rev) and not(At_rev & Bt_fwd) -> 9 valid states! (7 for self-dual: not(At&Bt) -> 3 states!)
    # Total 9^6 * 3^2 = 531,441 * 9 ~ 4.7M (too big for 5s), let's sample 50,000 random maximal compatible ones AND test alpha_0=alpha_1=1!
    rng = random.Random(2027)
    pairs = [
        ((0, 0, 1), (0, 0, 3)),
        ((1, 1, 1), (1, 1, 3)),
        ((0, 1, 0), (1, 0, 0)),
        ((0, 1, 1), (1, 0, 3)),
        ((0, 1, 2), (1, 0, 2)),
        ((0, 1, 3), (1, 0, 1)),
    ]
    self_dual = [(0, 0, 2), (1, 1, 2)]
    # Valid states for a pair (p, q): (Ap, Bp, Aq, Bq) with not(Ap and Bq) and not(Aq and Bp)
    pair_states = [
        (ap, bp, aq, bq)
        for ap in (0, 1) for bp in (0, 1) for aq in (0, 1) for bq in (0, 1)
        if not (ap and bq) and not (aq and bp)
    ]
    sd_states = [(a, b) for a in (0, 1) for b in (0, 1) if not (a and b)]

    def eval_pair(At, Bt):
        # Compute Ct = At*Bt union Bt*At
        Ct = [[[0] * 4 for _ in range(2)] for _ in range(2)]
        for a in range(2):
            for c in range(2):
                for b in range(2):
                    for d1 in range(4):
                        for d2 in range(4):
                            if (At[a][b][d1] and Bt[b][c][d2]) or (Bt[a][b][d1] and At[b][c][d2]):
                                Ct[a][c][(d1 + d2) % 4] = 1
        # Contribution matrix M[a][b][k] = At + Bt - Ct (excluding a==b and k==0)
        M = [[[0] * 4 for _ in range(2)] for _ in range(2)]
        for a in range(2):
            for b in range(2):
                for k in range(4):
                    if a == b and k == 0:
                        continue
                    M[a][b][k] = At[a][b][k] + Bt[a][b][k] - Ct[a][b][k]
        # Check if exists r > 0 (alpha_0 = 1, alpha_1 = r) such that BOTH rows a=0,1 satisfy:
        #   c(a, 0) >= 0, c(a, 1) > 0, c(a, 1) + 2 c(a, 2) >= 0, c(a, 1) + 2 c(a, 3) >= 0!
        # Wait: even check if (At, Bt) can dominate M_3(w) AT ALL on ZMod 4 x {0,1}!
        # For each a in {0, 1}, c(a, k) = M[a][0][k] + r * M[a][1][k]
        lo = Fraction(0)  # r > lo (or >= lo if strictness tracked)
        hi = Fraction(10**9)
        strict_lo = True
        for a in range(2):
            # Constraints of form A + B*r >= 0 (or > 0 for k=1)
            cons = [
                (M[a][0][0], M[a][1][0], False),
                (M[a][0][1], M[a][1][1], True),
                (M[a][0][1] + 2 * M[a][0][2], M[a][1][1] + 2 * M[a][1][2], False),
                (M[a][0][1] + 2 * M[a][0][3], M[a][1][1] + 2 * M[a][1][3], False),
            ]
            for A0, B0, strict in cons:
                if B0 == 0:
                    if (strict and A0 <= 0) or (not strict and A0 < 0):
                        return None
                elif B0 > 0:
                    bound = Fraction(-A0, B0)
                    if bound > lo or (bound == lo and strict):
                        lo = bound
                        strict_lo = strict
                else:
                    bound = Fraction(-A0, B0)
                    if bound < hi:
                        hi = bound
        if lo < hi or (lo == hi and not strict_lo and lo > 0):
            r_test = (lo + hi) / 2 if hi < Fraction(10**8) else lo + 1
            if r_test > 0:
                return r_test, M
        return None

    hits = 0
    for trial in range(40000):
        At = [[[1 if (a == b and d == 0) else 0 for d in range(4)] for b in range(2)] for a in range(2)]
        Bt = [[[1 if (a == b and d == 0) else 0 for d in range(4)] for b in range(2)] for a in range(2)]
        for (p, q) in pairs:
            ap, bp, aq, bq = rng.choice(pair_states)
            At[p[0]][p[1]][p[2]] = ap
            Bt[p[0]][p[1]][p[2]] = bp
            At[q[0]][q[1]][q[2]] = aq
            Bt[q[0]][q[1]][q[2]] = bq
        for s in self_dual:
            a0, b0 = rng.choice(sd_states)
            At[s[0]][s[1]][s[2]] = a0
            Bt[s[0]][s[1]][s[2]] = b0
        res = eval_pair(At, Bt)
        if res is not None:
            hits += 1
            r_test, M = res
            if hits <= 3:
                print(f"  *** HIT #{hits}! r={r_test}")
                for a in range(2):
                    c = [M[a][0][k] + r_test * M[a][1][k] for k in range(4)]
                    print(f"    row a={a}: coeff={[str(x) for x in c]}")
                print(f"    At={At}")
                print(f"    Bt={Bt}")
    print(f"Total hits in 40,000 random shift-invariant 2-layer compatible pairs on C_4: {hits}")


if __name__ == "__main__":
    test_multistep_bcct()
    test_nonprojected_2layer_c4()
