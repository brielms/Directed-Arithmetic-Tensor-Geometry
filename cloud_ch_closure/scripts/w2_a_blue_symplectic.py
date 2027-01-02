#!/usr/bin/env python3
"""W2-A-BLUE Engine 1: Exact F_p Symplectic / Multichannel / Frobenius-Algebra Probe
for Universal Coupled CFZ (d = 2 nested chains B_0 <= B_1 in B(A)).

Tests systematically over F_p (exact modular Gaussian elimination, zero floats!):
  1. Construction 1A (Filtered 2-channel symplectic in ChanVec(V, 2, F_p)):
       X = (M(A^o) + M(B_0^o)) + (M(A^o) + M(B_1^o)),  Z = M(C_0^o) + M(C_1^o)
       E^(0) in (A, B_0; 0, B_0),   E^(1) in (A, B_1; A, B_1)
     Measures:
       - Exact rank of Phi : X -> Z_0 + Z_1 (and per-row surjectivity!)
       - Exact pullback symplectic ranks: rho(im L_E) vs rho(im T_E) across random generic E!
       - Exact dimension of commutant {P in S : [P^(a), E^(b)] = 0 forall a, b}
       - Whether invertible / normalized P exists!
  2. Construction 1B (Frobenius Dual-Number Algebra F_p[eps]/(eps^2)):
       E~ = E_0 + eps E_1 (E_0, E_1 in M(A))
       F~ = F_0 + eps F_1 (F_0 in M(B_0), F_1 in M(B_1))
     Verifies:
       - Exact identity rho(im L) == rho(im T) (100% symmetric!)
       - Exact codim(im Phi) and ker(Phi) vs (X cap Y)
       - Shared-E variant (E_1 = 0, i.e., F_0, F_1 share the same E_0!)
  3. Construction 1C (General Invertible 2x2 Channel Coupling Matrix M and Block-Symmetric Twists):
       Tests whether ANY support/coupling pattern achieves BOTH:
         (a) X_1 feeds into Z_0 (so row-i surjectivity needs only 2|A^o|+|B_0^o| > |C_0^o|), AND
         (b) max rho(im L) == max rho(im T), AND
         (c) coupled P-solutions exist with invertible P-block!
  4. Direct Row-Space Commutant Analysis on shared-E pairs (A, B_0), (A, B_1) at r = 1, 2:
       Inspects L(A, B_0), L(A, B_1), and exact cross-relations on C_4, C_5, G6_bip, obs6^op.
"""

from __future__ import annotations

import random
import time

P_MOD = 10007


def gf_rank(rows: list[list[int]], ncols: int, p: int = P_MOD) -> int:
    """Exact Gaussian elimination rank over F_p."""
    pivots: dict[int, list[int]] = {}
    for raw in rows:
        row = [x % p for x in raw]
        for col in range(ncols):
            v = row[col]
            if v == 0:
                continue
            if col in pivots:
                prow = pivots[col]
                for k in range(col, ncols):
                    row[k] = (row[k] - v * prow[k]) % p
            else:
                inv = pow(v, p - 2, p)
                for k in range(col, ncols):
                    row[k] = (row[k] * inv) % p
                pivots[col] = row
                break
    return len(pivots)


def gf_nullspace_dim(rows: list[list[int]], ncols: int, p: int = P_MOD) -> int:
    return ncols - gf_rank(rows, ncols, p)


def mat_mul(A: list[list[int]], B: list[list[int]], p: int = P_MOD) -> list[list[int]]:
    n = len(A)
    m = len(B[0])
    klen = len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(klen):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(m):
                    oi[j] = (oi[j] + aik * Bk[j]) % p
    return out


def mat_sub(A: list[list[int]], B: list[list[int]], p: int = P_MOD) -> list[list[int]]:
    n = len(A)
    m = len(A[0])
    return [[(A[i][j] - B[i][j]) % p for j in range(m)] for i in range(n)]


def mat_trace(A: list[list[int]], p: int = P_MOD) -> int:
    return sum(A[i][i] for i in range(len(A))) % p


def rel_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if A[i][k]:
                for j in range(n):
                    if B[k][j]:
                        C[i][j] = 1
    return C


def rel_union(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[1 if (A[i][j] or B[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_off(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[1 if (i != j and A[i][j]) else 0 for j in range(n)] for i in range(n)]


def check_compat(A: list[list[int]], B: list[list[int]]) -> bool:
    n = len(A)
    for i in range(n):
        if not A[i][i] or not B[i][i]:
            return False
        for j in range(n):
            if i != j and A[i][j] and B[j][i]:
                return False
    return True


def rand_supported(R: list[list[int]], rng: random.Random, p: int = P_MOD) -> list[list[int]]:
    n = len(R)
    return [[rng.randrange(1, p) if R[i][j] else 0 for j in range(n)] for i in range(n)]


def zero_mat(n: int) -> list[list[int]]:
    return [[0] * n for _ in range(n)]


def single_mat(n: int, a: int, b: int) -> list[list[int]]:
    M = [[0] * n for _ in range(n)]
    M[a][b] = 1
    return M


def trace_orth_basis(Z_rel: list[list[int]]) -> list[tuple[int, int]]:
    """Basis of traceOrth(M(Z_rel)): single matrices e_{a, b} with Z_rel[b][a] == 0."""
    n = len(Z_rel)
    return [(a, b) for a in range(n) for b in range(n) if Z_rel[b][a] == 0]


def chan_bracket(x: list[tuple[list[list[int]], list[list[int]]]],
                 y: list[tuple[list[list[int]], list[list[int]]]],
                 M_coup: list[list[int]] | None = None,
                 p: int = P_MOD) -> list[list[int]]:
    """[x, y]_M = sum_{j, k} M[j][k] (x[j].0 * y[k].1 - x[j].1 * y[k].0)."""
    r = len(x)
    n = len(x[0][0])
    out = zero_mat(n)
    for j in range(r):
        for k in range(r):
            c = (1 if j == k else 0) if M_coup is None else (M_coup[j][k] % p)
            if c == 0:
                continue
            t1 = mat_mul(x[j][0], y[k][1], p)
            t2 = mat_mul(x[j][1], y[k][0], p)
            for a in range(n):
                for b in range(n):
                    out[a][b] = (out[a][b] + c * (t1[a][b] - t2[a][b])) % p
    return out


def chan_symp(x, y, M_coup=None, p: int = P_MOD) -> int:
    return mat_trace(chan_bracket(x, y, M_coup, p), p)


def left_mul_chan(U: list[list[int]], x, p: int = P_MOD):
    return [(mat_mul(U, a, p), mat_mul(U, b, p)) for (a, b) in x]


def right_mul_chan(x, U: list[list[int]], p: int = P_MOD):
    return [(mat_mul(a, U, p), mat_mul(b, U, p)) for (a, b) in x]


def gram_rank_L_and_T(
    D_tuple,
    R_bases: list[list[tuple[int, int]]],
    n: int,
    M_coup=None,
    p: int = P_MOD,
) -> tuple[int, int]:
    """Compute exact symplectic ranks rho(im L_D) and rho(im T_D) over F_p."""
    s = len(D_tuple)
    # Build basis images of L_D and T_D
    L_vecs = []
    T_vecs = []
    for h in range(s):
        for (a, b) in R_bases[h]:
            U = single_mat(n, a, b)
            L_vecs.append(left_mul_chan(U, D_tuple[h], p))
            T_vecs.append(right_mul_chan(D_tuple[h], U, p))
    m = len(L_vecs)
    G_L = [[0] * m for _ in range(m)]
    G_T = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            vL = chan_symp(L_vecs[i], L_vecs[j], M_coup, p)
            G_L[i][j] = vL
            G_L[j][i] = (-vL) % p
            vT = chan_symp(T_vecs[i], T_vecs[j], M_coup, p)
            G_T[i][j] = vT
            G_T[j][i] = (-vT) % p
    return gf_rank(G_L, m, p), gf_rank(G_T, m, p)


def test_construction_1A(name: str, A, B0, B1, rng: random.Random, trials: int = 5):
    """Test Construction 1A (filtered 2-channel symplectic) on (A, B0 <= B1)."""
    n = len(A)
    assert check_compat(A, B0) and check_compat(A, B1)
    for i in range(n):
        for j in range(n):
            assert B0[i][j] <= B1[i][j]
    C0 = rel_union(rel_mul(A, B0), rel_mul(B0, A))
    C1 = rel_union(rel_mul(A, B1), rel_mul(B1, A))
    Ao = rel_off(A)
    B0o = rel_off(B0)
    B1o = rel_off(B1)
    C0o = rel_off(C0)
    C1o = rel_off(C1)
    R0 = trace_orth_basis(C0o)
    R1 = trace_orth_basis(C1o)

    # Row-level counts
    row_info = []
    for i in range(n):
        a_cnt = sum(Ao[i])
        b0_cnt = sum(B0o[i])
        b1_cnt = sum(B1o[i])
        c0_cnt = sum(C0o[i])
        c1_cnt = sum(C1o[i])
        d0 = a_cnt + b0_cnt - c0_cnt
        d1 = a_cnt + b1_cnt - c1_cnt
        row_info.append((d0, d1, d0 + d1))

    # 1. Generic E in S: E^(0) = (E00:A, F00:B0; 0, F01:B0), E^(1) = (E10:A, F10:B1; E11:A, F11:B1)
    ranks_L = []
    ranks_T = []
    ranks_L_shared = []
    ranks_T_shared = []
    phi_coranks = []
    for tr in range(trials):
        E00 = rand_supported(A, rng)
        F00 = rand_supported(B0, rng)
        F01 = rand_supported(B0, rng)
        E10 = rand_supported(A, rng)
        F10 = rand_supported(B1, rng)
        E11 = rand_supported(A, rng)
        F11 = rand_supported(B1, rng)
        E_tup = [
            [(E00, F00), (zero_mat(n), F01)],
            [(E10, F10), (E11, F11)],
        ]
        rL, rT = gram_rank_L_and_T(E_tup, [R0, R1], n)
        ranks_L.append(rL)
        ranks_T.append(rT)

        # Also test Frobenius dual-number specialization:
        # E^(0) = (E0, F0; 0, 0), E^(1) = (E1, F1; E0, F0)? Wait: check M_coup = [[0,1],[1,0]]!
        # For M_coup = [[0,1],[1,0]] (eps^1 trace of Frobenius algebra):
        # E_frob^(0) = (0, F0; E0, F0) ? Wait: let's test Frobenius separately in test_frobenius!

        # Also test symmetric/tied E: E11 = E00, E10 = 0, F01 = F00, F10 = F00 (symmetric off-diag!)
        E_tied = [
            [(E00, F00), (zero_mat(n), F00)],
            [(zero_mat(n), F00), (E00, F11)],
        ]
        rLs, rTs = gram_rank_L_and_T(E_tied, [R0, R1], n)
        ranks_L_shared.append(rLs)
        ranks_T_shared.append(rTs)

        # Compute exact rank of Phi : X -> Z_0 + Z_1 on trial 0!
        if tr == 0:
            # Row-by-row Phi: for each row i, domain vars are X0[i, j in Ao(i)], Y0[i, j in B0o(i)],
            # X1[i, j in Ao(i)], Y1[i, j in B1o(i)], codomain is Z0[i, k in C0o(i)] + Z1[i, k in C1o(i)].
            tot_corank = 0
            for i in range(n):
                x0_js = [j for j in range(n) if Ao[i][j]]
                y0_js = [j for j in range(n) if B0o[i][j]]
                x1_js = [j for j in range(n) if Ao[i][j]]
                y1_js = [j for j in range(n) if B1o[i][j]]
                z0_ks = [k for k in range(n) if C0o[i][k]]
                z1_ks = [k for k in range(n) if C1o[i][k]]
                dom_dim = len(x0_js) + len(y0_js) + len(x1_js) + len(y1_js)
                cod_dim = len(z0_ks) + len(z1_ks)
                # Build matrix of Phi_i (rows = domain basis vectors, cols = codomain coords)
                mat_rows = []
                # X0_j -> Z0: F00[j, k], Z1: F10[j, k]
                for j in x0_js:
                    mat_rows.append([F00[j][k] for k in z0_ks] + [F10[j][k] for k in z1_ks])
                # Y0_j -> Z0: -E00[j, k], Z1: -E10[j, k]
                for j in y0_js:
                    mat_rows.append([(-E00[j][k]) % P_MOD for k in z0_ks] + [(-E10[j][k]) % P_MOD for k in z1_ks])
                # X1_j -> Z0: F01[j, k], Z1: F11[j, k]
                for j in x1_js:
                    mat_rows.append([F01[j][k] for k in z0_ks] + [F11[j][k] for k in z1_ks])
                # Y1_j -> Z0: 0, Z1: -E11[j, k]
                for j in y1_js:
                    mat_rows.append([0] * len(z0_ks) + [(-E11[j][k]) % P_MOD for k in z1_ks])
                rk_i = gf_rank(mat_rows, cod_dim)
                tot_corank += (cod_dim - rk_i)
            phi_coranks.append(tot_corank)

    # Also test M_coup = [[0, 1], [1, 0]] (cross-paired symplectic form) with its maximal allowed support!
    # In M_coup = [[0,1],[1,0]]:
    #   [x, E^(0)] = X0 F01 - Y0 E01 + X1 F00 - Y1 E00 in C0^o => E00=0, F00 in B0, E01 in A, F01 in B0
    #   [P^(0), x] = P00 Y1 - Q00 X1 + P01 Y0 - Q01 X0 in C0^o => P00=0, Q00 in B0, P01 in A, Q01 in B0
    #   [x, E^(1)] in C1^o => all nonzero: E10 in A, F10 in B1, E11 in A, F11 in B1
    #   [P^(1), x] in C1^o => all nonzero: P10 in A, Q10 in B1, P11 in A, Q11 in B1
    M_cross = [[0, 1], [1, 0]]
    ranks_Lc = []
    ranks_Tc = []
    for _ in range(trials):
        F00 = rand_supported(B0, rng)
        E01 = rand_supported(A, rng)
        F01 = rand_supported(B0, rng)
        E10 = rand_supported(A, rng)
        F10 = rand_supported(B1, rng)
        E11 = rand_supported(A, rng)
        F11 = rand_supported(B1, rng)
        Ec = [
            [(zero_mat(n), F00), (E01, F01)],
            [(E10, F10), (E11, F11)],
        ]
        rLc, rTc = gram_rank_L_and_T(Ec, [R0, R1], n, M_coup=M_cross)
        ranks_Lc.append(rLc)
        ranks_Tc.append(rTc)

    # Also test Frobenius algebra R_2 = F_p[eps]/(eps^2) embedded in ChanVec with M_cross!
    # Wait: in R_2, R~ = R_0 + eps R_1 has R_0 in R_1 (smaller!) and R_1 in R_0 (bigger!)
    # Check: (R_0 + eps R_1)(E_0 + eps E_1) = (R_0 E_0) + eps(R_0 E_1 + R_1 E_0)!
    # So as a 2-channel operator:
    #   Channel for R_1 (in R0 = Z0^perp): multiplies (0, 0; E0, F0)  (i.e. eps * (E0, F0))!
    #   Channel for R_0 (in R1 = Z1^perp): multiplies (E0, F0; E1, F1)!
    ranks_Lf = []
    ranks_Tf = []
    for _ in range(trials):
        E0 = rand_supported(A, rng)
        E1 = rand_supported(A, rng)
        F0 = rand_supported(B0, rng)
        F1 = rand_supported(B1, rng)
        # h=0 uses R0 (= Z0^perp), multiplying eps*(E0, F0) -> slot 0 is 0, slot 1 is (E0, F0)
        # h=1 uses R1 (= Z1^perp), multiplying (E0, F0) + eps*(E1, F1) -> slot 0 is (E0, F0), slot 1 is (E1, F1)
        Ef = [
            [(zero_mat(n), zero_mat(n)), (E0, F0)],
            [(E0, F0), (E1, F1)],
        ]
        rLf, rTf = gram_rank_L_and_T(Ef, [R0, R1], n, M_coup=M_cross)
        ranks_Lf.append(rLf)
        ranks_Tf.append(rTf)

    # NOW TEST THE HYBRID QUESTION!!
    # What if we add ONLY the missing X_1 F_01 term to Frobenius?!
    # Wait: in Ef, h=0 has (0, 0; E0, F0), so [x, Ef^(0)]_cross = X0 F0 - Y0 E0 (ONLY slot 0!).
    # To get X1 into slot 0 under M_cross, we need Ef^(0) = (0, F00; E0, F01) with F00 in B0!
    # Test Ef_plus = [(0, F00), (E0, F0)], [(E0, F0), (E1, F1)]!
    ranks_Lfp = []
    ranks_Tfp = []
    for _ in range(trials):
        E0 = rand_supported(A, rng)
        E1 = rand_supported(A, rng)
        F0 = rand_supported(B0, rng)
        F00 = rand_supported(B0, rng)
        F1 = rand_supported(B1, rng)
        Efp = [
            [(zero_mat(n), F00), (E0, F0)],
            [(E0, F0), (E1, F1)],
        ]
        rLfp, rTfp = gram_rank_L_and_T(Efp, [R0, R1], n, M_coup=M_cross)
        ranks_Lfp.append(rLfp)
        ranks_Tfp.append(rTfp)

    print(f"\n[{name}] n={n}, |R0|={len(R0)}, |R1|={len(R1)}, row (d0,d1,d0+d1)={row_info}")
    print(f"  1A (generic filtered, M=I):    rho(L)={ranks_L}  vs  rho(T)={ranks_T}  | max L={max(ranks_L)} vs T={max(ranks_T)} | codim(Phi)={phi_coranks[0]}")
    print(f"  1A-tied (E11=E00,E10=0,F01=F10=F00): rho(L)={ranks_L_shared} vs rho(T)={ranks_T_shared}")
    print(f"  1A-cross (generic, M=swap):    rho(L)={ranks_Lc} vs  rho(T)={ranks_Tc} | max L={max(ranks_Lc)} vs T={max(ranks_Tc)}")
    print(f"  1B (Frobenius F_p[eps]/eps^2): rho(L)={ranks_Lf} vs  rho(T)={ranks_Tf} | DIFF={[a-b for a,b in zip(ranks_Lf,ranks_Tf)]}")
    print(f"  1B+ (Frobenius + F00 in B0):   rho(L)={ranks_Lfp} vs  rho(T)={ranks_Tfp} | DIFF={[a-b for a,b in zip(ranks_Lfp,ranks_Tfp)]}")
    return max(ranks_L) - max(ranks_T), max(ranks_Lc) - max(ranks_Tc), max(ranks_Lfp) - max(ranks_Tfp)


def test_commutant_1A(name: str, A, B0, B1, rng: random.Random):
    """Test solving [P^(a), E^(b)] = 0 for P in S (Construction 1A) at r = 1!"""
    n = len(A)
    E00 = rand_supported(A, rng)
    F00 = rand_supported(B0, rng)
    F01 = rand_supported(B0, rng)
    E10 = rand_supported(A, rng)
    F10 = rand_supported(B1, rng)
    E11 = rand_supported(A, rng)
    F11 = rand_supported(B1, rng)

    # Solve row-by-row for P^(0) = (p00:A, q00:B0; 0, q01:B0) and P^(1) = (p10:A, q10:B1; p11:A, q11:B1)!
    # Notice [P^(0), E^(0)] = 0 and [P^(0), E^(1)] = 0 decouple by row i!
    # For P^(0) row i: vars are p00[i, j in A(i)], q00[i, j in B0(i)], q01[i, j in B0(i)]!
    # Eq (0,0): p00 F00 - q00 E00 = 0 (n eqs)
    # Eq (0,1): p00 F10 - q00 E10 - q01 E11 = 0 (n eqs)
    # Notice total vars for P^(0) row i: |A(i)| + 2|B0(i)|, total eqs: 2n!
    p0_dims = []
    p1_dims = []
    for i in range(n):
        # P^(0) at row i
        a_js = [j for j in range(n) if A[i][j]]
        b0_js = [j for j in range(n) if B0[i][j]]
        b1_js = [j for j in range(n) if B1[i][j]]
        # Columns = vars (p00, q00, q01), Rows = eqs (2n)
        ncols0 = len(a_js) + len(b0_js) + len(b0_js)
        eqs0 = []
        # Eq (0,0) col k: sum_{j in A} p00_j F00[j,k] - sum_{j in B0} q00_j E00[j,k] = 0
        for k in range(n):
            row = ([F00[j][k] for j in a_js] +
                   [(-E00[j][k]) % P_MOD for j in b0_js] +
                   [0] * len(b0_js))
            eqs0.append(row)
        # Eq (0,1) col k: sum p00_j F10[j,k] - sum q00_j E10[j,k] - sum q01_j E11[j,k] = 0
        for k in range(n):
            row = ([F10[j][k] for j in a_js] +
                   [(-E10[j][k]) % P_MOD for j in b0_js] +
                   [(-E11[j][k]) % P_MOD for j in b0_js])
            eqs0.append(row)
        p0_dims.append(gf_nullspace_dim(eqs0, ncols0))

        # P^(1) at row i: vars (p10:A, q10:B1, p11:A, q11:B1)
        # Eq (1,0): p10 F00 - q10 E00 + p11 F01 = 0
        # Eq (1,1): p10 F10 - q10 E10 + p11 F11 - q11 E11 = 0
        ncols1 = len(a_js) + len(b1_js) + len(a_js) + len(b1_js)
        eqs1 = []
        for k in range(n):
            row = ([F00[j][k] for j in a_js] +
                   [(-E00[j][k]) % P_MOD for j in b1_js] +
                   [F01[j][k] for j in a_js] +
                   [0] * len(b1_js))
            eqs1.append(row)
        for k in range(n):
            row = ([F10[j][k] for j in a_js] +
                   [(-E10[j][k]) % P_MOD for j in b1_js] +
                   [F11[j][k] for j in a_js] +
                   [(-E11[j][k]) % P_MOD for j in b1_js])
            eqs1.append(row)
        p1_dims.append(gf_nullspace_dim(eqs1, ncols1))

    print(f"  1A commutant [P^(a), E^(b)]=0 row nullspace dims: P^(0)={p0_dims}, P^(1)={p1_dims}")


def main():
    t0 = time.time()
    rng = random.Random(20270201)

    # 1. C_4 with B0 = A, B1 = A^2
    C4 = [[1 if (j == i or j == (i + 1) % 4) else 0 for j in range(4)] for i in range(4)]
    C4_2 = rel_mul(C4, C4)
    test_construction_1A("C4 (B0=A, B1=A^2)", C4, C4, C4_2, rng)
    test_commutant_1A("C4 (B0=A, B1=A^2)", C4, C4, C4_2, rng)

    # 2. C_5 with B0 = A, B1 = A^2
    C5 = [[1 if (j == i or j == (i + 1) % 5) else 0 for j in range(5)] for i in range(5)]
    C5_2 = rel_mul(C5, C5)
    test_construction_1A("C5 (B0=A, B1=A^2)", C5, C5, C5_2, rng)
    test_commutant_1A("C5 (B0=A, B1=A^2)", C5, C5, C5_2, rng)

    # 3. G6_bip with B0 = A, B1 = A^2
    G6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    for h in range(3):
        G6[h][3 + h] = 1
        G6[h][3 + (h + 1) % 3] = 1
        G6[3 + (h + 2) % 3][h] = 1
    G6_2 = rel_mul(G6, G6)
    test_construction_1A("G6_bip (B0=A, B1=A^2)", G6, G6, G6_2, rng, trials=3)
    test_commutant_1A("G6_bip (B0=A, B1=A^2)", G6, G6, G6_2, rng)

    # 4. obs6^op with nontrivial nested B0 < B1 in B(A)
    obs6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i][j] = 1
    obs6_op = [[obs6[j][i] for j in range(6)] for i in range(6)]
    # Make a nontrivial B0 < B1 compatible with obs6_op
    B0_o = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    B1_o = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    for i in range(6):
        for j in range(6):
            if i != j and obs6_op[j][i] == 0:
                B1_o[i][j] = 1
                if (i + j) % 2 == 0:
                    B0_o[i][j] = 1
    test_construction_1A("obs6^op (nested B0<B1)", obs6_op, B0_o, B1_o, rng, trials=3)

    # 5. 30 random ASYMMETRIC reflexive triples (A, B0 <= B1) on n=4, 5!
    print("\n" + "=" * 88)
    print("ASYMMETRIC SWEEP: 30 random reflexive (A, B0 < B1) on n=4, 5 checking L vs T rank gaps!")
    print("=" * 88)
    asym_1A = 0
    asym_1Ac = 0
    asym_1Bplus = 0
    max_gap_1A = 0
    max_gap_1Ac = 0
    max_gap_1Bplus = 0
    for k in range(30):
        n = 4 if k < 20 else 5
        A = [[1 if (i == j or rng.random() < 0.35) else 0 for j in range(n)] for i in range(n)]
        B0 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        B1 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and A[j][i] == 0:
                    u = rng.random()
                    if u < 0.35:
                        B0[i][j] = 1
                        B1[i][j] = 1
                    elif u < 0.75:
                        B1[i][j] = 1
        C0o = rel_off(rel_union(rel_mul(A, B0), rel_mul(B0, A)))
        C1o = rel_off(rel_union(rel_mul(A, B1), rel_mul(B1, A)))
        R0 = trace_orth_basis(C0o)
        R1 = trace_orth_basis(C1o)

        # Sample 3 generic draws for each construction
        bestL1, bestT1 = 0, 0
        bestLc, bestTc = 0, 0
        bestLfp, bestTfp = 0, 0
        M_cross = [[0, 1], [1, 0]]
        for _ in range(3):
            E00, F00, F01 = rand_supported(A, rng), rand_supported(B0, rng), rand_supported(B0, rng)
            E10, F10, E11, F11 = rand_supported(A, rng), rand_supported(B1, rng), rand_supported(A, rng), rand_supported(B1, rng)
            rL, rT = gram_rank_L_and_T([[(E00, F00), (zero_mat(n), F01)], [(E10, F10), (E11, F11)]], [R0, R1], n)
            bestL1, bestT1 = max(bestL1, rL), max(bestT1, rT)

            rLc, rTc = gram_rank_L_and_T([[(zero_mat(n), F00), (E00, F01)], [(E10, F10), (E11, F11)]], [R0, R1], n, M_coup=M_cross)
            bestLc, bestTc = max(bestLc, rLc), max(bestTc, rTc)

            rLfp, rTfp = gram_rank_L_and_T([[(zero_mat(n), F01), (E00, F00)], [(E00, F00), (E10, F10)]], [R0, R1], n, M_coup=M_cross)
            bestLfp, bestTfp = max(bestLfp, rLfp), max(bestTfp, rTfp)

        if bestL1 != bestT1:
            asym_1A += 1
            max_gap_1A = max(max_gap_1A, abs(bestL1 - bestT1))
            if asym_1A <= 4:
                print(f"  [1A ASYM k={k} n={n}] max_L={bestL1} vs max_T={bestT1} (diff={bestL1-bestT1:+d})")
        if bestLc != bestTc:
            asym_1Ac += 1
            max_gap_1Ac = max(max_gap_1Ac, abs(bestLc - bestTc))
            if asym_1Ac <= 4:
                print(f"  [1A-cross ASYM k={k} n={n}] max_L={bestLc} vs max_T={bestTc} (diff={bestLc-bestTc:+d})")
        if bestLfp != bestTfp:
            asym_1Bplus += 1
            max_gap_1Bplus = max(max_gap_1Bplus, abs(bestLfp - bestTfp))
            if asym_1Bplus <= 4:
                print(f"  [1B+ ASYM k={k} n={n}] max_L={bestLfp} vs max_T={bestTfp} (diff={bestLfp-bestTfp:+d})")

    print(f"\nSUMMARY over 30 random asymmetric triples:")
    print(f"  1A (generic filtered, M=I):    asymmetric={asym_1A}/30, max |L-T|={max_gap_1A}")
    print(f"  1A-cross (generic, M=swap):    asymmetric={asym_1Ac}/30, max |L-T|={max_gap_1Ac}")
    print(f"  1B+ (Frobenius + F00 in B0):   asymmetric={asym_1Bplus}/30, max |L-T|={max_gap_1Bplus}")
    print(f"Done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
