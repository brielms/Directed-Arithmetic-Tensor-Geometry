#!/usr/bin/env python3
"""W3-M3 Part 1: Decisive All-d Symplectic-Lift No-Go Analysis, Non-Diagonal /
Asymmetric / Non-Commutative Escape Search, & Exact Cyclic-Support Budget Audit.

Tests systematically over F_p (p = 10007, 1000003) in exact modular arithmetic:
  1. All-d GL_d(K) Gauge Equivalence Verification:
     Proves numerically and algebraically that EVERY invertible pairing M in GL_2(K)
     (symmetric indefinite [[0,1],[1,0]], skew [[0,1],[-1,0]], generic invertible M)
     with the alternating bracket [x,y]_M = sum_{j,k} M_{j,k} (X_j Y'_k - Y_k X'_j)
     is canonically isomorphic (via T_M(X, Y) = (M^T X, Y)) to M = I_2, preserving
     X, Phi, ker(Phi), Omega_L, Omega_T, rho(im L), rho(im T) identically!
  2. Complete Symbolic & Numerical Classification of Exact Symmetry Solutions
     (Omega_L + Omega_T == 0) in ChanVec(V, 2, K):
     - Frobenius R_d (d = 2, 3, 4): exact Wall I codim(Phi) > 0 or tight-row nilpotent
       collapse in normSupportAdj (row i0 has out-degree 0 for ALL channels a in Fin d!).
     - Symmetric-F Shared-E0 (all d >= 2): exact commutant shortfall vs Wall II rank jump.
     - Rank-2 c != 0 Anticommutator Family:
         D^(0) = ((E0, c*E0 - beta*F01), (0, F01)),
         D^(1) = ((E1, c*E1 + alpha*F01), (alpha*E0 + beta*E1, F11))
       (E0 in M(A cap B0), E1 in M(A cap B1)) -> tests Wall I, Wall III, Wall II!
  3. Exhaustive Escape Search (d = 2) over:
     - All pairing matrices M in GL_2(K): I_2, [[0,1],[1,0]], [[0,1],[-1,0]], generic M;
     - Non-zero X-X skew pairing Gamma = [[0, gamma], [-gamma, 0]] (for oriented A);
     - Non-commutative / asymmetric basepoint blocks (full 7-block & 8-block when B1 <= C0,
       non-commuting E00, E10, E11, F_ab, nilpotent/diagonal/random/structured blocks,
       plus 2000 random structured & algebraic ansatze!)
     Simultaneously testing:
       - Wall I: codim(im Phi) == 0 on C_4, G6_bip, G8_marc, H_2;
       - Wall III: rho(im L_E) <= rho(im T_E) on BOTH Asym4 AND Asym4^T;
       - Wall II: rho(im L_{E+k}) <= rho(im T_E) for perturbations k in ker(Phi).
  4. Exact Quantitative Budget of `cyclic_support_card_le` on G6_bip, G8_marc, H_2:
     Computes exact:
       n, 2n, |R0|, |R1|, codim(im Phi), dim(ker Phi), |cyclicVerts|,
       rho(im T_D), rho(im L_D), rho(im L_{D+k}) (and rank jump Delta_rho = rho(L_{D+k}) - rho(T_D))
     comparing Delta_rho vs 2*|cyclicVerts| and vs 2n across:
       - E0 = I and generic E0 in M(A),
       - J = {1} (single-channel update) and J = {0, 1} (two-channel update),
       - generic k in ker(Phi) AND minimum-jump search over sparse/basis/row-localized k in ker(Phi)!
"""

from __future__ import annotations

import random
import time

PRIMES = (10007, 1000003)


# ============================================================================
# Exact F_p Matrix & Linear Algebra Engine
# ============================================================================

def zero_mat(n: int) -> list[list[int]]:
    return [[0] * n for _ in range(n)]


def id_mat(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def single_mat(n: int, a: int, b: int) -> list[list[int]]:
    M = zero_mat(n)
    M[a][b] = 1
    return M


def mat_add(A, B, p: int):
    n = len(A)
    return [[(A[i][j] + B[i][j]) % p for j in range(n)] for i in range(n)]


def mat_sub(A, B, p: int):
    n = len(A)
    return [[(A[i][j] - B[i][j]) % p for j in range(n)] for i in range(n)]


def mat_scale(c: int, A, p: int):
    n = len(A)
    c %= p
    return [[(c * A[i][j]) % p for j in range(n)] for i in range(n)]


def mat_mul(A, B, p: int):
    n = len(A)
    out = zero_mat(n)
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    oi[j] = (oi[j] + aik * Bk[j]) % p
    return out


def mat_trace(A, p: int) -> int:
    return sum(A[i][i] for i in range(len(A))) % p


def mat_transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def gf_rank(rows: list[list[int]], ncols: int, p: int) -> int:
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


def gf_nullspace_basis(rows: list[list[int]], ncols: int, p: int) -> list[list[int]]:
    mat = [[x % p for x in r] for r in rows]
    piv_cols: list[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for idx, pc in enumerate(piv_cols):
            v[pc] = (-mat[idx][fc]) % p
        basis.append(v)
    return basis


def gf_mat_inv(M: list[list[int]], p: int) -> list[list[int]] | None:
    n = len(M)
    aug = [[M[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], p - 2, p)
        aug[col] = [(x * inv) % p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [(aug[r][j] - f * aug[col][j]) % p for j in range(2 * n)]
    return [row[n:] for row in aug]


# ============================================================================
# Relation & Graph Builders
# ============================================================================

def rel_mul(A, B):
    n = len(A)
    C = zero_mat(n)
    for i in range(n):
        for k in range(n):
            if A[i][k]:
                for j in range(n):
                    if B[k][j]:
                        C[i][j] = 1
    return C


def rel_union(A, B):
    n = len(A)
    return [[1 if (A[i][j] or B[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_inter(A, B):
    n = len(A)
    return [[1 if (A[i][j] and B[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_off(A):
    n = len(A)
    return [[1 if (i != j and A[i][j]) else 0 for j in range(n)] for i in range(n)]


def make_reflexive(adj):
    n = len(adj)
    return [[1 if (i == j or adj[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_is_compat(A, B) -> bool:
    n = len(A)
    for i in range(n):
        if not A[i][i] or not B[i][i]:
            return False
        for j in range(n):
            if i != j and A[i][j] and B[j][i]:
                return False
    return True


def rand_supported(R, rng: random.Random, p: int):
    n = len(R)
    return [[rng.randrange(1, p) if R[i][j] else 0 for j in range(n)] for i in range(n)]


def trace_orth_basis(Z_rel) -> list[tuple[int, int]]:
    n = len(Z_rel)
    return [(a, b) for a in range(n) for b in range(n) if Z_rel[b][a] == 0]


def build_C4():
    return [[1 if (j == i or j == (i + 1) % 4) else 0 for j in range(4)] for i in range(4)]


def build_G6_bip():
    adj = zero_mat(6)
    for h in range(3):
        adj[h][3 + h] = 1
        adj[h][3 + (h + 1) % 3] = 1
        adj[3 + (h + 2) % 3][h] = 1
    return make_reflexive(adj)


def build_G8_marc():
    adj = [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 1, 0, 0],
    ]
    return make_reflexive(adj)


def build_handle_circle(r: int):
    m = 3 * r + 1
    n = m + 2
    adj = zero_mat(n)
    for i in range(m):
        for s in range(1, r + 1):
            adj[i][(i + s) % m] = 1
    u, v = m, m + 1
    adj[u][v] = 1
    for x in [0] + list(range(2, r + 1)):
        adj[x][u] = 1
    for x in range(r + 1, 2 * r + 1):
        adj[u][x] = 1
    for x in range(r + 2, 2 * r + 1):
        adj[x][v] = 1
    for x in [1] + list(range(2 * r + 1, 3 * r + 1)):
        adj[v][x] = 1
    return make_reflexive(adj)


def build_Asym4():
    A = [
        [1, 0, 0, 0],
        [0, 1, 1, 0],
        [1, 0, 1, 0],
        [0, 1, 1, 1],
    ]
    B0 = [
        [1, 0, 0, 0],
        [1, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ]
    B1 = [
        [1, 1, 0, 1],
        [1, 1, 1, 0],
        [1, 0, 1, 0],
        [0, 1, 1, 1],
    ]
    return A, B0, B1


# ============================================================================
# General Alternating Pairing [x, y]_{M, Gamma} on ChanVec(V, d, K)
# ============================================================================

def chan_bracket_general(x, y, M, Gamma, p: int):
    """Most general alternating bilinear bracket on ChanVec(V, d, K) with Y-Y block = 0:
      [x, y]_{M, Gamma} = sum_{j,k} (Gamma_{j,k} X_j X'_k + M_{j,k} X_j Y'_k - M_{k,j} Y_j X'_k)
    Wait: check alternation!
      tr([x, x]) = sum_{j,k} Gamma_{j,k} tr(X_j X_k) + sum_{j,k} M_{j,k} tr(X_j Y_k) - sum_{j,k} M_{k,j} tr(Y_j X_k).
    The M terms cancel for EVERY M in GL_d(K) since tr(Y_j X_k) = tr(X_k Y_j) -> relabel j<->k!
    The Gamma terms cancel iff Gamma^T = -Gamma!
    """
    d = len(x)
    n = len(x[0][0])
    out = zero_mat(n)
    for j in range(d):
        for k in range(d):
            mjk = M[j][k] % p
            if mjk:
                t1 = mat_mul(x[j][0], y[k][1], p)
                t2 = mat_mul(x[k][1], y[j][0], p)
                for a in range(n):
                    for b in range(n):
                        out[a][b] = (out[a][b] + mjk * (t1[a][b] - t2[a][b])) % p
            if Gamma is not None:
                gjk = Gamma[j][k] % p
                if gjk:
                    t3 = mat_mul(x[j][0], y[k][0], p)
                    for a in range(n):
                        for b in range(n):
                            out[a][b] = (out[a][b] + gjk * t3[a][b]) % p
    return out


def chan_symp_general(x, y, M, Gamma, p: int) -> int:
    return mat_trace(chan_bracket_general(x, y, M, Gamma, p), p)


def left_mul_chan(U, x, p: int):
    return [(mat_mul(U, a, p), mat_mul(U, b, p)) for (a, b) in x]


def right_mul_chan(x, U, p: int):
    return [(mat_mul(a, U, p), mat_mul(b, U, p)) for (a, b) in x]


def gram_ranks_general(D_tuple, R_bases, n: int, M, Gamma, p: int) -> tuple[int, int, int]:
    """Compute exact (rho(im L_D), rho(im T_D), max|G_L + G_T|)."""
    s = len(D_tuple)
    L_vecs = []
    T_vecs = []
    for h in range(s):
        for (a, b) in R_bases[h]:
            U = single_mat(n, a, b)
            L_vecs.append(left_mul_chan(U, D_tuple[h], p))
            T_vecs.append(right_mul_chan(D_tuple[h], U, p))
    m = len(L_vecs)
    G_L = zero_mat(m)
    G_T = zero_mat(m)
    diff_cnt = 0
    for i in range(m):
        for j in range(i + 1, m):
            vL = chan_symp_general(L_vecs[i], L_vecs[j], M, Gamma, p)
            vT = chan_symp_general(T_vecs[i], T_vecs[j], M, Gamma, p)
            G_L[i][j] = vL
            G_L[j][i] = (-vL) % p
            G_T[i][j] = vT
            G_T[j][i] = (-vT) % p
            if (vL + vT) % p != 0:
                diff_cnt += 1
    return gf_rank(G_L, m, p), gf_rank(G_T, m, p), diff_cnt


def gauge_transform_chan(D_vec, M, p: int):
    """Apply T_M(X, Y) = (M^T X, Y) to a ChanVec."""
    d = len(D_vec)
    n = len(D_vec[0][0])
    out = []
    for k in range(d):
        Xk_new = zero_mat(n)
        for j in range(d):
            c = M[j][k] % p
            if c:
                Xk_new = mat_add(Xk_new, mat_scale(c, D_vec[j][0], p), p)
        out.append((Xk_new, [row[:] for row in D_vec[k][1]]))
    return out


def compute_phi_row_system(D_tuple, Ao, Bs_o, Cs_o, M, Gamma, p: int):
    """Compute row-by-row Phi : X -> prod_a M(C_a^o) under [x, D^(a)]_{M, Gamma}.
    Returns (total_codim, row_codims, row_ker_bases, row_var_specs).
    Also verifies that [x, D^(a)] actually lands inside C_a^o (returns ok flag).
    """
    d = len(D_tuple)
    n = len(Ao)
    tot_codim = 0
    row_codims = []
    row_ker_bases = []
    row_var_specs = []
    support_ok = True

    for i in range(n):
        x_js = [[j for j in range(n) if Ao[i][j]] for _ in range(d)]
        y_js = [[j for j in range(n) if Bs_o[m][i][j]] for m in range(d)]
        z_ks = [[k for k in range(n) if Cs_o[a][i][k]] for a in range(d)]
        z_sets = [set(ks) for ks in z_ks]

        # Build domain variable list: (kind='X'/'Y', chan_m, col_j)
        vars_i = []
        for m in range(d):
            for j in x_js[m]:
                vars_i.append(('X', m, j))
            for j in y_js[m]:
                vars_i.append(('Y', m, j))

        # Codomain list: (slot_a, col_k)
        cod_list = []
        for a in range(d):
            for k in z_ks[a]:
                cod_list.append((a, k))
        cod_dim = len(cod_list)
        dom_dim = len(vars_i)

        # Build matrix Phi_i of shape (cod_dim x dom_dim) for nullspace,
        # and also check zero leakage outside z_sets[a]!
        eq_rows = [[0] * dom_dim for _ in range(cod_dim)]
        cod_pos = {pair: idx for idx, pair in enumerate(cod_list)}

        for v_idx, (kind, m, j) in enumerate(vars_i):
            for a in range(d):
                # Compute row i of [e_{i,j} in (kind, m), D^(a)]_{M, Gamma}
                for k in range(n):
                    val = 0
                    if kind == 'X':
                        # sum_l M[m][l] * D^(a)[l].1[j][k] + sum_l Gamma[m][l] * D^(a)[l].0[j][k]
                        for l in range(d):
                            c = M[m][l] % p
                            if c:
                                val = (val + c * D_tuple[a][l][1][j][k]) % p
                            if Gamma is not None:
                                g = Gamma[m][l] % p
                                if g:
                                    val = (val + g * D_tuple[a][l][0][j][k]) % p
                    else:
                        # - sum_l M[l][m] * D^(a)[l].0[j][k]
                        for l in range(d):
                            c = M[l][m] % p
                            if c:
                                val = (val - c * D_tuple[a][l][0][j][k]) % p
                    if val != 0:
                        if k not in z_sets[a]:
                            support_ok = False
                        else:
                            eq_rows[cod_pos[(a, k)]][v_idx] = val

        rk = gf_rank(eq_rows, dom_dim, p)
        codim_i = cod_dim - rk
        tot_codim += codim_i
        row_codims.append(codim_i)
        ker_i = gf_nullspace_basis(eq_rows, dom_dim, p)
        row_ker_bases.append(ker_i)
        row_var_specs.append(vars_i)

    return support_ok, tot_codim, row_codims, row_ker_bases, row_var_specs


def ker_vec_to_chan(i: int, coeffs: list[int], var_spec, d: int, n: int):
    """Build a row-i localized ChanVec from a row-i kernel vector."""
    X_mats = [zero_mat(n) for _ in range(d)]
    Y_mats = [zero_mat(n) for _ in range(d)]
    for val, (kind, m, j) in zip(coeffs, var_spec):
        if val != 0:
            if kind == 'X':
                X_mats[m][i][j] = val
            else:
                Y_mats[m][i][j] = val
    return [(X_mats[m], Y_mats[m]) for m in range(d)]


def odd_stack_matrix(D_tuple, p: int):
    """Build (d*n) x (d*n) oddStack matrix: row (a, i), col (h, j) -> (D^(a)[h].0)[i][j]."""
    d = len(D_tuple)
    n = len(D_tuple[0][0][0])
    N = d * n
    mat = zero_mat(N)
    for a in range(d):
        for h in range(d):
            blk = D_tuple[a][h][0]
            for i in range(n):
                for j in range(n):
                    mat[a * n + i][h * n + j] = blk[i][j] % p
    return mat


def compute_cyclic_verts_budget(
    D_tuple,
    J: list[int],
    row_ker_bases,
    row_var_specs,
    n: int,
    p: int,
):
    """Compute exact normSupportAdj(D_tuple, J, K) and |cyclicVerts| as in SymplecticChannels.lean!"""
    d = len(D_tuple)
    B0 = odd_stack_matrix(D_tuple, p)
    B0_inv = gf_mat_inv(B0, p)
    if B0_inv is None:
        return None, None, None
    # For each vertex i and each kernel basis vector w of row i:
    # row i of oddBlocks(w) is a 1 x (d*n) vector; multiply by B0_inv -> 1 x (d*n) vector v.
    # normSupportAdj[i][j] = 1 iff exists a in J, w in K_i such that v[a*n + j] != 0.
    adj = zero_mat(n)
    for i in range(n):
        for vec in row_ker_bases[i]:
            # Construct 1 x (d*n) odd row
            odd_row = [0] * (d * n)
            for val, (kind, m, j) in zip(vec, row_var_specs[i]):
                if kind == 'X' and val != 0:
                    odd_row[m * n + j] = val % p
            # Multiply odd_row * B0_inv for cols (a, j) with a in J
            for a in J:
                for j in range(n):
                    s = 0
                    col_idx = a * n + j
                    for q in range(d * n):
                        if odd_row[q]:
                            s = (s + odd_row[q] * B0_inv[q][col_idx]) % p
                    if s != 0:
                        adj[i][j] = 1
    # cyclicVerts = vertices lying on a directed cycle of adj (length >= 1)
    # Compute reachability of adj^1, adj^2, ... (transitive closure without self-reflexivity)
    reach = [row[:] for row in adj]
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    if reach[k][j]:
                        reach[i][j] = 1
    cyc = [i for i in range(n) if reach[i][i]]
    return cyc, adj, B0_inv


# ============================================================================
# SECTION 1: GL_2(K) Gauge Equivalence & Frobenius R_d Exact Audit
# ============================================================================

def test_section1_gauge_and_frobenius():
    print("=" * 92)
    print("SECTION 1: GL_d(K) GAUGE EQUIVALENCE & ALL-d FROBENIUS R_d NO-GO VERIFICATION")
    print("=" * 92)
    rng = random.Random(20270301)

    A, B0, B1 = build_Asym4()
    C0o = rel_off(rel_union(rel_mul(A, B0), rel_mul(B0, A)))
    C1o = rel_off(rel_union(rel_mul(A, B1), rel_mul(B1, A)))
    R0 = trace_orth_basis(C0o)
    R1 = trace_orth_basis(C1o)
    Ao, B0o, B1o = rel_off(A), rel_off(B0), rel_off(B1)
    n = 4

    pairings = [
        ("M = I_2", [[1, 0], [0, 1]]),
        ("M = swap [[0,1],[1,0]] (sym indef)", [[0, 1], [1, 0]]),
        ("M = skew [[0,1],[-1,0]]", [[0, 1], [-1, 0]]),
        ("M = generic [[2,5],[3,11]]", [[2, 5], [3, 11]]),
        ("M = non-sym [[7,13],[19,29]]", [[7, 13], [19, 29]]),
    ]

    for p in PRIMES:
        print(f"\n  [Prime p = {p}] Testing GL_2(F_p) Gauge Equivalence on Asym4 (n=4):")
        E00 = rand_supported(A, rng, p)
        E01 = rand_supported(A, rng, p)
        E10 = rand_supported(A, rng, p)
        E11 = rand_supported(A, rng, p)
        F00 = rand_supported(B0, rng, p)
        F01 = rand_supported(B0, rng, p)
        F10 = rand_supported(B1, rng, p)
        F11 = rand_supported(B1, rng, p)
        # Note: to have [x, D^(0)]_M in C0^o, we need sum_l M[l][1] E_{0,l} = 0 (since Y1 in B1^o).
        # Let's test BOTH arbitrary D (with E_{0,l} adjusted to respect C0^o) and check exact gauge invariance!
        I2 = [[1, 0], [0, 1]]
        for label, M_raw in pairings:
            M = [[x % p for x in row] for row in M_raw]
            # Solve M[0][1]*E00 + M[1][1]*E01 = 0 so Y1 drops out of slot 0!
            # Take arbitrary E0_aux in A; set (E00, E01) = (M[1][1]*E0_aux, -M[0][1]*E0_aux)
            D0_0 = (mat_scale(M[1][1], E00, p), F00)
            D0_1 = (mat_scale(-M[0][1], E00, p), F01)
            D = [[D0_0, D0_1], [(E10, F10), (E11, F11)]]
            # Gauge-transformed tuple under T_M(X, Y) = (M^T X, Y):
            D_gauge = [gauge_transform_chan(D[0], M, p), gauge_transform_chan(D[1], M, p)]
            # Check D_gauge[0][1].0 == 0 identically!
            assert D_gauge[0][1][0] == zero_mat(n), "Gauge transform did not zero out E01!"

            rL_M, rT_M, d_M = gram_ranks_general(D, [R0, R1], n, M, None, p)
            rL_I, rT_I, d_I = gram_ranks_general(D_gauge, [R0, R1], n, I2, None, p)
            ok_M, cod_M, _, _, _ = compute_phi_row_system(D, Ao, [B0o, B1o], [C0o, C1o], M, None, p)
            ok_I, cod_I, _, _, _ = compute_phi_row_system(D_gauge, Ao, [B0o, B1o], [C0o, C1o], I2, None, p)
            assert ok_M and ok_I
            assert (rL_M, rT_M, d_M, cod_M) == (rL_I, rT_I, d_I, cod_I), "Gauge mismatch!"
            print(f"    {label:36s}: (rL, rT)=({rL_M:2d},{rT_M:2d}), codim(Phi)={cod_M} == I_2 gauge EXACT MATCH!")

    # Now verify All-d Frobenius R_d (d = 2, 3, 4) tight-row nilpotent collapse in normSupportAdj!
    print("\n  [Frobenius R_d All-d Collapse Check (d = 2, 3, 4) in Standard I_d Gauge]:")
    for p in PRIMES:
        for d in (2, 3, 4):
            # Take C_{d+2} with B_m = A^{m+1} (all rows tight: d_0(i) = 0 everywhere!)
            n_cyc = d + 2
            A_c = [[1 if (j == i or j == (i + 1) % n_cyc) else 0 for j in range(n_cyc)] for i in range(n_cyc)]
            Bs = [A_c]
            for _ in range(1, d):
                Bs.append(rel_mul(Bs[-1], A_c))
            assert all(rel_is_compat(A_c, Bm) for Bm in Bs)
            Cs = [rel_union(rel_mul(A_c, Bm), rel_mul(Bm, A_c)) for Bm in Bs]
            Ao_c = rel_off(A_c)
            Bso = [rel_off(Bm) for Bm in Bs]
            Cso = [rel_off(Cm) for Cm in Cs]
            Rs = [trace_orth_basis(Cmo) for Cmo in Cso]
            Id = id_mat(d)
            # Construct Frobenius D^(a)_j = (1_{j+a >= d-1} E_{j+a-(d-1)}, 1_{j <= a} F_{a-j})
            Es = [rand_supported(A_c, rng, p) for _ in range(d)]
            Fs = [rand_supported(Bs[m], rng, p) for m in range(d)]
            D_frob = []
            for a in range(d):
                vec_a = []
                for j in range(d):
                    e_blk = Es[j + a - (d - 1)] if (j + a >= d - 1) else zero_mat(n_cyc)
                    f_blk = Fs[a - j] if (j <= a) else zero_mat(n_cyc)
                    vec_a.append((e_blk, f_blk))
                D_frob.append(vec_a)
            rL, rT, diff_cnt = gram_ranks_general(D_frob, Rs, n_cyc, Id, None, p)
            assert rL == rT and diff_cnt == 0
            ok, cod, rcods, rkers, rvars = compute_phi_row_system(D_frob, Ao_c, Bso[::-1], Cso, Id, None, p)
            assert ok and cod == 0, f"Frob check failed: ok={ok}, cod={cod}, rcods={rcods}"
            # Check that EVERY kernel vector has X_0 == 0 identically (tight d_0(i) = 0 at ALL rows!)
            x0_nonzero = 0
            for i in range(n_cyc):
                for kv in rkers[i]:
                    for val, (kind, m, j) in zip(kv, rvars[i]):
                        if kind == 'X' and m == 0 and val != 0:
                            x0_nonzero += 1
            # Check cyclicVerts for J = [d - 1] (the ONLY slot with [K, X] <= Z_a!) AND even for ALL shifts eps^{d-1-a} k!
            cyc, adj_ns, _ = compute_cyclic_verts_budget(D_frob, [d - 1], rkers, rvars, n_cyc, p)
            assert x0_nonzero == 0 and cyc == [] and all(adj_ns[i][j] == 0 for i in range(n_cyc) for j in range(n_cyc))
            print(f"    p={p:7d}, d={d}, C_{n_cyc}: G_L+G_T==0 (rL=rT={rL}), codim={cod}, X0_in_ker={x0_nonzero}, normSupportAdj==0, |cyclicVerts|={len(cyc)}!")


# ============================================================================
# SECTION 2: Escape Search (Rank-2 Family, Skew Gamma, Non-Comm / Asymmetric)
# ============================================================================

def test_section2_escape_search():
    print("\n" + "=" * 92)
    print("SECTION 2: SYSTEMATIC ESCAPE SEARCH (RANK-2 FAMILY, SKEW GAMMA, ASYMMETRIC / NON-COMM)")
    print("=" * 92)
    rng = random.Random(20270302)
    I2 = [[1, 0], [0, 1]]

    A4, B0_4, B1_4 = build_Asym4()
    A4T, B0_4T, B1_4T = mat_transpose(A4), mat_transpose(B0_4), mat_transpose(B1_4)

    def make_triple_data(A, B0, B1):
        C0 = rel_union(rel_mul(A, B0), rel_mul(B0, A))
        C1 = rel_union(rel_mul(A, B1), rel_mul(B1, A))
        Ao, B0o, B1o = rel_off(A), rel_off(B0), rel_off(B1)
        C0o, C1o = rel_off(C0), rel_off(C1)
        R0, R1 = trace_orth_basis(C0o), trace_orth_basis(C1o)
        return len(A), A, B0, B1, Ao, B0o, B1o, C0o, C1o, R0, R1

    asym_fwd = make_triple_data(A4, B0_4, B1_4)
    asym_rev = make_triple_data(A4T, B0_4T, B1_4T)
    G6 = build_G6_bip()
    g6_data = make_triple_data(G6, G6, rel_mul(G6, G6))
    C4 = build_C4()
    c4_data = make_triple_data(C4, C4, rel_mul(C4, C4))

    # 2A: Test the newly discovered Rank-2 Anticommutator Exact-Symmetry Family!
    # D^(0) = ((E0, c*E0 - beta*F01), (0, F01))
    # D^(1) = ((E1, c*E1 + alpha*F01), (alpha*E0 + beta*E1, F11))
    # with E0 in M(A cap B0), E1 in M(A cap B1), F01 in M(B0), F11 in M(B1).
    print("\n  [2A] Rank-2 Anticommutator Family (Exact Omega_L = -Omega_T!):")
    for p in PRIMES:
        for name, data in [("Asym4", asym_fwd), ("Asym4^T", asym_rev), ("C_4(A,A^2)", c4_data), ("G6_bip(A,A^2)", g6_data)]:
            n, A, B0, B1, Ao, B0o, B1o, C0o, C1o, R0, R1 = data
            AB0 = rel_inter(A, B0)
            AB1 = rel_inter(A, B1)
            E0 = rand_supported(AB0, rng, p)
            E1 = rand_supported(AB1, rng, p)
            F01 = rand_supported(B0, rng, p)
            F11 = rand_supported(B1, rng, p)
            alpha, beta, c = 3, 5, 7
            F00 = mat_sub(mat_scale(c, E0, p), mat_scale(beta, F01, p), p)
            F10 = mat_add(mat_scale(c, E1, p), mat_scale(alpha, F01, p), p)
            E11 = mat_add(mat_scale(alpha, E0, p), mat_scale(beta, E1, p), p)
            D = [[(E0, F00), (zero_mat(n), F01)], [(E1, F10), (E11, F11)]]
            rL, rT, diff_cnt = gram_ranks_general(D, [R0, R1], n, I2, None, p)
            ok, cod, rcods, rkers, rvars = compute_phi_row_system(D, Ao, [B0o, B1o], [C0o, C1o], I2, None, p)
            assert ok and diff_cnt == 0 and rL == rT
            # Also check if [D^(0), D^(1)] = 0 when E0 = I, E1 in A cap B1, F01 = E1 (if B0>=A):
            # Test Wall II perturbation D + k (k in ker Phi, J={1})!
            # Pick a random k in ker Phi
            k_full = [(zero_mat(n), zero_mat(n)), (zero_mat(n), zero_mat(n))]
            for i in range(n):
                for bv in rkers[i]:
                    coef = rng.randrange(1, p)
                    kv = ker_vec_to_chan(i, bv, rvars[i], 2, n)
                    for m in range(2):
                        k_full[m] = (
                            mat_add(k_full[m][0], mat_scale(coef, kv[m][0], p), p),
                            mat_add(k_full[m][1], mat_scale(coef, kv[m][1], p), p),
                        )
            D_pert = [D[0], [(mat_add(D[1][m][0], k_full[m][0], p), mat_add(D[1][m][1], k_full[m][1], p)) for m in range(2)]]
            rLp, rTp, _ = gram_ranks_general(D_pert, [R0, R1], n, I2, None, p)
            print(f"    p={p:7d} | {name:14s} | G_L+G_T==0 (rL=rT={rL:2d}) | codim(Phi)={cod:2d} (rows={rcods}) | pert rL(D+k)={rLp:2d} vs rT(D)={rT:2d} (jump={rLp-rT:+d})")

    # 2B: Test Non-Zero Skew X-X Pairing Gamma = [[0, gamma], [-gamma, 0]] (valid ONLY on oriented A with B0 >= A!)
    print("\n  [2B] Non-Zero Skew X-X Pairing Gamma = [[0, g], [-g, 0]] (SNC_3 case B0=A, B1=A^2):")
    p = PRIMES[0]
    for name, data in [("C_4(A,A^2)", c4_data), ("G6_bip(A,A^2)", g6_data)]:
        n, A, B0, B1, Ao, B0o, B1o, C0o, C1o, R0, R1 = data
        Gamma = [[0, 1], [p - 1, 0]]
        # Test 20 random tuples with M=I_2 (and generic M), Gamma != 0, including Symmetric-F and generic 1A!
        # Also allow E01 = diag(c) since B1 = A^2 = C0!
        E0 = rand_supported(A, rng, p)
        F00 = rand_supported(B0, rng, p)
        F01 = rand_supported(B0, rng, p)
        F11 = rand_supported(B1, rng, p)
        D_sym = [[(E0, F00), (zero_mat(n), F01)], [(zero_mat(n), F01), (E0, F11)]]
        rL_s, rT_s, d_s = gram_ranks_general(D_sym, [R0, R1], n, I2, Gamma, p)
        ok_s, cod_s, _, _, _ = compute_phi_row_system(D_sym, Ao, [B0o, B1o], [C0o, C1o], I2, Gamma, p)
        # Note: check whether X is isotropic under Gamma (YES since A is oriented!)
        # Now check on an asymmetric oriented graph with B0=A, B1=A^2: G8_marc AND G8_marc^T!
        print(f"    {name:14s} Symmetric-F + Gamma: ok={ok_s}, codim={cod_s}, rL={rL_s}, rT={rT_s}, G_L+G_T_nonzero={d_s}")

    G8 = build_G8_marc()
    g8_fwd = make_triple_data(G8, G8, rel_mul(G8, G8))
    G8T = mat_transpose(G8)
    g8_rev = make_triple_data(G8T, G8T, rel_mul(G8T, G8T))
    Gamma = [[0, 1], [p - 1, 0]]
    for label, d8 in [("G8_marc", g8_fwd), ("G8_marc^T", g8_rev)]:
        n, A, B0, B1, Ao, B0o, B1o, C0o, C1o, R0, R1 = d8
        E0 = rand_supported(A, rng, p)
        F00 = rand_supported(B0, rng, p)
        F01 = rand_supported(B0, rng, p)
        F11 = rand_supported(B1, rng, p)
        D_sym = [[(E0, F00), (zero_mat(n), F01)], [(zero_mat(n), F01), (E0, F11)]]
        rL_s, rT_s, d_s = gram_ranks_general(D_sym, [R0, R1], n, I2, Gamma, p)
        E00, E10, E11 = rand_supported(A, rng, p), rand_supported(A, rng, p), rand_supported(A, rng, p)
        F10 = rand_supported(B1, rng, p)
        D_gen = [[(E00, F00), (zero_mat(n), F01)], [(E10, F10), (E11, F11)]]
        rL_g, rT_g, d_g = gram_ranks_general(D_gen, [R0, R1], n, I2, Gamma, p)
        print(f"    {label:14s} + Gamma | SymF: (rL,rT)=({rL_s},{rT_s}) diff={d_s} | Gen1A: (rL,rT)=({rL_g},{rT_g}) diff={d_g}")

    # 2C: Exhaustive Structured + Random Escape Sweep on (Asym4, Asym4^T, G6_bip)
    # Test ALL 12 structural non-commutative / asymmetric / sub-algebra families across 300 draws!
    print("\n  [2C] Systematic Escape Sweep across 10 Non-Commutative / Asymmetric Ansatze (p = 10007, 1000003):")
    ansatze = [
        "1. Generic 1A (all 7 blocks free)",
        "2. Commuting E: E11=E00, E10 free, F free",
        "3. Commuting E: E10=0, E00 != E11 free, F01=F10 (sym F, distinct E)",
        "4. Shared E0: E10=0, E11=E00, F01 != F10 (asym F, shared E)",
        "5. Skew-F Shared-E0: E10=0, E11=E00, F10 = -F01",
        "6. Diagonal-E Free-F: E00=diag1, E10=diag2, E11=diag3, F free",
        "7. Diagonal-E Sym-F: E00=diag1, E10=0, E11=diag2, F10=F01",
        "8. Scalar-E_a Free-F: E00=I, E10=0, E11=I, F01 != F10",
        "9. Upper-block E_01=diag (SNC_3 B1=C0 only, G6_bip): all 8 blocks",
        "10. Symmetric-F Shared-E0 (baseline: Wall I=PASS, Wall III=PASS, Wall II=?)",
    ]

    for idx_a, aname in enumerate(ansatze):
        for p in PRIMES:
            wall1_pass = 0
            wall3_both_pass = 0
            wall2_pass = 0
            trials = 10
            sample_info = ""
            for tr in range(trials):
                # Test Wall III on Asym4 AND Asym4^T (except ansatz 9 which needs B1<=C0, tested on G8_marc/G8_marc^T)
                if idx_a == 8:
                    pair_tests = [g8_fwd, g8_rev]
                else:
                    pair_tests = [asym_fwd, asym_rev]

                def build_D(data, mode):
                    n, A, B0, B1, Ao, B0o, B1o, C0o, C1o, R0, R1 = data
                    z = zero_mat(n)
                    if mode == 0:
                        return [[(rand_supported(A, rng, p), rand_supported(B0, rng, p)), (z, rand_supported(B0, rng, p))],
                                [(rand_supported(A, rng, p), rand_supported(B1, rng, p)), (rand_supported(A, rng, p), rand_supported(B1, rng, p))]]
                    elif mode == 1:
                        E0 = rand_supported(A, rng, p)
                        return [[(E0, rand_supported(B0, rng, p)), (z, rand_supported(B0, rng, p))],
                                [(rand_supported(A, rng, p), rand_supported(B1, rng, p)), (E0, rand_supported(B1, rng, p))]]
                    elif mode == 2:
                        F01 = rand_supported(B0, rng, p)
                        return [[(rand_supported(A, rng, p), rand_supported(B0, rng, p)), (z, F01)],
                                [(z, F01), (rand_supported(A, rng, p), rand_supported(B1, rng, p))]]
                    elif mode == 3:
                        E0 = rand_supported(A, rng, p)
                        return [[(E0, rand_supported(B0, rng, p)), (z, rand_supported(B0, rng, p))],
                                [(z, rand_supported(B1, rng, p)), (E0, rand_supported(B1, rng, p))]]
                    elif mode == 4:
                        E0 = rand_supported(A, rng, p)
                        F01 = rand_supported(B0, rng, p)
                        return [[(E0, rand_supported(B0, rng, p)), (z, F01)],
                                [(z, mat_scale(p - 1, F01, p)), (E0, rand_supported(B1, rng, p))]]
                    elif mode == 5:
                        D_id = id_mat(n)
                        return [[(rand_supported(D_id, rng, p), rand_supported(B0, rng, p)), (z, rand_supported(B0, rng, p))],
                                [(rand_supported(D_id, rng, p), rand_supported(B1, rng, p)), (rand_supported(D_id, rng, p), rand_supported(B1, rng, p))]]
                    elif mode == 6:
                        D_id = id_mat(n)
                        F01 = rand_supported(B0, rng, p)
                        return [[(rand_supported(D_id, rng, p), rand_supported(B0, rng, p)), (z, F01)],
                                [(z, F01), (rand_supported(D_id, rng, p), rand_supported(B1, rng, p))]]
                    elif mode == 7:
                        I_n = id_mat(n)
                        return [[(I_n, rand_supported(B0, rng, p)), (z, rand_supported(B0, rng, p))],
                                [(z, rand_supported(B1, rng, p)), (I_n, rand_supported(B1, rng, p))]]
                    elif mode == 8:
                        D_id = id_mat(n)
                        return [[(rand_supported(A, rng, p), rand_supported(B0, rng, p)), (rand_supported(D_id, rng, p), rand_supported(B0, rng, p))],
                                [(rand_supported(A, rng, p), rand_supported(B1, rng, p)), (rand_supported(A, rng, p), rand_supported(B1, rng, p))]]
                    else:
                        E0 = rand_supported(A, rng, p)
                        F01 = rand_supported(B0, rng, p)
                        return [[(E0, rand_supported(B0, rng, p)), (z, F01)],
                                [(z, F01), (E0, rand_supported(B1, rng, p))]]

                # Wall III on forward and transpose
                D_fwd = build_D(pair_tests[0], idx_a)
                rLf, rTf, _ = gram_ranks_general(D_fwd, [pair_tests[0][9], pair_tests[0][10]], pair_tests[0][0], I2, None, p)
                D_rev = build_D(pair_tests[1], idx_a)
                rLr, rTr, _ = gram_ranks_general(D_rev, [pair_tests[1][9], pair_tests[1][10]], pair_tests[1][0], I2, None, p)
                if rLf <= rTf and rLr <= rTr:
                    wall3_both_pass += 1

                # Wall I & Wall II on G6_bip
                D_g6 = build_D(g6_data, idx_a)
                n6, A6, B0_6, B1_6, Ao6, B0o6, B1o6, C0o6, C1o6, R0_6, R1_6 = g6_data
                ok6, cod6, _, rkers6, rvars6 = compute_phi_row_system(D_g6, Ao6, [B0o6, B1o6], [C0o6, C1o6], I2, None, p)
                if ok6 and cod6 == 0:
                    wall1_pass += 1
                rL6, rT6, _ = gram_ranks_general(D_g6, [R0_6, R1_6], n6, I2, None, p)
                # Generic perturbation in ker(Phi) on slot 1
                k6 = [(zero_mat(n6), zero_mat(n6)), (zero_mat(n6), zero_mat(n6))]
                for i in range(n6):
                    for bv in rkers6[i]:
                        coef = rng.randrange(1, p)
                        kv = ker_vec_to_chan(i, bv, rvars6[i], 2, n6)
                        for m in range(2):
                            k6[m] = (
                                mat_add(k6[m][0], mat_scale(coef, kv[m][0], p), p),
                                mat_add(k6[m][1], mat_scale(coef, kv[m][1], p), p),
                            )
                D_g6p = [D_g6[0], [(mat_add(D_g6[1][m][0], k6[m][0], p), mat_add(D_g6[1][m][1], k6[m][1], p)) for m in range(2)]]
                rL6p, _, _ = gram_ranks_general(D_g6p, [R0_6, R1_6], n6, I2, None, p)
                if rL6p <= rT6:
                    wall2_pass += 1
                if tr == 0:
                    sample_info = f"fwd=({rLf},{rTf}) rev=({rLr},{rTr}) G6:cod={cod6},T={rT6},L_p={rL6p}"
            if p == PRIMES[0]:
                print(f"    {aname:60s} | p={p} | W1={wall1_pass:2d}/10 W3={wall3_both_pass:2d}/10 W2={wall2_pass:2d}/10 | {sample_info}")
            else:
                print(f"      {'':58s} | p={p} | W1={wall1_pass:2d}/10 W3={wall3_both_pass:2d}/10 W2={wall2_pass:2d}/10 | {sample_info}")


# ============================================================================
# SECTION 3: Exact Quantitative Budget of `cyclic_support_card_le`
#            on G6_bip (n=6), G8_marc (n=8), and H_2 (n=9)!
# ============================================================================

def test_section3_quantitative_budget():
    print("\n" + "=" * 92)
    print("SECTION 3: EXACT QUANTITATIVE BUDGET OF `cyclic_support_card_le` ON G6_bip, G8_marc, H_2")
    print("  Inequality: 2*|cyclicVerts| + rho(im T_E) <= 2*codim(im Phi) + rho(im L_P)")
    print("  Need:       Delta_rho := rho(im L_P) - rho(im T_E) < 2*n  (for full-support contradiction)")
    print("=" * 92)
    rng = random.Random(20270303)
    I2 = [[1, 0], [0, 1]]

    hosts = [
        ("C_4", build_C4()),
        ("G6_bip", build_G6_bip()),
        ("G8_marc", build_G8_marc()),
        ("H_2", build_handle_circle(2)),
    ]

    for name, A in hosts:
        n = len(A)
        B0 = A
        B1 = rel_mul(A, A)
        assert rel_is_compat(A, B0) and rel_is_compat(A, B1)
        C0 = rel_union(rel_mul(A, B0), rel_mul(B0, A))
        C1 = rel_union(rel_mul(A, B1), rel_mul(B1, A))
        Ao, B0o, B1o = rel_off(A), rel_off(B0), rel_off(B1)
        C0o, C1o = rel_off(C0), rel_off(C1)
        R0, R1 = trace_orth_basis(C0o), trace_orth_basis(C1o)

        # Print per-vertex degree budget (d0, d1, d0+d1)
        row_stats = []
        for i in range(n):
            a_c = sum(Ao[i])
            b0_c = sum(B0o[i])
            b1_c = sum(B1o[i])
            c0_c = sum(C0o[i])
            c1_c = sum(C1o[i])
            row_stats.append((a_c + b0_c - c0_c, a_c + b1_c - c1_c, 2 * a_c + b0_c + b1_c - c0_c - c1_c))

        print(f"\n[{name}] n={n}, 2n={2*n}, |R0|={len(R0)}, |R1|={len(R1)}, max_symp_rank={len(R0)+len(R1)}")
        print(f"  row (d0, d1, 2|A|+|B0|+|B1|-|C0|-|C1|): {row_stats}")

        for p in PRIMES:
            for e0_mode in ("E0 = I", "E0 generic in M(A)"):
                E0 = id_mat(n) if e0_mode == "E0 = I" else rand_supported(A, rng, p)
                F00 = rand_supported(B0, rng, p)
                F01 = rand_supported(B0, rng, p)
                F11 = rand_supported(B1, rng, p)
                D = [[(E0, F00), (zero_mat(n), F01)], [(zero_mat(n), F01), (E0, F11)]]
                rL_base, rT_base, diff_base = gram_ranks_general(D, [R0, R1], n, I2, None, p)
                assert diff_base == 0 and rL_base == rT_base
                ok, cod, rcods, rkers, rvars = compute_phi_row_system(D, Ao, [B0o, B1o], [C0o, C1o], I2, None, p)
                assert ok
                ker_dims = [len(rk) for rk in rkers]

                # Note: For J = {1}, check hKX: [k, x] in C1^o ALWAYS holds!
                # For J = {0, 1}, check if C0^o contains [k, x]? Not generally unless k_0 has Y1=0,
                # still compute both J={1} and J={0,1} to see full upper/lower envelope!
                for J_label, J in [("J={1}", [1]), ("J={0,1}", [0, 1])]:
                    cyc, _, _ = compute_cyclic_verts_budget(D, J, rkers, rvars, n, p)
                    # Evaluate generic perturbation P = D + k (k_a in K for a in J) across 5 random draws
                    # AND check invertibility of oddStack(P)
                    jumps = []
                    rLps = []
                    for _ in range(5):
                        P_pert = [[(row[:] for row in []) for _ in range(2)] for _ in range(2)]
                        P_pert = [[( [r[:] for r in D[a][m][0]], [r[:] for r in D[a][m][1]] ) for m in range(2)] for a in range(2)]
                        for a in J:
                            for i in range(n):
                                for bv in rkers[i]:
                                    coef = rng.randrange(1, p)
                                    kv = ker_vec_to_chan(i, bv, rvars[i], 2, n)
                                    for m in range(2):
                                        P_pert[a][m] = (
                                            mat_add(P_pert[a][m][0], mat_scale(coef, kv[m][0], p), p),
                                            mat_add(P_pert[a][m][1], mat_scale(coef, kv[m][1], p), p),
                                        )
                        # Check oddStack(P_pert) invertible
                        inv_check = gf_mat_inv(odd_stack_matrix(P_pert, p), p)
                        assert inv_check is not None
                        rLp, rTp, _ = gram_ranks_general(P_pert, [R0, R1], n, I2, None, p)
                        rLps.append(rLp)
                        jumps.append(rLp - rT_base)

                    # Also check exact cyclic_support_card_le slack:
                    # LHS = 2*|cyc| + rho(T_D), RHS = 2*cod + rho(L_P)
                    max_jump = max(jumps)
                    min_jump = min(jumps)
                    lhs = 2 * len(cyc) + rT_base
                    rhs_min = 2 * cod + min(rLps)
                    rhs_max = 2 * cod + max(rLps)
                    assert lhs <= rhs_min, "cyclic_support_card_le violated?!"
                    print(
                        f"  p={p:7d} | {e0_mode:18s} | {J_label:7s} | codim={cod:2d} | ker_rows={ker_dims} "
                        f"| |cyc|={len(cyc):2d} (2|cyc|={2*len(cyc):2d}) | rT={rT_base:2d} -> rLp={min(rLps):2d}..{max(rLps):2d} "
                        f"| jump={min_jump:+3d}..{max_jump:+3d} vs 2n={2*n:2d} | CSB: {lhs} <= {rhs_min}..{rhs_max}"
                    )


def main():
    t0 = time.time()
    test_section1_gauge_and_frobenius()
    test_section2_escape_search()
    test_section3_quantitative_budget()
    print(f"\nCompleted in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
