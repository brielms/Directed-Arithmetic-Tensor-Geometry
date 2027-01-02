#!/usr/bin/env python3
"""W2-A-BLUE Exact-Arithmetic Verification Suite (Pure Stdlib, Zero Floats, Zero `/`).

Independently verifies with exact modular arithmetic (F_p), exact integers, and
exact `fractions.Fraction` every theorem, identity, and obstruction proved by W2-A-BLUE:

  CHECK 1 (Engine 1, Theorem E1.1):
    All-d Commutative Frobenius Algebra Lift R_d = F_p[eps]/(eps^d) (d = 2, 3):
    exact isotropy, exact entrywise Gram identity G_L + G_T == 0 (mod p),
    and exact nilpotent-perturbation obstruction on tight rows of C_4, C_5.

  CHECK 2 (Engine 1, Theorem E1.2):
    Filtered 2-Channel Lift 1A: exact minimal n = 4 asymmetric witness (A, B0 <= B1)
    and its transpose giving exact left-right pullback ranks (8, 10) vs (10, 8)
    over two independent primes p = 10007 and p = 1000003.

  CHECK 3 (Engine 1, Theorem E1.3):
    All-d Symmetric-F Shared-E0 Diagonal-Channel Lift D^(a)_j = (delta_{a,j} E0, F_{a,j}),
    F_{a,j} = F_{j,a} in M(B_{min(a,j)}) (d = 2, 3):
    - exact isotropy & exact basepoint commutant [D^(a), D^(b)] = 0 at E0 = I;
    - exact entrywise Gram identity G_L + G_T == 0 (mod p) over every field/prime;
    - exact Phi surjectivity (codim = 0) on C_4, C_5;
    - exact Wall II perturbation rank jump on G6_bip:
      rL(E)=rT(E)=0 -> rL(E+k)=6 at E0=I, and rL(E)=rT(E)=8 -> rL(E+k)=12, rT(E+k)=14 at generic E0;
    - exact 1B+ anti-commutator identity for G_L + G_T when E1 != 0, F01 != 0.

  CHECK 4 (Engine 2, Theorems E2.1 & E2.2):
    - Exhaustive binary verification of the exact alpha=1/2 arc-cancellation identity
      and decoupled upper bound D1 + D2;
    - Exhaustive binary verification of the exact Directed k-Cycle Telescoping Identity;
    - Exact Eulerian Circulation Bound certifying Statement (M) on G6_bip (-4),
      N3_RED (-26), N3_BLUE (-550), K55_d3 (-6), and C7(1,2) (0).

  CHECK 5 (Engine 2, Theorem E2.3):
    - Exact exhaustive binary refutation of fixed alpha = 1/2 alone on vertex-transitive
      C_7(1, 2), w = [1, 10, 1, 1, 8, 2, 4] (sum 27): all 14 arcs >= +1, min singleMax = -3;
    - Exact exhaustive binary refutation of crude bound C0 while C1 (D1 + D2) <= 0 holds
      on K_{5,5}(d_H=3), w = [5,5,5,5,5,2,2,2,2,2] (sum 35): min singleMax = +2,
      min C0 = +1, min C1 = -1, min C2(1/2) = -3;
    - Exact binary verification of C1 & C2(1/2) on G6_bip, N3_RED, and N3_BLUE.

  CHECK 6 (Engine 3, Theorems E3.1 & E3.2):
    - Exact Fraction identity for the Weighted Harmonic Arc Theorem;
    - Exact Fraction verification of Theorem E3.2 (Unconditional Real-Weighted SNC_3
      on diameter <= 3 complete oriented bipartite digraphs) across 7 families x 50
      diverse integer weight profiles (hitting both Case 1 and Case 2 explicitly).

  CHECK 7 (Engine 3, Theorem E3.3):
    - Exact verification of Prime-Cyclic Z_p Bipartite No-Split (p = 3, 5, 7) and
      the compatible bipartite CFZ k = 1 lift (A_bip, B_bip) on H u L.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import random


PRIMES = (10007, 1000003)


# ============================================================================
# Exact F_p Linear Algebra Helpers (Zero Floats, Zero Raw Division)
# ============================================================================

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


def zero_mat(n: int) -> list[list[int]]:
    return [[0] * n for _ in range(n)]


def id_mat(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def single_mat(n: int, a: int, b: int) -> list[list[int]]:
    M = zero_mat(n)
    M[a][b] = 1
    return M


def mat_mul(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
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


def mat_add(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
    n = len(A)
    return [[(A[i][j] + B[i][j]) % p for j in range(n)] for i in range(n)]


def mat_sub(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
    n = len(A)
    return [[(A[i][j] - B[i][j]) % p for j in range(n)] for i in range(n)]


def mat_trace(A: list[list[int]], p: int) -> int:
    return sum(A[i][i] for i in range(len(A))) % p


def mat_transpose(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def rel_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    C = zero_mat(n)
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


def rel_is_compat(A: list[list[int]], B: list[list[int]]) -> bool:
    n = len(A)
    for i in range(n):
        if A[i][i] != 1 or B[i][i] != 1:
            return False
        for j in range(n):
            if i != j and A[i][j] and B[j][i]:
                return False
    return True


def rel_leq(B0: list[list[int]], B1: list[list[int]]) -> bool:
    n = len(B0)
    return all(B0[i][j] <= B1[i][j] for i in range(n) for j in range(n))


def rand_supported(R: list[list[int]], rng: random.Random, p: int) -> list[list[int]]:
    n = len(R)
    return [[rng.randrange(1, p) if R[i][j] else 0 for j in range(n)] for i in range(n)]


def trace_orth_basis(Z_rel: list[list[int]]) -> list[tuple[int, int]]:
    n = len(Z_rel)
    return [(a, b) for a in range(n) for b in range(n) if Z_rel[b][a] == 0]


def chan_bracket(x, y, M_coup, p: int) -> list[list[int]]:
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


def chan_symp(x, y, M_coup, p: int) -> int:
    return mat_trace(chan_bracket(x, y, M_coup, p), p)


def left_mul_chan(U: list[list[int]], x, p: int):
    return [(mat_mul(U, a, p), mat_mul(U, b, p)) for (a, b) in x]


def right_mul_chan(x, U: list[list[int]], p: int):
    return [(mat_mul(a, U, p), mat_mul(b, U, p)) for (a, b) in x]


def gram_matrices_L_and_T(D_tuple, R_bases, n: int, M_coup, p: int):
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
    for i in range(m):
        for j in range(i + 1, m):
            vL = chan_symp(L_vecs[i], L_vecs[j], M_coup, p)
            G_L[i][j] = vL
            G_L[j][i] = (-vL) % p
            vT = chan_symp(T_vecs[i], T_vecs[j], M_coup, p)
            G_T[i][j] = vT
            G_T[j][i] = (-vT) % p
    return G_L, G_T


# ============================================================================
# Digraph & Exact Shell / Payoff Helpers (Zero Floats)
# ============================================================================

def circulant_adj(n: int, steps: list[int]) -> list[list[int]]:
    A = zero_mat(n)
    for i in range(n):
        for s in steps:
            A[i][(i + s) % n] = 1
    return A


def build_G6_bip() -> list[list[int]]:
    """Standard G6_bip: H={0,1,2}, L={3,4,5}; h -> {3+h, 3+(h+1)%3}, 3+(h+2)%3 -> h."""
    A = zero_mat(6)
    for h in range(3):
        A[h][3 + h] = 1
        A[h][3 + (h + 1) % 3] = 1
        A[3 + (h + 2) % 3][h] = 1
    return A


def build_complete_bip_circ(m: int, d_H: int) -> list[list[int]]:
    """Complete oriented bipartite K_{m, m}: h -> m + (h + t) % m for 0 <= t < d_H, else reversed."""
    n = 2 * m
    A = zero_mat(n)
    for h in range(m):
        for l in range(m):
            if (l - h) % m < d_H:
                A[h][m + l] = 1
            else:
                A[m + l][h] = 1
    return A


def build_paley_K77() -> list[list[int]]:
    """Complete oriented bipartite Paley K_{7,7}: h -> 7 + l iff (l - h) mod 7 in {0, 1, 2, 4}."""
    qr0 = {0, 1, 2, 4}
    A = zero_mat(14)
    for h in range(7):
        for l in range(7):
            if (l - h) % 7 in qr0:
                A[h][7 + l] = 1
            else:
                A[7 + l][h] = 1
    return A


def check_c3_free(A: list[list[int]]) -> bool:
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
        for j in range(n):
            if A[i][j] and A[j][i]:
                return False
            if A[i][j]:
                for k in range(n):
                    if A[j][k] and A[k][i]:
                        return False
    return True


def build_shells(A: list[list[int]]):
    n = len(A)
    N = [set() for _ in range(n)]
    S = [set() for _ in range(n)]
    T = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j]:
                N[i].add(j)
    for i in range(n):
        s_set = set()
        for j in N[i]:
            s_set.update(N[j])
        s_set.discard(i)
        s_set.difference_update(N[i])
        S[i] = s_set
    for i in range(n):
        t_set = set()
        for j in S[i]:
            t_set.update(N[j])
        t_set.discard(i)
        t_set.difference_update(N[i])
        t_set.difference_update(S[i])
        T[i] = t_set
    return N, S, T


def payoff_at_vertex(N, S, T, w: list[int], i: int, U_map: dict[int, set[int]]) -> int:
    """Exact integer payoff_i(z) where U_map[x] = {j in S[x] : z_{x, j} = 1}."""
    Ui = U_map.get(i, set())
    # Type-1 triggers from Ui and Type-2 triggers from x in N[i]
    triggered = set()
    for j in Ui:
        triggered.update(N[j])
    for x in N[i]:
        Ux = U_map.get(x)
        if Ux:
            triggered.update(Ux)
    triggered.intersection_update(T[i])
    return (
        sum(w[j] for j in N[i])
        - sum(w[j] for j in (S[i] - Ui))
        - sum(w[k] for k in triggered)
    )


def exact_single_max(N, S, T, w: list[int], i: int) -> tuple[int, set[int]]:
    """Exact exhaustive max_{U <= S[i]} single_payoff_i(U)."""
    Si = sorted(S[i])
    best = -(10 ** 18)
    best_U: set[int] = set()
    for r in range(len(Si) + 1):
        for comb in itertools.combinations(Si, r):
            U = set(comb)
            val = payoff_at_vertex(N, S, T, w, i, {i: U})
            if val > best:
                best = val
                best_U = U
    return best, best_U


def exact_arc_half_and_decoupled(N, S, T, w: list[int], u: int, v: int):
    """Exact exhaustive binary computation of:
      - C0(u->v) = w(N_u) + w(N_v) - w(S_v cap T_u)
      - C1(u->v) = D1(u->v) + D2(u->v) (exact decoupled upper bound from Theorem E2.2)
      - C2_2x(u->v) = max_{U <= S_u, W <= S_v} (payoff_u(U, W) + payoff_v(W))
    Also verifies Theorem E2.2 cancellation identity on EVERY (U, W) pair!
    """
    Su = sorted(S[u])
    Sv = sorted(S[v])
    Sv_T = S[v] & T[u]
    Sv_notT = sorted(S[v] - T[u])

    # C0
    c0 = sum(w[x] for x in N[u]) + sum(w[x] for x in N[v]) - sum(w[x] for x in Sv_T)

    # D1 = max_{U <= S_u} (w(N_u) - w(S_u \ U) - w((U A cap T_u) \ S_v))
    d1 = -(10 ** 18)
    for r in range(len(Su) + 1):
        for comb in itertools.combinations(Su, r):
            U = set(comb)
            ua_t = set()
            for j in U:
                ua_t.update(N[j])
            ua_t.intersection_update(T[u])
            val = sum(w[x] for x in N[u]) - sum(w[x] for x in (S[u] - U)) - sum(w[x] for x in (ua_t - Sv_T))
            if val > d1:
                d1 = val

    # D2 = max_{W0 <= S_v \ T_u} (w(N_v) - w(S_v) + w(W0) - w(W0 A cap T_v))
    d2 = -(10 ** 18)
    for r in range(len(Sv_notT) + 1):
        for comb in itertools.combinations(Sv_notT, r):
            W0 = set(comb)
            w0a_t = set()
            for j in W0:
                w0a_t.update(N[j])
            w0a_t.intersection_update(T[v])
            val = sum(w[x] for x in N[v]) - sum(w[x] for x in S[v]) + sum(w[x] for x in W0) - sum(w[x] for x in w0a_t)
            if val > d2:
                d2 = val
    c1 = d1 + d2

    # Exact 2-vertex max & cancellation identity verification over all (U, W)
    # Precompute U-side terms
    u_subsets = []
    for r in range(len(Su) + 1):
        for comb in itertools.combinations(Su, r):
            U = set(comb)
            ua_t = set()
            for j in U:
                ua_t.update(N[j])
            ua_t.intersection_update(T[u])
            u_subsets.append((U, sum(w[x] for x in (S[u] - U)), ua_t))

    w_subsets = []
    for r in range(len(Sv) + 1):
        for comb in itertools.combinations(Sv, r):
            W = set(comb)
            wa_t = set()
            for j in W:
                wa_t.update(N[j])
            wa_t.intersection_update(T[v])
            w_subsets.append((W, W & T[u], W - T[u], wa_t))

    wNu = sum(w[x] for x in N[u])
    wNv = sum(w[x] for x in N[v])
    wSv = sum(w[x] for x in S[v])

    c2_2x = -(10 ** 18)
    for U, w_Su_minus_U, ua_t in u_subsets:
        for W, W1, W0, wa_t in w_subsets:
            # Direct definition
            pu = wNu - w_Su_minus_U - sum(w[k] for k in (ua_t | W1))
            pv = wNv - (wSv - sum(w[j] for j in W)) - sum(w[k] for k in wa_t)
            lhs = pu + pv
            # Theorem E2.2 cancelled identity
            rhs = (
                wNu - w_Su_minus_U - sum(w[k] for k in (ua_t - W1))
                + wNv - wSv + sum(w[j] for j in W0) - sum(w[k] for k in wa_t)
            )
            assert lhs == rhs, f"Cancellation identity mismatch on ({u}->{v}): {lhs} != {rhs}"
            if lhs > c2_2x:
                c2_2x = lhs

    assert c2_2x <= c1 <= c0, f"Inequality chain violated: {c2_2x} <= {c1} <= {c0}"
    return c0, c1, c2_2x


# ============================================================================
# CHECK 1: Theorem E1.1 (All-d Frobenius Algebra Lift R_d = F_p[eps]/(eps^d))
# ============================================================================

def run_check_1() -> None:
    print("[CHECK 1] Theorem E1.1 — All-d Frobenius Algebra Lift R_d = F_p[eps]/(eps^d)")
    rng = random.Random(20271001)

    A4 = [[1 if (i == j or j == (i + 1) % 4) else 0 for j in range(4)] for i in range(4)]
    A5 = [[1 if (i == j or j == (i + 1) % 5) else 0 for j in range(5)] for i in range(5)]
    A_as = [[1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 1]]
    B0_as = [[1, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    B1_as = [[1, 1, 0, 1], [1, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 1]]

    chains_d2 = [
        ("C4", A4, [A4, rel_mul(A4, A4)]),
        ("C5", A5, [A5, rel_mul(A5, A5)]),
        ("Asym4", A_as, [B0_as, B1_as]),
    ]
    # Also d = 3 nested chain on C_5 (A <= A <= A^2) and Asym4 (Delta <= B0 <= B1)
    chains_d3 = [
        ("C5_d3", A5, [id_mat(5), A5, rel_mul(A5, A5)]),
        ("Asym4_d3", A_as, [id_mat(4), B0_as, B1_as]),
    ]

    for p in PRIMES:
        for name, A, Bs in chains_d2 + chains_d3:
            d = len(Bs)
            n = len(A)
            for m in range(d):
                assert rel_is_compat(A, Bs[m])
                if m > 0:
                    assert rel_leq(Bs[m - 1], Bs[m])

            # Anti-diagonal coupling M_anti[j][k] = 1 iff j + k == d - 1 (extracts eps^{d-1} coeff!)
            M_anti = [[1 if j + k == d - 1 else 0 for k in range(d)] for j in range(d)]

            # Verify isotropy of X = sum_m eps^m (M(A^o) + M(B_m^o)) on basis vectors
            Ao = rel_off(A)
            Bso = [rel_off(B) for B in Bs]
            X_basis = []
            for m in range(d):
                for i in range(n):
                    for j in range(n):
                        if Ao[i][j]:
                            vec = [(zero_mat(n), zero_mat(n)) for _ in range(d)]
                            vec[m] = (single_mat(n, i, j), zero_mat(n))
                            X_basis.append(vec)
                        if Bso[m][i][j]:
                            vec = [(zero_mat(n), zero_mat(n)) for _ in range(d)]
                            vec[m] = (zero_mat(n), single_mat(n, i, j))
                            X_basis.append(vec)
            for vx in X_basis:
                for vy in X_basis:
                    assert chan_symp(vx, vy, M_anti, p) == 0

            # Build R_d multiplication data D^(a)_j = (E_{j-a}, F_{j-a}) for j >= a else (0, 0)
            # Note: target slot a corresponds to eps^{d-1-a} orthogonal dual R_a = traceOrth(C_{d-1-a}^o).
            Es = [rand_supported(A, rng, p) for _ in range(d)]
            Fs = [rand_supported(Bs[m], rng, p) for m in range(d)]
            Cso = [rel_off(rel_union(rel_mul(A, Bs[m]), rel_mul(Bs[m], A))) for m in range(d)]
            # Under tr_{eps^{d-1}}, multiplying by U in eps^{d-1-a} R_a yields D^(a)_j = (E_{j-(d-1-a)}, F_{j-(d-1-a)})
            D_tuple = []
            R_bases = []
            for a in range(d):
                shift = d - 1 - a
                ch = []
                for j in range(d):
                    if j >= shift:
                        ch.append((Es[j - shift], Fs[j - shift]))
                    else:
                        ch.append((zero_mat(n), zero_mat(n)))
                D_tuple.append(ch)
                R_bases.append(trace_orth_basis(Cso[a]))

            G_L, G_T = gram_matrices_L_and_T(D_tuple, R_bases, n, M_anti, p)
            m_dim = len(G_L)
            for i in range(m_dim):
                for j in range(m_dim):
                    assert (G_L[i][j] + G_T[i][j]) % p == 0, f"Frobenius G_L + G_T != 0 on {name} p={p}"

            # Verify nilpotent-perturbation obstruction on C4 and C5 (d = 2):
            # At every row i, d0(i) = |A^o(i)| + |B0^o(i)| - |C0^o(i)| = 0, so every ker(Phi) vector has X0 = Y0 = 0!
            if name in ("C4", "C5") and d == 2:
                E0, E1 = Es[0], Es[1]
                F0, F1 = Fs[0], Fs[1]
                for i in range(n):
                    x0_js = [j for j in range(n) if Ao[i][j]]
                    y0_js = [j for j in range(n) if Bso[0][i][j]]
                    x1_js = [j for j in range(n) if Ao[i][j]]
                    y1_js = [j for j in range(n) if Bso[1][i][j]]
                    z0_ks = [k for k in range(n) if Cso[0][i][k]]
                    z1_ks = [k for k in range(n) if Cso[1][i][k]]
                    ncols = len(x0_js) + len(y0_js) + len(x1_js) + len(y1_js)
                    M_phi = []
                    for k in z0_ks:
                        M_phi.append(
                            [F0[j][k] for j in x0_js]
                            + [(-E0[j][k]) % p for j in y0_js]
                            + [0] * (len(x1_js) + len(y1_js))
                        )
                    for k in z1_ks:
                        M_phi.append(
                            [F1[j][k] for j in x0_js]
                            + [(-E1[j][k]) % p for j in y0_js]
                            + [F0[j][k] for j in x1_js]
                            + [(-E0[j][k]) % p for j in y1_js]
                        )
                    kb = gf_nullspace_basis(M_phi, ncols, p)
                    # Every kernel vector must vanish on eps^0 block (first len(x0_js) + len(y0_js) coords)
                    for v in kb:
                        assert all(v[t] == 0 for t in range(len(x0_js) + len(y0_js)))

    print("  PASS: Exact isotropy, exact entrywise G_L = -G_T (d = 2, 3), and nilpotent obstruction verified over p in {10007, 1000003}.")


# ============================================================================
# CHECK 2: Theorem E1.2 (Filtered 1A Exact Minimal n = 4 Asymmetry Witness)
# ============================================================================

def run_check_2() -> None:
    print("[CHECK 2] Theorem E1.2 — Filtered 2-Channel 1A Exact (8, 10) vs (10, 8) Rank Separation")
    rng = random.Random(20271002)

    A = [[1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 1]]
    B0 = [[1, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    B1 = [[1, 1, 0, 1], [1, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 1]]

    assert rel_is_compat(A, B0) and rel_is_compat(A, B1) and rel_leq(B0, B1)
    AT, B0T, B1T = mat_transpose(A), mat_transpose(B0), mat_transpose(B1)
    assert rel_is_compat(AT, B0T) and rel_is_compat(AT, B1T) and rel_leq(B0T, B1T)

    for p in PRIMES:
        for tag, Ar, B0r, B1r, exp_L, exp_T in [
            ("Asym4", A, B0, B1, 8, 10),
            ("Asym4^T", AT, B0T, B1T, 10, 8),
        ]:
            C0o = rel_off(rel_union(rel_mul(Ar, B0r), rel_mul(B0r, Ar)))
            C1o = rel_off(rel_union(rel_mul(Ar, B1r), rel_mul(B1r, Ar)))
            R0 = trace_orth_basis(C0o)
            R1 = trace_orth_basis(C1o)
            for _ in range(5):
                E00 = rand_supported(Ar, rng, p)
                F00 = rand_supported(B0r, rng, p)
                F01 = rand_supported(B0r, rng, p)
                E10 = rand_supported(Ar, rng, p)
                F10 = rand_supported(B1r, rng, p)
                E11 = rand_supported(Ar, rng, p)
                F11 = rand_supported(B1r, rng, p)
                D = [
                    [(E00, F00), (zero_mat(4), F01)],
                    [(E10, F10), (E11, F11)],
                ]
                G_L, G_T = gram_matrices_L_and_T(D, [R0, R1], 4, None, p)
                rL = gf_rank(G_L, len(G_L), p)
                rT = gf_rank(G_T, len(G_T), p)
                assert (rL, rT) == (exp_L, exp_T), f"{tag} p={p}: got {(rL, rT)} != {(exp_L, exp_T)}"

    print("  PASS: Minimal n = 4 witness achieves exact (rho(L), rho(T)) = (8, 10) and transpose (10, 8) across 5x2 draws.")


# ============================================================================
# CHECK 3: Theorem E1.3 (All-d Symmetric-F Shared-E0 Lift + Wall II Jump)
# ============================================================================

def run_check_3() -> None:
    print("[CHECK 3] Theorem E1.3 — All-d Symmetric-F Shared-E0 Congruence & Wall II Perturbation Jump")
    rng = random.Random(20271003)

    A4 = [[1 if (i == j or j == (i + 1) % 4) else 0 for j in range(4)] for i in range(4)]
    A5 = [[1 if (i == j or j == (i + 1) % 5) else 0 for j in range(5)] for i in range(5)]
    A_as = [[1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 1]]
    B0_as = [[1, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    B1_as = [[1, 1, 0, 1], [1, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 1]]
    G6_raw = build_G6_bip()
    A_g6 = [[1 if (i == j or G6_raw[i][j]) else 0 for j in range(6)] for i in range(6)]

    # Build 10 deterministic random asymmetric triples (n = 4, d = 2 and d = 3)
    rand_chains = []
    for idx in range(10):
        n = 4
        d = 2 if idx < 7 else 3
        Ar = [[1 if (i == j or rng.randrange(100) < 35) else 0 for j in range(n)] for i in range(n)]
        Bs = [id_mat(n) for _ in range(d)]
        for i in range(n):
            for j in range(n):
                if i != j and Ar[j][i] == 0:
                    lvl = rng.randrange(d + 1)
                    for m in range(lvl, d):
                        Bs[m][i][j] = 1
        rand_chains.append((f"Rand_{idx}_d{d}", Ar, Bs))

    all_chains = [
        ("C4", A4, [A4, rel_mul(A4, A4)]),
        ("C5", A5, [A5, rel_mul(A5, A5)]),
        ("Asym4", A_as, [B0_as, B1_as]),
        ("Asym4_d3", A_as, [id_mat(4), B0_as, B1_as]),
        ("G6_bip", A_g6, [A_g6, rel_mul(A_g6, A_g6)]),
    ] + rand_chains

    for p in PRIMES:
        for name, Ar, Bs in all_chains:
            n = len(Ar)
            d = len(Bs)
            Cso = [rel_off(rel_union(rel_mul(Ar, Bs[m]), rel_mul(Bs[m], Ar))) for m in range(d)]
            R_bases = [trace_orth_basis(Cso[m]) for m in range(d)]
            # Symmetric F_{a, b} = F_{b, a} in M(B_{min(a, b)})
            F_mat = [[zero_mat(n) for _ in range(d)] for _ in range(d)]
            for a in range(d):
                for b in range(a, d):
                    Fab = rand_supported(Bs[a], rng, p)
                    F_mat[a][b] = Fab
                    F_mat[b][a] = Fab

            # Test both E0 = I and E0 = generic in M(A)
            for E_use, is_id in [(id_mat(n), True), (rand_supported(Ar, rng, p), False)]:
                D = [
                    [(E_use if j == a else zero_mat(n), F_mat[a][j]) for j in range(d)]
                    for a in range(d)
                ]
                # Exact basepoint commutant [D^(a), D^(b)] = 0 when E0 = I!
                if is_id:
                    for a in range(d):
                        for b in range(d):
                            br = chan_bracket(D[a], D[b], None, p)
                            assert br == zero_mat(n)
                # Exact entrywise Gram identity G_L + G_T == 0 (mod p)!
                G_L, G_T = gram_matrices_L_and_T(D, R_bases, n, None, p)
                m_dim = len(G_L)
                for i in range(m_dim):
                    for j in range(m_dim):
                        assert (G_L[i][j] + G_T[i][j]) % p == 0, f"SymF G_L+G_T!=0 on {name}"

                # On C4 and C5 (d=2): verify Phi surjectivity (codim = 0)
                if name in ("C4", "C5") and d == 2:
                    Ao = rel_off(Ar)
                    B0o, B1o = rel_off(Bs[0]), rel_off(Bs[1])
                    for i in range(n):
                        x0_js = [j for j in range(n) if Ao[i][j]]
                        y0_js = [j for j in range(n) if B0o[i][j]]
                        x1_js = [j for j in range(n) if Ao[i][j]]
                        y1_js = [j for j in range(n) if B1o[i][j]]
                        z0_ks = [k for k in range(n) if Cso[0][i][k]]
                        z1_ks = [k for k in range(n) if Cso[1][i][k]]
                        ncols = len(x0_js) + len(y0_js) + len(x1_js) + len(y1_js)
                        M_phi = []
                        for k in z0_ks:
                            M_phi.append(
                                [F_mat[0][0][j][k] for j in x0_js]
                                + [(-E_use[j][k]) % p for j in y0_js]
                                + [F_mat[0][1][j][k] for j in x1_js]
                                + [0] * len(y1_js)
                            )
                        for k in z1_ks:
                            M_phi.append(
                                [F_mat[1][0][j][k] for j in x0_js]
                                + [0] * len(y0_js)
                                + [F_mat[1][1][j][k] for j in x1_js]
                                + [(-E_use[j][k]) % p for j in y1_js]
                            )
                        assert gf_rank(M_phi, ncols, p) == len(z0_ks) + len(z1_ks)

                # On G6_bip (d=2): verify exact Wall II perturbation rank jump rL(E+k) > rT(E)!
                if name == "G6_bip" and d == 2:
                    rL_E = gf_rank(G_L, m_dim, p)
                    rT_E = gf_rank(G_T, m_dim, p)
                    assert rL_E == rT_E
                    Ao = rel_off(Ar)
                    B0o, B1o = rel_off(Bs[0]), rel_off(Bs[1])
                    k_bases = []
                    for i in range(n):
                        x0_js = [j for j in range(n) if Ao[i][j]]
                        y0_js = [j for j in range(n) if B0o[i][j]]
                        x1_js = [j for j in range(n) if Ao[i][j]]
                        y1_js = [j for j in range(n) if B1o[i][j]]
                        z0_ks = [k for k in range(n) if Cso[0][i][k]]
                        z1_ks = [k for k in range(n) if Cso[1][i][k]]
                        ncols = len(x0_js) + len(y0_js) + len(x1_js) + len(y1_js)
                        M_phi = []
                        for k in z0_ks:
                            M_phi.append(
                                [F_mat[0][0][j][k] for j in x0_js]
                                + [(-E_use[j][k]) % p for j in y0_js]
                                + [F_mat[0][1][j][k] for j in x1_js]
                                + [0] * len(y1_js)
                            )
                        for k in z1_ks:
                            M_phi.append(
                                [F_mat[1][0][j][k] for j in x0_js]
                                + [0] * len(y0_js)
                                + [F_mat[1][1][j][k] for j in x1_js]
                                + [(-E_use[j][k]) % p for j in y1_js]
                            )
                        kb = gf_nullspace_basis(M_phi, ncols, p)
                        k_bases.append((x0_js, y0_js, x1_js, y1_js, kb))
                    P_pert = []
                    for a in range(2):
                        X0 = [row[:] for row in D[a][0][0]]
                        Y0 = [row[:] for row in D[a][0][1]]
                        X1 = [row[:] for row in D[a][1][0]]
                        Y1 = [row[:] for row in D[a][1][1]]
                        for i in range(n):
                            x0_js, y0_js, x1_js, y1_js, kb = k_bases[i]
                            for v in kb:
                                c = rng.randrange(1, p)
                                off = 0
                                for idx, j in enumerate(x0_js):
                                    X0[i][j] = (X0[i][j] + c * v[off + idx]) % p
                                off += len(x0_js)
                                for idx, j in enumerate(y0_js):
                                    Y0[i][j] = (Y0[i][j] + c * v[off + idx]) % p
                                off += len(y0_js)
                                for idx, j in enumerate(x1_js):
                                    X1[i][j] = (X1[i][j] + c * v[off + idx]) % p
                                off += len(x1_js)
                                for idx, j in enumerate(y1_js):
                                    Y1[i][j] = (Y1[i][j] + c * v[off + idx]) % p
                        P_pert.append([(X0, Y0), (X1, Y1)])
                    G_LP, G_TP = gram_matrices_L_and_T(P_pert, R_bases, n, None, p)
                    rL_P = gf_rank(G_LP, m_dim, p)
                    rT_P = gf_rank(G_TP, m_dim, p)
                    if is_id:
                        assert (rL_E, rT_E, rL_P, rT_P) == (0, 0, 6, 6), (rL_E, rT_E, rL_P, rT_P)
                    else:
                        assert (rL_E, rT_E, rL_P, rT_P) == (8, 8, 12, 14), (rL_E, rT_E, rL_P, rT_P)

        # Verify exact 1B+ anti-commutator identity when E1 != 0 and F01 != 0 on Asym4!
        C0o = rel_off(rel_union(rel_mul(A_as, B0_as), rel_mul(B0_as, A_as)))
        C1o = rel_off(rel_union(rel_mul(A_as, B1_as), rel_mul(B1_as, A_as)))
        R0, R1 = trace_orth_basis(C0o), trace_orth_basis(C1o)
        E0 = rand_supported(A_as, rng, p)
        E1 = rand_supported(A_as, rng, p)
        F0 = rand_supported(B0_as, rng, p)
        F01 = rand_supported(B0_as, rng, p)
        F1 = rand_supported(B1_as, rng, p)
        M_cross = [[0, 1], [1, 0]]
        D_1bp = [[(zero_mat(4), F01), (E0, F0)], [(E0, F0), (E1, F1)]]
        G_L, G_T = gram_matrices_L_and_T(D_1bp, [R0, R1], 4, M_cross, p)
        basis_tagged = [(0, single_mat(4, a, b)) for (a, b) in R0] + [(1, single_mat(4, a, b)) for (a, b) in R1]
        for i, (ti, Ui) in enumerate(basis_tagged):
            for j, (tj, Vj) in enumerate(basis_tagged):
                # Exact theoretical formula for (Omega_L + Omega_T)(U, V):
                # -tr(U0 (F01 V1 E1 + E1 V1 F01)) + tr(U1 (E1 V0 F01 + F01 V0 E1))
                expected = 0
                if ti == 0 and tj == 1:
                    t1 = mat_mul(F01, mat_mul(Vj, E1, p), p)
                    t2 = mat_mul(E1, mat_mul(Vj, F01, p), p)
                    expected = (-mat_trace(mat_mul(Ui, mat_add(t1, t2, p), p), p)) % p
                elif ti == 1 and tj == 0:
                    t1 = mat_mul(E1, mat_mul(Vj, F01, p), p)
                    t2 = mat_mul(F01, mat_mul(Vj, E1, p), p)
                    expected = mat_trace(mat_mul(Ui, mat_add(t1, t2, p), p), p)
                assert (G_L[i][j] + G_T[i][j]) % p == expected

    print("  PASS: All-d Symmetric-F G_L = -G_T, basepoint commutant, Phi surjectivity, Wall II jump (0->6, 8->12/14), and 1B+ anti-commutator verified.")


# ============================================================================
# CHECK 4: Theorems E2.1 & E2.2 (Cycle Telescoping & Circulation Bound)
# ============================================================================

def verify_cycle_telescoping_exhaustive(A: list[list[int]], w: list[int], cyc: tuple[int, ...]) -> None:
    N, S, T = build_shells(A)
    k = len(cyc)
    for idx in range(k):
        assert cyc[(idx + 1) % k] in N[cyc[idx]]
    cyc_set = set(cyc)
    # Enumerate all subsets U_idx <= S[cyc[idx]]
    all_u_lists = []
    for v in cyc:
        Sv = sorted(S[v])
        subs = []
        for r in range(len(Sv) + 1):
            for comb in itertools.combinations(Sv, r):
                subs.append(set(comb))
        all_u_lists.append(subs)

    crude_bound = sum(
        sum(w[x] for x in N[cyc[idx]]) - sum(w[x] for x in (S[cyc[(idx + 1) % k]] & T[cyc[idx]]))
        for idx in range(k)
    )
    max_lhs = -(10 ** 18)
    for U_tuple in itertools.product(*all_u_lists):
        U_map = {cyc[idx]: U_tuple[idx] for idx in range(k)}
        lhs = sum(payoff_at_vertex(N, S, T, w, cyc[idx], U_map) for idx in range(k))
        rhs = 0
        for idx in range(k):
            vi = cyc[idx]
            vprev = cyc[(idx - 1) % k]
            vnext = cyc[(idx + 1) % k]
            Ui = U_tuple[idx]
            Ui_not_Tprev = Ui - T[vprev]
            # P_i(U) = ((U_i A) u union_{x in N[vi] cap cyc} U_x) cap T[vi]
            Pi = set()
            for j in Ui:
                Pi.update(N[j])
            for x in N[vi]:
                if x in cyc_set:
                    Pi.update(U_map[x])
            Pi.intersection_update(T[vi])
            U_next_1 = U_tuple[(idx + 1) % k] & T[vi]
            assert U_next_1.issubset(Pi)
            rhs += (
                sum(w[x] for x in N[vi])
                - sum(w[x] for x in S[vi])
                + sum(w[x] for x in Ui_not_Tprev)
                - sum(w[x] for x in (Pi - U_next_1))
            )
        assert lhs == rhs, f"Cycle telescoping mismatch: {lhs} != {rhs}"
        assert lhs <= crude_bound
        if lhs > max_lhs:
            max_lhs = lhs


def run_check_4() -> None:
    print("[CHECK 4] Theorems E2.1 & E2.2 — Exhaustive Cycle Telescoping Identity & Eulerian Circulation Certificates")

    # 1. Exhaustive binary verification of the exact Directed C_4 Telescoping Identity on G6_bip and C_7(1,2)
    G6 = build_G6_bip()
    assert check_c3_free(G6)
    verify_cycle_telescoping_exhaustive(G6, [3, 3, 3, 1, 1, 1], (0, 3, 1, 5))

    C7 = circulant_adj(7, [1, 2])
    assert check_c3_free(C7)
    verify_cycle_telescoping_exhaustive(C7, [1, 10, 1, 1, 8, 2, 4], (0, 2, 4, 6))

    # 2. Exact Eulerian Circulation Bound sum_{i in C} (w(N_{v_i}) - w(S_{v_{i+1}} cap T_{v_i})) <= 0
    #    on ALL FIVE witnesses!
    N3 = circulant_adj(11, [1, 2, 4])
    assert check_c3_free(N3)
    K55 = build_complete_bip_circ(5, 3)
    assert check_c3_free(K55)

    circ_cases = [
        ("G6_bip", G6, [3, 3, 3, 1, 1, 1], (0, 3, 1, 5), -4),
        ("N3_RED", N3, [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], (0, 1, 5, 9), -26),
        ("N3_BLUE", N3, [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], (0, 4, 8, 10), -550),
        ("K55_d3", K55, [5, 5, 5, 5, 5, 2, 2, 2, 2, 2], (0, 5, 1, 8), -6),
        ("C7(1,2)", C7, [1, 10, 1, 1, 8, 2, 4], (0, 2, 4, 6, 1, 3, 5), 0),
    ]
    for name, A, w, cyc, expected in circ_cases:
        N, S, T = build_shells(A)
        k = len(cyc)
        total = 0
        for idx in range(k):
            u = cyc[idx]
            v = cyc[(idx + 1) % k]
            assert v in N[u], f"Not a cycle edge {u}->{v} on {name}"
            total += sum(w[x] for x in N[u]) - sum(w[x] for x in (S[v] & T[u]))
        assert total == expected and total <= 0, f"{name}: got {total}, expected {expected}"

    print("  PASS: Exhaustive C_4 telescoping identity & 5 exact Eulerian circulation certificates (-4, -26, -550, -6, 0) verified.")


# ============================================================================
# CHECK 5: Theorem E2.3 (Exact Rational Separations & Exact Arc Certificates)
# ============================================================================

def run_check_5() -> None:
    print("[CHECK 5] Theorem E2.3 — Exact Refutations of Fixed alpha=1/2 Alone & Crude Bound C0")

    # 1. Fixed alpha = 1/2 alone REFUTED on C_7(1, 2), w = [1, 10, 1, 1, 8, 2, 4] (sum 27)
    C7 = circulant_adj(7, [1, 2])
    w_c7 = [1, 10, 1, 1, 8, 2, 4]
    assert sum(w_c7) == 27
    N7, S7, T7 = build_shells(C7)
    s1_c7 = [exact_single_max(N7, S7, T7, w_c7, i)[0] for i in range(7)]
    assert min(s1_c7) == -3, f"Expected min singleMax = -3, got {s1_c7}"
    arc_vals_c7 = []
    for u in range(7):
        for v in sorted(N7[u]):
            _, _, c2_2x = exact_arc_half_and_decoupled(N7, S7, T7, w_c7, u, v)
            arc_vals_c7.append(c2_2x)
    assert len(arc_vals_c7) == 14
    assert min(arc_vals_c7) == 1, f"Expected min alpha=1/2 2x val = +1, got {min(arc_vals_c7)}"

    # 2. Crude bound C0 REFUTED while C1 (D1 + D2) <= 0 holds on K55_d3, w = [5,5,5,5,5,2,2,2,2,2] (sum 35)
    K55 = build_complete_bip_circ(5, 3)
    w_k55 = [5, 5, 5, 5, 5, 2, 2, 2, 2, 2]
    assert sum(w_k55) == 35
    Nk, Sk, Tk = build_shells(K55)
    s1_k55 = [exact_single_max(Nk, Sk, Tk, w_k55, i)[0] for i in range(10)]
    assert min(s1_k55) == 2, f"Expected min singleMax = +2, got {s1_k55}"
    c0_list, c1_list, c2_list = [], [], []
    for u in range(10):
        for v in sorted(Nk[u]):
            c0, c1, c2 = exact_arc_half_and_decoupled(Nk, Sk, Tk, w_k55, u, v)
            c0_list.append(c0)
            c1_list.append(c1)
            c2_list.append(c2)
    assert len(c0_list) == 25
    assert min(c0_list) == 1, f"Expected min C0 = +1, got {min(c0_list)}"
    assert min(c1_list) == -1, f"Expected min C1 = -1, got {min(c1_list)}"
    assert min(c2_list) == -3, f"Expected min C2(1/2) = -3, got {min(c2_list)}"

    # 3. Exact C1 & C2(1/2) arc certification on G6_bip, N3_RED, and N3_BLUE
    G6 = build_G6_bip()
    w_g6 = [3, 3, 3, 1, 1, 1]
    Ng, Sg, Tg = build_shells(G6)
    assert min(exact_single_max(Ng, Sg, Tg, w_g6, i)[0] for i in range(6)) == 1
    # Arc 3 -> 1 is in G6_bip (h=1 has 3+(1+2)%3 = 3 -> 1)
    assert 1 in Ng[3]
    c0_g6, c1_g6, c2_g6 = exact_arc_half_and_decoupled(Ng, Sg, Tg, w_g6, 3, 1)
    assert (c0_g6, c1_g6, c2_g6) == (-1, -1, -2), (c0_g6, c1_g6, c2_g6)

    N3 = circulant_adj(11, [1, 2, 4])
    Nn, Sn, Tn = build_shells(N3)
    w_red = [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1]
    assert min(exact_single_max(Nn, Sn, Tn, w_red, i)[0] for i in range(11)) == 1
    _, c1_red, c2_red = exact_arc_half_and_decoupled(Nn, Sn, Tn, w_red, 10, 3)
    assert (c1_red, c2_red) == (-13, -17), (c1_red, c2_red)

    w_blue = [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]
    assert min(exact_single_max(Nn, Sn, Tn, w_blue, i)[0] for i in range(11)) > 0
    _, c1_blue, c2_blue = exact_arc_half_and_decoupled(Nn, Sn, Tn, w_blue, 8, 10)
    assert (c1_blue, c2_blue) == (-364, -365), (c1_blue, c2_blue)

    print("  PASS: C_7(1,2) fixed-half refutation (+1 vs -3), K55_d3 C0 refutation (+1 vs C1=-1, C2=-3), and G6/N3 exact certificates verified.")


# ============================================================================
# CHECK 6: Theorems E3.1 & E3.2 (Harmonic Arc & Weighted SNC_3 on diam <= 3 K_{H,L})
# ============================================================================

def run_check_6() -> None:
    print("[CHECK 6] Theorems E3.1 & E3.2 — Weighted Harmonic Arc Identity & Real-Weighted SNC_3 on Diam <= 3 K_{H,L}")
    rng = random.Random(20271006)

    families = [
        ("K33_2", 3, build_complete_bip_circ(3, 2)),
        ("K44_2", 4, build_complete_bip_circ(4, 2)),
        ("K44_3", 4, build_complete_bip_circ(4, 3)),
        ("K55_2", 5, build_complete_bip_circ(5, 2)),
        ("K55_3", 5, build_complete_bip_circ(5, 3)),
        ("K66_3", 6, build_complete_bip_circ(6, 3)),
        ("Paley_K77", 7, build_paley_K77()),
    ]

    case1_hits = 0
    case2_hits = 0

    for name, m, A in families:
        n = 2 * m
        assert check_c3_free(A)
        N, S, T = build_shells(A)
        H = list(range(m))
        L = list(range(m, n))
        # Confirm diameter <= 3 complete oriented bipartite shell structure
        for h in H:
            assert S[h] == set(H) - {h}
            assert T[h] == set(L) - N[h]
            assert len(N[h]) > 0
        for l in L:
            assert S[l] == set(L) - {l}
            assert T[l] == set(H) - N[l]
            assert len(N[l]) > 0

        for trial in range(50):
            if trial == 0:
                w = [1] * n
            elif trial < 20:
                # Skew H heavier or L heavier to hit both cases robustly
                w = [rng.randint(1, 50) for _ in range(m)] + [rng.randint(1, 10) for _ in range(m)]
            elif trial < 35:
                w = [rng.randint(1, 10) for _ in range(m)] + [rng.randint(1, 50) for _ in range(m)]
            else:
                w = [rng.randint(1, 1000) for _ in range(n)]

            # Normalize orientation WLOG W_H >= W_L by swapping part labels if needed
            WH = sum(w[h] for h in H)
            WL = sum(w[l] for l in L)
            if WH >= WL:
                Hp, Lp = H, L
            else:
                Hp, Lp = L, H
                WH, WL = WL, WH

            # Exact Theorem E3.1 normalized harmonic sum == 0
            harm_sum = Fraction(0)
            harm_arc = None
            for l in Lp:
                wQl = sum(w[h] for h in N[l])
                y_l = Fraction(wQl, WH)
                for h in N[l]:
                    wPh = sum(w[x] for x in N[h])
                    x_h = Fraction(wPh, WL)
                    term = Fraction(1, 1) * WH * Fraction(1, wQl) - Fraction(1, 1) * WL * Fraction(1, WL - wPh)
                    harm_sum += Fraction(w[l] * w[h], 1) * term
                    if x_h + y_l <= 1 and harm_arc is None:
                        harm_arc = (l, h, x_h, y_l)
            assert harm_sum == 0, f"Harmonic identity failed on {name}: {harm_sum}"
            assert harm_arc is not None

            # Verify exact Theorem E3.2 proof inequalities!
            l, h, x_h, y_l = harm_arc
            M3 = [
                2 * sum(w[x] for x in N[v]) - sum(w[x] for x in S[v]) - sum(w[x] for x in T[v])
                for v in range(n)
            ]
            if y_l <= Fraction(1, 2):
                case1_hits += 1
                lhs = Fraction(M3[h] + M3[l], 1)
                rhs = (2 * y_l - 1) * (2 * WH - WL)
                assert lhs <= rhs <= 0, f"Case 1 bound failed on {name}: {lhs} <= {rhs} <= 0"
                assert min(M3[h], M3[l]) <= 0
            else:
                case2_hits += 1
                assert x_h < Fraction(1, 2)
                l_prime = next(iter(N[h]))
                lhs = Fraction(3 * M3[h] + M3[l_prime], 1)
                rhs = (10 * x_h - 4) * WL - WH
                assert lhs <= rhs < WL - WH <= 0, f"Case 2 bound failed on {name}"
                assert min(M3[h], M3[l_prime]) < 0

    assert case1_hits > 0 and case2_hits > 0
    print(f"  PASS: Exact harmonic sum == 0 and Theorem E3.2 verified across 350 trials (Case 1: {case1_hits}, Case 2: {case2_hits}).")


# ============================================================================
# CHECK 7: Theorem E3.3 (Prime-Cyclic Z_p No-Split & Bipartite CFZ Lift)
# ============================================================================

def run_check_7() -> None:
    print("[CHECK 7] Theorem E3.3 — Prime-Cyclic Z_p Bipartite No-Split & Compatible Bipartite CFZ Lift")

    # 1. Exhaustive check over ALL non-empty disjoint (S_P, S_Q) in Z_p (p = 3, 5, 7)
    checked_pairs = 0
    for p in (3, 5, 7):
        verts = list(range(p))
        for rP in range(1, p):
            for sP in itertools.combinations(verts, rP):
                SP = set(sP)
                neg_SP = {(-x) % p for x in SP}
                avail_Q = [x for x in verts if x not in neg_SP]
                for rQ in range(1, len(avail_Q) + 1):
                    for sQ in itertools.combinations(avail_Q, rQ):
                        SQ = set(sQ)
                        checked_pairs += 1
                        PQ = {(a + b) % p for a in SP for b in SQ}
                        PQP = {(a + b) % p for a in PQ for b in SP}
                        cond1 = len(PQP - SP) < len(SP)
                        cond2 = all(len(PQ - {(y - q) % p for y in SQ}) < len(SQ) for q in SQ)
                        assert not (cond1 and cond2), f"Z_{p} counterexample: SP={SP}, SQ={SQ}"

    # 2. Verify compatible bipartite CFZ k=1 lift (A_bip, B_bip) on H u L for G6_bip and K55_d3
    for name, m, A_raw in [("G6_bip", 3, build_G6_bip()), ("K55_d3", 5, build_complete_bip_circ(5, 3))]:
        n = 2 * m
        A_bip = [[1 if (i == j or A_raw[i][j]) else 0 for j in range(n)] for i in range(n)]
        # PQ restricted to H x H
        B_bip = [row[:] for row in A_bip]
        for h in range(m):
            for l in range(m, n):
                if A_raw[h][l]:
                    for h2 in range(m):
                        if A_raw[l][h2]:
                            B_bip[h][h2] = 1
        assert rel_is_compat(A_bip, B_bip)
        C_bip = rel_union(rel_mul(A_bip, B_bip), rel_mul(B_bip, A_bip))
        Ao, Bo, Co = rel_off(A_bip), rel_off(B_bip), rel_off(C_bip)
        # Check exact row formula at h in H: |A^o(h)| + |B^o(h)| - |C^o(h)| == |P(h)| - |(PQP)(h) \ P(h)|
        for h in range(m):
            Ph = {l for l in range(m, n) if A_raw[h][l]}
            PQh = {h2 for l in Ph for h2 in range(m) if A_raw[l][h2]}
            PQPh = {l2 for h2 in PQh for l2 in range(m, n) if A_raw[h2][l2]}
            cfz_h = sum(Ao[h]) + sum(Bo[h]) - sum(Co[h])
            expected_h = len(Ph) - len(PQPh - Ph)
            assert cfz_h == expected_h
        # Check exact row formula at l in L: |A^o(l)| + |B^o(l)| - |C^o(l)| == |Q(l)| - |QPQ(l)\Q(l)| - |QP(l)\{l}|
        for l in range(m, n):
            Ql = {h for h in range(m) if A_raw[l][h]}
            QPl = {l2 for h in Ql for l2 in range(m, n) if A_raw[h][l2]}
            QPQl = {h2 for l2 in QPl for h2 in range(m) if A_raw[l2][h2]}
            cfz_l = sum(Ao[l]) + sum(Bo[l]) - sum(Co[l])
            expected_l = len(Ql) - len(QPQl - Ql) - len(QPl - {l})
            assert cfz_l == expected_l

    print(f"  PASS: Exhaustive Z_p (p=3,5,7) no-split ({checked_pairs} pairs, 0 hits) and bipartite CFZ lift identities verified.")


def main() -> None:
    print("=" * 84)
    print("W2-A-BLUE EXACT-ARITHMETIC VERIFICATION SUITE (ZERO FLOATS, PURE STDLIB)")
    print("=" * 84)
    run_check_1()
    run_check_2()
    run_check_3()
    run_check_4()
    run_check_5()
    run_check_6()
    run_check_7()
    print("=" * 84)
    print("ALL 7 EXACT CHECKS PASSED WITH ZERO ERRORS!")
    print("=" * 84)


if __name__ == "__main__":
    main()
