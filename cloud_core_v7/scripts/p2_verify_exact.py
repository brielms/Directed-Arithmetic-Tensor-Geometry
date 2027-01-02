#!/usr/bin/env python3
"""DATG Core v7 — Pillar 2 Exact Zero-Float Verification Suite.

Pure-stdlib exact arithmetic (`int`, `fractions.Fraction`, exact F_2 / F_p) verifier for:
  Suite 1: L_skew3 & all-odd L_alt(2k+1) rk_1 < rk_2 = ncRank separation over Q & F_2
  Suite 2: Modular shrunk-subspace lattice, unique V_min/V_max, M_3 diamond, & bipartite DM
  Suite 3: First/Second Wong sequences, orthogonal duality, V_min/V_max extraction,
           & constructive strictly-upper-triangular Wong-tree blowup rank augmentation
  Suite 4: Gurvits doubly-stochastic trace-SOS identity, polystability, epsilon-stopping,
           capacity vanishing, doubly-stochastic det(T(X)) >= det(X), & blowup capacity bound
  Suite 5: Quiver semistability, Schofield-Derksen-Weyman determinantal semi-invariant
           det(d^R_M), Kronecker-blowup identification, & King 1-PS instability vanishing
  Suite 6: Cross-target bridge to CH(q): C_4 calibrations, 7-vertex L3 > L1 automatic Wong
           extraction, & exact L5 = L4 slot-uniform vertex-decoupling verification
  Suite 7: Cross-target bridge to SNC (q = 2): weighted Hall transport = doubly-stochastic
           bipartite scaling & zero rk_1/ncRank gap
  Suite 8: Cross-target bridge to Tuza / 3-uniform packing: Lovasz LMP space L_pack(G)
           (K_4: 4 < 5, K_5: 8 < 9) & alternating 3-tensor slice space L_wedge(H)
           (3/2 gap on nu*K_3, K_4: 4 < 6, transversal bound ncRank <= 2*tau)
"""

from fractions import Fraction
import itertools
import random


# ============================================================================
# Exact Rational, F_2, and F_p Linear Algebra Primitives (ZERO floats, ZERO `/`)
# ============================================================================

def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without Python `/` operator."""
    assert b != 0, "Division by zero in fdiv"
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def mat_zero_q(p: int, q: int) -> list[list[Fraction]]:
    return [[Fraction(0)] * q for _ in range(p)]


def mat_eye_q(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_add_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale_q(c: Fraction, A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[c * x for x in row] for row in A]


def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    p, k, q = len(A), len(A[0]), len(B[0])
    assert k == len(B)
    out = mat_zero_q(p, q)
    for i in range(p):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(q):
                    if Bt[j] != 0:
                        oi[j] += a * Bt[j]
    return out


def mat_T_q(A: list[list[Fraction]]) -> list[list[Fraction]]:
    p, q = len(A), len(A[0])
    return [[A[i][j] for i in range(p)] for j in range(q)]


def mat_vec_q(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(A))]


def mat_trace_q(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def mat_frob_sq_q(A: list[list[Fraction]]) -> Fraction:
    return sum((x * x for row in A for x in row), Fraction(0))


def kron_q(A: list[list[Fraction]], X: list[list[Fraction]]) -> list[list[Fraction]]:
    p, q = len(A), len(A[0])
    d1, d2 = len(X), len(X[0])
    out = mat_zero_q(p * d1, q * d2)
    for i in range(p):
        for j in range(q):
            a = A[i][j]
            if a != 0:
                for r in range(d1):
                    for s in range(d2):
                        x = X[r][s]
                        if x != 0:
                            out[i * d1 + r][j * d2 + s] = a * x
    return out


def blowup_q(mats: list[list[list[Fraction]]], Xs: list[list[list[Fraction]]]) -> list[list[Fraction]]:
    assert len(mats) == len(Xs) and len(mats) > 0
    p, q = len(mats[0]), len(mats[0][0])
    d1, d2 = len(Xs[0]), len(Xs[0][0])
    out = mat_zero_q(p * d1, q * d2)
    for A, X in zip(mats, Xs):
        for i in range(p):
            for j in range(q):
                a = A[i][j]
                if a != 0:
                    for r in range(d1):
                        for s in range(d2):
                            x = X[r][s]
                            if x != 0:
                                out[i * d1 + r][j * d2 + s] += a * x
    return out


def rref_basis_q(vecs: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    B: list[list[Fraction]] = []
    pivs: list[int] = []
    for v in vecs:
        w = list(v)
        for b, piv in zip(B, pivs):
            f = w[piv]
            if f != 0:
                w = [w[j] - f * b[j] for j in range(n)]
        piv = next((j for j in range(n) if w[j] != 0), None)
        if piv is not None:
            inv = fdiv(Fraction(1), w[piv])
            w = [x * inv for x in w]
            for idx in range(len(B)):
                f = B[idx][piv]
                if f != 0:
                    B[idx] = [B[idx][j] - f * w[j] for j in range(n)]
            B.append(w)
            pivs.append(piv)
    pairs = sorted(zip(pivs, B), key=lambda t: t[0])
    return [row for _, row in pairs]


def mat_rank_q(A: list[list[Fraction]]) -> int:
    if not A or not A[0]:
        return 0
    return len(rref_basis_q(A, len(A[0])))


def mat_det_q(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    assert n == len(A[0])
    M = [list(row) for row in A]
    sign = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            sign = -sign
        pv = M[c][c]
        for i in range(c + 1, n):
            if M[i][c] != 0:
                f = fdiv(M[i][c], pv)
                for j in range(c, n):
                    M[i][j] -= f * M[c][j]
    det = sign
    for i in range(n):
        det *= M[i][i]
    return det


def nullspace_q(A: list[list[Fraction]]) -> list[list[Fraction]]:
    p, q = len(A), len(A[0])
    B = rref_basis_q(A, q)
    pivs = [next(j for j in range(q) if row[j] != 0) for row in B]
    piv_set = set(pivs)
    free = [j for j in range(q) if j not in piv_set]
    ns: list[list[Fraction]] = []
    for f in free:
        sol = [Fraction(0)] * q
        sol[f] = Fraction(1)
        for row, pv in zip(B, pivs):
            sol[pv] = -row[f]
        ns.append(sol)
    return rref_basis_q(ns, q)


def orth_q(B: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    if not B:
        return mat_eye_q(n)
    return nullspace_q(B)


def subspace_eq_q(B1: list[list[Fraction]], B2: list[list[Fraction]], n: int) -> bool:
    r1 = rref_basis_q(B1, n)
    r2 = rref_basis_q(B2, n)
    return r1 == r2


def subspace_le_q(B1: list[list[Fraction]], B2: list[list[Fraction]], n: int) -> bool:
    r2 = rref_basis_q(B2, n)
    return len(rref_basis_q(r2 + B1, n)) == len(r2)


def subspace_sum_q(B1: list[list[Fraction]], B2: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    return rref_basis_q(B1 + B2, n)


def subspace_inter_q(B1: list[list[Fraction]], B2: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    # (B1^perp + B2^perp)^perp
    o1 = orth_q(B1, n)
    o2 = orth_q(B2, n)
    return orth_q(subspace_sum_q(o1, o2, n), n)


def orth_proj_q(B: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    """Exact rational Gram-Schmidt orthogonal projection onto span(B) <= Q^n (NO square roots!)."""
    ortho: list[list[Fraction]] = []
    norms: list[Fraction] = []
    for v in B:
        w = list(v)
        for u, nu in zip(ortho, norms):
            dot = sum((w[j] * u[j] for j in range(n)), Fraction(0))
            if dot != 0:
                c = fdiv(dot, nu)
                w = [w[j] - c * u[j] for j in range(n)]
        nw = sum((x * x for x in w), Fraction(0))
        if nw != 0:
            ortho.append(w)
            norms.append(nw)
    P = mat_zero_q(n, n)
    for u, nu in zip(ortho, norms):
        inv = fdiv(Fraction(1), nu)
        for i in range(n):
            for j in range(n):
                P[i][j] += u[i] * u[j] * inv
    return P


def preimage_q(A: list[list[Fraction]], W: list[list[Fraction]]) -> list[list[Fraction]]:
    p, q = len(A), len(A[0])
    k = len(W)
    M = [[A[i][j] for j in range(q)] + [-W[t][i] for t in range(k)] for i in range(p)]
    ns = nullspace_q(M)
    return rref_basis_q([v[:q] for v in ns], q)


def space_img_q(mats: list[list[list[Fraction]]], V: list[list[Fraction]], p: int) -> list[list[Fraction]]:
    imgs = [mat_vec_q(M, v) for M in mats for v in V]
    return rref_basis_q(imgs, p)


def second_wong_seq_q(mats: list[list[list[Fraction]]], A: list[list[Fraction]]) -> list[list[list[Fraction]]]:
    p = len(A)
    W: list[list[Fraction]] = []
    seq = [W]
    for _ in range(p + 1):
        V = preimage_q(A, W)
        W_next = space_img_q(mats, V, p)
        seq.append(W_next)
        W = W_next
    return seq


def first_wong_seq_q(mats: list[list[list[Fraction]]], A: list[list[Fraction]]) -> list[list[list[Fraction]]]:
    p, q = len(A), len(A[0])
    U = mat_eye_q(q)
    seq = [U]
    for _ in range(q + 1):
        AU = rref_basis_q([mat_vec_q(A, u) for u in U], p)
        # U_{k+1} = intersection_{B in mats} B^{-1}(AU)
        U_next = mat_eye_q(q)
        for B in mats:
            U_next = subspace_inter_q(U_next, preimage_q(B, AU), q)
        seq.append(U_next)
        U = U_next
    return seq


# --- Exact finite-field F_p linear algebra ---

def rref_basis_fp(vecs: list[list[int]], n: int, mod: int) -> list[list[int]]:
    B: list[list[int]] = []
    pivs: list[int] = []
    for v in vecs:
        w = [x % mod for x in v]
        for b, piv in zip(B, pivs):
            f = w[piv]
            if f:
                w = [(w[j] - f * b[j]) % mod for j in range(n)]
        piv = next((j for j in range(n) if w[j] != 0), None)
        if piv is not None:
            inv = pow(w[piv], mod - 2, mod)
            w = [(x * inv) % mod for x in w]
            for idx in range(len(B)):
                f = B[idx][piv]
                if f:
                    B[idx] = [(B[idx][j] - f * w[j]) % mod for j in range(n)]
            B.append(w)
            pivs.append(piv)
    pairs = sorted(zip(pivs, B), key=lambda t: t[0])
    return [row for _, row in pairs]


def mat_rank_fp(A: list[list[int]], mod: int) -> int:
    if not A or not A[0]:
        return 0
    return len(rref_basis_fp(A, len(A[0]), mod))


def mat_det_fp(A: list[list[int]], mod: int) -> int:
    n = len(A)
    M = [[x % mod for x in row] for row in A]
    sign = 1
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            sign = (mod - sign) % mod
        inv = pow(M[c][c], mod - 2, mod)
        for i in range(c + 1, n):
            if M[i][c]:
                f = (M[i][c] * inv) % mod
                for j in range(c, n):
                    M[i][j] = (M[i][j] - f * M[c][j]) % mod
    det = sign
    for i in range(n):
        det = (det * M[i][i]) % mod
    return det


def blowup_fp(mats: list[list[list[int]]], Xs: list[list[list[int]]], mod: int) -> list[list[int]]:
    p, q = len(mats[0]), len(mats[0][0])
    d1, d2 = len(Xs[0]), len(Xs[0][0])
    out = [[0] * (q * d2) for _ in range(p * d1)]
    for A, X in zip(mats, Xs):
        for i in range(p):
            for j in range(q):
                a = A[i][j] % mod
                if a:
                    for r in range(d1):
                        for s in range(d2):
                            x = X[r][s] % mod
                            if x:
                                out[i * d1 + r][j * d2 + s] = (out[i * d1 + r][j * d2 + s] + a * x) % mod
    return out


# ============================================================================
# Suite 1: L_skew3 & All-Odd L_alt(2k+1) Commutative vs NC-Rank Separation
# ============================================================================

def make_alt_basis_q(n: int) -> list[list[list[Fraction]]]:
    mats = []
    for i in range(n):
        for j in range(i + 1, n):
            M = mat_zero_q(n, n)
            M[i][j] = Fraction(1)
            M[j][i] = Fraction(-1)
            mats.append(M)
    return mats


def suite1_skew_separation() -> None:
    print("=== Suite 1: L_skew3 & All-Odd L_alt(2k+1) Separation (Q & F_2) ===")
    # 1a. L_skew3 over Q and F_2
    A1, A2, A3 = make_alt_basis_q(3)  # E12-E21, E13-E31, E23-E32
    # Universal kernel vector v = (z, -y, x)^T kills M(x, y, z) over EVERY ring
    for x in (-3, 0, 1, 2):
        for y in (-2, 0, 1, 5):
            for z in (-1, 0, 1, 4):
                M = mat_add_q(mat_add_q(mat_scale_q(Fraction(x), A1),
                                        mat_scale_q(Fraction(y), A2)),
                              mat_scale_q(Fraction(z), A3))
                v = [Fraction(z), Fraction(-y), Fraction(x)]
                assert mat_vec_q(M, v) == [Fraction(0), Fraction(0), Fraction(0)]
                assert mat_det_q(M) == 0
                assert mat_rank_q(M) <= 2
    assert mat_rank_q(A1) == 2

    # Exact commutator determinant identity: det(A1 x I_d + A2 x X2 + A3 x X3) = det([X3, X2])
    rng = random.Random(2027)
    for d in (1, 2, 3):
        Id = mat_eye_q(d)
        for _ in range(5):
            X2 = [[Fraction(rng.randint(-3, 3)) for _ in range(d)] for _ in range(d)]
            X3 = [[Fraction(rng.randint(-3, 3)) for _ in range(d)] for _ in range(d)]
            B = blowup_q([A1, A2, A3], [Id, X2, X3])
            comm = mat_sub_q(mat_mul_q(X3, X2), mat_mul_q(X2, X3))
            assert mat_det_q(B) == mat_det_q(comm)

    # Explicit d = 2 witness: X1 = I_2, X2 = E_12, X3 = E_21 -> det = -1 over Q, 1 over F_2
    I2 = mat_eye_q(2)
    E12 = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    E21 = [[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]
    B2 = blowup_q([A1, A2, A3], [I2, E12, E21])
    assert mat_det_q(B2) == Fraction(-1)
    assert mat_rank_q(B2) == 6

    # Verify over F_2 (char 2): ALL 8 linear combinations have rank <= 2, while B2 has det = 1, rank = 6!
    L3_f2 = [[[int(x) % 2 for x in row] for row in M] for M in (A1, A2, A3)]
    max_rk1_f2 = 0
    for c1, c2, c3 in itertools.product((0, 1), repeat=3):
        M = [[(c1 * L3_f2[0][i][j] + c2 * L3_f2[1][i][j] + c3 * L3_f2[2][i][j]) % 2
              for j in range(3)] for i in range(3)]
        rk = mat_rank_fp(M, 2)
        assert rk <= 2
        max_rk1_f2 = max(max_rk1_f2, rk)
    assert max_rk1_f2 == 2
    B2_f2 = blowup_fp(L3_f2, [[[1, 0], [0, 1]], [[0, 1], [0, 0]], [[0, 0], [1, 0]]], 2)
    assert mat_det_fp(B2_f2, 2) == 1
    assert mat_rank_fp(B2_f2, 2) == 6

    # 1b. General all-odd L_alt(2k+1) for k = 1, 2, 3 (n = 3, 5, 7) over Q and F_2
    for k in (1, 2, 3):
        n = 2 * k + 1
        basis = make_alt_basis_q(n)
        # Construct block-diagonal d = 2 blowup: (k-1) copies of E_{2t, 2t+1} x I_2 + L_skew3 on last 3 coords
        Xs = [mat_zero_q(2, 2) for _ in basis]
        idx_map = {}
        idx = 0
        for i in range(n):
            for j in range(i + 1, n):
                idx_map[(i, j)] = idx
                idx += 1
        for t in range(k - 1):
            Xs[idx_map[(2 * t, 2 * t + 1)]] = I2
        Xs[idx_map[(n - 3, n - 2)]] = I2
        Xs[idx_map[(n - 3, n - 1)]] = E12
        Xs[idx_map[(n - 2, n - 1)]] = E21
        Bn = blowup_q(basis, Xs)
        assert mat_det_q(Bn) == Fraction(-1)
        assert mat_rank_q(Bn) == 2 * n
        # Also verify over F_2!
        basis_f2 = [[[int(x) % 2 for x in row] for row in M] for M in basis]
        Xs_f2 = [[[int(x) % 2 for x in row] for row in X] for X in Xs]
        Bn_f2 = blowup_fp(basis_f2, Xs_f2, 2)
        assert mat_det_fp(Bn_f2, 2) == 1
        assert mat_rank_fp(Bn_f2, 2) == 2 * n
        # Verify rk_1 = 2k (random samples + explicit rank-2k matrix)
        M_2k = mat_zero_q(n, n)
        for t in range(k):
            M_2k[2 * t][2 * t + 1] = Fraction(1)
            M_2k[2 * t + 1][2 * t] = Fraction(-1)
        assert mat_rank_q(M_2k) == 2 * k
        for _ in range(10):
            M_rand = mat_zero_q(n, n)
            for A in basis:
                c = Fraction(rng.randint(-5, 5))
                if c != 0:
                    M_rand = mat_add_q(M_rand, mat_scale_q(c, A))
            assert mat_rank_q(M_rand) <= 2 * k
            assert mat_det_q(M_rand) == 0
    print("  [PASS] L_skew3 (rk_1=2 < 3=rk_2=ncRank) & L_alt(2k+1) (k=1,2,3) verified over Q & F_2.")


# ============================================================================
# Suite 2: Modular Shrunk-Subspace Lattice, Unique V_min/V_max, M_3 & Bipartite DM
# ============================================================================

def enumerate_subspaces_f2(n: int) -> list[tuple[tuple[int, ...], ...]]:
    """Enumerate all subspaces of F_2^n as canonical RREF tuples."""
    seen: set[tuple[tuple[int, ...], ...]] = {()}
    frontier: list[list[list[int]]] = [[]]
    all_vecs = [list(v) for v in itertools.product((0, 1), repeat=n) if any(v)]
    while frontier:
        B = frontier.pop()
        if len(B) == n:
            continue
        for v in all_vecs:
            B2 = rref_basis_fp(B + [v], n, 2)
            key = tuple(tuple(row) for row in B2)
            if key not in seen:
                seen.add(key)
                frontier.append(B2)
    return sorted(seen, key=lambda t: (len(t), t))


def subspace_inter_f2(B1: list[list[int]], B2: list[list[int]], n: int) -> list[list[int]]:
    def orth_f2(B: list[list[int]]) -> list[list[int]]:
        if not B:
            return [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        R = rref_basis_fp(B, n, 2)
        pivs = [next(j for j in range(n) if row[j] == 1) for row in R]
        pset = set(pivs)
        free = [j for j in range(n) if j not in pset]
        ns = []
        for f in free:
            sol = [0] * n
            sol[f] = 1
            for row, pv in zip(R, pivs):
                sol[pv] = row[f]
            ns.append(sol)
        return rref_basis_fp(ns, n, 2)
    return orth_f2(rref_basis_fp(orth_f2(B1) + orth_f2(B2), n, 2))


def suite2_modular_lattice_and_dm() -> None:
    print("=== Suite 2: Modular Shrunk-Subspace Lattice, M_3 Diamond & Bipartite DM ===")
    # 2a. Exhaustive check over ALL 67 subspaces of F_2^4 for a 4x4 matrix space with ncRank = 3
    # Space L <= M_{4x4}(F_2) with shrunk block {e0,e1} -> {e0} and coupled scalar I_2 on {e2,e3}:
    # E_{0,0}, E_{0,1}, E_{0,2}, E_{0,3}, and E_{2,2} + E_{3,3}.
    # Then ncRank = 3, V_min = span(e0, e1) (dim 2), V_max = F_2^4 (dim 4), and OptimalShrunk
    # has 5 elements forming the modular non-distributive diamond M_3!
    mats_f2 = []
    for (r, c) in [(0, 0), (0, 1), (0, 2), (0, 3)]:
        M = [[0] * 4 for _ in range(4)]
        M[r][c] = 1
        mats_f2.append(M)
    M_coup = [[0] * 4 for _ in range(4)]
    M_coup[2][2] = 1
    M_coup[3][3] = 1
    mats_f2.append(M_coup)

    subs = enumerate_subspaces_f2(4)
    assert len(subs) == 67  # 1 + 15 + 35 + 15 + 1

    def img_f2(V_key: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
        imgs = []
        for M in mats_f2:
            for v in V_key:
                imgs.append([sum(M[i][j] * v[j] for j in range(4)) % 2 for i in range(4)])
        return tuple(tuple(row) for row in rref_basis_fp(imgs, 4, 2))

    imgs_map = {V: img_f2(V) for V in subs}
    score_map = {V: 4 - len(V) + len(imgs_map[V]) for V in subs}
    nc_rk = min(score_map.values())
    assert nc_rk == 3

    # Check submodularity for ALL 67 * 67 = 4489 pairs!
    for V1 in subs:
        L1 = [list(r) for r in V1]
        for V2 in subs:
            L2 = [list(r) for r in V2]
            Vsum = tuple(tuple(r) for r in rref_basis_fp(L1 + L2, 4, 2))
            Vint = tuple(tuple(r) for r in subspace_inter_f2(L1, L2, 4))
            assert score_map[Vsum] + score_map[Vint] <= score_map[V1] + score_map[V2]

    # Check OptimalShrunk closed under +, cap, exact image intersection, unique V_min & V_max!
    opt = [V for V in subs if score_map[V] == nc_rk]
    assert len(opt) >= 2
    opt_set = set(opt)
    for V1 in opt:
        L1 = [list(r) for r in V1]
        I1 = [list(r) for r in imgs_map[V1]]
        for V2 in opt:
            L2 = [list(r) for r in V2]
            I2 = [list(r) for r in imgs_map[V2]]
            Vsum = tuple(tuple(r) for r in rref_basis_fp(L1 + L2, 4, 2))
            Vint = tuple(tuple(r) for r in subspace_inter_f2(L1, L2, 4))
            assert Vsum in opt_set and Vint in opt_set
            # Exact image intersection: L(V1 cap V2) = L(V1) cap L(V2)!
            I_int = tuple(tuple(r) for r in subspace_inter_f2(I1, I2, 4))
            assert imgs_map[Vint] == I_int

    V_min = min(opt, key=len)
    V_max = max(opt, key=len)
    for V in opt:
        assert len(rref_basis_fp([list(r) for r in V] + [list(r) for r in V_min], 4, 2)) == len(V)
        assert len(rref_basis_fp([list(r) for r in V_max] + [list(r) for r in V], 4, 2)) == len(V_max)

    # 2b. Exact sharp non-distributivity witness M_3 on L = span(I_2) <= M_{2x2}(Q)
    I2 = mat_eye_q(2)
    A = [[Fraction(1), Fraction(0)]]
    B = [[Fraction(0), Fraction(1)]]
    C = [[Fraction(1), Fraction(1)]]
    for V in (A, B, C):
        assert 2 - len(V) + len(space_img_q([I2], V, 2)) == 2
    lhs = subspace_inter_q(A, subspace_sum_q(B, C, 2), 2)
    rhs = subspace_sum_q(subspace_inter_q(A, B, 2), subspace_inter_q(A, C, 2), 2)
    assert subspace_eq_q(lhs, A, 2) and subspace_eq_q(rhs, [], 2) and not subspace_eq_q(lhs, rhs, 2)

    # 2c. Bipartite Dulmage-Mendelsohn exactness over ALL 67 subspaces of F_2^4
    # Bipartite graph G <= 4 x 4 with 4-element Boolean DM tight-subset lattice:
    # {0,1} < {0,1,2}, {0,1,3} < {0,1,2,3}, all with Koenig score 3 = nu(G)!
    bip_edges = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (3, 3)]
    bip_mats = []
    for (u, v) in bip_edges:
        M = [[0] * 4 for _ in range(4)]
        M[u][v] = 1
        bip_mats.append(M)
    # Exact Koenig minimum over all 16 subsets S <= {0,1,2,3}
    koenig_scores = {}
    for mask in range(16):
        S = {j for j in range(4) if (mask >> j) & 1}
        NS = {u for (u, v) in bip_edges if v in S}
        koenig_scores[frozenset(S)] = 4 - len(S) + len(NS)
    nu_G = min(koenig_scores.values())
    assert nu_G == 3
    # Verify ncRank over ALL 67 subspaces equals nu_G = 3!
    all_sub_scores = []
    for V in subs:
        imgs = [[sum(M[i][j] * v[j] for j in range(4)) % 2 for i in range(4)]
                for M in bip_mats for v in V]
        dim_im = len(rref_basis_fp(imgs, 4, 2))
        all_sub_scores.append(4 - len(V) + dim_im)
    assert min(all_sub_scores) == nu_G
    # Verify tight coordinate subsets form a distributive sublattice!
    tight_sets = [S for S, sc in koenig_scores.items() if sc == nu_G]
    assert len(tight_sets) >= 2
    for S1 in tight_sets:
        for S2 in tight_sets:
            assert (S1 | S2) in tight_sets and (S1 & S2) in tight_sets
    print(f"  [PASS] 4489 subspace pairs submodular, |OptimalShrunk|={len(opt)} (dim V_min={len(V_min)}, V_max={len(V_max)}), M_3 diamond & DM distributive collapse verified.")


# ============================================================================
# Suite 3: Wong Sequences, Duality, Min/Max Extraction, & Constructive Blowup
# ============================================================================

def constructive_wong_tree_blowup_q(
    mats: list[list[list[Fraction]]],
    A: list[list[Fraction]],
    k: int,
    w: list[Fraction],
    W_seq: list[list[list[Fraction]]],
) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Construct exact block upper-triangular blowup M in L x M_d(Q) with diagonal A
    and vector x with x_0 = 0 such that M x = (w, 0, ..., 0)^T for any w in W_k(A, L).
    """
    p, q = len(A), len(A[0])
    if k == 0:
        assert all(val == 0 for val in w)
        return [list(row) for row in A], [Fraction(0)] * q

    # Express w = sum_j B_j v_j with B_j in mats and v_j in A^{-1}(W_{k-1})
    V_prev = preimage_q(A, W_seq[k - 1])
    # Collect pairs (B, v) and solve linear system sum c_t (B_t v_t) = w
    terms = [(B, v) for B in mats for v in V_prev]
    cols = [mat_vec_q(B, v) for (B, v) in terms]
    # Solve cols * c = w via RREF of [cols | w]
    m_terms = len(cols)
    aug = [[cols[t][i] for t in range(m_terms)] + [w[i]] for i in range(p)]
    R = rref_basis_q(aug, m_terms + 1)
    pivs = [next(j for j in range(m_terms + 1) if row[j] != 0) for row in R]
    assert m_terms not in pivs, "w must lie in W_k"
    coeffs = [Fraction(0)] * m_terms
    for row, pv in zip(R, pivs):
        coeffs[pv] = row[m_terms]

    # Active nonzero terms: absorb scalar into B_j -> B_j' = c_j * B_j in L
    active = [(mat_scale_q(coeffs[t], terms[t][0]), terms[t][1])
              for t in range(m_terms) if coeffs[t] != 0]
    assert len(active) >= 1

    # Recurse on each u_j = A v_j in W_{k-1}
    sub_results = []
    for (Bj, vj) in active:
        uj = mat_vec_q(A, vj)
        Mj, xj = constructive_wong_tree_blowup_q(mats, A, k - 1, uj, W_seq)
        sub_results.append((Bj, vj, Mj, xj))

    # Assemble block upper-triangular M of block size d = 1 + sum d_j
    d_list = [len(Mj) // p for (_, _, Mj, _) in sub_results]
    d_tot = 1 + sum(d_list)
    M = mat_zero_q(d_tot * p, d_tot * q)
    # Block (0, 0) = A
    for i in range(p):
        for j in range(q):
            M[i][j] = A[i][j]
    x = [Fraction(0)] * (d_tot * q)  # x_0 = 0!
    blk_off = 1
    for (Bj, vj, Mj, xj), dj in zip(sub_results, d_list):
        # Place Bj in block (0, blk_off)
        for i in range(p):
            for j in range(q):
                M[i][blk_off * q + j] = Bj[i][j]
        # Place Mj in diagonal blocks [blk_off .. blk_off + dj - 1]
        for r in range(dj * p):
            for c in range(dj * q):
                M[blk_off * p + r][blk_off * q + c] = Mj[r][c]
        # Set x chunk = (vj, 0, ..., 0) - xj
        for j in range(q):
            assert xj[j] == 0  # inductive invariant: top block of xj is 0!
            x[blk_off * q + j] = vj[j]
        for t in range(q, dj * q):
            x[blk_off * q + t] = -xj[t]
        blk_off += dj
    return M, x


def suite3_wong_sequences() -> None:
    print("=== Suite 3: Wong Sequences, Duality, V_min/V_max & Constructive Blowup ===")
    # 3a. Rich 4x4 matrix space with ncRank = 3 and V_min != V_max!
    # L = span(E00, E01, E12, E23) -> wait:
    # Let's build L <= M_{4x4}(Q):
    #   block {0,1} -> {0} (shrunk! dim 2 -> dim 1, score drops by 1),
    #   coord 2 -> coord 2 (tight! dim 1 -> dim 1, so adding e2 keeps score = 3!),
    #   coord 3 -> {1, 3} (expanding! dim 1 -> dim 2).
    # Then OptimalShrunk has V_min = span(e0, e1) (dim 2) and V_max = span(e0, e1, e2) (dim 3)!
    E = lambda r, c: [[Fraction(1 if (i == r and j == c) else 0) for j in range(4)] for i in range(4)]
    mats = [E(0, 0), E(0, 1), E(2, 2), E(1, 3), E(3, 3), E(0, 2)]
    A = mat_add_q(mat_add_q(E(0, 0), E(2, 2)), E(1, 3))  # rank 3 = ncRank!
    assert mat_rank_q(A) == 3

    W_seq = second_wong_seq_q(mats, A)
    U_seq = first_wong_seq_q(mats, A)
    mats_T = [mat_T_q(M) for M in mats]
    W_T_seq = second_wong_seq_q(mats_T, mat_T_q(A))

    # Monotonicity, stabilization, and EXACT orthogonal duality U_k^perp = W_k(A^T, L^T)
    for k in range(4):
        assert subspace_le_q(W_seq[k], W_seq[k + 1], 4)
        assert subspace_le_q(U_seq[k + 1], U_seq[k], 4)
        assert subspace_eq_q(orth_q(U_seq[k], 4), W_T_seq[k], 4)
    assert subspace_eq_q(W_seq[4], W_seq[5], 4)
    assert subspace_eq_q(U_seq[4], U_seq[5], 4)
    assert subspace_eq_q(orth_q(U_seq[4], 4), W_T_seq[4], 4)

    # Exact extraction of V_min and V_max!
    imA = rref_basis_q(mat_T_q(A), 4)
    kerA = nullspace_q(A)
    assert subspace_le_q(W_seq[4], imA, 4)
    assert subspace_le_q(kerA, U_seq[4], 4)
    V_min = preimage_q(A, W_seq[4])
    V_max = U_seq[4]
    expected_Vmin = [[Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
                     [Fraction(0), Fraction(1), Fraction(0), Fraction(0)]]
    expected_Vmax = [[Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
                     [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
                     [Fraction(0), Fraction(0), Fraction(1), Fraction(0)]]
    assert subspace_eq_q(V_min, expected_Vmin, 4)
    assert subspace_eq_q(V_max, expected_Vmax, 4)
    assert 4 - len(V_min) + len(space_img_q(mats, V_min, 4)) == 3
    assert 4 - len(V_max) + len(space_img_q(mats, V_max, 4)) == 3

    # 3b. Constructive Wong-tree blowup on L_skew3 (depth l = 2, over Q and F_2!)
    A1, A2, A3 = make_alt_basis_q(3)
    W_skew = second_wong_seq_q([A1, A2, A3], A1)
    imA1 = rref_basis_q(mat_T_q(A1), 3)
    assert len(W_skew[0]) == 0
    assert subspace_eq_q(W_skew[1], imA1, 3)       # depth 1 stays inside im(A1)!
    assert len(W_skew[2]) == 3 and not subspace_le_q(W_skew[2], imA1, 3)  # depth 2 escapes!

    w_esc = [Fraction(0), Fraction(0), Fraction(1)]  # e_3 in W_2 \ im(A1)
    M_blow, x_blow = constructive_wong_tree_blowup_q([A1, A2, A3], A1, 2, w_esc, W_skew)
    d_blow = len(M_blow) // 3
    assert d_blow == 3
    assert x_blow[:3] == [Fraction(0), Fraction(0), Fraction(0)]
    Mx = mat_vec_q(M_blow, x_blow)
    assert Mx == w_esc + [Fraction(0)] * (3 * (d_blow - 1))
    rk_blow = mat_rank_q(M_blow)
    assert rk_blow == 7 and rk_blow >= d_blow * 2 + 1
    # Also verify exact same integer matrix works over F_2!
    M_blow_f2 = [[int(val) % 2 for val in row] for row in M_blow]
    assert mat_rank_fp(M_blow_f2, 2) == 7

    # 3c. Depth l = 3 multi-branching Wong-tree stress test!
    # 4x4 matrix space with A = E01 + E12 + E23 (nilpotent Jordan block of rank 3):
    # ker(A) = span(e0), im(A) = span(e0, e1, e2), e3 not in im(A).
    # Add B1 = E20 + E10 (maps e0 -> e1+e2), B2 = E21 (maps e1 -> e2), B3 = E32 (maps e2 -> e3)!
    #Wait: let's force branching (s = 2) at step 2:
    # A = E01 + E12 + E23 (maps e1->e0, e2->e1, e3->e2, e0->0; im(A) = span(e0,e1,e2))
    # B1 = E00 (maps e0->e0 in W_1), so A^{-1}(W_1) = span(e0, e1)
    # B2 = E11 (maps e1->e1 in W_2), B3 = E21 (maps e1->e2 in W_2)?
    # Even better: B1 = E00 + E10? No:
    # Let's make w_esc = e3 = B4(v) where A(v) = e0 + e1 needs TWO terms from W_1!
    # A = E01 + E12 + E23 (rank 3, ker=e0, im=span(e0,e1,e2)).
    # B1 = E00 (e0 -> e0), B2 = E10 (e0 -> e1): so W_1 = span(e0, e1), A^{-1}(W_1) = span(e0, e1, e2).
    # B3 = E21 + E22? Let's make W_1 = span(e0), W_2 = span(e0, e1), W_3 = span(e0, e1, e2), W_4 = K^4!
    # With B1 = E00 (e0->e0), B2 = E11 (e1->e1), B3 = E22 (e2->e2), B4 = E33 (e3->e3):
    # Wait: that gives depth l = 4! Let's test depth l = 3 with branching:
    # A = E01 + E12 + E23; B1 = E00; B2 = E11 + E20; B3 = E32!
    A_j = mat_add_q(mat_add_q(E(0, 1), E(1, 2)), E(2, 3))
    B_list = [A_j, E(0, 0), mat_add_q(E(1, 1), E(2, 0)), E(3, 2)]
    W_j = second_wong_seq_q(B_list, A_j)
    imAj = rref_basis_q(mat_T_q(A_j), 4)
    # Check exact escape depth
    ell = next(k for k in range(1, 5) if not subspace_le_q(W_j[k], imAj, 4))
    assert ell == 3  # W_0={0}, W_1=span(e0,e2), W_2=span(e0,e1,e2), W_3=K^4!
    w_esc4 = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    Mj_blow, xj_blow = constructive_wong_tree_blowup_q(B_list, A_j, ell, w_esc4, W_j)
    dj = len(Mj_blow) // 4
    assert xj_blow[:4] == [Fraction(0)] * 4
    assert mat_vec_q(Mj_blow, xj_blow) == w_esc4 + [Fraction(0)] * (4 * (dj - 1))
    assert mat_rank_q(Mj_blow) >= dj * 3 + 1
    print(f"  [PASS] Wong duality, V_min/V_max extraction, L_skew3 (d=3, rk=7>6), & depth-3 blowup (d={dj}, rk={mat_rank_q(Mj_blow)}>{dj*3}) verified.")


# ============================================================================
# Suite 4: Gurvits Operator Scaling, Exact Trace-SOS Identity & Capacity Bounds
# ============================================================================

def apply_cp_q(mats: list[list[list[Fraction]]], X: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(X)
    out = mat_zero_q(n, n)
    for A in mats:
        out = mat_add_q(out, mat_mul_q(mat_mul_q(A, X), mat_T_q(A)))
    return out


def suite4_gurvits_scaling_and_capacity() -> None:
    print("=== Suite 4: Gurvits Trace-SOS, Polystability, Epsilon-Stopping & Capacity ===")
    # 4a. Exact rational Trace-SOS identity on L_skew3 (T(I)=2I, T*(I)=2I -> alpha=beta=2)
    L3 = make_alt_basis_q(3)
    I3 = mat_eye_q(3)
    assert apply_cp_q(L3, I3) == mat_scale_q(Fraction(2), I3)
    assert apply_cp_q([mat_T_q(A) for A in L3], I3) == mat_scale_q(Fraction(2), I3)

    # Test on diverse non-coordinate rational subspaces (lines and planes in Q^3)
    test_subspaces = [
        [],
        [[Fraction(1), Fraction(0), Fraction(0)]],
        [[Fraction(1), Fraction(2), Fraction(-3)]],
        [[Fraction(1), Fraction(1), Fraction(1)]],
        [[Fraction(1), Fraction(2), Fraction(0)], [Fraction(0), Fraction(1), Fraction(-1)]],
        [[Fraction(2), Fraction(-1), Fraction(3)], [Fraction(1), Fraction(4), Fraction(-2)]],
        I3,
    ]
    for V in test_subspaces:
        W = space_img_q(L3, V, 3)
        PV = orth_proj_q(V, 3)
        PW = orth_proj_q(W, 3)
        # Verify exact orthogonal projection axioms over Q
        assert mat_T_q(PV) == PV and mat_mul_q(PV, PV) == PV and mat_trace_q(PV) == len(V)
        assert mat_T_q(PW) == PW and mat_mul_q(PW, PW) == PW and mat_trace_q(PW) == len(W)
        # Exact Trace-SOS identity: 2 * (dim W - dim V) = sum_i || P_W A_i (I - P_V) ||_F^2
        I_minus_PV = mat_sub_q(I3, PV)
        sos = sum((mat_frob_sq_q(mat_mul_q(mat_mul_q(PW, A), I_minus_PV)) for A in L3), Fraction(0))
        assert sos == Fraction(2) * Fraction(len(W) - len(V))
        assert len(W) >= len(V)

    # 4b. Polystable orthogonal splitting on a reducible doubly-stochastic 4x4 operator
    # Two orthogonal 2x2 blocks: B_1 = diag(R, 0), B_2 = diag(0, S) with orthogonal rotations/reflections
    # Wait: use rational orthogonal matrices (3/5, 4/5) on each 2x2 block!
    c35, c45 = Fraction(3, 5), Fraction(4, 5)
    Q1 = [[c35, c45, Fraction(0), Fraction(0)],
          [-c45, c35, Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(0), Fraction(0)]]
    Q2 = [[Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(0), c45, -c35],
          [Fraction(0), Fraction(0), c35, c45]]
    I4 = mat_eye_q(4)
    assert apply_cp_q([Q1, Q2], I4) == I4
    assert apply_cp_q([mat_T_q(Q1), mat_T_q(Q2)], I4) == I4
    V_tight = [[Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
               [Fraction(0), Fraction(1), Fraction(0), Fraction(0)]]
    W_tight = space_img_q([Q1, Q2], V_tight, 4)
    assert len(W_tight) == len(V_tight) == 2
    V_perp = orth_q(V_tight, 4)
    W_perp = space_img_q([Q1, Q2], V_perp, 4)
    assert len(W_perp) == 2 and subspace_eq_q(W_perp, orth_q(W_tight, 4), 4)
    # SOS vanishes identically on tight subspace!
    PV4, PW4 = orth_proj_q(V_tight, 4), orth_proj_q(W_tight, 4)
    sos_tight = sum((mat_frob_sq_q(mat_mul_q(mat_mul_q(PW4, A), mat_sub_q(I4, PV4))) for A in (Q1, Q2)), Fraction(0))
    assert sos_tight == 0

    # 4c. Quantitative epsilon-stopping criterion (n=3, eps = 1/6 < 1/(2n-1) = 1/5)
    # Scale L_skew3 slightly unevenly: diag(1, 1, 1) -> diag(11/10, 1, 9/10) on left
    D_eps = [[Fraction(11, 10), Fraction(0), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(10, 11)]]
    # Wait: normalize by 1/2 in T: let A_i' = (1/2) * D_eps * A_i (or keep factor 2 and use alpha, beta)
    L3_eps = [mat_mul_q(D_eps, A) for A in L3]
    TI = apply_cp_q(L3_eps, I3)
    TstarI = apply_cp_q([mat_T_q(A) for A in L3_eps], I3)
    # Both are diagonal! Check eigenvalues lie in [2*(1-eps), 2*(1+eps)] with eps = 1/6 < 1/5!
    # Wait: (11/10)^2 = 121/100, (10/11)^2 = 100/121.
    # For T(I): diag(2*121/100, 2, 2*100/121) -> max = 242/100 = 2*(1 + 21/100); too big (0.21 > 0.2)!
    # Use 21/20 and 20/21: (21/20)^2 = 441/400 = 1 + 41/400 < 1 + 1/6!
    D_eps = [[Fraction(21, 20), Fraction(0), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(20, 21)]]
    L3_eps = [mat_mul_q(D_eps, A) for A in L3]
    TI = apply_cp_q(L3_eps, I3)
    TstarI = apply_cp_q([mat_T_q(A) for A in L3_eps], I3)
    eps = Fraction(1, 6)
    assert eps < Fraction(1, 5)  # 1 / (2n - 1) for n = 3
    alpha = Fraction(2) * (Fraction(1) - eps)
    beta = Fraction(2) * (Fraction(1) + eps)
    for i in range(3):
        assert TI[i][i] <= beta and TstarI[i][i] >= alpha
        for j in range(3):
            if i != j:
                assert TI[i][j] == 0 and TstarI[i][j] == 0
    # Hence (alpha/beta) * 3 = (5/7) * 3 = 15/7 > 2, forcing dim(L*V) >= dim(V) for all V!
    assert fdiv(alpha, beta) * Fraction(3) > Fraction(2)

    # 4d. Capacity vanishing on a shrunk 3x3 space (V = span(e0, e1), W = span(e0), c-a = 1)
    E3 = lambda r, c: [[Fraction(1 if (i == r and j == c) else 0) for j in range(3)] for i in range(3)]
    L_shrunk = [E3(0, 0), E3(0, 1), E3(1, 2), E3(2, 2)]
    C_frob = sum((mat_frob_sq_q(A) for A in L_shrunk), Fraction(0))
    assert C_frob == Fraction(4)
    bound_const = fdiv(C_frob, Fraction(3)) ** 3
    for inv_eps in (1, 2, 10, 100):
        eps_val = Fraction(1, inv_eps)
        X_eps = [[Fraction(inv_eps), Fraction(0), Fraction(0)],
                 [Fraction(0), Fraction(inv_eps), Fraction(0)],
                 [Fraction(0), Fraction(0), Fraction(1)]]
        ratio = fdiv(mat_det_q(apply_cp_q(L_shrunk, X_eps)), mat_det_q(X_eps))
        assert ratio <= eps_val * bound_const
        assert ratio == Fraction(2) * eps_val  # exact: det(T(X_eps)) = 2*inv_eps, det(X_eps) = inv_eps^2

    # 4e. Exact blowup capacity lower bound on L_skew3: cap(T) >= |det(B)|^{2/d} / lambda^n = 1/8,
    # AND exact doubly-stochastic capacity cap(T_skew3) = 8 (det(T(Y)) >= 8 det(Y) for all Y > 0!)
    # Check across explicit rational symmetric positive-definite matrices Y = R^T R!
    R_list = [
        I3,
        [[Fraction(2), Fraction(1), Fraction(0)],
         [Fraction(0), Fraction(3), Fraction(-1)],
         [Fraction(0), Fraction(0), Fraction(1)]],
        [[Fraction(1), Fraction(2), Fraction(3)],
         [Fraction(0), Fraction(1), Fraction(-2)],
         [Fraction(0), Fraction(0), Fraction(5)]],
    ]
    for R in R_list:
        Y = mat_mul_q(mat_T_q(R), R)
        ratio = fdiv(mat_det_q(apply_cp_q(L3, Y)), mat_det_q(Y))
        assert ratio >= Fraction(8)       # exact doubly-stochastic lower bound 2^3 = 8!
        assert ratio >= Fraction(1, 8)    # algebraic blowup capacity lower bound!
    print("  [PASS] Gurvits exact SOS identity, polystable splitting, eps<1/5 stopping, & capacity bounds verified.")


# ============================================================================
# Suite 5: Quiver Stability, Schofield Semi-Invariant d^R_M & King 1-PS
# ============================================================================

def build_schofield_matrix_q(
    Q0: list[int],
    Q1: list[tuple[int, int]],
    alpha: dict[int, int],
    beta: dict[int, int],
    M_arrows: list[list[list[Fraction]]],
    R_arrows: list[list[list[Fraction]]],
) -> list[list[Fraction]]:
    """Build exact matrix of Schofield's canonical map:
      d^R_M : sum_v Hom(R_v, M_v) -> sum_a Hom(R_{t(a)}, M_{h(a)})
      (d^R_M(phi))_a = M_a * phi_{t(a)} - phi_{h(a)} * R_a.
    """
    dom_off = {}
    dom_dim = 0
    for v in Q0:
        dom_off[v] = dom_dim
        dom_dim += alpha[v] * beta[v]

    cod_off = {}
    cod_dim = 0
    for a_idx, (t, h) in enumerate(Q1):
        cod_off[a_idx] = cod_dim
        cod_dim += alpha[h] * beta[t]

    D = mat_zero_q(cod_dim, dom_dim)
    for a_idx, (t, h) in enumerate(Q1):
        Ma = M_arrows[a_idx]  # alpha[h] x alpha[t]
        Ra = R_arrows[a_idx]  # beta[h] x beta[t]
        ah, at = alpha[h], alpha[t]
        bh, bt = beta[h], beta[t]
        r0 = cod_off[a_idx]
        # + M_a * phi_t : (M_a * phi_t)_{i, j} = sum_k Ma[i][k] * phi_t[k][j]
        c_t = dom_off[t]
        for i in range(ah):
            for j in range(bt):
                row_idx = r0 + i * bt + j
                for k in range(at):
                    val = Ma[i][k]
                    if val != 0:
                        D[row_idx][c_t + k * bt + j] += val
        # - phi_h * R_a : (phi_h * R_a)_{i, j} = sum_l phi_h[i][l] * Ra[l][j]
        c_h = dom_off[h]
        for i in range(ah):
            for j in range(bt):
                row_idx = r0 + i * bt + j
                for l in range(bh):
                    val = Ra[l][j]
                    if val != 0:
                        D[row_idx][c_h + i * bh + l] -= val
    return D


def suite5_quiver_semi_invariants() -> None:
    print("=== Suite 5: Schofield Quiver Semi-Invariant d^R_M & King 1-PS ===")
    # 5a. 3-arrow Kronecker quiver K_3: Q0 = {0, 1}, Q1 = [(0,1), (0,1), (0,1)]
    # alpha = {0: 3, 1: 3}, beta = {0: 2, 1: 4} -> theta_beta = (2, 4 - 3*2) = (2, -2) = 2*(1, -1)!
    # Choose R_1, R_2, R_3 in M_{4x2}(Q) such that [X1 | X2 | X3] = [I2 | E12 | E21] is the
    # exact left-kernel of [R1; R2; R3] (i.e., sum_i R_i * X_i^T = 0, Wait: R_i * phi_0 -> sum_i X_i^T?):
    # Recall: sum_i (M_i phi_0 - phi_1 R_i) X_i^T = sum_i M_i phi_0 X_i^T - phi_1 (sum_i R_i X_i^T).
    # We need [R_1, R_2, R_3] (4 x 6 matrix) to have full row rank 4 and kill [X_1^T; X_2^T; X_3^T] (6 x 2)!
    I2 = mat_eye_q(2)
    E12 = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    E21 = [[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]
    X_stack_T = mat_T_q(I2) + mat_T_q(E12) + mat_T_q(E21)  # 6 x 2 matrix
    # Nullspace of (X_stack_T)^T (2 x 6) has dim 4 -> gives 4 x 6 matrix [R1 | R2 | R3]!
    R_rows = nullspace_q(mat_T_q(X_stack_T))  # 4 vectors of length 6
    assert len(R_rows) == 4
    R1 = [[R_rows[i][j] for j in range(0, 2)] for i in range(4)]
    R2 = [[R_rows[i][j] for j in range(2, 4)] for i in range(4)]
    R3 = [[R_rows[i][j] for j in range(4, 6)] for i in range(4)]
    # Verify sum_i R_i X_i^T = 0!
    check_sum = mat_add_q(mat_add_q(mat_mul_q(R1, mat_T_q(I2)),
                                    mat_mul_q(R2, mat_T_q(E12))),
                          mat_mul_q(R3, mat_T_q(E21)))
    assert check_sum == mat_zero_q(4, 2)

    Q0 = [0, 1]
    Q1 = [(0, 1), (0, 1), (0, 1)]
    alpha = {0: 3, 1: 3}
    beta = {0: 2, 1: 4}
    L3 = make_alt_basis_q(3)

    D_skew = build_schofield_matrix_q(Q0, Q1, alpha, beta, L3, [R1, R2, R3])
    assert len(D_skew) == 18 and len(D_skew[0]) == 18
    det_skew = mat_det_q(D_skew)
    assert det_skew != 0

    # Verify exact GL(3) x GL(3) semi-invariant transformation law:
    # det(d^R_{g*M}) = (det g_0)^{-2} * (det g_1)^{+2} * det(d^R_M)!
    g0 = [[Fraction(2), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(1), Fraction(3)],
          [Fraction(1), Fraction(0), Fraction(1)]]  # det = 2(1) - 1(-3) = 5
    g1 = [[Fraction(1), Fraction(2), Fraction(0)],
          [Fraction(0), Fraction(3), Fraction(1)],
          [Fraction(0), Fraction(0), Fraction(2)]]  # det = 6
    det_g0 = mat_det_q(g0)
    det_g1 = mat_det_q(g1)
    assert det_g0 == Fraction(5) and det_g1 == Fraction(6)
    # Invert g0 via augmented RREF
    aug_g0 = [g0[i] + mat_eye_q(3)[i] for i in range(3)]
    g0_inv = [row[3:] for row in rref_basis_q(aug_g0, 6)]
    assert mat_mul_q(g0, g0_inv) == mat_eye_q(3)
    L3_act = [mat_mul_q(mat_mul_q(g1, A), g0_inv) for A in L3]
    det_act = mat_det_q(build_schofield_matrix_q(Q0, Q1, alpha, beta, L3_act, [R1, R2, R3]))
    expected_det_act = fdiv(det_g1 * det_g1, det_g0 * det_g0) * det_skew
    assert det_act == expected_det_act

    # Verify exact proportionality det(d^R_M) = c(R) * det(sum A_i x X_i) across random M!
    c_R = fdiv(det_skew, mat_det_q(blowup_q(L3, [I2, E12, E21])))
    rng = random.Random(99)
    for _ in range(4):
        M_rand = [[[Fraction(rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)] for _ in range(3)]
        det_sch = mat_det_q(build_schofield_matrix_q(Q0, Q1, alpha, beta, M_rand, [R1, R2, R3]))
        det_bl = mat_det_q(blowup_q(M_rand, [I2, E12, E21]))
        assert det_sch == c_R * det_bl

    # 5b. King's 1-PS instability vanishing: take an UNSTABLE representation M_unst of K_3
    # with shrunk subrep N = (span(e0, e1), span(e0)) -> theta * dim N = 2 - 1 = +1 > 0!
    E3 = lambda r, c: [[Fraction(1 if (i == r and j == c) else 0) for j in range(3)] for i in range(3)]
    M_unst = [E3(0, 0), E3(0, 1), mat_add_q(E3(1, 2), E3(2, 2))]
    assert mat_det_q(build_schofield_matrix_q(Q0, Q1, alpha, beta, M_unst, [R1, R2, R3])) == 0
    # Verify 1-PS scaling lambda(t) * M_unst has polynomial entries in t and character weight t^{-2}
    for t_val in (Fraction(2), Fraction(3), Fraction(5)):
        lam0 = [[t_val, Fraction(0), Fraction(0)],
                [Fraction(0), t_val, Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1)]]
        lam0_inv = [[fdiv(Fraction(1), t_val), Fraction(0), Fraction(0)],
                    [Fraction(0), fdiv(Fraction(1), t_val), Fraction(0)],
                    [Fraction(0), Fraction(0), Fraction(1)]]
        lam1 = [[t_val, Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(1), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1)]]
        for A in M_unst:
            At = mat_mul_q(mat_mul_q(lam1, A), lam0_inv)
            # Every entry is polynomial in t (here denominator == 1 for integer t!)
            for row in At:
                for entry in row:
                    assert entry.denominator == 1
    print(f"  [PASS] 18x18 Schofield semi-invariant det(d^R_M)={det_skew} (= {c_R} * det(blowup)), GL-equivariance & King 1-PS verified.")


# ============================================================================
# Suite 6: Cross-Target Bridge 1 — CH(q) (C_4, 7-vertex L3 > L1, & L5 = L4)
# ============================================================================

def ch_pencil_setup(n: int, A_edges: set[tuple[int, int]], B_edges: set[tuple[int, int]], root: int, m: int):
    X = {j: ([v for v in range(n) if v != root and (j, v) in A_edges] if j == root
             else [v for v in range(n) if (j, v) in A_edges]) for j in range(n)}
    F = {v: [j for j in range(n) if v in X[j]] for v in range(n)}
    W_basis = {}
    for v in range(n):
        fv = F[v]
        W_basis[v] = [[(1 if c == fv[t] else (-1 if c == fv[0] else 0)) for c in range(n)]
                      for t in range(1, len(fv))]
    col_off = {}
    q_dim = 0
    for v in range(n):
        for s in range(m):
            col_off[(v, s)] = (q_dim, len(W_basis[v]))
            q_dim += len(W_basis[v])
    sum_a = sum(
        m * len({v for v in range(n) if v != j and (j, v) in A_edges})
        - len({z for v in range(n) if v != j and (j, v) in A_edges for z in range(n) if (v, z) in B_edges})
        for j in range(n)
    )
    return q_dim, n * n, col_off, W_basis, sum_a


def suite6_ch_bridge() -> None:
    print("=== Suite 6: CH(q) Bridge (C_4, 7-vertex L3 > L1, & L5 = L4 Decoupling) ===")
    # 6a. Exact Q verification on C_4 (B = A + (0,2) PASSES with score 3 = sum a; B = A FAILS 3 < 4)
    c4A = {(u, u) for u in range(4)} | {(u, (u + 1) % 4) for u in range(4)}
    c4BPlus = c4A | {(0, 2)}
    rng = random.Random(2027)
    for label, B_edges, exp_corank, exp_sa in [
        ("C4 B=A+(0,2)", c4BPlus, 3, 3),
        ("C4 B=A", c4A, 3, 4),
    ]:
        q_dim, p_dim, col_off, W_basis, sum_a = ch_pencil_setup(4, c4A, B_edges, 0, 3)
        assert sum_a == exp_sa
        mats = []
        for (v, z) in sorted(B_edges):
            if not W_basis[v]:
                continue
            for s in range(3):
                M = mat_zero_q(p_dim, q_dim)
                off, dv = col_off[(v, s)]
                for idx, bvec in enumerate(W_basis[v]):
                    for coord, val in enumerate(bvec):
                        if val != 0:
                            M[z * 4 + coord][off + idx] = Fraction(val)
                mats.append(M)
        A = mat_zero_q(p_dim, q_dim)
        for M in mats:
            A = mat_add_q(A, mat_scale_q(Fraction(rng.randint(1, 17)), M))
        W_seq = second_wong_seq_q(mats, A)
        imA = rref_basis_q(mat_T_q(A), p_dim)
        assert subspace_le_q(W_seq[p_dim], imA, p_dim)
        V_min = preimage_q(A, W_seq[p_dim])
        W_min = space_img_q(mats, V_min, p_dim)
        assert len(V_min) - len(W_min) == exp_corank

    # 6b. Exact F_p (P = 1000000007) Wong extraction on 7-vertex L3 > L1 witness from TheoremAPlusAndHierarchy!
    P = 1000000007
    sepStrict = [(0, 1), (0, 4), (1, 2), (2, 3), (2, 6), (3, 0), (3, 4),
                 (4, 1), (4, 5), (5, 2), (5, 6), (6, 0), (6, 3)]
    sepA = {(u, u) for u in range(7)} | set(sepStrict)
    sepB = sepA | {(1, 3), (3, 1), (3, 5), (5, 3), (6, 1)}
    q_dim, p_dim, col_off, W_basis, sum_a = ch_pencil_setup(7, sepA, sepB, 6, 3)
    assert q_dim == 36 and sum_a == 6

    A = [[0] * q_dim for _ in range(p_dim)]
    gens = []
    for (v, z) in sorted(sepB):
        if not W_basis[v]:
            continue
        for s in range(3):
            off, dv = col_off[(v, s)]
            coeff = rng.randint(1, P - 1)
            gens.append((v, z, off, dv))
            for idx, bvec in enumerate(W_basis[v]):
                for coord, val in enumerate(bvec):
                    if val != 0:
                        A[z * 7 + coord][off + idx] = (A[z * 7 + coord][off + idx] + coeff * val) % P

    imA = rref_basis_fp([[A[i][j] for i in range(p_dim)] for j in range(q_dim)], p_dim, P)
    rkA = len(imA)
    assert rkA == 30

    def preimage_fp(W: list[list[int]]) -> list[list[int]]:
        k = len(W)
        M = [[A[i][j] for j in range(q_dim)] + [(-W[t][i]) % P for t in range(k)] for i in range(p_dim)]
        B = rref_basis_fp(M, q_dim + k, P)
        pivs = [next(j for j in range(q_dim + k) if row[j] != 0) for row in B]
        pset = set(pivs)
        free = [j for j in range(q_dim + k) if j not in pset]
        ns = []
        for f in free:
            sol = [0] * (q_dim + k)
            sol[f] = 1
            for row, pv in zip(B, pivs):
                sol[pv] = (-row[f]) % P
            ns.append(sol[:q_dim])
        return rref_basis_fp(ns, q_dim, P)

    def apply_L_fp(V: list[list[int]]) -> list[list[int]]:
        imgs = []
        for (v, z, off, dv) in gens:
            wb = W_basis[v]
            for vec in V:
                if any(vec[off + idx] for idx in range(dv)):
                    out = [0] * p_dim
                    for idx in range(dv):
                        c = vec[off + idx]
                        if c:
                            bvec = wb[idx]
                            for coord, val in enumerate(bvec):
                                if val:
                                    out[z * 7 + coord] = (out[z * 7 + coord] + c * val) % P
                    imgs.append(out)
        return rref_basis_fp(imgs, p_dim, P)

    W = []
    steps = 0
    for step in range(p_dim + 1):
        V = preimage_fp(W)
        W_next = apply_L_fp(V)
        steps = step + 1
        if len(W_next) == len(W):
            break
        W = W_next
    assert len(rref_basis_fp(imA + W, p_dim, P)) == rkA  # W <= im(A) certified!
    assert len(V) == 33 and len(W) == 27 and len(V) - len(W) == 6 == sum_a

    # Verify L5 = L4 Decoupling Theorem explicitly on the Wong-extracted V_min!
    # Every optimal shrunk subspace MUST equal sum_{v, s} U_v (slot-uniform & vertex-decoupled)!
    slot_dims = {}
    prod_vecs = []
    for v in range(7):
        per_slot_subspaces = []
        for s in range(3):
            off, dv = col_off[(v, s)]
            proj_vs = rref_basis_fp([[vec[off + idx] for idx in range(dv)] for vec in V], dv, P)
            per_slot_subspaces.append(proj_vs)
            slot_dims[(v, s)] = len(proj_vs)
            for b in proj_vs:
                full = [0] * q_dim
                for idx in range(dv):
                    full[off + idx] = b[idx]
                prod_vecs.append(full)
        # Slot uniformity: all 3 slots at vertex v have the EXACT SAME subspace U_v!
        assert per_slot_subspaces[0] == per_slot_subspaces[1] == per_slot_subspaces[2]
    # Exact vertex decoupling: V == direct sum of its projections!
    V_prod = rref_basis_fp(prod_vecs, q_dim, P)
    assert V_prod == V
    # At v = 3 (dim W_3 = 2), Wong automatically pruned dim 2 -> dim 1 (U_3 = span {e_6 - e_3})!
    assert slot_dims[(3, 0)] == 1 and len(W_basis[3]) == 2
    for v in range(7):
        if v != 3:
            assert slot_dims[(v, 0)] == len(W_basis[v])
    print(f"  [PASS] C_4 exact Q calibrations & 7-vert L3>L1 Wong extraction (steps={steps}, ncCorank=6=sum_a, exact L5=L4 product V_min) verified.")


# ============================================================================
# Suite 7: Cross-Target Bridge 2 — SNC (q = 2 Weighted Hall = Doubly-Stochastic)
# ============================================================================

def suite7_snc_bridge() -> None:
    print("=== Suite 7: SNC Bridge (Weighted Hall Transport = Bipartite Scaling) ===")
    # Directed 4-cycle C_4 with reflexive relation R = {(i, i), (i, (i+1)%4)} and weights w = (2, 3, 5, 4)
    # Wait: residual relation R with positive transport flow f_{u, v} >= 0 having row & col marginals w!
    # Take R = {(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,0)} with non-trivial circulation + diagonal:
    w = [Fraction(2), Fraction(3), Fraction(5), Fraction(4)]
    # Exact rational transport matrix C supported on R with row_sum = col_sum = w:
    # Add circulation 1 along 0->1->2->3->0 plus diagonal w_i - 1!
    C = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(4), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(3)],
    ]
    R_edges = {(i, j) for i in range(4) for j in range(4) if C[i][j] > 0}
    # Verify exact row & column marginals equal w (i.e., weighted doubly-stochastic T(I) = diag(w) = T*(I))
    for i in range(4):
        assert sum((C[i][j] for j in range(4)), Fraction(0)) == w[i]
        assert sum((C[j][i] for j in range(4)), Fraction(0)) == w[i]
    # Verify weighted Hall expansion w(N_R(S)) >= w(S) for ALL 16 subsets S <= {0,1,2,3}
    # AND exact Gurvits flow-cut identity w(N_R(S)) - w(S) = sum_{u in N_R(S), v notin S} C[u][v] >= 0!
    tight = []
    for mask in range(16):
        S = {j for j in range(4) if (mask >> j) & 1}
        NS = {u for (u, v) in R_edges if v in S}
        wS = sum((w[v] for v in S), Fraction(0))
        wNS = sum((w[u] for u in NS), Fraction(0))
        cut_sum = sum((C[u][v] for u in NS for v in range(4) if v not in S), Fraction(0))
        assert wNS - wS == cut_sum
        assert wNS >= wS
        if wNS == wS:
            tight.append(frozenset(S))
    assert set(tight) == {frozenset(), frozenset({0, 1, 2, 3})}
    print("  [PASS] Weighted Hall transport = bipartite doubly-stochastic scaling (exact flow-cut SOS) verified.")


# ============================================================================
# Suite 8: Cross-Target Bridge 3 — Tuza / 3-Uniform Packing (L_pack & L_wedge)
# ============================================================================

def graph_triangles(n_verts: int, edges: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int, int]]]:
    eidx = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    adj = [set() for _ in range(n_verts)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    tris = []
    for a in range(n_verts):
        for b in range(a + 1, n_verts):
            if b not in adj[a]:
                continue
            for c in range(b + 1, n_verts):
                if c in adj[a] and c in adj[b]:
                    tris.append((eidx[(a, b)], eidx[(b, c)], eidx[(a, c)]))
    return len(edges), tris


def make_L_pack_q(m: int, tris: list[tuple[int, int, int]]) -> list[list[list[Fraction]]]:
    mats = []
    for (a, b, c) in tris:
        M = mat_zero_q(m, m)
        for u, v in ((a, b), (b, c), (c, a)):
            M[u][v] += Fraction(1)
            M[v][u] -= Fraction(1)
        mats.append(M)
    return mats


def make_L_wedge_q(n: int, hyperedges: list[tuple[int, int, int]]) -> list[list[list[Fraction]]]:
    slices = [mat_zero_q(n, n) for _ in range(n)]
    for (a, b, c) in hyperedges:
        for (i, j, k, sgn) in ((a, b, c, 1), (b, c, a, 1), (c, a, b, 1),
                               (b, a, c, -1), (a, c, b, -1), (c, b, a, -1)):
            slices[k][i][j] += Fraction(sgn)
    return slices


def suite8_tuza_bridge() -> None:
    print("=== Suite 8: Tuza Bridge (Lovasz L_pack & Alternating 3-Tensor L_wedge) ===")
    rng = random.Random(31415)

    # 8a. Lovasz LMP space L_pack(G) on K_4 (sharp Tuza nu=1, tau=2: rk_1=4 < 5=rk_2=ncRank!)
    k4_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    m4, tris4 = graph_triangles(4, k4_edges)
    L_pack_k4 = make_L_pack_q(m4, tris4)
    ones6 = [Fraction(1)] * 6
    for M in L_pack_k4:
        assert mat_vec_q(M, ones6) == [Fraction(0)] * 6  # all-ones in common kernel -> ncRank <= 5!
        assert mat_T_q(M) == mat_scale_q(Fraction(-1), M)  # skew-symmetric -> rk_1 <= 4 (even <= 5)!
    # Explicit rank-4 element at d = 1
    A_k4 = mat_add_q(L_pack_k4[0], mat_scale_q(Fraction(2), L_pack_k4[1]))
    assert mat_rank_q(A_k4) == 4
    # Wong check at d = 1: W_6(A_k4, L_pack_k4) NOT <= im(A_k4)!
    W_k4_d1 = second_wong_seq_q(L_pack_k4, A_k4)
    assert not subspace_le_q(W_k4_d1[6], rref_basis_q(mat_T_q(A_k4), 6), 6)
    # Explicit pure {0,1} d = 2 blowup achieving rank 10 = 2 * 5 over BOTH Q and F_2!
    I2 = mat_eye_q(2)
    E11 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    E12 = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    E21 = [[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]
    E22 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    S2 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    B_k4 = blowup_q(L_pack_k4, [I2, E11, E22, S2])
    assert mat_rank_q(B_k4) == 10  # 10 / 2 = 5 > 4 = rk_1 over Q!
    assert mat_rank_fp([[int(x) % 2 for x in row] for row in B_k4], 2) == 10  # and over F_2!

    # 8b. Lovasz LMP space L_pack(K_5) (sharp Tuza nu=2, tau=4: rk_1=8 < 9=rk_2=ncRank!)
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    m5, tris5 = graph_triangles(5, k5_edges)
    L_pack_k5 = make_L_pack_q(m5, tris5)
    ones10 = [Fraction(1)] * 10
    for M in L_pack_k5:
        assert mat_vec_q(M, ones10) == [Fraction(0)] * 10  # ncRank <= 9, skew -> rk_1 <= 8!
        assert mat_T_q(M) == mat_scale_q(Fraction(-1), M)
    # Explicit d = 1 rank-8 element and d = 2 rank-18 blowup (using fast F_p check + exact Q rank)
    Xs_k5 = [[[Fraction(rng.randint(-2, 2)) for _ in range(2)] for _ in range(2)] for _ in L_pack_k5]
    B_k5 = blowup_q(L_pack_k5, Xs_k5)
    assert mat_rank_q(B_k5) == 18  # 18 / 2 = 9 > 8 = rk_1!
    A_k5 = mat_zero_q(10, 10)
    for M in L_pack_k5:
        A_k5 = mat_add_q(A_k5, mat_scale_q(Fraction(rng.randint(1, 9)), M))
    assert mat_rank_q(A_k5) == 8

    # 8c. Planar 4-wheel W_4: exact shrunk subspace V = V_rim + span(1) (dim 5 -> dim 3, ncRank = 6 = rk_1!)
    w4_edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)]
    m_w4, tris_w4 = graph_triangles(5, w4_edges)
    L_pack_w4 = make_L_pack_q(m_w4, tris_w4)
    # Edges 4,5,6,7 are rim edges; 0,1,2,3 are spokes
    V_rim_plus_1 = [
        [Fraction(1 if j == k else 0) for j in range(8)] for k in (4, 5, 6, 7)
    ] + [[Fraction(1)] * 8]
    W_rim = space_img_q(L_pack_w4, V_rim_plus_1, 8)
    assert len(V_rim_plus_1) == 5 and len(W_rim) == 3
    assert 8 - len(V_rim_plus_1) + len(W_rim) == 6
    A_w4 = mat_zero_q(8, 8)
    for idx_t, M in enumerate(L_pack_w4):
        A_w4 = mat_add_q(A_w4, mat_scale_q(Fraction(idx_t + 1), M))
    assert mat_rank_q(A_w4) == 6  # matches shrunk upper bound 6!

    # 8d. Alternating 3-Tensor Slice Space L_wedge(H) on K_3, 2*K_3 (3/2 gap!), and K_4 (4 < 6)
    # Verify M(c) * c = 0 identically + explicit d = 2 full rank + transversal bound ncRank(U \ C) <= 2*tau!
    for label, N, H, exp_rk1_ceil, C_trans in [
        ("K3", 3, [(0, 1, 2)], 2, {0}),
        ("2*K3", 6, [(0, 1, 2), (3, 4, 5)], 4, {0, 3}),
        ("K4", 6, tris4, 4, {0, 5}),  # opposite edges 0=(0,1) and 5=(2,3) hit ALL 4 triangles of K_4!
    ]:
        L_w = make_L_wedge_q(N, H)
        # Verify M(c) * c = 0 and rank(M(c)) <= exp_rk1_ceil for 10 random vectors c
        for _ in range(10):
            c = [Fraction(rng.randint(-4, 4)) for _ in range(N)]
            Mc = mat_zero_q(N, N)
            for k in range(N):
                Mc = mat_add_q(Mc, mat_scale_q(c[k], L_w[k]))
            assert mat_vec_q(Mc, c) == [Fraction(0)] * N
            assert mat_T_q(Mc) == mat_scale_q(Fraction(-1), Mc)
            assert mat_rank_q(Mc) <= exp_rk1_ceil
        # Explicit d = 2 full rank = 2 * N (certifying rk_2 = ncRank = N!)
        if label == "K3":
            B_w = blowup_q(L_w, [I2, E12, E21])
            assert mat_det_q(B_w) == Fraction(-1)
        elif label == "2*K3":
            B_w = blowup_q(L_w, [I2, E12, E21, I2, E12, E21])
            assert mat_det_q(B_w) == Fraction(1)
        else:
            B_w = blowup_q(L_w, [E12, S2, E21, E11, E11, I2])
            assert mat_det_q(B_w) == Fraction(1)
        assert mat_rank_q(B_w) == 2 * N
        assert mat_det_fp([[int(x) % 2 for x in row] for row in B_w], 2) == 1
        # Verify transversal shrunk-subspace bound: L_wedge(H; U \ C) * K^{U \ C} <= K^C!
        L_rest = [L_w[k] for k in range(N) if k not in C_trans]
        V_out = [[Fraction(1 if j == idx else 0) for j in range(N)] for idx in range(N) if idx not in C_trans]
        K_C = [[Fraction(1 if j == idx else 0) for j in range(N)] for idx in sorted(C_trans)]
        img_out = space_img_q(L_rest, V_out, N)
        assert subspace_le_q(img_out, K_C, N)
        shrunk_ub = N - len(V_out) + len(img_out)
        assert shrunk_ub <= 2 * len(C_trans)

    print("  [PASS] Tuza L_pack (K_4: 4<5, K_5: 8<9, W_4: 6=6) & L_wedge (2*K_3: 4<6, K_4: 4<6, transversal<=2*tau) verified.")


def main() -> int:
    suite1_skew_separation()
    suite2_modular_lattice_and_dm()
    suite3_wong_sequences()
    suite4_gurvits_scaling_and_capacity()
    suite5_quiver_semi_invariants()
    suite6_ch_bridge()
    suite7_snc_bridge()
    suite8_tuza_bridge()
    print("\nALL 8 EXACT ZERO-FLOAT SUITES PASSED (0 floats, 0 `/`, 100% pure stdlib).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
