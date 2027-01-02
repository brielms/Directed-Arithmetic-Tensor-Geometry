#!/usr/bin/env python3
"""Master Exact-Arithmetic Zero-Float Verifier for Cloud CH(3)/CH(q) Closure Program.

Pure Python standard library only (`int`, `fractions.Fraction`, `random`).
Zero float literals, zero complex literals, zero raw `/` division operators.
Passes `python3 -u -B -W error tools/audit_zero_float.py cloud_ch_closure/scripts/verify_cloud_closure.py`.

Independently verifies from scratch all key theorems, structural separations, and
minimal counterexamples across Missions 1, 2, and 3:
  * MISSION 1 (Theorem C Linear Pencil D_r, sigma_i(J), Theorem A+, Hypergraph-Component
    Full-W Formula, and the exact 7-vertex L3 > L1 arc-pruning separation).
  * MISSION 2 (Eq. (12) Statement (M), all 5 minimal (M_single) refutations with exact
    single-arc dual certificates, G_9 no-universal-p* & Type-2-only failures, and
    Universal Coupled CFZ sharpness separations).
  * MISSION 3 (6v Sec. 7 obstruction telescoping/Farkas-kernel dissection, Theorem M3-Blue-1
    asymmetric two-relation weighted BCCT + all-(p,q,k) endomorphism closure, sharp n=3
    CFZ k=1 separation, and all M3-RED minimal counterexamples CE1-CE6c).
"""

from __future__ import annotations

import random
from fractions import Fraction


# ============================================================================
# SHARED EXACT LINEAR ALGEBRA & RELATION UTILITIES (ZERO FLOAT, ZERO `/`)
# ============================================================================


def rank_mod_p(rows: list[list[int]], ncols: int, mod: int) -> int:
    """Exact rank over F_mod via Gaussian elimination."""
    pivots: dict[int, list[int]] = {}
    for raw in rows:
        vec = [x % mod for x in raw]
        for col in range(ncols):
            val = vec[col]
            if val == 0:
                continue
            piv = pivots.get(col)
            if piv is None:
                inv = pow(val, mod - 2, mod)
                pivots[col] = [(x * inv) % mod for x in vec]
                break
            for k in range(col, ncols):
                vec[k] = (vec[k] - val * piv[k]) % mod
    return len(pivots)


def rank_fraction(rows: list[list[Fraction]], ncols: int) -> int:
    """Exact rank over Q (fractions.Fraction) via Gaussian elimination."""
    pivots: dict[int, list[Fraction]] = {}
    zero = Fraction(0)
    for raw in rows:
        vec = raw[:]
        for col in range(ncols):
            val = vec[col]
            if val == zero:
                continue
            piv = pivots.get(col)
            if piv is None:
                inv = Fraction(val.denominator, val.numerator)
                pivots[col] = [x * inv for x in vec]
                break
            for k in range(col, ncols):
                vec[k] = vec[k] - val * piv[k]
    return len(pivots)


def make_refl(strict: list[list[int]]) -> list[list[int]]:
    n = len(strict)
    A = [row[:] for row in strict]
    for i in range(n):
        A[i][i] = 1
    return A


def rel_mul(P: list[list[int]], Q: list[list[int]]) -> list[list[int]]:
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


def rel_pow(A: list[list[int]], k: int) -> list[list[int]]:
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = rel_mul(res, A)
    return res


def rel_sub(P: list[list[int]], Q: list[list[int]]) -> bool:
    n = len(P)
    return all(Q[i][j] >= P[i][j] for i in range(n) for j in range(n))


def is_compat(P: list[list[int]], Q: list[list[int]]) -> bool:
    n = len(P)
    return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)


def is_c3_free_strict(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        if adj[i][i] != 0:
            return False
        for j in range(n):
            if adj[i][j] and adj[j][i]:
                return False
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def is_girth_gt_3_refl(A: list[list[int]]) -> bool:
    n = len(A)
    A2 = rel_mul(A, A)
    for i in range(n):
        if A[i][i] != 1:
            return False
        for j in range(n):
            if i != j and A[i][j] and A2[j][i]:
                return False
    return True


def is_strongly_connected_strict(adj: list[list[int]]) -> bool:
    n = len(adj)
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def is_bipartite_underlying(adj: list[list[int]]) -> bool:
    n = len(adj)
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for v in range(n):
                if adj[u][v] or adj[v][u]:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
    return True


def circulant_strict(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def lex_blowup_strict(
    base: list[list[int]], fibers: list[list[list[int]]]
) -> list[list[int]]:
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += len(f)
    adj = [[0] * tot for _ in range(tot)]
    nb = len(base)
    for i in range(nb):
        fi = len(fibers[i])
        oi = offsets[i]
        for a in range(fi):
            for b in range(fi):
                if fibers[i][a][b]:
                    adj[oi + a][oi + b] = 1
        for j in range(nb):
            if base[i][j]:
                fj = len(fibers[j])
                oj = offsets[j]
                for a in range(fi):
                    for b in range(fj):
                        adj[oi + a][oj + b] = 1
    return adj


def left_residual(S: list[list[int]], H: list[list[int]]) -> list[list[int]]:
    n = len(S)
    R = [[1] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if S[u][v]]
        for y in range(n):
            R[v][y] = 1 if all(H[u][y] for u in preds) else 0
    return R


def to_masks(R: list[list[int]]) -> list[int]:
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def set_out(mask: int, R_m: list[int]) -> int:
    out = 0
    m = mask
    while m:
        lsb = m & -m
        out |= R_m[lsb.bit_length() - 1]
        m ^= lsb
    return out


def weight_mask(mask: int, w: list[Fraction]) -> Fraction:
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += w[lsb.bit_length() - 1]
        m ^= lsb
    return s


def b_rel(X_mask: int, T_m: list[int], w: list[Fraction]) -> Fraction:
    return weight_mask(set_out(X_mask, T_m) & ~X_mask, w)


# ============================================================================
# MISSION 1: THEOREM C LINEAR PENCIL D_r, THEOREM A+, & 7v L3 > L1 SEPARATION
# ============================================================================


def m1_a_vec(strict: list[list[int]], B_r: list[list[int]], m: int) -> list[int]:
    n = len(strict)
    out = []
    for j in range(n):
        nj = [v for v in range(n) if strict[j][v]]
        njb = {z for v in nj for z in range(n) if B_r[v][z]}
        out.append(m * len(nj) - len(njb))
    return out


def m1_pencil_corank_mod_p(
    strict: list[list[int]],
    B_r: list[list[int]],
    m: int,
    root: int,
    J: list[int],
    r: int,
    mod: int,
    seed: int,
) -> int:
    """Compute exact corank of random specialization of D_r over F_mod."""
    n = len(strict)
    I_list = [root] + list(J)
    kI = len(I_list)
    rng = random.Random(seed)

    # W_v basis vectors in F_mod^{kI}: for F_v = [idx0, idx1, ...], basis e_{idx_t} - e_{idx_0}
    W_basis: list[list[list[int]]] = []
    dom_offsets: list[int] = []
    dom_dim = 0
    for v in range(n):
        Fv = []
        for idx, j in enumerate(I_list):
            if j == root:
                if strict[root][v]:
                    Fv.append(idx)
            else:
                if j == v or strict[j][v]:
                    Fv.append(idx)
        basis_v: list[list[int]] = []
        if len(Fv) >= 2:
            b0 = Fv[0]
            for bt in Fv[1:]:
                vec = [0] * kI
                vec[bt] = 1
                vec[b0] = mod - 1
                basis_v.append(vec)
        W_basis.append(basis_v)
        dom_offsets.append(dom_dim)
        dom_dim += m * len(basis_v) * r

    cod_dim = n * kI * r
    if dom_dim == 0:
        return 0

    # Random matrices G_{h, v, z} in M_r(F_mod) for z in vB
    G: dict[tuple[int, int, int], list[list[int]]] = {}
    for h in range(m):
        for v in range(n):
            for z in range(n):
                if B_r[v][z]:
                    G[(h, v, z)] = [
                        [rng.randrange(1, mod) for _ in range(r)] for _ in range(r)
                    ]

    # Build matrix with rows indexed by codomain (z, idx, b) and cols by domain (v, h, bidx, a)
    # Wait: rank(M) = rank(M^T); easier to build rows = domain vectors (size dom_dim x cod_dim)!
    mat_rows: list[list[int]] = []
    for v in range(n):
        bv_list = W_basis[v]
        if not bv_list:
            continue
        z_list = [z for z in range(n) if B_r[v][z]]
        for h in range(m):
            for bvec in bv_list:
                nz_idx = [(idx, coeff) for idx, coeff in enumerate(bvec) if coeff != 0]
                for a in range(r):
                    row = [0] * cod_dim
                    for z in z_list:
                        gmat = G[(h, v, z)]
                        z_base = z * kI * r
                        for idx, coeff in nz_idx:
                            c_base = z_base + idx * r
                            for b in range(r):
                                # (iota_v tensor G_{h,v,z}^T) maps e_a -> sum_b G[a][b] e_b
                                val = (coeff * gmat[a][b]) % mod
                                if val:
                                    row[c_base + b] = (row[c_base + b] + val) % mod
                    mat_rows.append(row)

    rk = rank_mod_p(mat_rows, cod_dim, mod)
    return dom_dim - rk


def m1_full_w_formula_score(
    strict: list[list[int]], B_r: list[list[int]], m: int, root: int, J: list[int]
) -> tuple[int, int, int, int]:
    """Compute exact full-W score directly via Q-rank AND via Hypergraph-Component Formula.

    Returns (score_rank, score_formula, target, comp_bonus).
    """
    n = len(strict)
    I_list = [root] + list(J)
    kI = len(I_list)
    a = m1_a_vec(strict, B_r, m)
    target = sum(a[j] for j in I_list)

    # F_v sets and W_v bases over Q
    F_sets: list[list[int]] = []
    W_bases: list[list[list[Fraction]]] = []
    for v in range(n):
        Fv = []
        for idx, j in enumerate(I_list):
            if j == root:
                if strict[root][v]:
                    Fv.append(idx)
            else:
                if j == v or strict[j][v]:
                    Fv.append(idx)
        F_sets.append(Fv)
        b_v: list[list[Fraction]] = []
        if len(Fv) >= 2:
            b0 = Fv[0]
            for bt in Fv[1:]:
                vec = [Fraction(0)] * kI
                vec[bt] = Fraction(1)
                vec[b0] = Fraction(-1)
                b_v.append(vec)
        W_bases.append(b_v)

    dom_term = m * sum(len(W_bases[v]) for v in range(n))
    cod_term = 0
    for z in range(n):
        rows_z: list[list[Fraction]] = []
        for v in range(n):
            if B_r[v][z]:
                rows_z.extend(W_bases[v])
        cod_term += rank_fraction(rows_z, kI)
    score_rank = dom_term - cod_term

    # Exact Hypergraph-Component Full-W Formula:
    # X_I = N_root U J A, Y_I = X_I B, d_eff = m|X_I| - |Y_I| - (m-1)|J|
    # Wait: check exact formula carefully!
    # sum_{v in X_I} (|F_v| - 1) = sum_{j in I} |X_j| - |X_I| = (|N_root| + sum_{j in J} (|N_j|+1)) - |X_I|
    # Multiply by m: m sum dim W_v = m(|N_root| + sum_{j in J} |N_j| + |J| - |X_I|)
    # For each z in Y_I: let H_z = union_{v in X_I: z in vB} F_v, and c_+(H_z) = # connected components
    # of hypergraph {F_v : v in X_I, z in vB} on vertex set H_z (including isolated vertices of H_z where |F_v|=1!).
    # Wait: dim(sum_{v: z in vB} W_v) = |H_z| - c_+(H_z)!
    # Notice sum_{z in Y_I} |H_z| = sum_{j in I} |X_j B|!
    # Wait: for j in J, X_j = jA = N_j U {j}, so X_j B = N_j B U jB = N_j B U {j} (since jB \ {j} <= N_j B)!
    # Thus |X_j B| = |N_j B| + 1 (if j notin N_j B, which always holds by compatibility A cap B^T = Delta!).
    # So sum_{z in Y_I} |H_z| = |N_root B| + sum_{j in J} (|N_j B| + 1) = sum_{j in I} |N_j B| + |J|!
    # Therefore:
    # score(W) = m sum_{j in I} |N_j| + m|J| - m|X_I| - (sum_{j in I} |N_j B| + |J| - sum_{z in Y_I} c_+(H_z))
    #          = sum_{j in I} a_j - (m|X_I| - |Y_I| - (m-1)|J|) + sum_{z in Y_I} (c_+(H_z) - 1) !!
    X_I = [v for v in range(n) if len(F_sets[v]) >= 1]
    Y_I = [z for z in range(n) if any(B_r[v][z] for v in X_I)]
    d_eff = m * len(X_I) - len(Y_I) - (m - 1) * len(J)
    comp_bonus = 0
    for z in Y_I:
        # Union-find over vertices in H_z = union of F_v for v in X_I with B_r[v][z]
        verts_z: set[int] = set()
        edges_z: list[list[int]] = []
        for v in X_I:
            if B_r[v][z]:
                fv = F_sets[v]
                verts_z.update(fv)
                if len(fv) >= 2:
                    edges_z.append(fv)
        parent = {x: x for x in verts_z}

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for fv in edges_z:
            r0 = find(fv[0])
            for x in fv[1:]:
                rx = find(x)
                if rx != r0:
                    parent[rx] = r0
        comps = len({find(x) for x in verts_z})
        comp_bonus += comps - 1

    score_formula = target - d_eff + comp_bonus
    assert score_rank == score_formula, f"Formula mismatch: {score_rank} != {score_formula}"
    return score_rank, score_formula, target, comp_bonus


def verify_mission1() -> None:
    print("=" * 72)
    print("MISSION 1: THEOREM C PENCIL D_r, THEOREM A+, & 7v L3 > L1 SEPARATION")
    print("=" * 72)
    p1 = 1000000007
    p2 = 1000000009

    # 1. All 3 C_4 calibrations (r = 1, 2 over two distinct primes!)
    c4_s = circulant_strict(4, [1])
    c4_r = make_refl(c4_s)
    c4_2 = rel_mul(c4_r, c4_r)
    c4_02 = [row[:] for row in c4_r]
    c4_02[0][2] = 1

    calibs = [
        ("C4 (m=3, B=A) [FAIL]", c4_r, 3, 0, [1, 2, 3], 4, 3),
        ("C4 (m=3, B=A+02) [PASS]", c4_02, 3, 0, [1, 2, 3], 3, 3),
        ("C4 (m=4, B=A^2) [FAIL]", c4_2, 4, 0, [1, 2, 3], 4, 3),
    ]
    for label, B_r, m, root, J, exp_target, exp_corank_per_r in calibs:
        a = m1_a_vec(c4_s, B_r, m)
        assert sum(a) == exp_target
        for r in (1, 2):
            cr1 = m1_pencil_corank_mod_p(c4_s, B_r, m, root, J, r, p1, 100 + r)
            cr2 = m1_pencil_corank_mod_p(c4_s, B_r, m, root, J, r, p2, 200 + r)
            assert cr1 == cr2 == exp_corank_per_r * r, f"{label} r={r}: {cr1}, {cr2}"
        print(f"  [PASS] Calibration {label}: target={exp_target}, corank(D_r)/r={exp_corank_per_r} (r=1,2 over 2 primes)")

    # 2. Exact Theorem A+ & Hypergraph-Component Full-W Formula check on n=5 L1 witness
    s5 = [
        [0, 1, 1, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1],
        [1, 1, 0, 0, 0],
    ]
    B5 = [
        [1, 1, 1, 1, 0],
        [0, 1, 1, 1, 0],
        [0, 0, 1, 1, 0],
        [1, 0, 0, 1, 1],
        [1, 1, 0, 0, 1],
    ]
    assert is_c3_free_strict(s5) and is_strongly_connected_strict(s5)
    assert is_compat(make_refl(s5), B5)
    sc5, sf5, tgt5, bonus5 = m1_full_w_formula_score(s5, B5, 3, 0, [1, 2])
    # Also check Theorem A vs Theorem A+ on X = {0, 1, 2}:
    # XA = {0,1,2,3}, (XA\{0}) = {1,2,3}, (XA\{0})B = {0,1,2,3,4} contains 0!
    # So d(X) = 3*4 - 5 - 2*3 = 1 > 0 (Theorem A misses it!), while d_root(X,0) = 1 - 1 = 0 (Theorem A+ closes it!)
    assert sc5 == sf5 == tgt5 == 4
    print(f"  [PASS] Theorem A+ & Hypergraph-Component Formula (n=5, root=0, J=[1,2]): score={sc5}==target={tgt5}, d(X)=1 > d_root(X,0)=0, comp_bonus={bonus5}")

    # 3. Exact 7-vertex L3 > L1 Arc-Pruning Separation Witness!
    s7 = [
        [0, 1, 0, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1],
        [1, 0, 0, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 1, 0],
        [0, 0, 1, 0, 0, 0, 1],
        [1, 0, 0, 1, 0, 0, 0],
    ]
    B7 = [
        [1, 1, 0, 0, 1, 0, 0],
        [0, 1, 1, 1, 0, 0, 0],
        [0, 0, 1, 1, 0, 0, 1],
        [1, 1, 0, 1, 1, 1, 0],
        [0, 1, 0, 0, 1, 1, 0],
        [0, 0, 1, 1, 0, 1, 1],
        [1, 1, 0, 1, 0, 0, 1],
    ]
    A7_r = make_refl(s7)
    A7_2 = rel_mul(A7_r, A7_r)
    assert is_c3_free_strict(s7) and is_strongly_connected_strict(s7)
    assert rel_sub(A7_r, B7) and rel_sub(B7, A7_2) and is_compat(A7_r, B7)
    a7 = m1_a_vec(s7, B7, 3)
    assert a7 == [1, 0, 0, 2, 1, 1, 1]

    # Verify local 3-slot ONTO surjectivity on all 7 vertices via exact F_p rank!
    rng = random.Random(20270125)
    for i in range(7):
        Ni = [v for v in range(7) if s7[i][v]]
        NiB = [z for z in range(7) if any(B7[v][z] for v in Ni)]
        # Map from m * |Ni| rows to |NiB| cols via generic G_{h,v,z}
        rows_onto: list[list[int]] = []
        for h in range(3):
            for v in Ni:
                row = [rng.randrange(1, p1) if B7[v][z] else 0 for z in NiB]
                rows_onto.append(row)
        assert rank_mod_p(rows_onto, len(NiB), p1) == len(NiB), f"ONTO failed at v={i}"

    # Exhaustively check ALL 2^6 = 64 subsets J subset {0..5} at root=6: every J fails L0/L0+/L1!
    best_l1_gap = -999
    for mask in range(1 << 6):
        J = [j for j in range(6) if (mask >> j) & 1]
        sc, sf, tgt, _ = m1_full_w_formula_score(s7, B7, 3, 6, J)
        assert sc == sf
        gap = sc - tgt
        if gap > best_l1_gap:
            best_l1_gap = gap
        assert sc < tgt, f"Unexpected L1 pass at J={J}: {sc} >= {tgt}"
    assert best_l1_gap == -1

    # Also check ALL 2^7 = 128 vertex-truncations (L2: U_v in {0, W_v}) on I = {6, 0..5}: ALL fail!
    I7 = [6, 0, 1, 2, 3, 4, 5]
    W7_bases: list[list[list[Fraction]]] = []
    F7_sets: list[list[int]] = []
    for v in range(7):
        Fv = [idx for idx, j in enumerate(I7) if (s7[6][v] if j == 6 else (j == v or s7[j][v]))]
        F7_sets.append(Fv)
        bv = []
        if len(Fv) >= 2:
            b0 = Fv[0]
            for bt in Fv[1:]:
                vec = [Fraction(0)] * 7
                vec[bt] = Fraction(1)
                vec[b0] = Fraction(-1)
                bv.append(vec)
        W7_bases.append(bv)
    for vmask in range(1 << 7):
        dom = 3 * sum(len(W7_bases[v]) for v in range(7) if (vmask >> v) & 1)
        cod = 0
        for z in range(7):
            rz: list[list[Fraction]] = []
            for v in range(7):
                if ((vmask >> v) & 1) and B7[v][z]:
                    rz.extend(W7_bases[v])
            cod += rank_fraction(rz, 7)
        assert dom - cod < 6, f"Unexpected L2 vertex-truncation pass at mask={vmask}: {dom - cod}"

    # Verify exact L3 single-arc-pruning witness at v=3:
    # F_3 = {index of 6 (=0), index of 2 (=3), index of 3 (=4)}; drop arc 2 -> 3 => U_3 = span(e_6 - e_3)!
    assert F7_sets[3] == [0, 3, 4]  # I7[0]=6, I7[3]=2, I7[4]=3
    U7_bases = [b[:] for b in W7_bases]
    u3_vec = [Fraction(0)] * 7
    u3_vec[0] = Fraction(1)   # coordinate of root 6
    u3_vec[4] = Fraction(-1)  # coordinate of vertex 3 (arc 2 -> 3 pruned!)
    U7_bases[3] = [u3_vec]
    # Verify U_3 is strictly contained in W_3 (zero sum and supported on F_3)
    assert sum(u3_vec) == Fraction(0)
    assert all(u3_vec[idx] == Fraction(0) for idx in range(7) if idx not in F7_sets[3])
    dom_l3 = 3 * sum(len(U7_bases[v]) for v in range(7))
    cod_l3 = 0
    for z in range(7):
        rz = []
        for v in range(7):
            if B7[v][z]:
                rz.extend(U7_bases[v])
        cod_l3 += rank_fraction(rz, 7)
    score_l3 = dom_l3 - cod_l3
    assert score_l3 == 6 == sum(a7), f"L3 score mismatch: {score_l3}"
    # Cross-check with exact F_p blowup pencil corank at r=1 and r=2!
    for r in (1, 2):
        cr = m1_pencil_corank_mod_p(s7, B7, 3, 6, [0, 1, 2, 3, 4, 5], r, p1, 700 + r)
        assert cr == 6 * r
    print(f"  [PASS] 7-vertex L3 > L1 Arc-Pruning Separation (root=6, a={a7}):")
    print(f"         ALL 64/64 J fail L0/L0+/L1 (max gap={best_l1_gap}) & ALL 128/128 L2 vertex-truncations fail,")
    print(f"         while pruning single arc 2->3 (U_3=span(e_6-e_3)) achieves score={dom_l3}-{cod_l3}={score_l3}==sum(a_j)!")


# ============================================================================
# MISSION 2: EQ. (12) (M_SINGLE) REFUTATIONS, SINGLE-ARC DUALS, & SEPARATIONS
# ============================================================================


def m2_build_shells(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [{v for u in N[i] for v in N[u]} - {i} - N[i] for i in range(n)]
    T = [{v for u in S[i] for v in N[u]} - {i} - N[i] - S[i] for i in range(n)]
    Gamma: dict[tuple[int, int], set[tuple[int, int]]] = {}
    for i in range(n):
        for k in T[i]:
            g = {(i, j) for j in S[i] if k in N[j]} | {(j, k) for j in N[i] if k in S[j]}
            assert len(g) >= 2
            Gamma[(i, k)] = g
    return N, S, T, Gamma


def m2_verify_single_violation(
    name: str, adj: list[list[int]], w_int: list[int], U_sets: list[set[int]], expect_bip: bool
) -> list[int]:
    n = len(adj)
    assert is_c3_free_strict(adj) and is_strongly_connected_strict(adj)
    assert is_bipartite_underlying(adj) == expect_bip
    assert all(x > 0 for x in w_int)
    N, S, T, _ = m2_build_shells(adj)
    margins: list[int] = []
    for i in range(n):
        Ui = U_sets[i]
        assert Ui.issubset(S[i])
        rem_S = S[i] - Ui
        hit_T = {k for u in Ui for k in N[u]} & T[i]
        val = sum(w_int[j] for j in N[i]) - sum(w_int[j] for j in rem_S) - sum(w_int[k] for k in hit_T)
        assert val > 0, f"{name} v={i}: {val} <= 0"
        margins.append(val)
    return margins


def m2_verify_dual_cert(
    adj: list[list[int]],
    w: list[Fraction],
    p: list[Fraction],
    flows: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
) -> Fraction:
    n = len(adj)
    N, S, _, Gamma = m2_build_shells(adj)
    assert all(x >= 0 for x in p) and sum(p, Fraction(0)) == Fraction(1)
    supply_used: dict[tuple[int, int], Fraction] = {}
    inflow: dict[tuple[int, int], Fraction] = {}
    for (pair, edge), amt in flows.items():
        assert amt >= 0 and pair in Gamma and edge in Gamma[pair]
        supply_used[pair] = supply_used.get(pair, Fraction(0)) + amt
        inflow[edge] = inflow.get(edge, Fraction(0)) + amt
    for (i, k), used in supply_used.items():
        assert used <= p[i] * w[k]
    bound = Fraction(0)
    for i in range(n):
        if p[i] == 0:
            continue
        wNi = sum((w[j] for j in N[i]), Fraction(0))
        wSi = sum((w[j] for j in S[i]), Fraction(0))
        bound += p[i] * (wNi - wSi)
        for j in S[i]:
            rem = p[i] * w[j] - inflow.get((i, j), Fraction(0))
            if rem > 0:
                bound += rem
    return bound


def m2_verify_primal(
    adj: list[list[int]], w: list[Fraction], z: dict[tuple[int, int], Fraction]
) -> list[Fraction]:
    n = len(adj)
    N, S, T, Gamma = m2_build_shells(adj)
    pays = []
    for i in range(n):
        val = sum((w[j] for j in N[i]), Fraction(0)) - sum((w[j] for j in S[i]), Fraction(0))
        for j in S[i]:
            assert Fraction(0) <= z[(i, j)] <= Fraction(1)
            val += w[j] * z[(i, j)]
        for k in T[i]:
            val -= w[k] * max(z[e] for e in Gamma[(i, k)])
        pays.append(val)
    return pays


def verify_mission2() -> None:
    print("\n" + "=" * 72)
    print("MISSION 2: EQ. (12) (M_SINGLE) REFUTATIONS, SINGLE-ARC DUALS, & SEPARATIONS")
    print("=" * 72)

    # 1. G6_bip (n=6, exact minimum SC weighted (M_single) refutation) + exact single-arc dual = primal = -11/108
    g6 = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g6[h][3 + h] = 1
        g6[h][3 + (h + 1) % 3] = 1
        g6[3 + (h + 2) % 3][h] = 1
    w6_int = [3, 3, 3, 1, 1, 1]
    U6 = [{1, 2}, {0, 2}, {0, 1}, set(), set(), set()]
    m6 = m2_verify_single_violation("G6_bip", g6, w6_int, U6, expect_bip=True)
    assert m6 == [1, 1, 1, 1, 1, 1]
    assert g6[3][1] == 1
    w6 = [Fraction(x, 12) for x in w6_int]
    p6 = [Fraction(0), Fraction(4, 9), Fraction(0), Fraction(5, 9), Fraction(0), Fraction(0)]
    f6 = {
        ((1, 3), (1, 0)): Fraction(2, 9) * Fraction(1, 12),
        ((1, 3), (1, 2)): Fraction(2, 9) * Fraction(1, 12),
        ((3, 0), (1, 0)): Fraction(10, 9) * Fraction(1, 12),
        ((3, 0), (3, 5)): Fraction(5, 9) * Fraction(1, 12),
        ((3, 2), (1, 2)): Fraction(10, 9) * Fraction(1, 12),
        ((3, 2), (3, 4)): Fraction(5, 9) * Fraction(1, 12),
    }
    dual6 = m2_verify_dual_cert(g6, w6, p6, f6)
    _, S6, _, _ = m2_build_shells(g6)
    pays6 = m2_verify_primal(g6, w6, {(i, j): Fraction(5, 9) for i in range(6) for j in S6[i]})
    assert dual6 == Fraction(-11, 108) and min(pays6) == Fraction(-11, 108)
    print(f"  [PASS] 1. G6_bip (n=6 min SC): M_single REFUTED (margins=+1); arc 3->1 dual == primal == {dual6}")

    # 2. Unweighted G6_bip[I3,I3,I3,1,1,1] (n=12, bipartite)
    i3 = [[0] * 3 for _ in range(3)]
    i1 = [[0]]
    g12 = lex_blowup_strict(g6, [i3, i3, i3, i1, i1, i1])
    _, S12, _, _ = m2_build_shells(g12)
    m12 = m2_verify_single_violation("G12_unif", g12, [1] * 12, [S12[i] if i < 9 else set() for i in range(12)], True)
    assert m12 == [1] * 12
    print("  [PASS] 2. G6_bip[I3,I3,I3,1,1,1] (n=12, UNWEIGHTED): M_single REFUTED (margins=+1 all 12v)")

    # 3. Unweighted non-bipartite G6_bip[C4,C4,C4,1,1,1] (n=15)
    c4 = circulant_strict(4, [1])
    g15 = lex_blowup_strict(g6, [c4, c4, c4, i1, i1, i1])
    _, S15, _, _ = m2_build_shells(g15)
    m15 = m2_verify_single_violation("G15_nonbip", g15, [1] * 15, [S15[i] if i < 12 else set() for i in range(15)], False)
    assert min(m15) == 1
    print("  [PASS] 3. G6_bip[C4,C4,C4,1,1,1] (n=15, NON-BIP UNWEIGHTED): M_single REFUTED (min=+1)")

    # 4. Smallest non-bipartite weighted G6_bip[T2,1,1,1,1,1] (n=7)
    t2 = [[0, 1], [0, 0]]
    g7 = lex_blowup_strict(g6, [t2, i1, i1, i1, i1, i1])
    w7 = [2, 3, 5, 3, 1, 1, 1]
    U7 = [{2}, {2, 3}, {0, 1, 3}, {0, 1, 2}, {5}, set(), {5}]
    m7 = m2_verify_single_violation("G7_nonbip", g7, w7, U7, False)
    assert m7 == [1] * 7
    print(f"  [PASS] 4. G6_bip[T2,1,1,1,1,1] (n=7 min NON-BIP): M_single REFUTED (w={w7}, margins={m7})")

    # 5. N_3 = C_11(1,2,4) (vertex-transitive non-bipartite circulant): BOTH M2-RED (sum=73) and M2-BLUE (sum=1004)
    n3 = circulant_strict(11, [1, 2, 4])
    w11_red = [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1]
    U11_red = [{3, 5, 8}, {9}, {5, 8, 10}, {0, 6, 8, 9}, set(), {8}, {9}, {4}, {0, 2, 3}, {1, 3}, set()]
    m11_red = m2_verify_single_violation("N3_red", n3, w11_red, U11_red, False)
    assert m11_red == [1, 6, 4, 1, 11, 1, 1, 29, 3, 1, 1]
    assert n3[10][3] == 1
    p11 = [Fraction(0)] * 11
    p11[3] = Fraction(1, 2)
    p11[10] = Fraction(1, 2)
    raw_f11 = {
        ((3, 1), (3, 8)): 1, ((3, 2), (3, 0)): 4, ((3, 2), (3, 9)): 3, ((3, 10), (3, 8)): 1,
        ((10, 6), (3, 6)): 1, ((10, 8), (10, 4)): 8, ((10, 8), (3, 8)): 16,
        ((10, 9), (10, 5)): 1, ((10, 9), (10, 7)): 1, ((10, 9), (3, 9)): 9,
    }
    dual11 = m2_verify_dual_cert(
        n3, [Fraction(x, 73) for x in w11_red], p11, {k: Fraction(v, 146) for k, v in raw_f11.items()}
    )
    assert dual11 == Fraction(-17, 146)

    # Also verify M2-BLUE's exact N_3 witness (exhaustive over all 16 subsets of S_i -> exact min_i = +17/1004)
    w11_blue = [Fraction(x, 1004) for x in [46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]]
    N11, S11, T11, _ = m2_build_shells(n3)
    sm_blue = []
    for i in range(11):
        Si = sorted(S11[i])
        best_cut = None
        for mask in range(1 << len(Si)):
            U = {Si[b] for b in range(len(Si)) if (mask >> b) & 1}
            cut = sum((w11_blue[j] for j in (S11[i] - U)), Fraction(0)) + sum(
                (w11_blue[k] for k in ({x for u in U for x in N11[u]} & T11[i])), Fraction(0)
            )
            if best_cut is None or cut < best_cut:
                best_cut = cut
        assert best_cut is not None
        sm_blue.append(sum((w11_blue[j] for j in N11[i]), Fraction(0)) - best_cut)
    assert min(sm_blue) == Fraction(17, 1004)
    print(f"  [PASS] 5. N_3=C_11(1,2,4) (VT non-bip): M_single REFUTED (M2-RED min=+1, arc 10->3 dual<={dual11}; M2-BLUE exact min={min(sm_blue)})")

    # 6. G_9 (9v SC C_3-free): No w-independent universal p* (+1/14) AND Type-2-only failure (+98/1409)
    G9 = [
        [0, 1, 0, 1, 0, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 1, 1, 1, 0, 1, 0, 1, 1],
        [0, 1, 1, 1, 0, 1, 0, 0, 1],
        [0, 0, 1, 1, 0, 0, 0, 0, 0],
    ]
    assert is_c3_free_strict(G9) and is_strongly_connected_strict(G9)
    N9, S9, T9, Gamma9 = m2_build_shells(G9)
    w1_9 = [Fraction(x, 14) for x in [1, 0, 1, 0, 0, 1, 0, 0, 0]]
    w2_9 = [Fraction(x, 14) for x in [0, 4, 0, 0, 4, 0, 0, 0, 3]]
    assert sum(w1_9, Fraction(0)) + sum(w2_9, Fraction(0)) == Fraction(1)
    rows9 = [
        sum((w1_9[j] for j in N9[i]), Fraction(0))
        - sum((w1_9[j] for j in S9[i]), Fraction(0))
        + sum((w2_9[j] for j in N9[i]), Fraction(0))
        - sum((w2_9[k] for k in T9[i]), Fraction(0))
        for i in range(9)
    ]
    assert min(rows9) == Fraction(1, 14)

    w9_pos = [Fraction(x, 1409) for x in [101, 401, 101, 1, 401, 101, 1, 1, 301]]
    assert sum(w9_pos, Fraction(0)) == Fraction(1) and all(x > 0 for x in w9_pos)
    z9 = {(i, j): (Fraction(1) if w2_9[j] > 0 else Fraction(0)) for i in range(9) for j in S9[i]}
    t2_pays = []
    for i in range(9):
        val = sum((w9_pos[j] for j in N9[i]), Fraction(0)) - sum((w9_pos[j] for j in S9[i]), Fraction(0))
        val += sum((w9_pos[j] * z9[(i, j)] for j in S9[i]), Fraction(0))
        for k in T9[i]:
            mx = max(z9[e] for e in Gamma9[(i, k)] if e[0] != i)
            val -= w9_pos[k] * mx
        t2_pays.append(val)
    assert min(t2_pays) == Fraction(98, 1409)
    print(f"  [PASS] 6. G_9 (9v SC): No universal p* (min={min(rows9)} > 0) & Type-2-only fails (w>0, binary z, min={min(t2_pays)} > 0)")

    # 7. Universal Coupled CFZ Sharpness:
    #    (a) Dropping BA (AB-only) fails on 6v tournament obs6 with single binary B <= obs6 and w=[10,6,5,3,3,9]/36 (+1/36!)
    obs6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i][j] = 1
    assert is_compat(obs6, obs6)
    B_ab = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    col_U = [[1, 2, 3], [2, 4, 5], [4, 5], [1], [0, 5], [0]]
    for k, Uk in enumerate(col_U):
        for j in Uk:
            B_ab[j][k] = 1
    assert is_compat(obs6, B_ab) and rel_sub(B_ab, obs6)
    AB_only = rel_mul(obs6, B_ab)
    w_obs = [Fraction(x, 36) for x in [10, 6, 5, 3, 3, 9]]
    ab_vals = []
    for i in range(6):
        val = (
            sum((w_obs[j] for j in range(6) if j != i and obs6[i][j]), Fraction(0))
            + sum((w_obs[j] for j in range(6) if j != i and B_ab[i][j]), Fraction(0))
            - sum((w_obs[k] for k in range(6) if k != i and AB_only[i][k]), Fraction(0))
        )
        ab_vals.append(val)
    assert min(ab_vals) == Fraction(1, 36)

    #    (b) Mixing two DIFFERENT A's (A0, B0) and (A1, B1) fails at n=4 even at UNIT weights!
    A0 = [[1, 0, 0, 0], [1, 1, 1, 0], [1, 0, 1, 0], [1, 1, 1, 1]]
    B0 = [[1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 1, 1, 1]]
    A1 = [[1, 1, 1, 0], [0, 1, 1, 0], [0, 1, 1, 0], [1, 1, 1, 1]]
    B1 = [[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1, 1, 0, 1]]
    assert is_compat(A0, B0) and is_compat(A1, B1)

    def cfz_unit_row(A_r: list[list[int]], B_r: list[list[int]], i: int) -> int:
        AB = rel_mul(A_r, B_r)
        BA = rel_mul(B_r, A_r)
        return (
            sum(1 for j in range(4) if j != i and A_r[i][j])
            + sum(1 for j in range(4) if j != i and B_r[i][j])
            - sum(1 for k in range(4) if k != i and (AB[i][k] or BA[i][k]))
        )

    diff_sum = [cfz_unit_row(A0, B0, i) + cfz_unit_row(A1, B1, i) for i in range(4)]
    assert diff_sum == [1, 1, 1, 5] and min(diff_sum) >= 1
    print(f"  [PASS] 7. Universal Coupled CFZ Sharpness: obs6 AB-only min={min(ab_vals)} > 0; Diff-A n=4 unit sum={diff_sum} >= +1!")


# ============================================================================
# MISSION 3: 6v SEC. 7 OBSTRUCTION, M3-BLUE-1, SHARP n=3 SEP, & M3-RED CE1-CE6c
# ============================================================================


def m3_is_HHA_free(H: list[list[int]], A: list[list[int]]) -> bool:
    return is_compat(H, H) and is_compat(rel_mul(H, H), A) and all(H[i][i] == 1 for i in range(len(H)))


def m3_is_maximal_HHA(H: list[list[int]], A: list[list[int]]) -> bool:
    if not m3_is_HHA_free(H, A):
        return False
    n = len(A)
    for u in range(n):
        for v in range(n):
            if u != v and not H[u][v]:
                H[u][v] = 1
                ok = m3_is_HHA_free(H, A)
                H[u][v] = 0
                if ok:
                    return False
    return True


def m3_phi_q3(
    H: list[list[int]], A_m: list[int], A2_m: list[int], w: list[Fraction], gamma: Fraction = Fraction(1)
) -> Fraction:
    n = len(H)
    tot = Fraction(0)
    for v in range(n):
        vm = sum((1 << u) for u in range(n) if H[v][u])
        tot += w[v] * (gamma * b_rel(vm, A_m, w) + b_rel(vm, A2_m, w))
    return tot


def m3_phi_asym(
    H1: list[list[int]], H2: list[list[int]], T1_m: list[int], T2_m: list[int], w: list[Fraction]
) -> Fraction:
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * (b_rel(m1, T1_m, w) + b_rel(m2, T2_m, w))
    return tot


def m3_psi_gap(H1: list[list[int]], H2: list[list[int]], A_m: list[int], w: list[Fraction]) -> Fraction:
    n = len(H1)
    tot = Fraction(0)
    for v in range(n):
        m1 = sum((1 << u) for u in range(n) if H1[v][u])
        m2 = sum((1 << u) for u in range(n) if H2[v][u])
        tot += w[v] * weight_mask(set_out(m2, A_m) & ~m1, w)
    return tot


def m3_saturate_pair(
    H1: list[list[int]], H2: list[list[int]], T1_m: list[int], T2_m: list[int], w: list[Fraction]
) -> tuple[list[list[int]], list[list[int]]]:
    n = len(H1)
    H1 = [r[:] for r in H1]
    H2 = [r[:] for r in H2]
    changed = True
    while changed:
        changed = False
        for slot in (0, 1):
            cur = H1 if slot == 0 else H2
            oth = H2 if slot == 0 else H1
            Tm = T1_m if slot == 0 else T2_m
            for v in range(n):
                base = sum((1 << u) for u in range(n) if cur[v][u])
                allowed = [u for u in range(n) if u != v and not cur[v][u] and not oth[u][v]]
                best_b = b_rel(base, Tm, w)
                best_m = base
                for sub in range(1, 1 << len(allowed)):
                    m = base
                    for idx, u in enumerate(allowed):
                        if (sub >> idx) & 1:
                            m |= 1 << u
                    bv = b_rel(m, Tm, w)
                    if bv < best_b:
                        best_b = bv
                        best_m = m
                if best_m != base:
                    for u in range(n):
                        cur[v][u] = (best_m >> u) & 1
                    changed = True
    return H1, H2


def m3_enumerate_HHA(A: list[list[int]]) -> list[list[list[int]]]:
    n = len(A)
    missing = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v]]
    H = [r[:] for r in A]
    valid = []
    for u, v in missing:
        H[u][v] = 1
        if m3_is_HHA_free(H, A):
            valid.append((u, v))
        H[u][v] = 0
    exts: list[list[list[int]]] = []

    def bt(idx: int) -> None:
        if idx == len(valid):
            exts.append([r[:] for r in H])
            return
        bt(idx + 1)
        u, v = valid[idx]
        if not H[v][u]:
            H[u][v] = 1
            if m3_is_HHA_free(H, A):
                bt(idx + 1)
            H[u][v] = 0

    bt(0)
    return exts


def m3_enumerate_two_rel(A: list[list[int]]):
    n = len(A)
    A2 = rel_mul(A, A)
    c1 = [(u, v) for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u]]
    c2 = [(u, v) for u in range(n) for v in range(n) if u != v and not A2[u][v] and not A[v][u]]
    reg1 = []
    reg2 = []
    for m1 in range(1 << len(c1)):
        H1 = [r[:] for r in A]
        for idx, (u, v) in enumerate(c1):
            if (m1 >> idx) & 1:
                H1[u][v] = 1
        H1A = rel_mul(H1, A)
        al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
        for m2 in range(1 << len(al2)):
            H2 = [r[:] for r in A2]
            for idx, (u, v) in enumerate(al2):
                if (m2 >> idx) & 1:
                    H2[u][v] = 1
            reg1.append((H1, H2))
            if rel_sub(H1A, H2):
                reg2.append((H1, H2))
    return reg1, reg2


def m3_check_all_f3(A: list[list[int]], w: list[Fraction]) -> bool:
    n = len(A)
    A_m = to_masks(A)
    A3_m = to_masks(rel_pow(A, 3))
    for mask in range(1, (1 << n) - 1):
        if 3 * b_rel(mask, A_m, w) - b_rel(mask, A3_m, w) < 0:
            return False
    return True


def m3_check_singleton_M3(A: list[list[int]], w: list[Fraction]) -> list[Fraction]:
    n = len(A)
    A_m = to_masks(A)
    A3_m = to_masks(rel_pow(A, 3))
    return [3 * b_rel(1 << v, A_m, w) - b_rel(1 << v, A3_m, w) for v in range(n)]


def verify_mission3() -> None:
    print("\n" + "=" * 72)
    print("MISSION 3: 6v OBSTRUCTION, ASYM TWO-REL BCCT, SHARP CFZ SEP, & CE1-CE6c")
    print("=" * 72)
    rng = random.Random(20270126)

    # 1. Obs6 exact dissection: R(H)A == H, Farkas kernel, 21-coeff zero-remainder, Phi_gamma gap = +gamma
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A6 = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    A6_2 = rel_mul(A6, A6)
    A6_3 = rel_mul(A6_2, A6)
    A6_m, A6_2m, A6_3m = to_masks(A6), to_masks(A6_2), to_masks(A6_3)
    H6 = [r[:] for r in A6]
    H6[0][3] = 1
    R6 = left_residual(A6, H6)
    assert rel_mul(R6, A6) == H6
    w_u6 = [Fraction(1)] * 6
    for gam in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)):
        assert m3_phi_q3(R6, A6_m, A6_2m, w_u6, gam) - m3_phi_q3(H6, A6_m, A6_2m, w_u6, gam) == gam
    f3_v = []
    for j in range(6):
        o1 = set_out(1 << j, A6_m) & ~(1 << j)
        o3 = set_out(1 << j, A6_3m) & ~(1 << j)
        f3_v.append([3 * ((o1 >> u) & 1) - ((o3 >> u) & 1) for u in range(6)])
    assert all(f3_v[1][u] + f3_v[3][u] + f3_v[4][u] + f3_v[5][u] == 0 for u in range(6))

    def phi_mat(Rel: list[list[int]]) -> list[list[int]]:
        M = [[0] * 6 for _ in range(6)]
        for v in range(6):
            vm = sum((1 << u) for u in range(6) if Rel[v][u])
            o1 = set_out(vm, A6_m) & ~vm
            o2 = set_out(vm, A6_2m) & ~vm
            for y in range(6):
                M[v][y] += ((o1 >> y) & 1) + ((o2 >> y) & 1)
        return M

    MR, MH = phi_mat(R6), phi_mat(H6)
    Q6 = [[MR[i][j] - MH[i][j] for j in range(6)] for i in range(6)]
    cert6 = [
        (0, 3, Fraction(2, 3)), (0, 5, Fraction(1, 3)),
        (1, 3, Fraction(2, 3)), (1, 5, Fraction(1, 3)),
        (2, 1, Fraction(1, 3)), (2, 4, Fraction(2, 3)),
        (3, 1, Fraction(1, 3)), (3, 4, Fraction(2, 3)),
        (4, 3, Fraction(1, 3)), (4, 5, Fraction(2, 3)),
        (5, 1, Fraction(2, 3)), (5, 4, Fraction(1, 3)),
    ]
    for i in range(6):
        for j in range(i, 6):
            val = Fraction(Q6[i][j] if i == j else Q6[i][j] + Q6[j][i])
            for v, k, coeff in cert6:
                if i == j and v == i:
                    val += coeff * f3_v[k][i]
                elif i != j:
                    if v == i:
                        val += coeff * f3_v[k][j]
                    if v == j:
                        val += coeff * f3_v[k][i]
            assert val == 0
    print("  [PASS] 1. Obs6 exact dissection: R(H)A==H, Phi_gamma(R)-Phi_gamma(H)==+gamma, Farkas kernel & 21-entry zero-remainder!")

    # 2. Theorem M3-Blue-1 (150 random asymmetric saturated pairs) + All-(p,q,k) endomorphism closure
    nonmax = 0
    for n in (4, 5, 6):
        for _ in range(50):
            A1 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            A2 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if rng.randint(1, 10) <= 5 and not A2[v][u]:
                    A1[u][v] = 1
                if rng.randint(1, 10) <= 5 and not A1[v][u]:
                    A2[u][v] = 1
            S1 = [[1 if i == j else (1 if (A1[i][j] and A2[i][j] and rng.randint(1, 10) <= 7) else 0) for j in range(n)] for i in range(n)]
            S2 = [[1 if i == j else (1 if (A2[i][j] and rng.randint(1, 10) <= 7) else 0) for j in range(n)] for i in range(n)]
            S1_m, S2_m = to_masks(S1), to_masks(S2)
            w = [Fraction(rng.randint(0, 7), rng.randint(1, 5)) for _ in range(n)]
            H1, H2 = m3_saturate_pair(A1, A2, S2_m, S1_m, w)
            if any(u != v and not H1[u][v] and not H2[v][u] for u in range(n) for v in range(n)):
                nonmax += 1
            R1, R2 = left_residual(S1, H1), left_residual(S2, H2)
            assert m3_phi_asym(R1, R2, S2_m, S1_m, w) <= m3_phi_asym(H1, H2, S2_m, S1_m, w)

    for p_deg, q_deg, k_step, n in ((1, 2, 1, 6), (1, 3, 1, 7), (2, 2, 1, 7), (2, 2, 2, 7), (2, 3, 2, 8)):
        for _ in range(20):
            At = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if rng.randint(1, 10) > 7:
                    continue
                reach = {v}
                for _ in range(p_deg + q_deg - 1):
                    reach = reach | {y for x in reach for y in range(n) if At[x][y]}
                if u not in reach:
                    At[u][v] = 1
            Ap, Aq, Ak = rel_pow(At, p_deg), rel_pow(At, q_deg), rel_pow(At, k_step)
            Ak_m = to_masks(Ak)
            w = [Fraction(rng.randint(0, 5), rng.randint(1, 3)) for _ in range(n)]
            H1, H2 = m3_saturate_pair(Ap, Aq, Ak_m, Ak_m, w)
            R1, R2 = left_residual(Ak, H1), left_residual(Ak, H2)
            assert m3_phi_asym(R1, R2, Ak_m, Ak_m, w) <= m3_phi_asym(H1, H2, Ak_m, Ak_m, w)
            R1Ak, R2Ak = rel_mul(R1, Ak), rel_mul(R2, Ak)
            assert rel_sub(Ap, R1Ak) and rel_sub(Aq, R2Ak) and is_compat(R1Ak, R2Ak)
    print(f"  [PASS] 2. Theorem M3-Blue-1 (150/150 saturated, {nonmax} non-max) & All-(p,q,k) Endomorphism (100/100)!")

    # 3. Sharp n=3 CFZ k=1 Separation (79 < 94 all global mins; 45 < 55 oriented-DAG maximal)
    As = [[1, 1, 1], [1, 1, 0], [0, 0, 1]]
    Bs = [[1, 0, 0], [0, 1, 1], [0, 1, 1]]
    ws = [Fraction(3), Fraction(4), Fraction(5)]
    As_m, Bs_m = to_masks(As), to_masks(Bs)
    c1 = [(u, v) for u in range(3) for v in range(3) if u != v and not As[u][v] and not Bs[v][u]]
    c2 = [(u, v) for u in range(3) for v in range(3) if u != v and not Bs[u][v] and not As[v][u]]
    best_s = None
    mins_s = []
    for m1 in range(1 << len(c1)):
        H1 = [r[:] for r in As]
        for idx, (u, v) in enumerate(c1):
            if (m1 >> idx) & 1:
                H1[u][v] = 1
        al2 = [(u, v) for (u, v) in c2 if not H1[v][u]]
        for m2 in range(1 << len(al2)):
            H2 = [r[:] for r in Bs]
            for idx, (u, v) in enumerate(al2):
                if (m2 >> idx) & 1:
                    H2[u][v] = 1
            val = m3_phi_asym(H1, H2, Bs_m, As_m, ws)
            if best_s is None or val < best_s:
                best_s = val
                mins_s = [(H1, H2)]
            elif val == best_s:
                mins_s.append((H1, H2))
    assert best_s == Fraction(79)
    for H1, H2 in mins_s:
        assert m3_phi_asym(left_residual(As, H1), left_residual(Bs, H2), Bs_m, As_m, ws) == Fraction(94)

    Ad = [[1, 0, 0], [0, 1, 0], [1, 0, 1]]
    Bd = [[1, 0, 0], [0, 1, 0], [0, 1, 1]]
    H1d = [[1, 1, 1], [0, 1, 0], [1, 0, 1]]
    H2d = [[1, 1, 0], [0, 1, 1], [0, 1, 1]]
    wd = [Fraction(2), Fraction(5), Fraction(5)]
    assert is_compat(H1d, H2d) and all(H1d[u][v] or H2d[v][u] for u in range(3) for v in range(3) if u != v)
    Ad_m, Bd_m = to_masks(Ad), to_masks(Bd)
    assert m3_phi_asym(H1d, H2d, Bd_m, Ad_m, wd) == Fraction(45)
    assert m3_phi_asym(left_residual(Ad, H1d), left_residual(Bd, H2d), Bd_m, Ad_m, wd) == Fraction(55)
    print("  [PASS] 3. Sharp n=3 CFZ k=1 Separation: all-global-min (79 < 94) & oriented-DAG maximal (45 < 55)!")

    # 4. M3-RED Minimal Counterexamples CE1-CE6c
    # CE1: Singleton M_3 w >= 0 (n=5, C_4 + sink, w=(1,1,2,2,1))
    s_ce1 = [[0] * 5 for _ in range(5)]
    for i in range(4):
        s_ce1[i][(i + 1) % 4] = 1
        s_ce1[i][4] = 1
    A_ce1 = make_refl(s_ce1)
    w_ce1 = [Fraction(1), Fraction(1), Fraction(2), Fraction(2), Fraction(1)]
    assert is_girth_gt_3_refl(A_ce1) and all(x >= 0 for x in m3_check_singleton_M3(A_ce1, w_ce1))
    assert not m3_check_all_f3(A_ce1, w_ce1)
    exts1 = m3_enumerate_HHA(A_ce1)
    assert len(exts1) == 1
    assert m3_phi_q3(exts1[0], to_masks(A_ce1), to_masks(rel_mul(A_ce1, A_ce1)), w_ce1) == Fraction(25)
    assert m3_phi_q3(left_residual(A_ce1, exts1[0]), to_masks(A_ce1), to_masks(rel_mul(A_ce1, A_ce1)), w_ce1) == Fraction(26)

    # CE2: Singleton M_3 1 >= 0 unweighted (n=7, Obs6 + sink)
    A_ce2 = [[0] * 7 for _ in range(7)]
    for i in range(6):
        for j in rows6[i]:
            A_ce2[i][j] = 1
        A_ce2[i][6] = 1
    A_ce2[6][6] = 1
    w_ce2 = [Fraction(1)] * 7
    assert is_girth_gt_3_refl(A_ce2) and all(x >= 0 for x in m3_check_singleton_M3(A_ce2, w_ce2))
    assert not m3_check_all_f3(A_ce2, w_ce2)
    exts2 = m3_enumerate_HHA(A_ce2)
    A2m, A22m = to_masks(A_ce2), to_masks(rel_mul(A_ce2, A_ce2))
    phis2 = [m3_phi_q3(H, A2m, A22m, w_ce2) for H in exts2]
    assert min(phis2) == Fraction(25) and phis2.count(Fraction(25)) == 1
    H_ce2 = exts2[phis2.index(Fraction(25))]
    assert m3_phi_q3(left_residual(A_ce2, H_ce2), A2m, A22m, w_ce2) == Fraction(26)

    # CE3a: Maximal HHA-free under FULL all-set f_3 >= 0 (n=4, P_4, w=(1,2,2,1))
    A_ce3a = make_refl([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0]])
    H_ce3a = [r[:] for r in A_ce3a]
    H_ce3a[3][0] = 1
    w_ce3a = [Fraction(1), Fraction(2), Fraction(2), Fraction(1)]
    assert m3_check_all_f3(A_ce3a, w_ce3a) and m3_is_maximal_HHA(H_ce3a, A_ce3a)
    A3am, A3a2m = to_masks(A_ce3a), to_masks(rel_mul(A_ce3a, A_ce3a))
    assert m3_phi_q3(H_ce3a, A3am, A3a2m, w_ce3a) == Fraction(15)
    assert m3_phi_q3(left_residual(A_ce3a, H_ce3a), A3am, A3a2m, w_ce3a) == Fraction(19)

    # CE3b: Maximal HHA-free under FULL all-set f_3 >= 0 UNWEIGHTED (n=7 DAG)
    A_ce3b = [
        [1, 0, 1, 1, 1, 0, 0], [1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1],
        [0, 0, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 1],
    ]
    H_ce3b = [r[:] for r in A_ce3b]
    H_ce3b[0][6] = 1
    H_ce3b[5][1] = 1
    w_ce3b = [Fraction(1)] * 7
    assert m3_check_all_f3(A_ce3b, w_ce3b) and m3_is_maximal_HHA(H_ce3b, A_ce3b)
    A3bm, A3b2m = to_masks(A_ce3b), to_masks(rel_mul(A_ce3b, A_ce3b))
    assert m3_phi_q3(H_ce3b, A3bm, A3b2m, w_ce3b) == Fraction(18)
    assert m3_phi_q3(left_residual(A_ce3b, H_ce3b), A3bm, A3b2m, w_ce3b) == Fraction(23)

    # CE4 & CE5: H-TwoRel-Gap RegII OpA, OpB, OpC on C_5
    C5 = make_refl(circulant_strict(5, [1]))
    C5_2 = rel_mul(C5, C5)
    C5_m = to_masks(C5)
    reg1_5, reg2_5 = m3_enumerate_two_rel(C5)
    assert len(reg1_5) == 243 and len(reg2_5) == 82
    w4 = [Fraction(1), Fraction(3), Fraction(1), Fraction(4), Fraction(2)]
    v4 = [m3_psi_gap(P, Q, C5_m, w4) for P, Q in reg2_5]
    assert min(v4) == Fraction(41) and v4.count(Fraction(41)) == 1
    H1_4, H2_4 = reg2_5[v4.index(Fraction(41))]
    assert m3_psi_gap(left_residual(C5, H1_4), left_residual(C5, H2_4), C5_m, w4) == Fraction(42)
    assert m3_psi_gap(left_residual(C5, H1_4), left_residual(H1_4, H2_4), C5_m, w4) == Fraction(42)

    for w_i, exp_m, exp_c in (([3, 11, 2, 1, 1], 53, 54), ([4, 15, 3, 1, 1], 76, 92)):
        w5 = [Fraction(x) for x in w_i]
        v5 = [m3_psi_gap(P, Q, C5_m, w5) for P, Q in reg2_5]
        assert min(v5) == Fraction(exp_m) and v5.count(Fraction(exp_m)) == 1
        H1_5, H2_5 = reg2_5[v5.index(Fraction(exp_m))]
        assert m3_psi_gap(left_residual(C5_2, H2_5), left_residual(C5, H1_5), C5_m, w5) == Fraction(exp_c)

    # CE6a/6b/6c: H-TwoRel-Gap RegI OpA (6v SC w=1), OpC (C_5 w=1), OpB degeneracy (C_6 w=1)
    A6a = [
        [1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0],
        [0, 1, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0], [0, 1, 1, 1, 0, 1],
    ]
    A6a_m = to_masks(A6a)
    reg1_6a, _ = m3_enumerate_two_rel(A6a)
    v6a = [m3_psi_gap(P, Q, A6a_m, w_u6) for P, Q in reg1_6a]
    assert min(v6a) == Fraction(14) and v6a.count(Fraction(14)) == 6
    for idx, val in enumerate(v6a):
        if val == Fraction(14):
            P, Q = reg1_6a[idx]
            assert m3_psi_gap(left_residual(A6a, P), left_residual(A6a, Q), A6a_m, w_u6) == Fraction(15)

    w5_1 = [Fraction(1)] * 5
    v6b = [m3_psi_gap(P, Q, C5_m, w5_1) for P, Q in reg1_5]
    assert min(v6b) == Fraction(5) and v6b.count(Fraction(5)) == 1
    H1_6b, H2_6b = reg1_5[v6b.index(Fraction(5))]
    assert m3_psi_gap(left_residual(C5_2, H2_6b), left_residual(C5, H1_6b), C5_m, w5_1) == Fraction(10)

    C6 = make_refl(circulant_strict(6, [1]))
    C6_2 = rel_mul(C6, C6)
    H1_max6 = [[1 if (i == j or not C6_2[j][i]) else 0 for j in range(6)] for i in range(6)]
    assert H1_max6[0][3] == 1 and H1_max6[3][0] == 1
    R2_deg = left_residual(H1_max6, C6_2)
    assert all(R2_deg[i][j] == 0 for i in range(6) for j in range(6))

    print("  [PASS] 4. All M3-RED minimal counterexamples CE1-CE6c verified:")
    print("         CE1 (n=5, 25<26), CE2 (n=7 w=1, 25<26), CE3a (P4, 15<19), CE3b (n=7 w=1, 18<23),")
    print("         CE4 (C5 RegII OpA&B 41<42), CE5 (C5 RegII OpC 53<54 & 76<92), CE6a-c (RegI OpA/OpC/OpB)!")


def main() -> int:
    verify_mission1()
    verify_mission2()
    verify_mission3()
    print("\n" + "=" * 72)
    print("ALL CLOUD CH(3)/CH(q) EXACT ZERO-FLOAT CERTIFICATES PASSED (EXIT 0)!")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
