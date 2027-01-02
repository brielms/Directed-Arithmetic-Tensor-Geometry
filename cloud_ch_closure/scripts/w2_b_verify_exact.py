#!/usr/bin/env python3
r"""W2-B Exact Zero-Float Master Verifier (Pure Python Stdlib, Exact int / Fraction Arithmetic).

Certifies all Wave-2 Mission B separations and theorems with ZERO floats, ZERO raw `/`
operators, and ZERO third-party imports (passes tools/audit_zero_float.py):

  1. 7-Vertex L3 > (L0, L0+, L1, L2, AND DM-L2) Separation over exact Q (Fraction):
     - Full tight lattice L_tight(G) over all 128 subsets (|L_tight| = 10, exact closure & intersection),
     - Explicit invertible normalized (P | Q) over Q (det(P) != 0, P_{jj} = I_2),
     - Exact Bridge Theorem on all 7 roots,
     - Root 6: [6]={6}, 6 in A(J^<(6)) (DM-L2 fails!), all 64/64 L0/L0+/L1 & 128/128 L2 fail,
       single-arc-pruning L3 hits 6 = sum a_j and K_6 <= L_{J^<(6)} in exact Q!
     - Root 3: L1 > DM-L2 separation (3 in A(J^<(3)), DM-L2 fails, L1 hits 5 = sum a_j).

  2. 5-Vertex SING_IN_A_FAIL Sharpness Refutation of Dropping i not in A(J^<(i)) from DM-L2 (exact Q):
     - Strongly connected, compatible, local 3slot-ONTO (a = [2, 0, 0, 0, 0]),
     - Full tight lattice L_tight(G) over all 32 subsets (|L_tight| = 17),
     - Explicit invertible normalized (P | Q) over Q (det(P) != 0, P_{jj} = I_2),
     - Root 0: [0]={0}, J^<(0)={1,2,3,4}, 0 in A(J^<(0)), yet K_0 NOT<= L_{J^<(0)}
       (all 16/16 subsets J fail Theorem C),
     - Explicit 0-row kernel perturbation Delta (w in K_0) with exact rational determinants
       det(P + t*Delta) = det(P) * (1 + c*t), c in Q \ {0} -> RowConstDet explicitly FAILS!

  3. Characteristic-Free L4 > L3 Non-Graphic Subspace Separations (over BOTH Q and F_2!):
     - 14-vertex C_3-free B = A core (m = 3): EXHAUSTIVELY all 240/240 graphic L3 <= 0,
       while non-graphic U_4 = span(e_0 + e_1 - e_2 - e_3) scores +1 over BOTH Q and F_2!
     - 22-vertex strongly connected C_3-free compatible A <= B <= A^2 local 3slot-ONTO
       PQ-admitting host (m = 3): by No-Pruning Lemma (|vB| <= 3 for v in 5..17),
       EXHAUSTIVELY all 240/240 prunable graphic L3 <= 6, while non-graphic
       U_0 = span(e_1 + e_2 - e_3 - e_4) scores 7 over BOTH Q and F_2, and invertible
       normalized P (rank 44/44) is certified over F_{10^9+7}!

  4. Exact Generalized Hypergraph-Component Partition Formula & Coupled Multi-Vertex
     Tree-SFM > Exhaustive Single-Vertex Pruning Separation (14v indep_2^7 & trans_2^7):
     - Cross-checks generalized partition formula vs exact Q RREF (0 mismatches),
     - Certifies on both 14-vertex blowups of the 7v L3 > L1 witness that EXHAUSTIVELY all
       single-vertex arbitrary partitions score <= fullW (22 < 24 and 36 < 38), whereas
       coupled multi-vertex pruning hits exact targets 24 = sum a_j and 38 = sum a_j!
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
import itertools


# ============================================================================
# EXACT LINEAR ALGEBRA KERNELS (EXACT Q Fraction, EXACT F_2, AND EXACT F_p)
# ============================================================================


def q_rref(mat: list[list[Fraction]]) -> tuple[int, list[int], list[list[Fraction]]]:
    """Exact RREF over Q (Fraction). Returns (rank, pivots, rref_mat)."""
    if not mat or not mat[0]:
        return 0, [], []
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    pivots: list[int] = []
    r = 0
    zero = Fraction(0, 1)
    for c in range(n):
        if r == m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] != zero:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        inv_pv = Fraction(pv.denominator, pv.numerator)
        row_r = [x * inv_pv for x in A[r]]
        A[r] = row_r
        for i in range(m):
            if i != r and A[i][c] != zero:
                fac = A[i][c]
                row_i = A[i]
                for j in range(c, n):
                    if row_r[j] != zero:
                        row_i[j] = row_i[j] - fac * row_r[j]
        pivots.append(c)
        r += 1
    return r, pivots, A


def q_rank(mat: list[list[Fraction]]) -> int:
    rk, _, _ = q_rref(mat)
    return rk


def q_det(mat: list[list[Fraction]]) -> Fraction:
    """Exact determinant over Q (Fraction) via Gaussian elimination."""
    n = len(mat)
    A = [row[:] for row in mat]
    det = Fraction(1, 1)
    zero = Fraction(0, 1)
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if A[i][c] != zero:
                piv = i
                break
        if piv == -1:
            return zero
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det = det * pv
        inv_pv = Fraction(pv.denominator, pv.numerator)
        row_c = A[c]
        for i in range(c + 1, n):
            if A[i][c] != zero:
                fac = A[i][c] * inv_pv
                row_i = A[i]
                for j in range(c, n):
                    if row_c[j] != zero:
                        row_i[j] = row_i[j] - fac * row_c[j]
    return det


def q_nullspace_basis(mat: list[list[Fraction]], ncols: int) -> list[list[Fraction]]:
    """Exact right nullspace basis over Q (Fraction)."""
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    if not mat:
        return [[one if i == j else zero for j in range(ncols)] for i in range(ncols)]
    _, pivots, R = q_rref(mat)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [zero] * ncols
        vec[fc] = one
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -R[row_idx][fc]
        basis.append(vec)
    return basis


def q_rowspace_basis(vecs: list[list[Fraction]]) -> list[list[Fraction]]:
    if not vecs:
        return []
    rk, _, R = q_rref(vecs)
    return R[:rk]


def mod_rref(mat: list[list[int]], p: int) -> tuple[int, list[int], list[list[int]]]:
    """Exact RREF over F_p (works for any prime p, including p = 2)."""
    if not mat or not mat[0]:
        return 0, [], []
    m = len(mat)
    n = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    pivots: list[int] = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        row_r = [(x * inv) % p for x in A[r]]
        A[r] = row_r
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                row_i = A[i]
                for j in range(c, n):
                    if row_r[j]:
                        row_i[j] = (row_i[j] - fac * row_r[j]) % p
        pivots.append(c)
        r += 1
    return r, pivots, A


def mod_nullspace_basis(mat: list[list[int]], ncols: int, p: int) -> list[list[int]]:
    if not mat:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    _, pivots, R = mod_rref(mat, p)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-R[row_idx][fc]) % p
        basis.append(vec)
    return basis


# ============================================================================
# EXACT COMBINATORIAL HELPERS
# ============================================================================


def make_reflexive(strict: list[list[int]]) -> list[list[int]]:
    n = len(strict)
    A = [row[:] for row in strict]
    for i in range(n):
        A[i][i] = 1
    return A


def rel_mul(R1: list[list[int]], R2: list[list[int]]) -> list[list[int]]:
    n = len(R1)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if R1[i][k]:
                row2 = R2[k]
                out_i = out[i]
                for j in range(n):
                    if row2[j]:
                        out_i[j] = 1
    return out


def is_c3_free(strict: list[list[int]]) -> bool:
    n = len(strict)
    for i in range(n):
        if strict[i][i]:
            return False
        for j in range(n):
            if strict[i][j] and strict[j][i]:
                return False
            if strict[i][j]:
                for k in range(n):
                    if strict[j][k] and strict[k][i]:
                        return False
    return True


def is_strongly_connected(strict: list[list[int]]) -> bool:
    n = len(strict)
    for s in range(n):
        seen = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if strict[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < n:
            return False
    return True


def check_compatible(A_r: list[list[int]], B_r: list[list[int]]) -> bool:
    n = len(A_r)
    for i in range(n):
        if not A_r[i][i] or not B_r[i][i]:
            return False
        for j in range(n):
            if i != j and A_r[i][j] and B_r[j][i]:
                return False
    for i in range(n):
        Ni = [u for u in range(n) if u != i and A_r[i][u]]
        NiB = {z for u in Ni for z in range(n) if B_r[u][z]}
        for z in range(n):
            if z != i and B_r[i][z] and z not in NiB:
                return False
    return True


def max_bipartite_m_matching(
    left_nodes: list[int],
    right_nodes: list[int],
    adj_sets: dict[int, set[int]],
    m: int,
) -> int:
    L = len(left_nodes)
    R = len(right_nodes)
    SRC = 0
    SNK = 1 + L + R
    N_tot = SNK + 1
    cap: list[dict[int, int]] = [{} for _ in range(N_tot)]

    def add_edge(u: int, v: int, c: int) -> None:
        cap[u][v] = cap[u].get(v, 0) + c
        cap[v].setdefault(u, 0)

    r_idx = {node: 1 + L + idx for idx, node in enumerate(right_nodes)}
    for idx, u in enumerate(left_nodes):
        lu = 1 + idx
        add_edge(SRC, lu, m)
        for z in adj_sets[u]:
            if z in r_idx:
                add_edge(lu, r_idx[z], 1)
    for idx in range(R):
        add_edge(1 + L + idx, SNK, 1)

    flow = 0
    while True:
        parent = [-1] * N_tot
        parent[SRC] = SRC
        q = deque([SRC])
        while q and parent[SNK] == -1:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and parent[v] == -1:
                    parent[v] = u
                    q.append(v)
        if parent[SNK] == -1:
            break
        aug = 1000000000
        v = SNK
        while v != SRC:
            u = parent[v]
            if cap[u][v] < aug:
                aug = cap[u][v]
            v = u
        v = SNK
        while v != SRC:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug
    return flow


def check_local_onto(A_r: list[list[int]], B_r: list[list[int]], m: int) -> tuple[bool, list[int]]:
    n = len(A_r)
    B_out = {v: {z for z in range(n) if B_r[v][z]} for v in range(n)}
    a_vec: list[int] = []
    ok = True
    for j in range(n):
        Nj = [u for u in range(n) if u != j and A_r[j][u]]
        NjB = sorted({z for u in Nj for z in B_out[u]})
        a_vec.append(m * len(Nj) - len(NjB))
        flow = max_bipartite_m_matching(Nj, NjB, B_out, m)
        if flow < len(NjB):
            ok = False
    return ok, a_vec


def build_fibers(A_r: list[list[int]], root_i: int, J: list[int]) -> tuple[list[int], list[list[int]]]:
    n = len(A_r)
    I_list = [root_i] + sorted(J)
    kI = len(I_list)
    X: dict[int, set[int]] = {}
    X[0] = {v for v in range(n) if v != root_i and A_r[root_i][v]}
    for pos, j in enumerate(I_list[1:], 1):
        X[pos] = {v for v in range(n) if A_r[j][v]}
    F_v = [[pos for pos in range(kI) if v in X[pos]] for v in range(n)]
    return I_list, F_v


def set_partitions(items: list[int]):
    if not items:
        yield []
        return
    first = items[0]
    for rest in set_partitions(items[1:]):
        for idx in range(len(rest)):
            yield rest[:idx] + [[first] + rest[idx]] + rest[idx + 1 :]
        yield [[first]] + rest


def score_partitions_union_find(
    parts_per_v: list[list[list[int]]],
    B_r: list[list[int]],
    m: int,
    kI: int,
) -> int:
    """Exact generalized hypergraph-component partition formula (integer union-find)."""
    n = len(B_r)
    dom = 0
    for pv in parts_per_v:
        for blk in pv:
            if len(blk) >= 2:
                dom += len(blk) - 1
    dom *= m
    cod = 0
    for z in range(n):
        parent = list(range(kI))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        merges = 0
        for v in range(n):
            if B_r[v][z]:
                for blk in parts_per_v[v]:
                    if len(blk) >= 2:
                        r0 = find(blk[0])
                        for x in blk[1:]:
                            rx = find(x)
                            if rx != r0:
                                parent[rx] = r0
                                merges += 1
        cod += merges
    return dom - cod


def eval_subspace_tuple_q(U_bases: list[list[list[Fraction]]], B_r: list[list[int]], m: int) -> int:
    n = len(B_r)
    dom = m * sum(len(ub) for ub in U_bases)
    cod = 0
    for z in range(n):
        vecs: list[list[Fraction]] = []
        for v in range(n):
            if B_r[v][z] and U_bases[v]:
                vecs.extend(U_bases[v])
        if vecs:
            cod += q_rank(vecs)
    return dom - cod


def eval_subspace_tuple_mod(U_bases: list[list[list[int]]], B_r: list[list[int]], m: int, p: int) -> int:
    n = len(B_r)
    dom = m * sum(len(ub) for ub in U_bases)
    cod = 0
    for z in range(n):
        vecs: list[list[int]] = []
        for v in range(n):
            if B_r[v][z] and U_bases[v]:
                vecs.extend(U_bases[v])
        if vecs:
            rk, _, _ = mod_rref(vecs, p)
            cod += rk
    return dom - cod


def is_nongraphic_q(ub: list[list[Fraction]], kI: int) -> bool:
    """Return True iff ub is NOT generated by pair-differences (e_a - e_b) over Q."""
    d = len(ub)
    if d == 0:
        return False
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    neg_one = Fraction(-1, 1)
    pair_vecs: list[list[Fraction]] = []
    for a in range(kI):
        for b in range(a + 1, kI):
            ev = [zero] * kI
            ev[a] = one
            ev[b] = neg_one
            if q_rank(ub + [ev]) == d:
                pair_vecs.append(ev)
    rk_p = q_rank(pair_vecs) if pair_vecs else 0
    return rk_p < d


def is_nongraphic_mod(ub: list[list[int]], kI: int, p: int) -> bool:
    """Return True iff ub is NOT generated by pair-differences (e_a - e_b) over F_p."""
    d = len(ub)
    if d == 0:
        return False
    pair_vecs: list[list[int]] = []
    for a in range(kI):
        for b in range(a + 1, kI):
            ev = [0] * kI
            ev[a] = 1
            ev[b] = (p - 1) % p
            rk, _, _ = mod_rref(ub + [ev], p)
            if rk == d:
                pair_vecs.append(ev)
    rk_p = mod_rref(pair_vecs, p)[0] if pair_vecs else 0
    return rk_p < d


def det_lcg(seed: int) -> list[int]:
    """Deterministic integer stream (pure int LCG) for explicit reproducible rational G."""
    x = seed
    out: list[int] = []
    for _ in range(5000):
        x = (1103515245 * x + 12345) % 2147483648
        val = (x // 65536) % 97 + 1
        out.append(val)
    return out


def build_exact_q_G(B_r: list[list[int]], m: int, seed: int) -> list[list[list[Fraction]]]:
    n = len(B_r)
    stream = det_lcg(seed)
    idx = 0
    zero = Fraction(0, 1)
    G: list[list[list[Fraction]]] = [[[zero for _ in range(n)] for _ in range(n)] for _ in range(m)]
    for h in range(m):
        for v in range(n):
            for z in range(n):
                if B_r[v][z]:
                    G[h][v][z] = Fraction(stream[idx], 1)
                    idx += 1
    return G


def build_left_kernel_q(
    B_r: list[list[int]],
    G: list[list[list[Fraction]]],
    S: list[int],
    m: int,
) -> list[list[Fraction]]:
    n = len(B_r)
    ambient = n * m
    zero = Fraction(0, 1)
    if not S:
        return []
    S_sorted = sorted(S)
    SB = sorted({z for v in S_sorted for z in range(n) if B_r[v][z]})
    ncols = len(S_sorted) * m
    nrows = len(SB)
    mat = [[zero] * ncols for _ in range(nrows)]
    for zi, z in enumerate(SB):
        for vi, v in enumerate(S_sorted):
            if B_r[v][z]:
                for h in range(m):
                    mat[zi][vi * m + h] = G[h][v][z]
    ns = q_nullspace_basis(mat, ncols)
    embedded: list[list[Fraction]] = []
    for vec in ns:
        full = [zero] * ambient
        for vi, v in enumerate(S_sorted):
            full[v * m : v * m + m] = vec[vi * m : vi * m + m]
        embedded.append(full)
    return embedded


def build_normalized_pq_q(
    L_j: list[list[list[Fraction]]],
    n: int,
    m: int,
    seed: int,
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[list[Fraction]]]]:
    """Construct an explicit normalized (P | Q) solution over exact Q (P_{jj} = I_k)."""
    k = m - 1
    ambient = n * m
    stream = det_lcg(seed)
    s_idx = 0
    full_rows: list[list[Fraction]] = []
    P_mat: list[list[Fraction]] = []
    K_bases: list[list[list[Fraction]]] = []

    for j in range(n):
        bj = L_j[j]
        aug = [vec[j * m : j * m + k] + vec for vec in bj]
        _, pivs, R = q_rref(aug)
        assert len(pivs) >= k and pivs[:k] == list(range(k)), f"Diag normalization failed at {j}"
        sec = [R[t][k:] for t in range(k)]
        ker = [R[t][k:] for t in range(k, len(bj))]
        K_bases.append(ker)
        for t in range(k):
            row = sec[t][:]
            for kv in ker:
                c = Fraction(stream[s_idx] % 11 + 1, 1)
                s_idx += 1
                for idx in range(ambient):
                    if kv[idx] != 0:
                        row[idx] = row[idx] + c * kv[idx]
            full_rows.append(row)
            prow: list[Fraction] = []
            for v in range(n):
                prow.extend(row[v * m : v * m + k])
            P_mat.append(prow)
    return P_mat, full_rows, K_bases


# ============================================================================
# CHECK 1: 7-VERTEX L3 > (L0, L0+, L1, L2, AND DM-L2) OVER EXACT Q
# ============================================================================


def verify_check1_7v_l3_vs_dm_l2() -> None:
    print("[CHECK 1] 7-Vertex L3 > (L0, L0+, L1, L2, AND DM-L2) Exact Q Certification")
    strict7 = [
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
    n = 7
    m = 3
    k = 2
    A7 = make_reflexive(strict7)
    A7_2 = rel_mul(A7, A7)
    assert is_c3_free(strict7)
    assert is_strongly_connected(strict7)
    assert check_compatible(A7, B7)
    assert all(A7_2[i][j] for i in range(n) for j in range(n) if B7[i][j])
    ok_onto, a_vec = check_local_onto(A7, B7, m)
    assert ok_onto and a_vec == [1, 0, 0, 2, 1, 1, 1]

    # Exact Q generic realization G
    G = build_exact_q_G(B7, m, seed=202701)
    L_j = [build_left_kernel_q(B7, G, [v for v in range(n) if A7[j][v]], m) for j in range(n)]
    K_j = [build_left_kernel_q(B7, G, [v for v in range(n) if v != j and A7[j][v]], m) for j in range(n)]
    for j in range(n):
        assert len(L_j[j]) == k + a_vec[j]
        assert len(K_j[j]) == a_vec[j]

    # Explicit invertible normalized (P | Q) over exact Q!
    P_mat, _, _ = build_normalized_pq_q(L_j, n, m, seed=202702)
    detP = q_det(P_mat)
    assert detP != Fraction(0, 1)
    # Check P_{jj} = I_2 for all j
    for j in range(n):
        for r1 in range(k):
            for c1 in range(k):
                expected = Fraction(1, 1) if r1 == c1 else Fraction(0, 1)
                assert P_mat[j * k + r1][j * k + c1] == expected

    # Exhaustive exact Q tight lattice L_tight(G) over ALL 2^7 = 128 subsets!
    tight_masks: list[int] = []
    basis_LJ: dict[int, list[list[Fraction]]] = {}
    for mask in range(1 << n):
        vecs = [vec for j in range(n) if ((mask >> j) & 1) for vec in L_j[j]]
        b_j = q_rowspace_basis(vecs)
        cnt = mask.bit_count()
        assert len(b_j) >= k * cnt, "Rado bound violated!"
        if len(b_j) == k * cnt:
            tight_masks.append(mask)
            basis_LJ[mask] = b_j

    expected_tight = [
        [], [1], [2], [1, 2], [2, 5], [1, 2, 5], [1, 2, 4, 5],
        [0, 1, 2, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6],
    ]
    actual_tight = [[j for j in range(n) if (t >> j) & 1] for t in tight_masks]
    assert actual_tight == expected_tight

    # Verify exact DM Theorem L1 (lattice closure + exact intersection dim(L_{J1} cap L_{J2}) == dim L_{J1 cap J2})
    tight_set = set(tight_masks)
    for m1 in tight_masks:
        for m2 in tight_masks:
            assert (m1 | m2) in tight_set and (m1 & m2) in tight_set
            rk_sum = q_rank(basis_LJ[m1] + basis_LJ[m2])
            dim_cap = len(basis_LJ[m1]) + len(basis_LJ[m2]) - rk_sum
            assert dim_cap == len(basis_LJ[m1 & m2])

    # Verify DM components & Exact Bridge at root 6 and root 3!
    # At root 6: J*(6) = V, J<(6) = {0,1,2,3,4,5}, 6 in A(J<(6)) because 2->6 and 5->6!
    assert strict7[2][6] == 1 and strict7[5][6] == 1
    m_lt6 = sum(1 << j for j in [0, 1, 2, 3, 4, 5])
    assert q_rank(basis_LJ[m_lt6] + K_j[6]) == len(basis_LJ[m_lt6])  # K_6 <= L_{J<(6)}!

    # At root 3: J*(3) = {0,1,2,3,4,5}, J<(3) = {0,1,2,4,5}, 3 in A(J<(3)) because 2->3!
    assert strict7[2][3] == 1
    m_lt3 = sum(1 << j for j in [0, 1, 2, 4, 5])
    assert q_rank(basis_LJ[m_lt3] + K_j[3]) == len(basis_LJ[m_lt3])  # K_3 <= L_{J<(3)}!
    # Check L1 full-W closes root 3 with J = {0,1,2,4,5} (L1 > DM-L2!)
    I3, F3 = build_fibers(A7, 3, [0, 1, 2, 4, 5])
    sc3_full = score_partitions_union_find([[fv[:]] if fv else [] for fv in F3], B7, m, len(I3))
    assert sc3_full == a_vec[3] + sum(a_vec[j] for j in [0, 1, 2, 4, 5])

    # Exhaustively verify ALL 64 subsets J fail L0/L0+/L1 at root 6, ALL 128 L2 fail on J={0..5},
    # and single-arc-pruning L3 hits 6 = sum a_j!
    for mask in range(1 << 6):
        J_try = [j for j in range(6) if (mask >> j) & 1]
        I_t, F_t = build_fibers(A7, 6, J_try)
        tgt = a_vec[6] + sum(a_vec[j] for j in J_try)
        sc_w = score_partitions_union_find([[fv[:]] if fv else [] for fv in F_t], B7, m, len(I_t))
        assert sc_w < tgt
    I6, F6 = build_fibers(A7, 6, [0, 1, 2, 3, 4, 5])
    for vmask in range(1 << 7):
        parts_v = [[F6[v][:]] if ((vmask >> v) & 1) else [] for v in range(7)]
        assert score_partitions_union_find(parts_v, B7, m, len(I6)) < 6
    # Single-arc-pruning L3 at v=3: F6[3] = [0, 3, 4] (representing I6 positions for vertices 6, 2, 3)
    # Prune vertex 2 (position 3 in I6=[6,0,1,2,3,4,5]) off F6[3]!
    pos2 = I6.index(2)
    parts_l3 = [[fv[:]] if fv else [] for fv in F6]
    parts_l3[3] = [[x for x in F6[3] if x != pos2], [pos2]]
    sc_l3_uf = score_partitions_union_find(parts_l3, B7, m, len(I6))
    # Cross-check against exact Q RREF!
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    neg_one = Fraction(-1, 1)
    U_l3_q: list[list[list[Fraction]]] = []
    for v in range(n):
        ub: list[list[Fraction]] = []
        for blk in parts_l3[v]:
            if len(blk) >= 2:
                for x in blk[1:]:
                    vec = [zero] * len(I6)
                    vec[blk[0]] = neg_one
                    vec[x] = one
                    ub.append(vec)
        U_l3_q.append(ub)
    sc_l3_q = eval_subspace_tuple_q(U_l3_q, B7, m)
    assert sc_l3_uf == 6 and sc_l3_q == 6
    print("  PASS: |L_tight|=10 (exact Q), det(P)!=0 (P_jj=I_2), root 6 beats DM-L2 & all L0/L0+/L1/L2 (L3=6=sum a_j)!")


# ============================================================================
# CHECK 2: 5-VERTEX SING_IN_A_FAIL — EXPLICIT RowConstDet REFUTATION OVER Q
# ============================================================================


def verify_check2_5v_sing_in_a_fail() -> None:
    print("[CHECK 2] 5-Vertex SING_IN_A_FAIL: Dropping i not in A(J^<(i)) from DM-L2 Breaks RowConstDet (Exact Q)")
    strict5 = [
        [0, 1, 1, 0, 0],
        [0, 0, 0, 0, 1],
        [0, 0, 0, 1, 0],
        [0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0],
    ]
    B5 = [
        [1, 1, 1, 0, 0],
        [0, 1, 1, 0, 1],
        [0, 1, 1, 1, 0],
        [0, 1, 0, 1, 1],
        [1, 0, 1, 0, 1],
    ]
    n = 5
    m = 3
    k = 2
    A5 = make_reflexive(strict5)
    assert is_strongly_connected(strict5)
    assert check_compatible(A5, B5)
    ok_onto, a_vec = check_local_onto(A5, B5, m)
    assert ok_onto and a_vec == [2, 0, 0, 0, 0]

    G = build_exact_q_G(B5, m, seed=202705)
    L_j = [build_left_kernel_q(B5, G, [v for v in range(n) if A5[j][v]], m) for j in range(n)]
    K_j = [build_left_kernel_q(B5, G, [v for v in range(n) if v != j and A5[j][v]], m) for j in range(n)]
    for j in range(n):
        assert len(L_j[j]) == k + a_vec[j]
        assert len(K_j[j]) == a_vec[j]

    # Exhaustive exact Q tight lattice over ALL 2^5 = 32 subsets!
    tight_masks: list[int] = []
    basis_LJ: dict[int, list[list[Fraction]]] = {}
    for mask in range(1 << n):
        vecs = [vec for j in range(n) if ((mask >> j) & 1) for vec in L_j[j]]
        b_j = q_rowspace_basis(vecs)
        cnt = mask.bit_count()
        assert len(b_j) >= k * cnt
        if len(b_j) == k * cnt:
            tight_masks.append(mask)
            basis_LJ[mask] = b_j

    assert len(tight_masks) == 17  # all 16 subsets of {1,2,3,4} plus V={0,1,2,3,4}
    m_Jlt0 = sum(1 << j for j in [1, 2, 3, 4])
    assert m_Jlt0 in basis_LJ and ((1 << n) - 1) in basis_LJ
    assert strict5[4][0] == 1  # 0 in A(J^<(0))!

    # Verify K_0 NOT<= L_{J^<(0)} AND all 16 subsets J <= {1,2,3,4} fail dim(K_0 + L_J) == 2|J|!
    rk_Jlt = len(basis_LJ[m_Jlt0])
    rk_Jlt_K0 = q_rank(basis_LJ[m_Jlt0] + K_j[0])
    assert rk_Jlt == 8 and rk_Jlt_K0 == 9  # STRICTLY GREATER!
    for mask in range(1 << 4):
        J_sub = [1 + idx for idx in range(4) if (mask >> idx) & 1]
        vecs = [vec for j in J_sub for vec in L_j[j]] + K_j[0]
        assert q_rank(vecs) > k * len(J_sub)

    # Explicit invertible normalized (P | Q) over exact Q!
    P_mat, _, _ = build_normalized_pq_q(L_j, n, m, seed=202706)
    det0 = q_det(P_mat)
    assert det0 != Fraction(0, 1)
    for j in range(n):
        for r1 in range(k):
            for c1 in range(k):
                expected = Fraction(1, 1) if r1 == c1 else Fraction(0, 1)
                assert P_mat[j * k + r1][j * k + c1] == expected

    # Pick w in K_0 \ L_{J^<(0)} and explicitly refute RowConstDet via det(P + t * Delta)!
    w_chosen: list[Fraction] | None = None
    for w in K_j[0]:
        if q_rank(basis_LJ[m_Jlt0] + [w]) > rk_Jlt:
            w_chosen = w
            break
    assert w_chosen is not None
    # Verify w_chosen is genuinely in K_0 = L(N_0): vanishes outside N_0={1,2} and satisfies w G = 0
    zero = Fraction(0, 1)
    for v in [0, 3, 4]:
        for h in range(m):
            assert w_chosen[v * m + h] == zero
    for z in range(n):
        tot = zero
        for v in range(n):
            if B5[v][z]:
                for h in range(m):
                    tot = tot + G[h][v][z] * w_chosen[v * m + h]
        assert tot == zero

    # Extract P-part of w_chosen
    w_P: list[Fraction] = []
    for v in range(n):
        w_P.extend(w_chosen[v * m : v * m + k])

    # Test perturbing row 0 or row 1 of P (both in vertex 0's row block!)
    found_nonconst = False
    for row_idx in range(k):
        P1 = [r[:] for r in P_mat]
        P2 = [r[:] for r in P_mat]
        for c in range(n * k):
            P1[row_idx][c] = P1[row_idx][c] + w_P[c]
            P2[row_idx][c] = P2[row_idx][c] + Fraction(2, 1) * w_P[c]
        det1 = q_det(P1)
        det2 = q_det(P2)
        if det1 != det0:
            # Verify exact linearity det(P + t Delta) = det0 * (1 + c * t): det2 - det1 == det1 - det0!
            assert det2 - det1 == det1 - det0
            c_slope = (det1 - det0) * Fraction(det0.denominator, det0.numerator)
            assert c_slope != zero
            found_nonconst = True
            print(
                f"  PASS: |L_tight|=17, [0]={{0}}, 0 in A(J^<(0)), K_0 NOT<= L_{{J^<(0)}} (dim 9>8), "
                f"RowConstDet REFUTED at row {row_idx} with exact rational slope c = {c_slope} != 0!"
            )
            break
    assert found_nonconst


# ============================================================================
# CHECK 3: CHARACTERISTIC-FREE L4 > L3 SEPARATIONS (14v CORE & 22v SC HOST)
# ============================================================================


def verify_check3_l4_gt_l3() -> None:
    print("[CHECK 3] Characteristic-Free L4 > L3 Non-Graphic Separations (14v Core & 22v SC Host, Q & F_2)")
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    neg_one = Fraction(-1, 1)

    # --- 3A: 14-vertex C_3-free B = A core ---
    n14 = 14
    s14 = [[0] * n14 for _ in range(n14)]
    a, b, c, d = 0, 1, 2, 3
    v0, u1, u2, w1, w2 = 4, 5, 6, 7, 8
    z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13
    for x in [v0, u1, w1]:
        s14[a][x] = 1
    for x in [v0, u2, w2]:
        s14[b][x] = 1
    for x in [v0, u1, w2]:
        s14[c][x] = 1
    for x in [v0, u2, w1]:
        s14[d][x] = 1
    for z in [z0, z1, z2, z3, z4]:
        s14[v0][z] = 1
    for z in [z1, z2]:
        s14[u1][z] = 1
        s14[u2][z] = 1
    for z in [z3, z4]:
        s14[w1][z] = 1
        s14[w2][z] = 1

    A14 = make_reflexive(s14)
    B14 = [r[:] for r in A14]
    assert is_c3_free(s14) and check_compatible(A14, B14)

    I14, F14 = build_fibers(A14, a, [b, c, d])
    kI14 = len(I14)
    active14 = [v for v in range(n14) if len(F14[v]) >= 2]
    assert active14 == [4, 5, 6, 7, 8]
    all_parts14 = [list(set_partitions(F14[v])) for v in active14]
    best_l3_14 = -1000000
    cnt14 = 0
    for combo in itertools.product(*all_parts14):
        pf = [[] for _ in range(n14)]
        for v, pv in zip(active14, combo):
            pf[v] = pv
        sc = score_partitions_union_find(pf, B14, 3, kI14)
        if sc > best_l3_14:
            best_l3_14 = sc
        cnt14 += 1
    assert cnt14 == 240 and best_l3_14 == 0

    # Non-graphic witness over exact Q and exact F_2
    U14_q: list[list[list[Fraction]]] = [[] for _ in range(n14)]
    U14_q[v0] = [[one, one, neg_one, neg_one]]
    U14_q[u1] = [[one, zero, neg_one, zero]]
    U14_q[u2] = [[zero, one, zero, neg_one]]
    U14_q[w1] = [[one, zero, zero, neg_one]]
    U14_q[w2] = [[zero, one, neg_one, zero]]
    assert is_nongraphic_q(U14_q[v0], kI14)
    assert eval_subspace_tuple_q(U14_q, B14, 3) == 1

    U14_f2: list[list[list[int]]] = [[] for _ in range(n14)]
    U14_f2[v0] = [[1, 1, 1, 1]]
    U14_f2[u1] = [[1, 0, 1, 0]]
    U14_f2[u2] = [[0, 1, 0, 1]]
    U14_f2[w1] = [[1, 0, 0, 1]]
    U14_f2[w2] = [[0, 1, 1, 0]]
    assert is_nongraphic_mod(U14_f2[v0], kI14, 2)
    assert eval_subspace_tuple_mod(U14_f2, B14, 3, 2) == 1

    # --- 3B: 22-vertex Strongly Connected C_3-free A <= B <= A^2 local 3slot-ONTO PQ-admitting Host ---
    n22 = 22
    v0 = 0
    a, b, c, d = 1, 2, 3, 4
    u1, u2, w1, w2 = 5, 6, 7, 8
    z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13
    ta, tb, tc, td = 14, 15, 16, 17
    sa, sb, sc, sd = 18, 19, 20, 21
    s22 = [[0] * n22 for _ in range(n22)]
    for x in [v0, u1, w1]:
        s22[a][x] = 1
    for x in [v0, u2, w2]:
        s22[b][x] = 1
    for x in [v0, u1, w2]:
        s22[c][x] = 1
    for x in [v0, u2, w1]:
        s22[d][x] = 1
    for z in [z0, z1, z2, z3, z4]:
        s22[v0][z] = 1
    for z in [z1, z2]:
        s22[u1][z] = 1
        s22[u2][z] = 1
    for z in [z3, z4]:
        s22[w1][z] = 1
        s22[w2][z] = 1
    s22[z0][ta] = 1
    s22[z1][ta] = 1
    s22[z2][tb] = 1
    s22[z3][tc] = 1
    s22[z4][td] = 1
    s22[ta][a] = 1; s22[ta][sa] = 1; s22[sa][u1] = 1
    s22[tb][b] = 1; s22[tb][sb] = 1; s22[sb][u2] = 1
    s22[tc][c] = 1; s22[tc][sc] = 1; s22[sc][w2] = 1
    s22[td][d] = 1; s22[td][sd] = 1; s22[sd][w1] = 1

    A22 = make_reflexive(s22)
    A22_2 = rel_mul(A22, A22)
    B22 = [r[:] for r in A22]
    B22[sa][z1] = 1; B22[sb][z2] = 1; B22[sc][z3] = 1; B22[sd][z4] = 1

    assert is_strongly_connected(s22) and is_c3_free(s22) and check_compatible(A22, B22)
    assert all(A22_2[i][j] for i in range(n22) for j in range(n22) if B22[i][j])
    ok22, a22 = check_local_onto(A22, B22, 3)
    assert ok22 and a22 == [6, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

    J22 = [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td]
    I22, F22 = build_fibers(A22, v0, J22)
    kI22 = len(I22)
    # By No-Pruning Lemma: verify |vB| <= 3 for all active v not in {0, 1, 2, 3, 4}!
    prunable22 = [v for v in range(n22) if len(F22[v]) >= 2 and sum(B22[v]) > 3]
    assert prunable22 == [0, 1, 2, 3, 4]
    base_parts22 = [[F22[v][:]] if F22[v] else [] for v in range(n22)]
    all_parts22 = [list(set_partitions(F22[v])) for v in prunable22]
    best_l3_22 = -1000000
    cnt22 = 0
    for combo in itertools.product(*all_parts22):
        pf = [pv[:] for pv in base_parts22]
        for v, pv in zip(prunable22, combo):
            pf[v] = pv
        sc = score_partitions_union_find(pf, B22, 3, kI22)
        if sc > best_l3_22:
            best_l3_22 = sc
        cnt22 += 1
    assert cnt22 == 240 and best_l3_22 == 6

    # Non-graphic witness on 22v over exact Q and exact F_2!
    pos_of = {vert: pos for pos, vert in enumerate(I22)}
    U22_q: list[list[list[Fraction]]] = [[] for _ in range(n22)]
    U22_f2: list[list[list[int]]] = [[] for _ in range(n22)]
    for v in range(n22):
        if v == v0:
            vq = [zero] * kI22
            vq[pos_of[a]] = one; vq[pos_of[b]] = one; vq[pos_of[c]] = neg_one; vq[pos_of[d]] = neg_one
            U22_q[v] = [vq]
            vf = [0] * kI22
            vf[pos_of[a]] = 1; vf[pos_of[b]] = 1; vf[pos_of[c]] = 1; vf[pos_of[d]] = 1
            U22_f2[v] = [vf]
        elif v in (a, b, c, d):
            U22_q[v] = []
            U22_f2[v] = []
        elif len(F22[v]) >= 2:
            fv = F22[v]
            U22_q[v] = [
                [one if x == pos else (neg_one if x == fv[0] else zero) for x in range(kI22)]
                for pos in fv[1:]
            ]
            U22_f2[v] = [
                [1 if x == pos else (1 if x == fv[0] else 0) for x in range(kI22)]
                for pos in fv[1:]
            ]
    assert is_nongraphic_q(U22_q[v0], kI22)
    assert is_nongraphic_mod(U22_f2[v0], kI22, 2)
    assert eval_subspace_tuple_q(U22_q, B22, 3) == 7
    assert eval_subspace_tuple_mod(U22_f2, B22, 3, 2) == 7

    # Certify invertible normalized (P | Q) on 22v over exact F_{1000000007}!
    p_mod = 1000000007
    stream = det_lcg(202709)
    idx = 0
    Gm = [[[0 for _ in range(n22)] for _ in range(n22)] for _ in range(3)]
    for h in range(3):
        for v in range(n22):
            for z in range(n22):
                if B22[v][z]:
                    Gm[h][v][z] = stream[idx]
                    idx += 1
    P_rows_m: list[list[int]] = []
    for j in range(n22):
        S_j = [v for v in range(n22) if A22[j][v]]
        SB_j = sorted({z for v in S_j for z in range(n22) if B22[v][z]})
        mat_j = [[0] * (len(S_j) * 3) for _ in range(len(SB_j))]
        for zi, z in enumerate(SB_j):
            for vi, v in enumerate(S_j):
                if B22[v][z]:
                    for h in range(3):
                        mat_j[zi][vi * 3 + h] = Gm[h][v][z]
        ns_j = mod_nullspace_basis(mat_j, len(S_j) * 3, p_mod)
        emb_j: list[list[int]] = []
        for vec in ns_j:
            full = [0] * (n22 * 3)
            for vi, v in enumerate(S_j):
                full[v * 3 : v * 3 + 3] = vec[vi * 3 : vi * 3 + 3]
            emb_j.append(full)
        aug = [vec[j * 3 : j * 3 + 2] + vec for vec in emb_j]
        _, pivs, R = mod_rref(aug, p_mod)
        assert len(pivs) >= 2 and pivs[:2] == [0, 1]
        sec = [R[t][2:] for t in range(2)]
        ker = [R[t][2:] for t in range(2, len(emb_j))]
        for t in range(2):
            row = sec[t][:]
            for kv in ker:
                c_val = stream[idx % len(stream)]
                idx += 1
                for ii in range(n22 * 3):
                    if kv[ii]:
                        row[ii] = (row[ii] + c_val * kv[ii]) % p_mod
            prow: list[int] = []
            for v in range(n22):
                prow.extend(row[v * 3 : v * 3 + 2])
            P_rows_m.append(prow)
    rkP_22, _, _ = mod_rref(P_rows_m, p_mod)
    assert rkP_22 == 44
    print("  PASS: 14v core (240/240 L3<=0 < 1=L4 over Q & F_2) AND 22v SC 3slot-ONTO PQ host (240/240 L3<=6 < 7=L4 over Q & F_2, rank(P)=44/44)!")


# ============================================================================
# CHECK 4: GENERALIZED PARTITION FORMULA & COUPLED TREE-SFM > SINGLE-VERTEX
# ============================================================================


def verify_check4_coupled_l3_blowups() -> None:
    print("[CHECK 4] Generalized Partition Formula & Coupled Multi-Vertex L3 > Exhaustive Single-Vertex Pruning")
    strict7 = [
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
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    neg_one = Fraction(-1, 1)

    for label, is_trans, expected_tgt, expected_full in [
        ("indep_2^7", False, 24, 22),
        ("trans_2^7", True, 38, 36),
    ]:
        N = 14
        sb = [[0] * N for _ in range(N)]
        Bb = [[0] * N for _ in range(N)]
        for i in range(7):
            for j in range(7):
                if i == j:
                    for a1 in range(2):
                        for b1 in range(2):
                            if is_trans and a1 < b1:
                                sb[2 * i + a1][2 * i + b1] = 1
                            if a1 == b1 or (is_trans and a1 < b1):
                                Bb[2 * i + a1][2 * i + b1] = 1
                else:
                    if strict7[i][j]:
                        for a1 in range(2):
                            for b1 in range(2):
                                sb[2 * i + a1][2 * j + b1] = 1
                    if B7[i][j]:
                        for a1 in range(2):
                            for b1 in range(2):
                                Bb[2 * i + a1][2 * j + b1] = 1
        Ab = make_reflexive(sb)
        assert is_c3_free(sb) and is_strongly_connected(sb) and check_compatible(Ab, Bb)
        ok, av = check_local_onto(Ab, Bb, 3)
        assert ok and sum(av) == expected_tgt

        rt = 12
        J = [j for j in range(N) if j != rt]
        Ib, Fb = build_fibers(Ab, rt, J)
        kIb = len(Ib)
        parts_full = [[fv[:]] if fv else [] for fv in Fb]
        sc_full = score_partitions_union_find(parts_full, Bb, 3, kIb)
        assert sc_full == expected_full

        # EXHAUSTIVELY check ALL arbitrary partitions of EVERY single prunable vertex v!
        single_v_checked = 0
        for v in range(N):
            if len(Fb[v]) >= 2 and sum(Bb[v]) > 3:
                for pv in set_partitions(Fb[v]):
                    parts_try = [p[:] for p in parts_full]
                    parts_try[v] = pv
                    sc = score_partitions_union_find(parts_try, Bb, 3, kIb)
                    assert sc <= expected_full
                    single_v_checked += 1

        # Coupled 2-vertex (plus twin of root) pruned partition:
        # Split twins of vertex 2 ({4, 5}) off fibers F_6 and F_7 (twins of vertex 3),
        # and split vertex 13 off F_13!
        pos_of = {vert: pos for pos, vert in enumerate(Ib)}
        twin2_pos = {pos_of[4], pos_of[5]}
        parts_coupled = [p[:] for p in parts_full]
        for v3 in [6, 7]:
            p_keep = [x for x in Fb[v3] if x not in twin2_pos]
            p_drop = [x for x in Fb[v3] if x in twin2_pos]
            parts_coupled[v3] = [p_keep, p_drop]
        # Split twins of vertex 6 ({12, 13} cap F_13) off F_13!
        twin6_pos = {pos_of[12], pos_of[13]}
        p13_keep = [x for x in Fb[13] if x not in twin6_pos]
        p13_drop = [x for x in Fb[13] if x in twin6_pos]
        parts_coupled[13] = [p13_keep, p13_drop]

        sc_coupled_uf = score_partitions_union_find(parts_coupled, Bb, 3, kIb)
        # Cross-check against BOTH Formula 2 (shifted relative to sum a_j - d_eff) AND exact Q RREF!
        XI = [v for v in range(N) if Fb[v]]
        YI = sorted({z for v in XI for z in range(N) if Bb[v][z]})
        deff = 3 * len(XI) - len(YI) - 2 * len(J)
        pen = 3 * sum(len(parts_coupled[v]) - 1 for v in XI)
        cbonus = 0
        for z in YI:
            Hz = sorted({x for v in XI if Bb[v][z] for x in Fb[v]})
            par = {x: x for x in Hz}

            def find_z(x: int) -> int:
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for v in XI:
                if Bb[v][z]:
                    for blk in parts_coupled[v]:
                        if len(blk) >= 2:
                            r0 = find_z(blk[0])
                            for x in blk[1:]:
                                rx = find_z(x)
                                if rx != r0:
                                    par[rx] = r0
            cbonus += len({find_z(x) for x in Hz}) - 1
        sc_coupled_f2 = expected_tgt - deff - pen + cbonus

        U_q: list[list[list[Fraction]]] = []
        for v in range(N):
            ub: list[list[Fraction]] = []
            for blk in parts_coupled[v]:
                if len(blk) >= 2:
                    for x in blk[1:]:
                        vec = [zero] * kIb
                        vec[blk[0]] = neg_one
                        vec[x] = one
                        ub.append(vec)
            U_q.append(ub)
        sc_coupled_q = eval_subspace_tuple_q(U_q, Bb, 3)

        assert sc_coupled_uf == expected_tgt
        assert sc_coupled_f2 == expected_tgt
        assert sc_coupled_q == expected_tgt
        print(
            f"  PASS [{label}]: fullW={expected_full}, EXHAUSTIVE {single_v_checked} single-vertex "
            f"partitions <= {expected_full}, coupled partition hits {expected_tgt} (UF == Form2 == Q-RREF)!"
        )


def main() -> None:
    print("=" * 78)
    print("W2-B MASTER EXACT ZERO-FLOAT VERIFIER (PURE STDLIB, EXACT int / Fraction)")
    print("=" * 78)
    verify_check1_7v_l3_vs_dm_l2()
    verify_check2_5v_sing_in_a_fail()
    verify_check3_l4_gt_l3()
    verify_check4_coupled_l3_blowups()
    print("=" * 78)
    print("ALL 4 MASTER EXACT ZERO-FLOAT CHECKS PASSED WITH 0 ERRORS!")
    print("=" * 78)


if __name__ == "__main__":
    main()
