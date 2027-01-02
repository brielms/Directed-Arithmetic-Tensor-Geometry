#!/usr/bin/env python3
r"""Mission 1 Discovery Script: Exact Nc-Rank Linear Pencil D_r & Subspace Witness Theory (Theorem C).

Implements:
1. Exact combinatorial Hall check + generic F_p check for local `ONTO` (m, B).
2. Exact blowup rank/corank of D_r over multiple large primes F_p for r = 1, 2, 3, 4.
3. Exact Wong-sequence shrunk-subspace extractor on D_r -> base-field subspace tuple (U_v <= W_v),
   certifying exact equality sigma_i(J) = corank(D_r)/r whenever lower bound == upper bound!
4. Coordinate-line (Theorem A tight rooted set) vs genuinely non-coordinate subspace witness analysis.
5. Comprehensive crucible across C_4 calibrations, structured families, rigid H^1=0 hosts,
   random 3slot-ONTO C_3-free digraphs (n=4..16), and integer-weight blowups.
"""

from __future__ import annotations

import itertools
import json
import random
import time
from collections import deque

import numpy as np

PRIMES = [1000000007, 1000000009]


def mod_rref(mat: list[list[int]], p: int) -> tuple[int, list[int], list[list[int]]]:
    r"""Exact RREF over F_p. Returns (rank, pivot_cols, rref_mat)."""
    if not mat or not mat[0]:
        return 0, [], []
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    pivots = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c] % p, p - 2, p)
        row_r = [(x * inv) % p for x in A[r]]
        A[r] = row_r
        for i in range(m):
            if i != r and A[i][c] % p != 0:
                fac = A[i][c] % p
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - fac * row_r[j]) % p
        pivots.append(c)
        r += 1
    return r, pivots, A


def mod_nullspace_basis(mat: list[list[int]], ncols: int, p: int) -> list[list[int]]:
    r"""Return basis of right nullspace {x in F_p^ncols : mat @ x = 0}."""
    if not mat:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    rk, pivots, R = mod_rref(mat, p)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-R[row_idx][fc]) % p
        basis.append(vec)
    return basis


def mod_rowspace_basis(vecs: list[list[int]], dim: int, p: int) -> list[list[int]]:
    r"""Return RREF basis of span(vecs) in F_p^dim."""
    if not vecs:
        return []
    rk, _, R = mod_rref(vecs, p)
    return R[:rk]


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


def make_reflexive(strict_adj: list[list[int]]) -> list[list[int]]:
    n = len(strict_adj)
    A = [row[:] for row in strict_adj]
    for i in range(n):
        A[i][i] = 1
    return A


def check_compatible(A_refl, B_refl) -> bool:
    r"""Check A cap B^T = Delta and iB \ {i} subseteq N_i B."""
    n = len(A_refl)
    for i in range(n):
        if not A_refl[i][i] or not B_refl[i][i]:
            return False
        for j in range(n):
            if i != j and A_refl[i][j] and B_refl[j][i]:
                return False
    for i in range(n):
        Ni = [u for u in range(n) if u != i and A_refl[i][u]]
        NiB = {z for u in Ni for z in range(n) if B_refl[u][z]}
        for z in range(n):
            if z != i and B_refl[i][z] and z not in NiB:
                return False
    return True


def max_bipartite_m_matching(left_nodes: list[int], right_nodes: list[int], adj_sets: dict[int, set[int]], m: int) -> int:
    r"""Max flow from S -> left (cap m) -> right (cap 1) -> T (cap 1)."""
    # Simple Edmonds-Karp
    L = len(left_nodes)
    R = len(right_nodes)
    SRC = 0
    SNK = 1 + L + R
    N_tot = SNK + 1
    cap = [dict() for _ in range(N_tot)]

    def add_edge(u, v, c):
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
        # Augment
        aug = 10**9
        v = SNK
        while v != SRC:
            u = parent[v]
            aug = min(aug, cap[u][v])
            v = u
        v = SNK
        while v != SRC:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug
    return flow


def check_local_onto(A_refl, B_refl, m: int) -> tuple[bool, list[int]]:
    r"""Check local ONTO via exact Hall / bipartite m-matching at every vertex i.
    Returns (is_onto, a_vec) where a_j = m*|N_j| - |N_j B|.
    """
    n = len(A_refl)
    B_out = {v: {z for z in range(n) if B_refl[v][z]} for v in range(n)}
    a_vec = []
    ok = True
    for j in range(n):
        Nj = [u for u in range(n) if u != j and A_refl[j][u]]
        NjB = sorted({z for u in Nj for z in B_out[u]})
        a_vec.append(m * len(Nj) - len(NjB))
        flow = max_bipartite_m_matching(Nj, NjB, B_out, m)
        if flow < len(NjB):
            ok = False
    return ok, a_vec


def build_W_spaces(A_refl, root_i: int, J: list[int]):
    r"""Construct I = J u {root_i}, X_j, F_v, and explicit bases of W_v in F^|I|."""
    n = len(A_refl)
    I_list = [root_i] + sorted(J)
    kI = len(I_list)
    X = {}
    X[0] = {v for v in range(n) if v != root_i and A_refl[root_i][v]}  # N_i
    for pos, j in enumerate(I_list[1:], 1):
        X[pos] = {v for v in range(n) if A_refl[j][v]}  # jA

    F_v = []
    W_bases = []  # for each v, list of basis vectors in Z^kI (with sum = 0)
    for v in range(n):
        fv = [pos for pos in range(kI) if v in X[pos]]
        F_v.append(fv)
        if len(fv) <= 1:
            W_bases.append([])
        else:
            # Basis: e_{fv[t]} - e_{fv[0]} for t = 1..len(fv)-1
            b = []
            first = fv[0]
            for pos in fv[1:]:
                vec = [0] * kI
                vec[first] = -1
                vec[pos] = 1
                b.append(vec)
            W_bases.append(b)
    return I_list, F_v, W_bases


def eval_subspace_tuple(U_bases: list[list[list[int]]], B_refl, m: int, kI: int, p: int) -> int:
    r"""Compute exact score: m * sum_v dim U_v - sum_z dim(sum_{v: z in vB} U_v) over F_p."""
    n = len(B_refl)
    dom_part = m * sum(len(ub) for ub in U_bases)
    cod_part = 0
    for z in range(n):
        vecs = []
        for v in range(n):
            if B_refl[v][z] and U_bases[v]:
                vecs.extend(U_bases[v])
        if vecs:
            rk, _, _ = mod_rref(vecs, p)
            cod_part += rk
    return dom_part - cod_part


def build_Dr_matrix(A_refl, B_refl, m: int, root_i: int, J: list[int], r: int, p: int, rng: random.Random):
    r"""Build exact matrix of D_r over F_p for random generic G_{h, v, z} in M_r(F_p).
    Returns (mat, nrows, ncols, col_blocks, I_list, W_bases).
    """
    n = len(A_refl)
    I_list, F_v, W_bases = build_W_spaces(A_refl, root_i, J)
    kI = len(I_list)

    # Column layout: for each v in 0..n-1, h in 0..m-1, basis vector b in W_bases[v], copy c in 0..r-1
    col_blocks = {}  # (v, h) -> (start_col, dim_Wv)
    col_offset = 0
    for v in range(n):
        dv = len(W_bases[v])
        for h in range(m):
            col_blocks[(v, h)] = (col_offset, dv)
            col_offset += dv * r
    ncols = col_offset
    nrows = n * kI * r

    if ncols == 0:
        return [], nrows, 0, col_blocks, I_list, W_bases

    # Build dense matrix (nrows x ncols)
    mat = [[0] * ncols for _ in range(nrows)]
    for v in range(n):
        dv = len(W_bases[v])
        if dv == 0:
            continue
        wb = W_bases[v]
        for z in range(n):
            if not B_refl[v][z]:
                continue
            row_z_base = z * kI * r
            for h in range(m):
                c0, _ = col_blocks[(v, h)]
                # Random r x r matrix G^T
                GT = [[rng.randrange(1, p) for _ in range(r)] for _ in range(r)]
                # (iota_v otimes G^T): basis vector b_idx (dim dv) x c_in (0..r-1)
                # maps to sum_{pos} wb[b_idx][pos] * e_pos otimes (sum_{c_out} GT[c_out][c_in] e_{c_out})
                for b_idx in range(dv):
                    vec = wb[b_idx]
                    nz_pos = [(pos, val % p) for pos, val in enumerate(vec) if val != 0]
                    for c_in in range(r):
                        col = c0 + b_idx * r + c_in
                        for c_out in range(r):
                            gval = GT[c_out][c_in]
                            for pos, wval in nz_pos:
                                row = row_z_base + pos * r + c_out
                                mat[row][col] = (mat[row][col] + wval * gval) % p

    return mat, nrows, ncols, col_blocks, I_list, W_bases


def wong_extract_subspaces(A_refl, B_refl, m: int, root_i: int, J: list[int], p: int, rng: random.Random):
    r"""Run exact r=1 generic matrix D_1 + Wong sequence to extract candidate shrunk subspaces U_v <= W_v.
    Returns (corank_r1, extracted_score, U_bases, is_exact_match).
    """
    n = len(A_refl)
    mat, nrows, ncols, col_blocks, I_list, W_bases = build_Dr_matrix(A_refl, B_refl, m, root_i, J, 1, p, rng)
    kI = len(I_list)
    if ncols == 0:
        return 0, 0, [[] for _ in range(n)], True

    # Compute rank and right nullspace K_0 = ker(D_1)
    rk, pivots, R = mod_rref(mat, p)
    corank_r1 = ncols - rk
    if corank_r1 == 0:
        return 0, 0, [[] for _ in range(n)], True

    # Right nullspace basis of D_1
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    K_vecs = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-R[row_idx][fc]) % p
        K_vecs.append(vec)

    # Wong sequence iteration:
    # Given K subseteq dom(D_1):
    # 1. Project K to U_v = sum_h pi_{v,h}(K) <= W_v (expressed in F_p^kI)
    # 2. Image S_z = sum_{v: z in vB} U_v <= F_p^kI
    # 3. Compute K_next = D_1^{-1}(oplus_z S_z)!
    # Wait: even easier! Solve D_1 x in oplus_z S_z by computing orthogonal complement S_z^perp (row vectors in F_p^kI)
    # and taking ker( (oplus_z S_z^perp) @ D_1 )!
    U_bases = [[] for _ in range(n)]
    best_score = 0
    best_U = [[] for _ in range(n)]

    for _step in range(n * kI + 5):
        # Extract U_v in F_p^kI from K_vecs
        new_U = [[] for _ in range(n)]
        for v in range(n):
            dv = len(W_bases[v])
            if dv == 0:
                continue
            wb = W_bases[v]
            collected = []
            for kv in K_vecs:
                for h in range(m):
                    c0, _ = col_blocks[(v, h)]
                    # Reconstruct vector in F_p^kI
                    vec = [0] * kI
                    nz = False
                    for b_idx in range(dv):
                        coeff = kv[c0 + b_idx]
                        if coeff != 0:
                            nz = True
                            bvec = wb[b_idx]
                            for pos in range(kI):
                                if bvec[pos]:
                                    vec[pos] = (vec[pos] + coeff * bvec[pos]) % p
                    if nz:
                        collected.append(vec)
            new_U[v] = mod_rowspace_basis(collected, kI, p)

        score = eval_subspace_tuple(new_U, B_refl, m, kI, p)
        if score > best_score:
            best_score = score
            best_U = [ub[:] for ub in new_U]
        if best_score == corank_r1:
            return corank_r1, best_score, best_U, True

        # Check convergence of U_v dimensions
        if [len(u) for u in new_U] == [len(u) for u in U_bases]:
            break
        U_bases = new_U

        # Compute S_z = sum_{v: z in vB} U_v, and its annihilator S_z^perp
        # Then K_next = ker(M_perp @ D_1)
        proj_rows = []
        for z in range(n):
            vecs = []
            for v in range(n):
                if B_refl[v][z] and U_bases[v]:
                    vecs.extend(U_bases[v])
            S_z = mod_rowspace_basis(vecs, kI, p)
            if len(S_z) == kI:
                continue
            # Nullspace of S_z gives annihilators in F_p^kI
            ann = mod_nullspace_basis(S_z, kI, p)
            row_z_base = z * kI
            for a_vec in ann:
                # Compute a_vec^T @ mat[row_z_base : row_z_base + kI, :]
                comb = [0] * ncols
                for pos in range(kI):
                    av = a_vec[pos]
                    if av != 0:
                        mrow = mat[row_z_base + pos]
                        for c in range(ncols):
                            if mrow[c]:
                                comb[c] = (comb[c] + av * mrow[c]) % p
                proj_rows.append(comb)

        if not proj_rows:
            # S_z = full for all z -> K_next = full dom, done
            K_vecs = [[1 if c == j else 0 for c in range(ncols)] for j in range(ncols)]
            # Re-evaluate full W_v once
            full_U = [mod_rowspace_basis(W_bases[v], kI, p) for v in range(n)]
            sc = eval_subspace_tuple(full_U, B_refl, m, kI, p)
            if sc > best_score:
                best_score = sc
                best_U = full_U
            break
        K_vecs = mod_nullspace_basis(proj_rows, ncols, p)

    # Also test full U_v = W_v (the Theorem A / full coordinate witness!)
    full_U = [mod_rowspace_basis(W_bases[v], kI, p) for v in range(n)]
    sc_full = eval_subspace_tuple(full_U, B_refl, m, kI, p)
    if sc_full > best_score:
        best_score = sc_full
        best_U = full_U

    return corank_r1, best_score, best_U, (best_score == corank_r1)


def is_coordinate_subspace_tuple(U_bases: list[list[list[int]]], kI: int, p: int) -> tuple[bool, str]:
    r"""Check whether every U_v is generated by pair-differences (e_a - e_b), i.e., a graphic/partition
    (coordinate-cluster) subspace of the zero-sum hyperplane, or genuinely non-coordinate!
    Note: A subspace U <= {sum x = 0} is a partition/coordinate subspace iff it is the direct sum
    of zero-sum hyperplanes on disjoint subsets of I (equivalently, generated by differences e_a - e_b).
    """
    non_coord_vs = []
    for v, ub in enumerate(U_bases):
        if not ub:
            continue
        # Find all pairs (a, b) such that e_a - e_b lies in span(ub)
        # Build RREF of ub; test each e_a - e_b
        # Even simpler: check rank([ub; e_a - e_b]) == len(ub)
        pair_vecs = []
        d = len(ub)
        for a in range(kI):
            for b in range(a + 1, kI):
                ev = [0] * kI
                ev[a] = 1
                ev[b] = p - 1
                rk, _, _ = mod_rref(ub + [ev], p)
                if rk == d:
                    pair_vecs.append(ev)
        rk_pairs, _, _ = mod_rref(pair_vecs, p) if pair_vecs else (0, [], [])
        if rk_pairs < d:
            non_coord_vs.append((v, d, rk_pairs))
    if not non_coord_vs:
        return True, "pure-partition (coordinate differences)"
    return False, f"GENUINELY NON-COORDINATE at {len(non_coord_vs)} vertices: {non_coord_vs[:5]}"


def check_tight_rooted_set(A_refl, B_refl, m: int, root_i: int) -> tuple[bool, list[int] | None]:
    r"""Exact search for a Theorem A tight rooted set X at root_i (for n <= 16):
    i in X, i not in (X \ {i}) A, and d(X) = m*|XA| - |XAB| - (m-1)*|X| == 0.
    """
    n = len(A_refl)
    # Candidate vertices for J = X \ {i}: must NOT have j -> i
    cands = [j for j in range(n) if j != root_i and not A_refl[j][root_i]]
    A_masks = [sum((1 << u) for u in range(n) if A_refl[v][u]) for v in range(n)]
    AB = rel_mul(A_refl, B_refl)
    AB_masks = [sum((1 << u) for u in range(n) if AB[v][u]) for v in range(n)]

    k = m - 1
    # Check all subsets of cands (fast for |cands| <= 16)
    if len(cands) > 16:
        return False, None
    for mask in range(1 << len(cands)):
        xa = A_masks[root_i]
        xab = AB_masks[root_i]
        sz = 1
        for idx in range(len(cands)):
            if (mask >> idx) & 1:
                j = cands[idx]
                xa |= A_masks[j]
                xab |= AB_masks[j]
                sz += 1
        dX = m * xa.bit_count() - xab.bit_count() - k * sz
        if dX == 0:
            X = [root_i] + [cands[idx] for idx in range(len(cands)) if (mask >> idx) & 1]
            return True, X
    return False, None


def compute_betti1_h1(strict_adj: list[list[int]]) -> int:
    r"""Compute dimension of directed cycle space H^1 of underlying undirected graph (|E| - |V| + c)
    and also check C_3-free homology (no 3-cycles, so undirected cycle space minus 4-cycles? Here compute
    standard undirected graph H_1 = |E| - |V| + c, plus 2-complex with 4-cycles filled!).
    """
    n = len(strict_adj)
    edges = [(i, j) for i in range(n) for j in range(n) if strict_adj[i][j]]
    # Undirected connected components
    seen = [False] * n
    comps = 0
    for i in range(n):
        if not seen[i]:
            comps += 1
            q = [i]
            seen[i] = True
            while q:
                u = q.pop()
                for v in range(n):
                    if not seen[v] and (strict_adj[u][v] or strict_adj[v][u]):
                        seen[v] = True
                        q.append(v)
    return len(edges) - n + comps


def compute_slot_H1(strict_adj: list[list[int]]) -> int:
    r"""Compute dim H^1 of the directed flag complex (arcs mod directed 3-paths/squares:
    standard H^1(A) = ker(d_0) / im(d_2) where 2-cells are transitive triangles u->v->w with u->w,
    i.e. empty for triangle-free, or transitive triangles in C_3-free!)."""
    n = len(strict_adj)
    edges = [(i, j) for i in range(n) for j in range(n) if strict_adj[i][j]]
    e_idx = {e: idx for idx, e in enumerate(edges)}
    ne = len(edges)
    p = 1000000007
    # Coboundary d_0: C^0 -> C^1 (rank = n - comps)
    # Transitive triangles: u -> v, v -> w, u -> w give 2-cell (u,v) + (v,w) - (u,w)
    tris = []
    for u in range(n):
        for v in range(n):
            if strict_adj[u][v]:
                for w in range(n):
                    if strict_adj[v][w] and strict_adj[u][w]:
                        row = [0] * ne
                        row[e_idx[(u, v)]] = 1
                        row[e_idx[(v, w)]] = 1
                        row[e_idx[(u, w)]] = p - 1
                        tris.append(row)
    rk_tri, _, _ = mod_rref(tris, p) if tris else (0, [], [])
    # Undirected Betti_1 = ne - n + comps; H^1(flag) = Betti_1 - rk_tri
    betti1 = compute_betti1_h1(strict_adj)
    return betti1 - rk_tri


def analyze_root(A_refl, B_refl, m: int, root_i: int, a_vec: list[int], rng: random.Random, full_subset_limit: int = 10):
    r"""Analyze Theorem C condition at root_i:
    Search for J subseteq V \ {root_i} achieving sigma_i(J) >= sum_{j in I} a_j!
    """
    n = len(A_refl)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # First check Theorem A tight rooted set!
    has_tight, tight_X = check_tight_rooted_set(A_refl, B_refl, m, root_i)

    # Trivial check: a_i == 0 -> J = empty works trivially
    if a_vec[root_i] == 0:
        return {
            "root": root_i,
            "a_i": 0,
            "has_tight_rooted": has_tight,
            "passed": True,
            "best_J": [],
            "target": 0,
            "corank_r1": 0,
            "sigma_lower": 0,
            "exact_witness": True,
            "coord_status": "trivial (a_i=0)",
        }

    # Candidate J's to test:
    # 1. If n - 1 <= full_subset_limit, test ALL subsets J!
    # 2. Always test J = V \ {root_i} (full), J = {j : not j -> i} (all non-in-neighbors),
    #    J = tight_X \ {root_i} (if exists), plus greedy/random subsets.
    others = [j for j in range(n) if j != root_i]
    cand_Js = []
    if has_tight and tight_X is not None:
        cand_Js.append([j for j in tight_X if j != root_i])
    cand_Js.append(others)  # full J = V \ {i}
    non_in = [j for j in others if not A_refl[j][root_i]]
    if non_in not in cand_Js:
        cand_Js.append(non_in)

    if len(others) <= full_subset_limit:
        # Sort by size descending or check all
        for mask in range(1, 1 << len(others)):
            J = [others[idx] for idx in range(len(others)) if (mask >> idx) & 1]
            cand_Js.append(J)
    else:
        # Add BFS/reachability neighborhoods and random subsets
        for sz in range(1, len(others)):
            for _ in range(8):
                J = sorted(rng.sample(others, sz))
                cand_Js.append(J)

    # Deduplicate preserving order
    seen_J = set()
    uniq_Js = []
    for J in cand_Js:
        t = tuple(sorted(J))
        if t not in seen_J:
            seen_J.add(t)
            uniq_Js.append(list(t))

    best_gap = -10**9
    best_info = None

    for J in uniq_Js:
        target = a_vec[root_i] + sum(a_vec[j] for j in J)
        c1, sig_lo, U_bases, exact = wong_extract_subspaces(A_refl, B_refl, m, root_i, J, p, rng)
        # Double-check upper bound with r=2 if c1 >= target but sig_lo < target!
        c2_avg = None
        if c1 >= target and sig_lo < target:
            mat2, nr2, nc2, _, _, _ = build_Dr_matrix(A_refl, B_refl, m, root_i, J, 2, p2, rng)
            rk2, _, _ = mod_rref(mat2, p2)
            c2_avg = (nc2 - rk2) / 2.0

        gap = sig_lo - target
        if best_info is None or gap > best_gap or (gap == best_gap and c1 - target > best_info["corank_r1"] - best_info["target"]):
            kI = 1 + len(J)
            is_coord, coord_msg = is_coordinate_subspace_tuple(U_bases, kI, p) if sig_lo >= target else (True, "not passed")
            best_gap = gap
            best_info = {
                "root": root_i,
                "a_i": a_vec[root_i],
                "has_tight_rooted": has_tight,
                "tight_X": tight_X,
                "passed": (sig_lo >= target),
                "passed_r1_upper": (c1 >= target),
                "best_J": J,
                "target": target,
                "corank_r1": c1,
                "corank_r2_avg": c2_avg,
                "sigma_lower": sig_lo,
                "exact_witness": exact,
                "is_coord": is_coord,
                "coord_status": coord_msg,
                "U_dims": [len(u) for u in U_bases],
            }
            # Stop early ONLY if we found an exact witness AND either we already have a tight set OR it's non-coordinate
            if sig_lo >= target and (has_tight or not is_coord):
                # Keep checking if we want to see if non-coord exists? If has_tight, tight set already explains it.
                if has_tight:
                    break
                else:
                    # Found a witness WITHOUT any tight rooted set! Record immediately!
                    break

    return best_info


def circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def lex_blowup(base, fibers):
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


def random_c3_free(n: int, p_keep: float, rng: random.Random) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    for u, v in pairs:
        if adj[v][u]:
            continue
        if any(adj[v][w] and adj[w][u] for w in range(n)):
            continue
        if rng.random() <= p_keep:
            adj[u][v] = 1
    return adj


def main():
    t0 = time.time()
    rng = random.Random(20270101)

    print("=" * 78)
    print("MISSION 1: EXACT NC-RANK PENCIL D_r & SUBSPACE WITNESS THEORY (THEOREM C)")
    print("=" * 78)

    # 1. CALIBRATION ON C_4
    print("\n--- PHASE 1: C_4 Theorem C Calibration Checks ---")
    c4_strict = circulant(4, [1])
    A_c4 = make_reflexive(c4_strict)
    A2_c4 = rel_mul(A_c4, A_c4)
    B_c4_plus = [row[:] for row in A_c4]
    B_c4_plus[0][2] = 1

    calibs = [
        ("C4 (m=3, B=A) [EXPECT FAIL]", A_c4, A_c4, 3),
        ("C4 (m=3, B=A+02) [EXPECT PASS]", A_c4, B_c4_plus, 3),
        ("C4 (m=4, B=A^2) [EXPECT FAIL]", A_c4, A2_c4, 4),
    ]
    for label, A_r, B_r, m_val in calibs:
        ok_onto, a_vec = check_local_onto(A_r, B_r, m_val)
        info0 = analyze_root(A_r, B_r, m_val, 0, a_vec, rng, full_subset_limit=10)
        # Also test r=2, 3 blowup rank for J={1,2,3}
        J_full = [1, 2, 3]
        blowups = []
        for r in [1, 2, 3]:
            mat, nr, nc, _, _, _ = build_Dr_matrix(A_r, B_r, m_val, 0, J_full, r, PRIMES[0], rng)
            rk, _, _ = mod_rref(mat, PRIMES[0])
            blowups.append((r, (nc - rk) / r))
        print(f"  {label}: ONTO={ok_onto}, a={a_vec}, root0_pass={info0['passed']}, sigma_lo={info0['sigma_lower']}/{info0['target']}, J=123 corank/r={blowups}")

    # 2. BENCHMARK CRUCIBLE ON C_3-FREE 3slot-ONTO DIGRAPHS
    print("\n--- PHASE 2: Structured C_3-Free 3slot-ONTO Benchmark Crucible ---")
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    c10 = circulant(10, [1, 2, 3])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])

    # Build SC12-style 4-layer DAG cycle (4 layers of size 3: L0->L1->L2->L3->L0, internal transitive triples)
    sc12 = lex_blowup(c4, [t3, t3, t3, t3])
    # Also C4[T2]
    c4_t2 = lex_blowup(c4, [t2, t2, t2, t2])
    c5_t2 = lex_blowup(c5, [t2, t2, t2, t2, t2])
    c7_t2 = lex_blowup(c7, [t2] + [[[0]]] * 6)
    c4_c4 = lex_blowup(c4, [c4, c4, c4, c4])
    # Non-uniform weight blowup of C5: weights [2, 2, 1, 1, 1] (n=7) and [3, 2, 2, 1, 1] (n=9)
    i2 = [[0, 0], [0, 0]]
    i3 = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    c5_w22111 = lex_blowup(c5, [i2, i2, [[0]], [[0]], [[0]]])
    c5_w32211 = lex_blowup(c5, [i3, i2, i2, [[0]], [[0]]])
    # Blowup with internal edges (T2, T3) on C5
    c5_t2_mix = lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])

    benchmarks = [
        ("C4", c4),
        ("C5", c5),
        ("C4[T2]", c4_t2),
        ("C5[T2]", c5_t2),
        ("Circ7(1,2)", c7),
        ("Circ7[T2,1..]", c7_t2),
        ("Circ10(1,2,3)", c10),
        ("N2=Circ8(1,3)", n2),
        ("N3=Circ11(1,2,4)", n3),
        ("SC12=C4[T3]", sc12),
        ("C4[C4]", c4_c4),
        ("C5_w(2,2,1,1,1)", c5_w22111),
        ("C5_w(3,2,2,1,1)", c5_w32211),
        ("C5_mix(T2,T2,1,1,1)", c5_t2_mix),
    ]

    summary_rows = []
    for name, strict in benchmarks:
        n = len(strict)
        A_r = make_reflexive(strict)
        B_r = rel_mul(A_r, A_r)
        assert check_compatible(A_r, B_r), f"{name} not C3-free!"
        ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
        h1 = compute_slot_H1(strict)
        if not ok_onto:
            print(f"  {name:20s} (n={n:2d}, H1={h1:2d}): NOT 3slot-ONTO (a={a_vec})")
            continue
        # Test roots (all roots for n <= 12, sample 4 roots for n > 12)
        roots_to_test = list(range(n)) if n <= 10 else sorted(set([0, 1, n // 2, n - 1]))
        all_pass = True
        no_tight_pass = []
        non_coord_hits = []
        fail_roots = []
        for rt in roots_to_test:
            info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=9)
            if not info["passed"]:
                all_pass = False
                fail_roots.append((rt, info["sigma_lower"], info["corank_r1"], info["target"], info["corank_r2_avg"]))
            else:
                if not info["has_tight_rooted"] and info["a_i"] > 0:
                    no_tight_pass.append((rt, info["best_J"], info["sigma_lower"], info["target"], info["coord_status"]))
                if not info.get("is_coord", True):
                    non_coord_hits.append((rt, info["best_J"], info["coord_status"]))
        print(
            f"  {name:20s} (n={n:2d}, H1={h1:2d}): ONTO=True, a_min/max={min(a_vec)}/{max(a_vec)}, "
            f"all_pass={all_pass}, no_tight_passes={len(no_tight_pass)}, non_coord={len(non_coord_hits)}, fails={fail_roots[:2]}"
        )
        if no_tight_pass:
            print(f"    -> NO-TIGHT-SET PASS EXAMPLE: {no_tight_pass[0]}")
        summary_rows.append((name, n, h1, ok_onto, all_pass, len(no_tight_pass), len(non_coord_hits), fail_roots))

    # 3. RANDOM 3slot-ONTO CRUCIBLE (INCLUDING H^1 = 0 RIGID HOSTS!)
    print("\n--- PHASE 3: Random 3slot-ONTO C_3-Free Crucible (n=6..12, hunting H^1=0, no-tight-set, non-coord, & failures) ---")
    onto_count = 0
    h1_zero_onto = 0
    no_tight_roots_total = 0
    no_tight_passed_total = 0
    no_tight_failed_total = 0
    non_coord_witnesses = []
    interesting_cases = []

    for n, trials in [(6, 500), (7, 800), (8, 800), (9, 600), (10, 400), (11, 200)]:
        n_onto = 0
        n_h1_0 = 0
        n_notight = 0
        n_fail = 0
        for t in range(trials):
            p_keep = 1.0 if (t % 2 == 0) else rng.uniform(0.65, 0.98)
            strict = random_c3_free(n, p_keep, rng)
            A_r = make_reflexive(strict)
            B_r = rel_mul(A_r, A_r)
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto:
                continue
            # Require at least one a_i > 0 so it's nontrivial
            if max(a_vec) == 0:
                continue
            n_onto += 1
            onto_count += 1
            h1 = compute_slot_H1(strict)
            if h1 == 0:
                n_h1_0 += 1
                h1_zero_onto += 1

            # Check every root with a_i > 0
            for rt in range(n):
                if a_vec[rt] == 0:
                    continue
                has_tight, _ = check_tight_rooted_set(A_r, B_r, 3, rt)
                if has_tight:
                    continue
                # INTERESTING ROOT: a_i > 0 and NO tight rooted set!
                n_notight += 1
                no_tight_roots_total += 1
                info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=9)
                if info["passed"]:
                    no_tight_passed_total += 1
                    if not info.get("is_coord", True):
                        non_coord_witnesses.append((n, h1, strict, rt, a_vec, info))
                        print(f"    *** NON-COORDINATE WITNESS FOUND! n={n}, H1={h1}, root={rt}, {info['coord_status']} ***")
                    if len(interesting_cases) < 20:
                        interesting_cases.append(("PASS_NO_TIGHT", n, h1, strict, rt, a_vec, info))
                else:
                    n_fail += 1
                    no_tight_failed_total += 1
                    if len(interesting_cases) < 20:
                        interesting_cases.append(("FAIL_ROOT", n, h1, strict, rt, a_vec, info))
                    # Check if ALL roots of this graph fail!
                    all_roots_fail = True
                    for rt2 in range(n):
                        if a_vec[rt2] == 0:
                            all_roots_fail = False
                            break
                        ht2, _ = check_tight_rooted_set(A_r, B_r, 3, rt2)
                        if ht2:
                            all_roots_fail = False
                            break
                        inf2 = analyze_root(A_r, B_r, 3, rt2, a_vec, rng, full_subset_limit=9)
                        if inf2["passed"]:
                            all_roots_fail = False
                            break
                    if all_roots_fail:
                        print(f"    *** ALL-ROOTS FAIL ON 3slot-ONTO GRAPH! n={n}, H1={h1}, a={a_vec} ***")
                        interesting_cases.append(("ALL_ROOTS_FAIL", n, h1, strict, rt, a_vec, info))
                        break
        print(f"  n={n:2d}: trials={trials}, ONTO(a>0)={n_onto:3d}, H1=0_ONTO={n_h1_0:3d}, no_tight_roots={n_notight:3d}, fail_roots={n_fail:3d}")

    print("\n--- MISSION 1 SUMMARY ---")
    print(f"  Total ONTO(a>0) random graphs: {onto_count} (H^1=0: {h1_zero_onto})")
    print(f"  No-tight-rooted-set roots tested: {no_tight_roots_total}")
    print(f"    -> Passed via Theorem C (sigma_i(J) >= sum a_j): {no_tight_passed_total}")
    print(f"    -> Failed Theorem C at that root: {no_tight_failed_total}")
    print(f"    -> Genuinely non-coordinate subspace witnesses: {len(non_coord_witnesses)}")
    print(f"  Elapsed: {time.time() - t0:.1f}s")

    out_path = "cloud_ch_closure/scripts/mission1_results.json"
    with open(out_path, "w") as f:
        json.dump(
            {
                "onto_count": onto_count,
                "h1_zero_onto": h1_zero_onto,
                "no_tight_roots_total": no_tight_roots_total,
                "no_tight_passed_total": no_tight_passed_total,
                "no_tight_failed_total": no_tight_failed_total,
                "non_coord_count": len(non_coord_witnesses),
                "interesting": [
                    {
                        "tag": x[0],
                        "n": x[1],
                        "h1": x[2],
                        "strict_adj": x[3],
                        "root": x[4],
                        "a_vec": x[5],
                        "info": x[6],
                    }
                    for x in interesting_cases[:15]
                ],
            },
            f,
            indent=2,
        )
    print(f"Saved results to {out_path}")


if __name__ == "__main__":
    main()
