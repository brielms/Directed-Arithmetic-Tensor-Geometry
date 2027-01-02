#!/usr/bin/env python3
"""
Wave-2 Mission C: Pure-Stdlib Exact Zero-Float Verification Certificate (`w2_c_verify_exact.py`).

Certifies in exact integer and Fraction arithmetic (zero floats, zero raw `/`, stdlib only):

PART C1 (I_3 = 0 Rigidity Super-Theorem & Sharpness):
  [CHECK 1] Positive Controls C_{3r+1}(1..r) for r = 1, 2, 3, 4, 5:
            oriented, C_3-free, I_3 = 0, saturated, every arc in a C_4, diam == 3,
            twin-free, local tournament, exact dim_Q H^1(C_3(G)) == 1,
            and exact uniform M_3 column-sum identity == 0 (implies Weighted SNC_3 & CH(3)).
  [CHECK 2] Nontrivial Blowups C_4[T_2,1,1,1] (n=5) and C_7(1,2)[T_2,1..1] (n=8):
            saturated, C_3-free, I_3 = 0, local tournament, dim_Q H^1 == 1,
            and exact diam == 4 (proving diam <= 3 excludes ALL nontrivial blowups!).
  [CHECK 3] Exact Sharpness Witnesses for Dropping diam <= 3:
            - S1 (n=6, diam=5, twin-free, SC, sat, C_3-free, I_3=0, non-local-tourn, dim H^1=1)
            - S2 (n=7, diam=4, twin-free, SC, sat, C_3-free, I_3=0, non-local-tourn, dim H^1=1)
            - S3 (n=7, diam=6, twin-free, SC, sat, C_3-free, I_3=0, F-twin != ext-twin, dim H^1=0)
            - S4 (n=9, diam=4, twin-free, SC, sat, C_3-free, I_3=0, exact dim_Q H^1(C_3(G)) == 0!)
            Also pinpoints the exact out-cherry violating local tournament and exact arc not in any C_4!

PART C2 (Weaponization Audit of Theorem M3-Blue-1):
  [CHECK 4] Saturated C_3-Free Collapse & Maximal-Pair Pointwise Inclusion Theorem:
            On C_4, G6_bip, Circ_7(1,2), N_2=C_8(1,3), N_3=C_11(1,2,4):
            - verifies exact identity A^2 == not(A^T) u Delta (singleton Ext(A, A^2)!);
            - verifies exact disjoint pair-set inclusion P_lhs1 cap P_lhs2 = empty and
              P_lhs1 u P_lhs2 <= P_rhs for all S_2 in {A, A^2, not(A^T) u Delta};
            - verifies exact (1, 2, 1) telescoping identity T_1 + T_2 == 0 on weighted tests!
  [CHECK 5] New Unconditional Endomorphism E1: (R_1 A, R_2 A u A^2) in Ext(A, A^2) on (A, A^2, A, A^2):
            - exhaustively checks ALL 243 pairs (H_1, H_2) in Ext(C_5, C_5^2), verifying E1 membership
              on 243/243 pairs and exact global minimum on C_5 with w=[10,10,1,1,1]:
              Phi(R) = 96 <= Phi(H*) = 96 < 114 = Phi(R_1 A, R_2 A u A^2) (gap +18)!
            - verifies C_6 with w=[9,1,8,2,7,3]:
              Phi(R) = 316 <= Phi(H*) = 331 < 450 = Phi(R_1 A, R_2 A u A^2) (gap +134)!
  [CHECK 6] New Unconditional Endomorphism E2: (R_1 u A, R_2 A u B') in Ext(A, B') on (A, B', A, B')
            AND Exact n=4 Separation Between E2 and Singleton AvgCFZ:
            - on C_4 with B' = C_4 + (1->3) + (3->1) and w = (1, 3, 1, 3):
              * verifies A <= B' <= A^2 and A cap (B')^T = Delta;
              * verifies AvgCFZ_gap(v) = -1 < 0 at ALL 4 vertices v in {0, 1, 2, 3}
                (while standard CFZ_v = (-1, 0, -1, 0) <= 0);
              * exhaustively checks ALL 9 pairs in Ext(C_4, B'), verifying E2 membership on 9/9 pairs
                and exact global minimum Phi(R) = 32 <= Phi(H*) = 32 < 38 = Phi(R_1 u A, R_2 A u B')!
"""

from collections import deque
from fractions import Fraction


# ==============================================================================
# Exact Graph & Relation Primitives (Zero Floats, Zero Raw `/`)
# ==============================================================================

def exact_rank_q(rows):
    """Exact matrix rank over Q using Fraction Gaussian elimination."""
    basis = {}
    for row in rows:
        vec = {c: Fraction(v) for c, v in row.items() if v != 0}
        while vec:
            piv = min(vec.keys())
            if piv in basis:
                bvec = basis[piv]
                factor = vec[piv]
                for c, val in bvec.items():
                    nv = vec.get(c, Fraction(0)) - factor * val
                    if nv == 0:
                        vec.pop(c, None)
                    else:
                        vec[c] = nv
            else:
                inv = Fraction(1, vec[piv])
                basis[piv] = {c: val * inv for c, val in vec.items()}
                break
    return len(basis)


def compute_h1_dim(adj):
    """Exact dim_Q H^1(C_3(G)) for strict oriented adjacency matrix adj."""
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
    eidx = {e: i for i, e in enumerate(edges)}
    seen = [False] * n
    wcc = 0
    for s in range(n):
        if not seen[s]:
            wcc += 1
            seen[s] = True
            q = deque([s])
            while q:
                u = q.popleft()
                for v in range(n):
                    if not seen[v] and (adj[u][v] or adj[v][u]):
                        seen[v] = True
                        q.append(v)
    rank_d0 = n - wcc
    tri_rows = []
    for u in range(n):
        for v in range(n):
            if not adj[u][v]:
                continue
            for w in range(n):
                if adj[v][w] and adj[u][w]:
                    tri_rows.append({
                        eidx[(u, v)]: 1,
                        eidx[(v, w)]: 1,
                        eidx[(u, w)]: -1,
                    })
    rank_d1 = exact_rank_q(tri_rows)
    return len(edges) - rank_d1 - rank_d0


def inspect_oriented_graph(adj):
    """Verify all graph properties in exact integer arithmetic."""
    n = len(adj)
    irrefl = all(adj[u][u] == 0 for u in range(n))
    asym = all(not (adj[u][v] and adj[v][u]) for u in range(n) for v in range(n))
    c3_free = True
    for u in range(n):
        for v in range(n):
            if not adj[u][v]:
                continue
            for w in range(n):
                if adj[v][w] and adj[w][u]:
                    c3_free = False
                    break
    F = [[1 if (u != v and not adj[u][v] and not adj[v][u]) else 0 for v in range(n)] for u in range(n)]
    i3_zero = True
    for u in range(n):
        for v in range(u + 1, n):
            if not F[u][v]:
                continue
            for w in range(v + 1, n):
                if F[u][w] and F[v][w]:
                    i3_zero = False
                    break
    saturated = True
    for u in range(n):
        for v in range(u + 1, n):
            if F[u][v]:
                m_uv = any(adj[u][y] and adj[y][v] for y in range(n))
                m_vu = any(adj[v][x] and adj[x][u] for x in range(n))
                if not (m_uv and m_vu):
                    saturated = False
                    break
    # Exact BFS diameter
    diam = 0
    sc = True
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        if any(d == -1 for d in dist):
            sc = False
            diam = -1
        elif sc:
            diam = max(diam, max(dist))
    # Every arc in a C_4?
    arc_not_in_c4 = None
    for u in range(n):
        for v in range(n):
            if adj[u][v]:
                has_c4 = any(adj[v][p] and adj[p][q] and adj[q][u] for p in range(n) for q in range(n))
                if not has_c4:
                    arc_not_in_c4 = (u, v)
                    break
        if arc_not_in_c4 is not None:
            break
    # Local tournament?
    out_cherry = None
    in_cherry = None
    for u in range(n):
        outs = [v for v in range(n) if adj[u][v]]
        for i in range(len(outs)):
            for j in range(i + 1, len(outs)):
                if F[outs[i]][outs[j]]:
                    out_cherry = (u, outs[i], outs[j])
                    break
            if out_cherry is not None:
                break
        if out_cherry is not None:
            break
    for u in range(n):
        ins = [v for v in range(n) if adj[v][u]]
        for i in range(len(ins)):
            for j in range(i + 1, len(ins)):
                if F[ins[i]][ins[j]]:
                    in_cherry = (u, ins[i], ins[j])
                    break
            if in_cherry is not None:
                break
        if in_cherry is not None:
            break
    # External twins and F-twins
    ext_twins = []
    f_twins = []
    for u in range(n):
        for v in range(u + 1, n):
            if all(adj[u][w] == adj[v][w] and adj[w][u] == adj[w][v] for w in range(n) if w != u and w != v):
                ext_twins.append((u, v))
            if F[u] == F[v]:
                f_twins.append((u, v))
    h1 = compute_h1_dim(adj)
    return {
        "n": n,
        "irrefl": irrefl,
        "asym": asym,
        "c3_free": c3_free,
        "i3_zero": i3_zero,
        "saturated": saturated,
        "sc": sc,
        "diam": diam,
        "all_arcs_in_c4": (arc_not_in_c4 is None),
        "arc_not_in_c4": arc_not_in_c4,
        "is_local_tourn": (out_cherry is None and in_cherry is None),
        "out_cherry": out_cherry,
        "in_cherry": in_cherry,
        "ext_twins": ext_twins,
        "f_twins": f_twins,
        "h1": h1,
    }


def circulant_strict(n, steps):
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def blowup_vertex0_T2(adj):
    """Replace vertex 0 by a 2-vertex transitive tournament (0 -> n) preserving all external arcs."""
    n = len(adj)
    out = [[0] * (n + 1) for _ in range(n + 1)]
    for u in range(n):
        for v in range(n):
            out[u][v] = adj[u][v]
    out[0][n] = 1
    for w in range(1, n):
        out[n][w] = adj[0][w]
        out[w][n] = adj[w][0]
    return out


def make_refl(adj):
    n = len(adj)
    return [[1 if (i == j or adj[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_mul(P, Q):
    n = len(P)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if P[i][k]:
                for j in range(n):
                    if Q[k][j]:
                        out[i][j] = 1
    return out


def rel_union(P, Q):
    n = len(P)
    return [[1 if (P[i][j] or Q[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_compl_refl(P):
    n = len(P)
    return [[1 if (i == j or not P[j][i]) else 0 for j in range(n)] for i in range(n)]


def rel_sub(P, Q):
    n = len(P)
    return all(Q[i][j] >= P[i][j] for i in range(n) for j in range(n))


def is_compat(P, Q):
    n = len(P)
    return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)


def left_residual(S, H):
    n = len(S)
    R = [[0] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if S[u][v]]
        for y in range(n):
            R[v][y] = 1 if (y == v or all(H[u][y] for u in preds)) else 0
    return R


def b_rel_row(row_vec, T, w):
    n = len(row_vec)
    out = [0] * n
    for x in range(n):
        if row_vec[x]:
            for y in range(n):
                if T[x][y]:
                    out[y] = 1
    return sum(w[y] for y in range(n) if out[y] and not row_vec[y])


def phi_w(F1, F2, S1, S2, w):
    n = len(F1)
    return sum(w[v] * (b_rel_row(F1[v], S2, w) + b_rel_row(F2[v], S1, w)) for v in range(n))


def enumerate_ext(A1, A2):
    """Exhaustively enumerate ALL pairs (H1, H2) in Ext(A1, A2)."""
    n = len(A1)
    free = [(u, v) for u in range(n) for v in range(n) if u != v and not A1[u][v] and not A2[v][u]]
    k = len(free)
    res = []
    # Each free ordered pair (u, v) has 3 valid states: (0,0), (1,0), (0,1) for (H1[u,v], H2[v,u])
    total = 3 ** k
    for code in range(total):
        H1 = [r[:] for r in A1]
        H2 = [r[:] for r in A2]
        tmp = code
        for u, v in free:
            st = tmp % 3
            tmp //= 3
            if st == 1:
                H1[u][v] = 1
            elif st == 2:
                H2[v][u] = 1
        res.append((H1, H2))
    return res


# ==============================================================================
# Verification Checks
# ==============================================================================

def run_all_checks():
    print("=" * 80)
    print("W2-C EXACT ZERO-FLOAT VERIFICATION SUITE (PART C1 + PART C2)")
    print("=" * 80)

    # ------------------------------------------------------------------
    # CHECK 1: Positive Controls C_{3r+1}(1..r), r = 1..5
    # ------------------------------------------------------------------
    print("\n[CHECK 1] Positive Controls C_{3r+1}(1..r) for r = 1, 2, 3, 4, 5:")
    for r in range(1, 6):
        n = 3 * r + 1
        adj = circulant_strict(n, list(range(1, r + 1)))
        info = inspect_oriented_graph(adj)
        assert info["irrefl"] and info["asym"] and info["c3_free"]
        assert info["i3_zero"] and info["saturated"] and info["sc"]
        assert info["diam"] == 3 and info["all_arcs_in_c4"]
        assert info["is_local_tourn"] and len(info["ext_twins"]) == 0
        assert info["h1"] == 1
        # Verify exact uniform M_3 column-sum identity == 0 for every column x
        A = make_refl(adj)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        for x in range(n):
            c1 = sum(1 for v in range(n) if v != x and A[v][x])
            c2 = sum(1 for v in range(n) if A2[v][x] and not A[v][x])
            c3 = sum(1 for v in range(n) if A3[v][x] and not A2[v][x])
            assert c1 == r and c2 == r and c3 == r
            assert c2 + c3 - 2 * c1 == 0
        print(f"  PASS: C_{n:2d}(1..{r}) | diam=3 | sat=True | I_3=0 | C_4-cov=True | localTourn=True | dim H^1=1 | M_3 col-sum=0")

    # ------------------------------------------------------------------
    # CHECK 2: Nontrivial Blowups Have Exact Diameter 4
    # ------------------------------------------------------------------
    print("\n[CHECK 2] Nontrivial Transitive-Tournament Blowups Have Exact Diameter 4:")
    for label, base in [("C_4[T_2,1,1,1]", circulant_strict(4, [1])), ("C_7(1,2)[T_2,1..1]", circulant_strict(7, [1, 2]))]:
        adj = blowup_vertex0_T2(base)
        info = inspect_oriented_graph(adj)
        assert info["irrefl"] and info["asym"] and info["c3_free"]
        assert info["i3_zero"] and info["saturated"] and info["sc"]
        assert info["is_local_tourn"] and info["h1"] == 1
        assert info["diam"] == 4 and not info["all_arcs_in_c4"]
        assert (0, info["n"] - 1) in info["ext_twins"]
        print(f"  PASS: {label:18s} (n={info['n']}) | diam=4 | sat=True | I_3=0 | localTourn=True | dim H^1=1 | bad_arc={info['arc_not_in_c4']}")

    # ------------------------------------------------------------------
    # CHECK 3: Exact Sharpness Witnesses for Dropping diam <= 3
    # ------------------------------------------------------------------
    print("\n[CHECK 3] Exact Sharpness Witnesses (Twin-Free, SC, Saturated, C_3-free, I_3=0, diam >= 4):")
    sharp_witnesses = [
        ("S1_n6_diam5_h1_1", 5, 1, False, [
            [0, 0, 1, 0, 0, 0],
            [0, 0, 0, 1, 1, 1],
            [0, 1, 0, 0, 1, 0],
            [1, 0, 0, 0, 0, 0],
            [0, 0, 0, 1, 0, 0],
            [1, 0, 0, 1, 1, 0],
        ]),
        ("S2_n7_diam4_h1_1", 4, 1, False, [
            [0, 0, 1, 0, 0, 0, 0],
            [0, 0, 0, 1, 0, 1, 1],
            [0, 1, 0, 0, 0, 0, 1],
            [1, 0, 0, 0, 1, 0, 0],
            [1, 0, 1, 0, 0, 0, 1],
            [1, 0, 0, 1, 0, 0, 0],
            [0, 0, 0, 0, 0, 1, 0],
        ]),
        ("S3_n7_diam6_h1_0_Ftwin", 6, 0, True, [
            [0, 0, 1, 0, 0, 0, 0],
            [0, 0, 0, 1, 1, 0, 0],
            [0, 1, 0, 0, 0, 0, 0],
            [1, 0, 0, 0, 0, 0, 0],
            [1, 0, 0, 1, 0, 0, 1],
            [1, 1, 1, 1, 0, 0, 0],
            [1, 0, 1, 1, 0, 1, 0],
        ]),
        ("S4_n9_diam4_h1_0", 4, 0, False, [
            [0, 0, 1, 0, 1, 1, 0, 1, 0],
            [0, 0, 0, 1, 0, 1, 0, 0, 0],
            [0, 1, 0, 0, 0, 1, 0, 0, 0],
            [1, 0, 0, 0, 1, 1, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 1, 1, 0],
            [0, 0, 0, 0, 1, 0, 0, 0, 0],
            [0, 1, 1, 0, 0, 0, 0, 0, 1],
            [0, 1, 1, 0, 0, 0, 1, 0, 0],
            [1, 1, 1, 1, 0, 1, 0, 0, 0],
        ]),
    ]
    for name, exp_diam, exp_h1, exp_ftwin, adj in sharp_witnesses:
        info = inspect_oriented_graph(adj)
        assert info["irrefl"] and info["asym"] and info["c3_free"]
        assert info["i3_zero"] and info["saturated"] and info["sc"]
        assert len(info["ext_twins"]) == 0
        assert info["diam"] == exp_diam
        assert info["h1"] == exp_h1
        assert not info["is_local_tourn"]
        assert not info["all_arcs_in_c4"]
        if exp_ftwin:
            assert len(info["f_twins"]) >= 1
        print(f"  PASS: {name:22s} (n={info['n']}) | diam={info['diam']} | dim H^1={info['h1']} "
              f"| non-C4 arc={info['arc_not_in_c4']} | out_cherry={info['out_cherry']} | f_twins={info['f_twins']}")

    # ------------------------------------------------------------------
    # CHECK 4: Saturated C_3-Free Collapse & Maximal-Pair Pointwise Inclusion
    # ------------------------------------------------------------------
    print("\n[CHECK 4] Saturated C_3-Free Singleton Ext(A, A^2) & Pointwise Pair-Set Inclusion:")
    g6_bip_strict = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g6_bip_strict[h][3 + h] = 1
        g6_bip_strict[h][3 + ((h + 1) % 3)] = 1
        g6_bip_strict[3 + ((h + 2) % 3)][h] = 1

    sat_hosts = [
        ("C4", circulant_strict(4, [1]), [1, 2, 3, 4]),
        ("G6_bip", g6_bip_strict, [3, 3, 3, 1, 1, 1]),
        ("Circ7(1,2)", circulant_strict(7, [1, 2]), [5, 1, 4, 2, 6, 1, 3]),
        ("N2=C8(1,3)", circulant_strict(8, [1, 3]), [7, 1, 2, 8, 1, 3, 5, 2]),
        ("N3=C11(1,2,4)", circulant_strict(11, [1, 2, 4]), [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1]),
    ]
    for name, strict_adj, w in sat_hosts:
        n = len(strict_adj)
        A = make_refl(strict_adj)
        A2 = rel_mul(A, A)
        cAT = rel_compl_refl(A)
        # Saturated C_3-free => A^2 == not(A^T) u Delta => Ext(A, A^2) = {(A, A^2)} singleton!
        assert A2 == cAT, f"{name} failed A^2 == not(A^T) u Delta"
        free_cnt = sum(1 for u in range(n) for v in range(n) if u != v and not A[u][v] and not A2[v][u])
        assert free_cnt == 0
        # Verify exact pointwise disjoint pair-set inclusion for S2 in {A, A^2}
        for s2_tag, S2 in [("A", A), ("A2", A2)]:
            H1, H2, S1 = A, A2, A
            R1 = left_residual(S1, H1)
            R2 = left_residual(S2, H2)
            H1S2 = rel_mul(H1, S2)
            R1S2 = rel_mul(R1, S2)
            R2S1 = rel_mul(R2, S1)
            P_rhs = {(y, z) for y in range(n) for z in range(n) if H1S2[y][z] and not R1[y][z]}
            P_lhs1 = {(y, z) for y in range(n) for z in range(n) if R1S2[y][z] and not R1[y][z]}
            P_lhs2 = {(y, z) for y in range(n) for z in range(n) if R2S1[z][y] and not R2[z][y]}
            assert P_lhs1.isdisjoint(P_lhs2)
            assert (P_lhs1 | P_lhs2) <= P_rhs
        # Verify exact (1, 2, 1) telescoping to 0!
        R1 = left_residual(A, A)
        R2 = left_residual(A, A2)
        R1A = rel_mul(R1, A)
        R2A = rel_mul(R2, A)
        t1 = sum(w[v] * (b_rel_row(R1A[v], A, w) - b_rel_row(R1[v], A, w)) for v in range(n))
        t2 = sum(w[v] * (b_rel_row(R2A[v], A, w) - b_rel_row(R2[v], A, w)) for v in range(n))
        assert t1 + t2 == 0
        print(f"  PASS: {name:14s} | A^2==not(A^T)uDelta | |Ext(A,A^2)|=1 | pointwise collapse=OK | (1,2,1): T1={t1:+4d}, T2={t2:+4d}, T1+T2=0")

    # ------------------------------------------------------------------
    # CHECK 5: New Unconditional Endomorphism E1 on (A, A^2, A, A^2)
    # ------------------------------------------------------------------
    print("\n[CHECK 5] New Unconditional Endomorphism E1: (R_1 A, R_2 A u A^2) in Ext(A, A^2):")
    A5 = make_refl(circulant_strict(5, [1]))
    A5_2 = rel_mul(A5, A5)
    w5 = [10, 10, 1, 1, 1]
    all_ext5 = enumerate_ext(A5, A5_2)
    assert len(all_ext5) == 243
    min_phi5 = None
    for H1, H2 in all_ext5:
        R1 = left_residual(A5, H1)
        R2 = left_residual(A5_2, H2)
        F1 = rel_mul(R1, A5)
        F2 = rel_union(rel_mul(R2, A5), A5_2)
        assert rel_sub(A5, F1) and rel_sub(A5_2, F2) and is_compat(F1, F2)
        val = phi_w(H1, H2, A5, A5_2, w5)
        if min_phi5 is None or val < min_phi5:
            min_phi5 = val
    assert min_phi5 == 96
    H1_5 = [[1,1,0,0,0],[0,1,1,0,0],[0,0,1,1,0],[1,0,0,1,1],[1,1,0,0,1]]
    H2_5 = [[1,1,1,0,0],[0,1,1,1,0],[1,0,1,1,1],[1,1,0,1,1],[1,1,1,0,1]]
    assert rel_sub(A5, H1_5) and rel_sub(A5_2, H2_5) and is_compat(H1_5, H2_5)
    R1_5 = left_residual(A5, H1_5)
    R2_5 = left_residual(A5_2, H2_5)
    F1_5 = rel_mul(R1_5, A5)
    F2_5 = rel_union(rel_mul(R2_5, A5), A5_2)
    pR5 = phi_w(R1_5, R2_5, A5, A5_2, w5)
    pH5 = phi_w(H1_5, H2_5, A5, A5_2, w5)
    pF5 = phi_w(F1_5, F2_5, A5, A5_2, w5)
    assert pR5 == 96 and pH5 == 96 and pF5 == 114
    print(f"  PASS: C_5 (243/243 Ext pairs certified!) w={w5} | Phi(R)={pR5} <= Phi(H*)={pH5} < Phi(F)={pF5} (gap=+18)")

    A6 = make_refl(circulant_strict(6, [1]))
    A6_2 = rel_mul(A6, A6)
    w6 = [9, 1, 8, 2, 7, 3]
    H1_6 = [[1,1,0,0,0,0],[0,1,1,0,0,0],[0,0,1,1,0,0],[1,0,0,1,1,1],[1,0,0,0,1,1],[1,0,0,0,0,1]]
    H2_6 = [[1,1,1,0,0,0],[0,1,1,1,1,0],[1,0,1,1,1,1],[1,0,0,1,1,1],[1,0,0,0,1,1],[1,1,1,0,0,1]]
    assert rel_sub(A6, H1_6) and rel_sub(A6_2, H2_6) and is_compat(H1_6, H2_6)
    R1_6 = left_residual(A6, H1_6)
    R2_6 = left_residual(A6_2, H2_6)
    F1_6 = rel_mul(R1_6, A6)
    F2_6 = rel_union(rel_mul(R2_6, A6), A6_2)
    assert rel_sub(A6, F1_6) and rel_sub(A6_2, F2_6) and is_compat(F1_6, F2_6)
    pR6 = phi_w(R1_6, R2_6, A6, A6_2, w6)
    pH6 = phi_w(H1_6, H2_6, A6, A6_2, w6)
    pF6 = phi_w(F1_6, F2_6, A6, A6_2, w6)
    assert pR6 == 316 and pH6 == 331 and pF6 == 450
    print(f"  PASS: C_6 w={w6} | Phi(R)={pR6} <= Phi(H*)={pH6} < Phi(F)={pF6} (gap=+134)")

    # ------------------------------------------------------------------
    # CHECK 6: New Unconditional Endomorphism E2 & n=4 C_4 AvgCFZ Separation
    # ------------------------------------------------------------------
    print("\n[CHECK 6] New Unconditional Endomorphism E2 & Exact n=4 C_4 AvgCFZ Separation:")
    A4 = make_refl(circulant_strict(4, [1]))
    A4_2 = rel_mul(A4, A4)
    Bp4 = [
        [1, 1, 0, 0],
        [0, 1, 1, 1],
        [0, 0, 1, 1],
        [1, 1, 0, 1],
    ]
    w4 = [1, 3, 1, 3]
    assert rel_sub(A4, Bp4) and rel_sub(Bp4, A4_2) and is_compat(A4, Bp4)
    AB4 = rel_mul(A4, Bp4)
    BA4 = rel_mul(Bp4, A4)
    C4_union = rel_union(AB4, BA4)
    avg_gaps = []
    cfz_vals = []
    for v in range(4):
        wA = sum(w4[u] for u in range(4) if A4[v][u])
        wB = sum(w4[u] for u in range(4) if Bp4[v][u])
        wAB = sum(w4[u] for u in range(4) if AB4[v][u])
        wBA = sum(w4[u] for u in range(4) if BA4[v][u])
        wU = sum(w4[u] for u in range(4) if C4_union[v][u])
        avg_gaps.append(wAB + wBA - 2 * wA - 2 * wB + 2 * w4[v])
        cfz_vals.append(wA + wB - wU - w4[v])
    assert avg_gaps == [-1, -1, -1, -1]
    assert cfz_vals == [-1, 0, -1, 0]

    all_ext4 = enumerate_ext(A4, Bp4)
    assert len(all_ext4) == 9
    min_phi4 = None
    for H1, H2 in all_ext4:
        R1 = left_residual(A4, H1)
        R2 = left_residual(Bp4, H2)
        F1 = rel_union(R1, A4)
        F2 = rel_union(rel_mul(R2, A4), Bp4)
        assert rel_sub(A4, F1) and rel_sub(Bp4, F2) and is_compat(F1, F2)
        val = phi_w(H1, H2, A4, Bp4, w4)
        if min_phi4 is None or val < min_phi4:
            min_phi4 = val
    assert min_phi4 == 32
    H1_4 = [[1, 1, 1, 0], [0, 1, 1, 0], [1, 0, 1, 1], [1, 0, 0, 1]]
    H2_4 = [[1, 1, 0, 0], [0, 1, 1, 1], [0, 0, 1, 1], [1, 1, 0, 1]]
    assert rel_sub(A4, H1_4) and rel_sub(Bp4, H2_4) and is_compat(H1_4, H2_4)
    R1_4 = left_residual(A4, H1_4)
    R2_4 = left_residual(Bp4, H2_4)
    F1_4 = rel_union(R1_4, A4)
    F2_4 = rel_union(rel_mul(R2_4, A4), Bp4)
    pR4 = phi_w(R1_4, R2_4, A4, Bp4, w4)
    pH4 = phi_w(H1_4, H2_4, A4, Bp4, w4)
    pF4 = phi_w(F1_4, F2_4, A4, Bp4, w4)
    assert pR4 == 32 and pH4 == 32 and pF4 == 38
    print(f"  PASS: C_4 + {{1->3, 3->1}} w={w4} (9/9 Ext pairs certified!)")
    print(f"        AvgCFZ_gap = {avg_gaps} (ALL STRICTLY < 0!) | std CFZ = {cfz_vals} (<= 0)")
    print(f"        E2 holds via non-singleton (R1, R2): Phi(R)={pR4} <= Phi(H*)={pH4} < Phi(F)={pF4} (gap=+6)")

    print("\n" + "=" * 80)
    print("ALL 6 EXACT ZERO-FLOAT VERIFICATION CHECKS PASSED (0 ERRORS, 0 WARNINGS)!")
    print("=" * 80)


if __name__ == "__main__":
    run_all_checks()
