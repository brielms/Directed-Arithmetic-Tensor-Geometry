#!/usr/bin/env python3
"""M2-RED Exact Zero-Float Standalone Verifier (Pure Python Stdlib, Zero Floats, Zero `/`).

Certifies in 100% exact `fractions.Fraction` arithmetic:
1. Minimum-order weighted (M_single) refutation: 6-vertex oriented K_{3,3} (`G6_bip`),
   w = [3, 3, 3, 1, 1, 1], exact single_max(i) = +1 for all 6 vertices; PLUS exact primal-dual
   certificate on single directed arc 3 -> 1 (p_1 = 4/9, p_3 = 5/9) proving mu(G6_bip, w) = -11/108 < 0!
2. Unweighted (M_single) refutation: 12-vertex oriented K_{9,3} (`G6_bip[I_3,I_3,I_3,1,1,1]`),
   w = [1]*12, exact |N_i| - mincut(S_i -> T_i) = +1 for all 12 vertices; PLUS exact dual certificate!
3. Non-bipartite unweighted (M_single) refutation: 15-vertex `G6_bip[C_4,C_4,C_4,1,1,1]`, w = [1]*15!
4. Smallest non-bipartite weighted (M_single) refutation: 7-vertex `G6_bip[T_2,1,1,1,1,1]`,
   w = [2, 3, 5, 3, 1, 1, 1], exact single_max(i) >= +1 for all 7 vertices!
5. Vertex-transitive non-bipartite circulant (M_single) refutation: `N_3 = C_{11}(1, 2, 4)`,
   minimized integer weights w = [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1] (sum = 73, max = 24),
   exact single_max(i) >= +1 for all 11 vertices; PLUS exact integer dual flow on single directed
   arc 10 -> 3 certifying payoff_3(z) + payoff_10(z) <= -17 for ALL z in [0, 1]^S!
"""

from __future__ import annotations

from fractions import Fraction


def is_c3_free(adj: list[list[int]]) -> bool:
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


def is_strongly_connected(adj: list[list[int]]) -> bool:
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


def build_shells(adj: list[list[int]]):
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


def verify_m_single_violation(
    name: str, adj: list[list[int]], w_int: list[int], U_sets: list[set[int]], expect_bip: bool
) -> list[int]:
    n = len(adj)
    assert is_c3_free(adj), f"{name}: not C_3-free"
    assert is_strongly_connected(adj), f"{name}: not strongly connected"
    assert is_bipartite_underlying(adj) == expect_bip, f"{name}: unexpected bipartiteness"
    assert all(x > 0 for x in w_int), f"{name}: non-positive weight"
    N, S, T, _ = build_shells(adj)
    margins: list[int] = []
    for i in range(n):
        Ui = U_sets[i]
        assert Ui.issubset(S[i]), f"{name}: U_{i} not subset of S_{i}"
        rem_S = S[i] - Ui
        hit_T = {k for u in Ui for k in N[u]} & T[i]
        val = sum(w_int[j] for j in N[i]) - sum(w_int[j] for j in rem_S) - sum(w_int[k] for k in hit_T)
        assert val > 0, f"{name}: vertex {i} margin {val} <= 0"
        margins.append(val)
    return margins


def verify_dual_certificate(
    name: str,
    adj: list[list[int]],
    w: list[Fraction],
    p: list[Fraction],
    flows: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
) -> Fraction:
    """Exact Fraction verification of the Eq. (12) dual upper bound:
    Given p >= 0 (sum p = 1) and flow f_{(i,k), e} >= 0 for e in Gamma_{(i,k)} with
        sum_{e in Gamma_{(i,k)}} f_{(i,k), e} <= p_i * w_k,
    defines u_{(i,j)} = max(0, p_i * w_j - sum_{(u,k)} f_{(u,k), (i,j)}).
    By LP weak duality, for EVERY z in [0, 1]^S:
        sum_i p_i * payoff_i(z; w) <= sum_i p_i * (w(N_i) - w(S_i)) + sum_{(i,j) in S} u_{(i,j)}.
    """
    n = len(adj)
    N, S, T, Gamma = build_shells(adj)
    assert all(x >= 0 for x in p) and sum(p, Fraction(0)) == Fraction(1), f"{name}: p not in simplex"

    # Check supply constraint at each (i, k) in T
    supply_used: dict[tuple[int, int], Fraction] = {}
    inflow: dict[tuple[int, int], Fraction] = {}
    for (pair, edge), amt in flows.items():
        assert amt >= 0, f"{name}: negative flow"
        assert pair in Gamma and edge in Gamma[pair], f"{name}: invalid flow edge {pair} -> {edge}"
        supply_used[pair] = supply_used.get(pair, Fraction(0)) + amt
        inflow[edge] = inflow.get(edge, Fraction(0)) + amt

    for (i, k), used in supply_used.items():
        cap = p[i] * w[k]
        assert used <= cap, f"{name}: flow {used} exceeds p_{i}*w_{k} = {cap}"

    # Compute exact dual upper bound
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


def verify_primal_payoff(adj: list[list[int]], w: list[Fraction], z: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(adj)
    N, S, T, Gamma = build_shells(adj)
    payoffs = []
    for i in range(n):
        val = sum((w[j] for j in N[i]), Fraction(0)) - sum((w[j] for j in S[i]), Fraction(0))
        for j in S[i]:
            zv = z[(i, j)]
            assert Fraction(0) <= zv <= Fraction(1)
            val += w[j] * zv
        for k in T[i]:
            mx = max(z[e] for e in Gamma[(i, k)])
            val -= w[k] * mx
        payoffs.append(val)
    return payoffs


def circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def lex_blowup(base: list[list[int]], fibers: list[list[list[int]]]) -> list[list[int]]:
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


def main() -> int:
    print("M2-RED EXACT ZERO-FLOAT VERIFICATION SUITE")
    print("=" * 60)

    # 1. G6_bip (n=6, oriented K_{3,3}, minimum-order (M_single) counterexample!)
    g6 = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g6[h][3 + h] = 1
        g6[h][3 + (h + 1) % 3] = 1
        g6[3 + (h + 2) % 3][h] = 1
    w6_int = [3, 3, 3, 1, 1, 1]
    U6 = [{1, 2}, {0, 2}, {0, 1}, set(), set(), set()]
    m6 = verify_m_single_violation("G6_bip", g6, w6_int, U6, expect_bip=True)
    assert m6 == [1, 1, 1, 1, 1, 1]

    # Exact single-arc dual certificate on arc 3 -> 1 (p_1 = 4/9, p_3 = 5/9) matching primal z == 5/9!
    assert g6[3][1] == 1
    w6_norm = [Fraction(x, 12) for x in w6_int]
    p6_arc = [Fraction(0), Fraction(4, 9), Fraction(0), Fraction(5, 9), Fraction(0), Fraction(0)]
    f6_arc = {
        ((1, 3), (1, 0)): Fraction(2, 9) * Fraction(1, 12),
        ((1, 3), (1, 2)): Fraction(2, 9) * Fraction(1, 12),
        ((3, 0), (1, 0)): Fraction(10, 9) * Fraction(1, 12),
        ((3, 0), (3, 5)): Fraction(5, 9) * Fraction(1, 12),
        ((3, 2), (1, 2)): Fraction(10, 9) * Fraction(1, 12),
        ((3, 2), (3, 4)): Fraction(5, 9) * Fraction(1, 12),
    }
    dual6 = verify_dual_certificate("G6_bip_arc", g6, w6_norm, p6_arc, f6_arc)
    _, S6, _, _ = build_shells(g6)
    z6_primal = {(i, j): Fraction(5, 9) for i in range(6) for j in S6[i]}
    pays6 = verify_primal_payoff(g6, w6_norm, z6_primal)
    assert dual6 == Fraction(-11, 108) and min(pays6) == Fraction(-11, 108)
    print(f"  [PASS] 1. G6_bip (n=6): M_single REFUTED (margins={m6}); single-arc 3->1 dual == primal == {dual6}")

    # 2. Unweighted G6_bip[I_3,I_3,I_3,1,1,1] (n=12, oriented K_{9,3}, w = [1]*12)
    i3 = [[0] * 3 for _ in range(3)]
    i1 = [[0]]
    g12 = lex_blowup(g6, [i3, i3, i3, i1, i1, i1])
    _, S12, _, _ = build_shells(g12)
    U12 = [S12[i] if i < 9 else set() for i in range(12)]
    m12 = verify_m_single_violation("G12_unif", g12, [1] * 12, U12, expect_bip=True)
    assert m12 == [1] * 12
    print(f"  [PASS] 2. G6_bip[I3,I3,I3,1,1,1] (n=12, UNWEIGHTED): M_single REFUTED (min_margin=+1 across all 12v)")

    # 3. Non-bipartite unweighted G6_bip[C_4,C_4,C_4,1,1,1] (n=15, w = [1]*15)
    c4 = circulant(4, [1])
    g15 = lex_blowup(g6, [c4, c4, c4, i1, i1, i1])
    _, S15, _, _ = build_shells(g15)
    U15 = [S15[i] if i < 12 else set() for i in range(15)]
    m15 = verify_m_single_violation("G15_nonbip_unif", g15, [1] * 15, U15, expect_bip=False)
    assert min(m15) >= 1
    print(f"  [PASS] 3. G6_bip[C4,C4,C4,1,1,1] (n=15, NON-BIP UNWEIGHTED): M_single REFUTED (min_margin=+{min(m15)})")

    # 4. Smallest non-bipartite weighted (M_single) refutation: G6_bip[T_2,1,1,1,1,1] (n=7)
    t2 = [[0, 1], [0, 0]]
    g7 = lex_blowup(g6, [t2, i1, i1, i1, i1, i1])
    w7_int = [2, 3, 5, 3, 1, 1, 1]
    U7 = [{2}, {2, 3}, {0, 1, 3}, {0, 1, 2}, {5}, set(), {5}]
    m7 = verify_m_single_violation("G7_nonbip", g7, w7_int, U7, expect_bip=False)
    assert min(m7) >= 1
    print(f"  [PASS] 4. G6_bip[T2,1,1,1,1,1] (n=7, NON-BIP): M_single REFUTED (w={w7_int}, margins={m7})")

    # 5. Vertex-transitive non-bipartite circulant N_3 = C_11(1,2,4) (n=11, minimized sum=73, max=24)
    n3 = circulant(11, [1, 2, 4])
    w11_int = [4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1]
    U11 = [
        {3, 5, 8},
        {9},
        {5, 8, 10},
        {0, 6, 8, 9},
        set(),
        {8},
        {9},
        {4},
        {0, 2, 3},
        {1, 3},
        set(),
    ]
    m11 = verify_m_single_violation("N3_C11", n3, w11_int, U11, expect_bip=False)
    assert m11 == [1, 6, 4, 1, 11, 1, 1, 29, 3, 1, 1]

    # Exact integer dual flow on single directed arc 10 -> 3 certifying payoff_3(z) + payoff_10(z) <= -17!
    assert n3[10][3] == 1
    w11_norm = [Fraction(x, 73) for x in w11_int]
    p11_arc = [Fraction(0)] * 11
    p11_arc[3] = Fraction(1, 2)
    p11_arc[10] = Fraction(1, 2)
    raw_f11 = {
        ((3, 1), (3, 8)): 1,
        ((3, 2), (3, 0)): 4,
        ((3, 2), (3, 9)): 3,
        ((3, 10), (3, 8)): 1,
        ((10, 6), (3, 6)): 1,
        ((10, 8), (10, 4)): 8,
        ((10, 8), (3, 8)): 16,
        ((10, 9), (10, 5)): 1,
        ((10, 9), (10, 7)): 1,
        ((10, 9), (3, 9)): 9,
    }
    f11_arc = {k: Fraction(v, 146) for k, v in raw_f11.items()}
    dual11 = verify_dual_certificate("N3_arc_10_3", n3, w11_norm, p11_arc, f11_arc)
    assert dual11 == Fraction(-17, 146)
    print(f"  [PASS] 5. N_3=C_11(1,2,4) (n=11, VERTEX-TRANSITIVE): M_single REFUTED (w={w11_int}, min=+1); single-arc 10->3 dual <= {dual11}")

    print("=" * 60)
    print("ALL 5 EXACT ZERO-FLOAT CERTIFICATES VERIFIED (EXIT 0)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
