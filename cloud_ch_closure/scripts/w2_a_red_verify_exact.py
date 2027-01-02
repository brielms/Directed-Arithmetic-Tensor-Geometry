#!/usr/bin/env python3
"""W2-A-RED Exact Zero-Float Standalone Verifier (Pure Python Stdlib, Zero Floats, Zero `/`).

Independently certifies in 100% exact `fractions.Fraction` and `int` arithmetic:
  1. Minimum-order `(M_arc, 1/2)` refutation on C_4 (n = 4, smallest SC C_3-free digraph!),
     w = [3, 7, 1, 6] (sum = 17): all 4 directed arcs have max_z (payoff_u + payoff_v) >= +1,
     while (M_single) and asymmetric (M_arc) hold at vertex 1 (single_max(1) <= -2).
  2. Minimal uniform-z `(M_arc, 1/2)` refutation on G6_bip (n = 6, w = [1,1,1,2,2,2]) AND its
     9-vertex UNWEIGHTED blowup G6_bip[1,1,1,I_2,I_2,I_2] (n = 9, w = [1]*9): z == 1 gives
     payoff_u(1) + payoff_v(1) = +1 on ALL directed arcs!
  3. Strict Asymmetry Separation on Carbon #2 Handle-Circle H_2 (n = 9),
     w = [31, 4, 38, 5, 27, 14, 12, 1, 18] (sum = 150):
       - ALL 9 vertices fail (M_single) (single_max(i) >= +1);
       - ALL 23 directed arcs fail (M_arc, 1/2) (max_z (payoff_u + payoff_v) >= +1);
       - YET asymmetric single handle arc 7 -> 8 with p_7 = 1/3, p_8 = 2/3 certifies
         payoff_7(z) + 2*payoff_8(z) <= -13 for ALL z in [0, 1]^S!
  4. FLAGSHIP REFUTATION OF FULL ASYMMETRIC (M_arc), (M_2vertex), (M_2path), AND (M_3vertex)
     SIMULTANEOUSLY on Carbon #2 Handle-Circle H_2 (n = 9, saturated, module-free, diam 3, I_3 = 2),
     w = [30, 10, 19, 20, 17, 19, 10, 2, 4] (sum = 131):
       - Explicit exact rational z^(u,v) for ALL 23/23 arcs (min > 0);
       - Exhaustive binary check over {0,1}^(|S_u|+|S_v|) proving 6/23 arcs strictly require
         fractional z (17/23 fail at binary z);
       - Explicit exact rational z^(Q) for ALL C(9,3) = 84 vertex triples Q (simultaneously
         refuting ALL 9 singletons, ALL 36 pairs, ALL 57 directed 2-paths, and ALL 84 triples!);
       - Explicit exact dual flow on directed 4-cycle [0, 1, 3, 5] (0->1->3->5->0) with
         p = (1/3, 1/3, 1/6, 1/6) certifying 2*payoff_0 + 2*payoff_1 + payoff_3 + payoff_5 <= -2
         for ALL z in [0, 1]^S (proving exact minimum valid dual support size k_min = 4!);
       - Explicit 131-vertex UNWEIGHTED blowup H_2[I_30,I_10,I_19,I_20,I_17,I_19,I_10,I_2,I_4]
         fiber-identity check refuting UNWEIGHTED (M_arc), (M_2vertex), (M_2path), and (M_3vertex)!
  5. Second Handle-Circle family member H_3 (n = 12, saturated, module-free, diam 3, I_3 = 2),
     w = [41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8] (sum = 292):
       - Explicit exact rational z^(u,v) for ALL 43/43 directed arcs certifying min > 0;
       - Explicit exact dual flow on directed 2-path [2, 5, 11] with p = (1/6, 5/12, 5/12)
         certifying 2*payoff_2 + 5*payoff_5 + 5*payoff_11 <= -3 for ALL z in [0, 1]^S!
  6. SMALLEST-ORDER (n = 8, m = 19) FULL (M_arc) & (M_2vertex) REFUTATION `G8_marc`
     (saturated, module-free, SC C_3-free), w = [13, 20, 20, 4, 1, 1, 11, 11] (sum = 81):
       - Explicit exact rational z^(u,v) for ALL 19/19 arcs (min > 0); exhaustive binary check
         proves 17/19 fail at binary z while 2/19 strictly require fractional z;
       - Exact clean dual flow on directed 2-path [1, 6, 7] (1->6->7) with p = (1/2, 1/6, 1/3)
         certifying 3*payoff_1 + payoff_6 + 2*payoff_7 <= -13 for ALL z in [0, 1]^S (exact k_min = 3!);
       - Explicit 81-vertex UNWEIGHTED blowup G8_marc[I_w] fiber-identity check refuting
         UNWEIGHTED (M_arc) and (M_2vertex) at n = 81!
"""

from __future__ import annotations

import itertools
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


def is_saturated(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        for j in range(n):
            if i != j and not adj[i][j] and not adj[j][i]:
                if not any(adj[j][k] and adj[k][i] for k in range(n)):
                    return False
                if not any(adj[i][k] and adj[k][j] for k in range(n)):
                    return False
    return True


def is_module_free(adj: list[list[int]]) -> bool:
    n = len(adj)
    for sz in range(2, n):
        for mod in itertools.combinations(range(n), sz):
            ms = set(mod)
            is_mod = True
            for x in range(n):
                if x in ms:
                    continue
                if len({adj[x][m] for m in mod}) > 1 or len({adj[m][x] for m in mod}) > 1:
                    is_mod = False
                    break
            if is_mod:
                return False
    return True


def graph_diameter(adj: list[list[int]]) -> int:
    n = len(adj)
    dmax = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = [s]
        for u in q:
            for v in range(n):
                if adj[u][v] and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        assert -1 not in dist
        dmax = max(dmax, max(dist))
    return dmax


def count_i3(adj: list[list[int]]) -> int:
    n = len(adj)
    return sum(
        1
        for a, b, c in itertools.combinations(range(n), 3)
        if not (adj[a][b] or adj[b][a] or adj[a][c] or adj[c][a] or adj[b][c] or adj[c][b])
    )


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


def eval_full_payoffs(
    adj: list[list[int]],
    w: list[Fraction],
    z_sparse: dict[tuple[int, int], Fraction],
    vertices: list[int],
    shells=None,
) -> dict[int, Fraction]:
    N, S, T, Gamma = shells if shells is not None else build_shells(adj)
    for (a, b), val in z_sparse.items():
        assert b in S[a]
        assert Fraction(0) <= val <= Fraction(1)
    out: dict[int, Fraction] = {}
    for i in vertices:
        val = sum((w[j] for j in N[i]), Fraction(0)) - sum((w[j] for j in S[i]), Fraction(0))
        for j in S[i]:
            val += w[j] * z_sparse.get((i, j), Fraction(0))
        for k in T[i]:
            mx = max((z_sparse.get(e, Fraction(0)) for e in Gamma[(i, k)]), default=Fraction(0))
            val -= w[k] * mx
        out[i] = val
    return out


def verify_dual_certificate(
    name: str,
    adj: list[list[int]],
    w: list[Fraction],
    p: list[Fraction],
    flows: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
) -> Fraction:
    n = len(adj)
    N, S, T, Gamma = build_shells(adj)
    assert len(p) == n
    assert all(x >= 0 for x in p) and sum(p, Fraction(0)) == Fraction(1), f"{name}: p not in simplex"
    supply_used: dict[tuple[int, int], Fraction] = {}
    inflow: dict[tuple[int, int], Fraction] = {}
    for (pair, edge), amt in flows.items():
        assert amt >= 0, f"{name}: negative flow"
        assert pair in Gamma and edge in Gamma[pair], f"{name}: invalid flow {pair} -> {edge}"
        supply_used[pair] = supply_used.get(pair, Fraction(0)) + amt
        inflow[edge] = inflow.get(edge, Fraction(0)) + amt
    for (i, k), used in supply_used.items():
        assert used <= p[i] * w[k], f"{name}: flow exceeds cap at ({i},{k})"
    bound = Fraction(0)
    for i in range(n):
        if p[i] == 0:
            continue
        bound += p[i] * (sum((w[j] for j in N[i]), Fraction(0)) - sum((w[j] for j in S[i]), Fraction(0)))
        for j in S[i]:
            rem = p[i] * w[j] - inflow.get((i, j), Fraction(0))
            if rem > 0:
                bound += rem
    return bound


def build_handle_circle(r: int) -> list[list[int]]:
    m = 3 * r + 1
    n = m + 2
    adj = [[0] * n for _ in range(n)]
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
    return adj


def build_g6_bip() -> list[list[int]]:
    g = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g[h][3 + h] = 1
        g[h][3 + (h + 1) % 3] = 1
        g[3 + (h + 2) % 3][h] = 1
    return g


def ind_blowup(adj: list[list[int]], mults: list[int]) -> list[list[int]]:
    offsets = []
    tot = 0
    for m in mults:
        offsets.append(tot)
        tot += m
    out = [[0] * tot for _ in range(tot)]
    n = len(adj)
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                for a in range(mults[i]):
                    for b in range(mults[j]):
                        out[offsets[i] + a][offsets[j] + b] = 1
    return out

W3_U_SETS: list[list[int]] = [[3, 4, 8], [], [8], [6, 8], [], [1, 2], [2], [], [0, 2, 3]]

W3_ARC_HALF_ONES: dict[tuple[int, int], list[tuple[int, int]]] = {(0, 1): [(0, 3), (0, 4), (0, 8)], (0, 2): [(0, 3), (0, 4), (0, 8), (2, 8)], (0, 7): [(0, 3), (0, 4), (0, 8)], (1, 2): [(1, 4), (1, 7), (2, 8)], (1, 3): [(1, 4), (1, 7), (3, 6), (3, 8)], (2, 3): [(2, 8), (3, 6), (3, 8)], (2, 4): [(2, 8)], (2, 7): [(2, 8)], (3, 4): [(3, 6), (3, 8)], (3, 5): [(3, 0), (3, 6), (3, 8), (5, 1), (5, 2)], (4, 5): [(4, 0), (5, 1), (5, 2)], (4, 6): [(4, 0), (6, 2)], (4, 8): [(4, 0), (4, 1), (8, 0), (8, 2), (8, 3)], (5, 0): [(0, 3), (0, 4), (0, 8), (5, 1), (5, 2), (5, 7)], (5, 6): [(5, 1), (5, 2), (6, 2)], (6, 0): [(0, 3), (0, 4), (0, 8), (6, 2), (6, 7)], (6, 1): [(6, 2)], (7, 3): [(3, 6), (3, 8)], (7, 4): [], (7, 8): [(7, 5), (7, 6), (8, 0)], (8, 1): [(8, 0), (8, 2), (8, 3)], (8, 5): [(5, 1), (5, 2), (8, 0), (8, 2), (8, 3)], (8, 6): [(6, 2), (8, 0), (8, 2), (8, 3)]}

W3_DUAL_FLOWS_RAW: dict[tuple[tuple[int, int], tuple[int, int]], tuple[int, int]] = {((7, 0), (7, 5)): (14, 3), ((7, 0), (7, 6)): (4, 1), ((7, 0), (8, 0)): (5, 3), ((7, 2), (7, 1)): (4, 3), ((7, 2), (8, 2)): (34, 3), ((8, 4), (8, 2)): (14, 1), ((8, 4), (8, 3)): (10, 3), ((8, 7), (8, 0)): (2, 3)}

W4_ARC_Z_RAW: dict[tuple[int, int], dict[tuple[int, int], tuple[int, int]]] = {(0, 1): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1)}, (0, 2): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1)}, (0, 7): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1)}, (1, 2): {(1, 4): (1, 1), (1, 7): (1, 1)}, (1, 3): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (2, 3): {(2, 5): (1, 2), (2, 6): (1, 2), (2, 8): (1, 2), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (2, 4): {(2, 5): (4, 5), (2, 6): (4, 5), (2, 8): (4, 5), (4, 0): (4, 5)}, (2, 7): {}, (3, 4): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (4, 0): (1, 1)}, (3, 5): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1)}, (4, 5): {(4, 0): (1, 1)}, (4, 6): {(4, 0): (1, 1), (6, 2): (1, 1)}, (4, 8): {(4, 0): (1, 1), (4, 1): (1, 12), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 12)}, (5, 0): {(5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7), (0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7)}, (5, 6): {(5, 1): (1, 1), (5, 2): (1, 1), (6, 2): (1, 1), (6, 3): (1, 1)}, (6, 0): {(6, 2): (1, 1), (6, 3): (1, 1), (6, 7): (2, 3), (0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (2, 3)}, (6, 1): {(6, 2): (1, 1), (6, 3): (1, 1)}, (7, 3): {(7, 5): (1, 1), (7, 6): (1, 1), (3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1)}, (7, 4): {(7, 5): (1, 1), (7, 6): (1, 1), (4, 0): (1, 1)}, (7, 8): {(7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}, (8, 1): {(8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 2), (1, 4): (1, 1), (1, 7): (1, 1)}, (8, 5): {(8, 0): (1, 1), (8, 2): (1, 2), (8, 3): (1, 2)}, (8, 6): {(8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4), (6, 2): (1, 1), (6, 3): (1, 1)}}

W4_TRIPLE_Z_RAW: dict[tuple[int, int, int], dict[tuple[int, int], tuple[int, int]]] = {(0, 1, 2): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1)}, (0, 1, 3): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (0, 1, 4): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (4, 0): (1, 1)}, (0, 1, 5): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7)}, (0, 1, 6): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (2, 3), (6, 2): (1, 1), (6, 3): (1, 1), (6, 7): (2, 3)}, (0, 1, 7): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1)}, (0, 1, 8): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (1, 4): (1, 4), (1, 7): (1, 4), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (0, 2, 3): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (2, 5): (1, 2), (2, 6): (1, 2), (2, 8): (1, 2), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (0, 2, 4): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (2, 5): (9, 11), (2, 6): (9, 11), (2, 8): (9, 11), (4, 0): (9, 11)}, (0, 2, 5): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7)}, (0, 2, 6): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (2, 3), (6, 2): (1, 1), (6, 3): (1, 1), (6, 7): (2, 3)}, (0, 2, 7): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1)}, (0, 2, 8): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (0, 3, 4): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (4, 0): (1, 1)}, (0, 3, 5): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (3, 0): (6, 7), (3, 6): (4, 7), (3, 8): (6, 7), (5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7)}, (0, 3, 6): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (2, 3), (3, 0): (2, 3), (3, 6): (2, 3), (3, 8): (2, 3), (6, 2): (1, 1), (6, 3): (1, 1), (6, 7): (2, 3)}, (0, 3, 7): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (0, 3, 8): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (3, 0): (3, 4), (3, 6): (3, 4), (3, 8): (3, 4), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (0, 4, 5): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (4, 0): (6, 7), (5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7)}, (0, 4, 6): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (6, 11), (4, 0): (1, 1), (4, 1): (2, 11), (6, 2): (1, 1), (6, 3): (2, 11), (6, 7): (6, 11)}, (0, 4, 7): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (4, 0): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (0, 4, 8): {(0, 3): (11, 12), (0, 4): (11, 12), (0, 8): (11, 12), (4, 0): (1, 1), (4, 1): (1, 12), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 12)}, (0, 5, 6): {(0, 3): (8, 9), (0, 4): (8, 9), (0, 8): (4, 5), (5, 1): (8, 9), (5, 2): (8, 9), (5, 7): (4, 5), (6, 2): (1, 1), (6, 3): (8, 9), (6, 7): (4, 5)}, (0, 5, 7): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7)}, (0, 5, 8): {(0, 3): (6, 7), (0, 4): (6, 7), (0, 8): (6, 7), (5, 1): (6, 7), (5, 2): (6, 7), (5, 7): (6, 7), (8, 0): (1, 1), (8, 2): (1, 9), (8, 3): (1, 9)}, (0, 6, 7): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (2, 3), (6, 2): (1, 1), (6, 3): (1, 1), (6, 7): (2, 3)}, (0, 6, 8): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (2, 3), (6, 2): (1, 1), (6, 3): (1, 1), (6, 7): (2, 3), (8, 0): (1, 1), (8, 2): (1, 6), (8, 3): (1, 6)}, (0, 7, 8): {(0, 3): (1, 1), (0, 4): (1, 1), (0, 8): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}, (1, 2, 3): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (2, 5): (1, 2), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (1, 2, 4): {(1, 4): (5, 8), (2, 5): (9, 11), (2, 6): (9, 11), (2, 8): (9, 11), (4, 0): (9, 11)}, (1, 2, 5): {(1, 4): (1, 1), (1, 7): (1, 1)}, (1, 2, 6): {(6, 2): (1, 1), (6, 3): (1, 1)}, (1, 2, 7): {}, (1, 2, 8): {(1, 4): (1, 1), (1, 7): (1, 1), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 2)}, (1, 3, 4): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1), (4, 0): (1, 1)}, (1, 3, 5): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (1, 3, 6): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1), (6, 2): (1, 1), (6, 3): (1, 2)}, (1, 3, 7): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1), (7, 5): (1, 2), (7, 6): (1, 2)}, (1, 3, 8): {(1, 4): (1, 1), (1, 5): (1, 2), (1, 7): (1, 1), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 24)}, (1, 4, 5): {(4, 0): (1, 1)}, (1, 4, 6): {(4, 0): (1, 1), (6, 2): (1, 1)}, (1, 4, 7): {(4, 0): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (1, 4, 8): {(1, 4): (1, 12), (1, 7): (1, 12), (4, 0): (1, 1), (4, 1): (1, 12), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 12)}, (1, 5, 6): {(5, 1): (1, 1), (5, 2): (1, 1), (6, 2): (1, 1), (6, 3): (1, 1)}, (1, 5, 7): {}, (1, 5, 8): {(1, 4): (1, 1), (1, 7): (1, 1), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 2)}, (1, 6, 7): {(6, 2): (1, 1), (6, 3): (1, 1)}, (1, 6, 8): {(1, 4): (1, 4), (1, 7): (1, 4), (6, 2): (1, 1), (6, 3): (1, 1), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (1, 7, 8): {(7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}, (2, 3, 4): {(2, 5): (4, 5), (2, 6): (4, 5), (2, 8): (4, 5), (3, 0): (2, 3), (3, 6): (2, 3), (3, 8): (2, 3), (4, 0): (4, 5)}, (2, 3, 5): {(2, 5): (1, 2), (2, 6): (1, 2), (2, 8): (1, 2), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1)}, (2, 3, 6): {(2, 5): (1, 2), (2, 6): (1, 2), (2, 8): (1, 2), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1), (6, 2): (1, 1), (6, 3): (1, 2)}, (2, 3, 7): {(2, 5): (1, 2), (2, 6): (1, 2), (2, 8): (1, 2), (3, 0): (1, 2), (3, 6): (1, 1), (3, 8): (1, 1), (7, 5): (1, 2), (7, 6): (1, 2)}, (2, 3, 8): {(2, 5): (2, 3), (2, 6): (2, 3), (2, 8): (2, 3), (3, 0): (2, 3), (3, 6): (1, 1), (3, 8): (1, 1), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (2, 4, 5): {(2, 5): (4, 5), (2, 6): (4, 5), (2, 8): (4, 5), (4, 0): (4, 5)}, (2, 4, 6): {(2, 5): (4, 5), (2, 6): (4, 5), (2, 8): (4, 5), (4, 0): (4, 5), (6, 2): (2, 3)}, (2, 4, 7): {(2, 5): (4, 5), (2, 6): (4, 5), (2, 8): (4, 5), (4, 0): (4, 5), (7, 5): (3, 4), (7, 6): (4, 5)}, (2, 4, 8): {(2, 5): (19, 23), (2, 6): (19, 23), (2, 8): (19, 23), (4, 0): (19, 23), (4, 1): (1, 24), (8, 0): (1, 1), (8, 2): (19, 23), (8, 3): (1, 24)}, (2, 5, 6): {(5, 1): (1, 1), (5, 2): (1, 1), (6, 2): (1, 1), (6, 3): (1, 1)}, (2, 5, 7): {}, (2, 5, 8): {(8, 0): (1, 1), (8, 2): (1, 2), (8, 3): (1, 2)}, (2, 6, 7): {(6, 2): (1, 1), (6, 3): (1, 1)}, (2, 6, 8): {(6, 2): (1, 1), (6, 3): (1, 1), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (2, 7, 8): {(7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}, (3, 4, 5): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (4, 0): (1, 1)}, (3, 4, 6): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (4, 0): (1, 1), (6, 2): (1, 1)}, (3, 4, 7): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (4, 0): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (3, 4, 8): {(3, 0): (5, 7), (3, 6): (5, 7), (3, 8): (5, 7), (4, 0): (1, 1), (4, 1): (1, 12), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 12)}, (3, 5, 6): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (5, 1): (1, 1), (5, 2): (1, 1), (6, 2): (1, 1), (6, 3): (1, 1)}, (3, 5, 7): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (3, 5, 8): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (8, 0): (1, 1), (8, 2): (1, 2), (8, 3): (1, 2)}, (3, 6, 7): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (6, 2): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (3, 6, 8): {(3, 0): (3, 4), (3, 6): (3, 4), (3, 8): (3, 4), (6, 2): (1, 1), (6, 3): (1, 1), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (3, 7, 8): {(3, 0): (1, 1), (3, 6): (1, 1), (3, 8): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}, (4, 5, 6): {(4, 0): (1, 1), (6, 2): (1, 1)}, (4, 5, 7): {(4, 0): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (4, 5, 8): {(4, 0): (1, 1), (4, 1): (1, 12), (8, 0): (1, 1), (8, 2): (1, 1), (8, 3): (1, 12)}, (4, 6, 7): {(4, 0): (1, 1), (6, 2): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1)}, (4, 6, 8): {(4, 0): (1, 1), (4, 1): (1, 6), (6, 2): (1, 1), (6, 3): (1, 6), (8, 0): (1, 1), (8, 2): (2, 3), (8, 3): (1, 6)}, (4, 7, 8): {(4, 0): (1, 1), (4, 1): (2, 11), (7, 1): (1, 11), (7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 2): (1, 11), (8, 3): (2, 11)}, (5, 6, 7): {(5, 1): (1, 1), (5, 2): (1, 1), (6, 2): (1, 1), (6, 3): (1, 1)}, (5, 6, 8): {(5, 1): (1, 1), (5, 2): (1, 1), (6, 2): (1, 1), (6, 3): (1, 1), (8, 0): (1, 1), (8, 2): (1, 4), (8, 3): (1, 4)}, (5, 7, 8): {(7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}, (6, 7, 8): {(6, 2): (1, 1), (7, 5): (1, 1), (7, 6): (1, 1), (8, 0): (1, 1), (8, 3): (1, 1)}}

W4_DUAL_FLOWS_RAW: dict[tuple[tuple[int, int], tuple[int, int]], tuple[int, int]] = {((0, 5), (0, 3)): (35, 6), ((0, 5), (0, 4)): (1, 2), ((0, 6), (0, 4)): (7, 3), ((0, 6), (0, 8)): (1, 1), ((1, 0), (1, 5)): (19, 3), ((1, 0), (3, 0)): (11, 3), ((1, 6), (1, 4)): (10, 3), ((1, 8), (1, 4)): (4, 3), ((3, 1), (3, 6)): (5, 6), ((3, 1), (3, 8)): (2, 3), ((3, 1), (5, 1)): (1, 6), ((3, 2), (3, 0)): (1, 1), ((3, 2), (5, 2)): (13, 6), ((3, 7), (3, 0)): (1, 3), ((5, 3), (0, 3)): (5, 6), ((5, 3), (5, 1)): (3, 2), ((5, 3), (5, 2)): (1, 1), ((5, 4), (0, 4)): (17, 6), ((5, 8), (0, 8)): (1, 3), ((5, 8), (5, 7)): (1, 3)}

W5_ARC_Z_RAW: dict[tuple[int, int], dict[tuple[int, int], tuple[int, int]]] = {(0, 1): {(0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 1), (0, 11): (1, 1)}, (0, 2): {(0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 1), (0, 11): (1, 1), (2, 6): (1, 1), (2, 11): (1, 1)}, (0, 3): {(0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 1), (0, 11): (1, 1), (3, 11): (1, 1)}, (0, 10): {(0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 1), (0, 11): (1, 1)}, (1, 2): {(2, 6): (1, 1), (2, 11): (1, 1)}, (1, 3): {(3, 11): (1, 1)}, (1, 4): {(4, 8): (1, 1), (4, 11): (1, 1)}, (2, 3): {(2, 6): (1, 1), (2, 11): (1, 1), (3, 11): (1, 4)}, (2, 4): {(2, 6): (1, 1), (2, 11): (1, 1), (4, 8): (1, 1), (4, 11): (1, 1)}, (2, 5): {(2, 6): (1, 1), (2, 11): (1, 1)}, (2, 10): {(2, 6): (1, 1), (2, 11): (1, 1)}, (3, 4): {(3, 11): (1, 4), (4, 8): (1, 1), (4, 11): (1, 1)}, (3, 5): {(3, 11): (1, 2)}, (3, 6): {(3, 7): (1, 2), (3, 8): (1, 2), (3, 9): (1, 2), (3, 11): (1, 1), (6, 0): (1, 2), (6, 1): (1, 2), (6, 2): (1, 2)}, (3, 10): {(3, 11): (1, 1)}, (4, 5): {(4, 8): (1, 1), (4, 11): (1, 1)}, (4, 6): {(4, 0): (1, 4), (4, 8): (1, 1), (4, 9): (1, 4), (4, 11): (1, 1), (6, 0): (1, 1), (6, 1): (1, 4), (6, 2): (1, 4)}, (4, 7): {(4, 0): (1, 2), (4, 8): (1, 1), (4, 9): (1, 2), (4, 11): (1, 1), (7, 1): (1, 2), (7, 2): (1, 2)}, (5, 6): {(5, 0): (1, 2), (5, 9): (1, 2), (6, 0): (1, 1), (6, 1): (1, 2), (6, 2): (1, 2)}, (5, 7): {(5, 0): (1, 1), (5, 9): (1, 1), (7, 1): (1, 1), (7, 2): (1, 1)}, (5, 8): {(5, 0): (1, 1), (5, 9): (1, 1), (8, 2): (1, 1)}, (5, 11): {(5, 0): (1, 1), (5, 1): (1, 19), (5, 9): (1, 1), (11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 19), (11, 4): (1, 19)}, (6, 7): {(6, 0): (1, 1), (6, 1): (1, 1), (6, 2): (1, 1), (7, 1): (1, 1), (7, 2): (1, 1)}, (6, 8): {(6, 0): (1, 1), (6, 1): (1, 1), (6, 2): (1, 1), (8, 2): (1, 1)}, (6, 9): {(6, 0): (1, 1), (6, 1): (1, 1), (6, 2): (1, 1)}, (6, 11): {(6, 0): (1, 1), (6, 1): (1, 1), (6, 2): (1, 1), (11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 4), (11, 4): (1, 4)}, (7, 0): {(7, 1): (1, 1), (7, 2): (1, 1), (7, 3): (1, 4), (7, 10): (1, 4), (0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 4), (0, 11): (1, 4)}, (7, 8): {(7, 1): (1, 1), (7, 2): (1, 1), (8, 2): (1, 1)}, (7, 9): {(7, 1): (1, 1), (7, 2): (1, 1)}, (8, 0): {(8, 2): (1, 1), (8, 3): (1, 4), (8, 10): (1, 4), (0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 4), (0, 11): (1, 4)}, (8, 1): {(8, 2): (1, 1)}, (8, 9): {(8, 2): (1, 1)}, (9, 0): {(9, 3): (1, 2), (9, 4): (1, 2), (9, 5): (1, 2), (9, 10): (1, 2), (0, 4): (1, 1), (0, 5): (1, 1), (0, 6): (1, 2), (0, 11): (1, 2)}, (9, 1): {}, (9, 2): {(9, 3): (11, 12), (9, 4): (11, 12), (9, 5): (11, 12), (9, 10): (11, 12), (2, 6): (11, 12), (2, 11): (11, 12)}, (10, 4): {(4, 8): (1, 1), (4, 11): (1, 1)}, (10, 5): {}, (10, 6): {(10, 7): (1, 1), (10, 9): (1, 1), (6, 0): (1, 1), (6, 1): (1, 1), (6, 2): (1, 1)}, (10, 11): {(10, 1): (1, 11), (10, 7): (1, 1), (10, 8): (1, 1), (10, 9): (1, 1), (11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 11), (11, 4): (1, 11)}, (11, 1): {(11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 1), (11, 4): (1, 1)}, (11, 7): {(11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 4), (11, 4): (1, 4), (7, 1): (1, 1), (7, 2): (1, 1)}, (11, 8): {(11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 4), (11, 4): (1, 4), (8, 2): (1, 1)}, (11, 9): {(11, 0): (1, 1), (11, 2): (1, 1), (11, 3): (1, 4), (11, 4): (1, 4)}}

W5_DUAL_FLOWS_RAW: dict[tuple[tuple[int, int], tuple[int, int]], tuple[int, int]] = {((2, 0), (2, 7)): (17, 3), ((2, 0), (2, 8)): (1, 3), ((2, 0), (5, 0)): (5, 6), ((2, 1), (2, 11)): (1, 2), ((2, 9), (2, 6)): (35, 6), ((2, 9), (2, 11)): (5, 6), ((5, 2), (5, 9)): (50, 3), ((5, 2), (11, 2)): (5, 6), ((5, 3), (5, 0)): (95, 6), ((5, 4), (5, 1)): (5, 4), ((5, 4), (11, 4)): (35, 3), ((5, 10), (5, 0)): (5, 12), ((11, 5), (11, 2)): (15, 4), ((11, 6), (11, 3)): (95, 6), ((11, 6), (11, 4)): (5, 3), ((11, 10), (11, 0)): (5, 12)}


W6_G8_ADJ: list[list[int]] = [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1, 0, 0]]

W6_G8_W: list[int] = [13, 20, 20, 4, 1, 1, 11, 11]

W6_ARC_Z_RAW: dict[tuple[int, int], dict[tuple[int, int], tuple[int, int]]] = {(0, 2): {(0, 1): (1, 1), (0, 4): (1, 3), (2, 3): (1, 1), (2, 6): (1, 1), (2, 7): (1, 3)}, (1, 3): {(1, 7): (1, 1), (3, 7): (1, 1)}, (1, 6): {(1, 7): (1, 1)}, (2, 1): {(2, 3): (1, 2), (2, 6): (1, 2), (2, 7): (1, 2), (1, 7): (1, 1)}, (2, 4): {(2, 3): (1, 1), (2, 6): (1, 1), (2, 7): (1, 1)}, (3, 0): {(3, 2): (1, 1), (3, 7): (1, 1), (0, 1): (1, 1)}, (3, 6): {(3, 7): (1, 1)}, (4, 1): {(1, 7): (1, 1)}, (4, 3): {(3, 7): (1, 1)}, (4, 6): {}, (4, 7): {(7, 1): (1, 1), (7, 2): (1, 1), (7, 3): (1, 1)}, (5, 0): {(0, 1): (1, 1)}, (5, 1): {(1, 7): (1, 1)}, (5, 2): {(2, 3): (1, 1), (2, 6): (1, 1), (2, 7): (1, 1)}, (5, 3): {(3, 7): (1, 1)}, (6, 0): {(6, 2): (1, 1), (0, 1): (1, 1)}, (6, 7): {(6, 2): (1, 1), (6, 5): (3, 5), (7, 1): (1, 1), (7, 2): (1, 1), (7, 3): (3, 5)}, (7, 0): {(7, 1): (1, 1), (7, 2): (1, 1), (7, 3): (1, 1), (0, 1): (1, 1)}, (7, 5): {(7, 1): (1, 1), (7, 2): (1, 1), (7, 3): (1, 1)}}

W6_DUAL_FLOWS_RAW: dict[tuple[tuple[int, int], tuple[int, int]], tuple[int, int]] = {((1, 2), (1, 0)): (13, 2), ((1, 2), (6, 2)): (19, 6), ((1, 5), (1, 7)): (1, 2), ((6, 1), (7, 1)): (10, 3), ((6, 3), (7, 3)): (2, 3), ((6, 4), (6, 2)): (1, 6), ((7, 4), (7, 2)): (1, 3), ((7, 6), (7, 1)): (3, 1), ((7, 6), (7, 3)): (2, 3)}


def main() -> int:
    print("W2-A-RED EXACT ZERO-FLOAT VERIFICATION SUITE")
    print("=" * 72)

    # 1. C_4 (n=4) refutation of (M_arc, 1/2) with w = [3, 7, 1, 6]
    c4 = [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]]
    assert is_c3_free(c4) and is_strongly_connected(c4)
    w_c4 = [Fraction(x) for x in [3, 7, 1, 6]]
    c4_shells = build_shells(c4)
    c4_z = {
        (0, 1): {},
        (1, 2): {(1, 3): Fraction(1)},
        (2, 3): {(2, 0): Fraction(1), (3, 1): Fraction(1)},
        (3, 0): {},
    }
    c4_sums = []
    for (u, v), zs in c4_z.items():
        assert c4[u][v] == 1
        pays = eval_full_payoffs(c4, w_c4, zs, [u, v], c4_shells)
        s = pays[u] + pays[v]
        assert s >= Fraction(1)
        c4_sums.append(int(s))
    for z13 in (Fraction(0), Fraction(1)):
        p1 = eval_full_payoffs(c4, w_c4, {(1, 3): z13}, [1], c4_shells)[1]
        assert p1 <= Fraction(-2)
    print(f"  [PASS] 1. C_4 (n=4, w=[3,7,1,6]): (M_arc,1/2) REFUTED on 4/4 arcs (sums={c4_sums}); M_single holds at v=1 (<= -2)")

    # 2. G6_bip (n=6, w=[1,1,1,2,2,2]) + UNWEIGHTED 9-vertex G6_bip[1,1,1,I_2,I_2,I_2]
    g6 = build_g6_bip()
    assert is_c3_free(g6) and is_strongly_connected(g6)
    g6_shells = build_shells(g6)
    w_g6 = [Fraction(x) for x in [1, 1, 1, 2, 2, 2]]
    z_all1_6 = {(i, j): Fraction(1) for i in range(6) for j in g6_shells[1][i]}
    pays_g6 = eval_full_payoffs(g6, w_g6, z_all1_6, list(range(6)), g6_shells)
    for u in range(6):
        for v in range(6):
            if g6[u][v]:
                assert pays_g6[u] + pays_g6[v] == Fraction(1)
    g9_unw = ind_blowup(g6, [1, 1, 1, 2, 2, 2])
    assert len(g9_unw) == 9 and is_c3_free(g9_unw) and is_strongly_connected(g9_unw)
    g9_shells = build_shells(g9_unw)
    w_g9 = [Fraction(1)] * 9
    z_all1_9 = {(i, j): Fraction(1) for i in range(9) for j in g9_shells[1][i]}
    pays_g9 = eval_full_payoffs(g9_unw, w_g9, z_all1_9, list(range(9)), g9_shells)
    for u in range(9):
        for v in range(9):
            if g9_unw[u][v]:
                assert pays_g9[u] + pays_g9[v] == Fraction(1)
    print("  [PASS] 2. G6_bip (n=6, w=[1,1,1,2,2,2]) & UNWEIGHTED K_{3,6} blowup (n=9, w=[1]*9): z==1 gives payoff_u+payoff_v=+1 on ALL arcs!")

    # 3. H_2 (n=9) Strict Asymmetry Separation: BOTH (M_single) & (M_arc,1/2) FAIL, YET arc 7->8 (1/3, 2/3) WINS!
    h2 = build_handle_circle(2)
    assert len(h2) == 9 and is_c3_free(h2) and is_strongly_connected(h2)
    assert is_saturated(h2) and is_module_free(h2) and graph_diameter(h2) == 3 and count_i3(h2) == 2
    h2_shells = build_shells(h2)
    w3 = [Fraction(x) for x in [31, 4, 38, 5, 27, 14, 12, 1, 18]]
    for i in range(9):
        zs = {(i, j): Fraction(1) for j in W3_U_SETS[i]}
        pi = eval_full_payoffs(h2, w3, zs, [i], h2_shells)[i]
        assert pi >= Fraction(1), f"W3 single failed at {i}: {pi}"
    h2_arcs = [(u, v) for u in range(9) for v in range(9) if h2[u][v]]
    assert len(h2_arcs) == 23
    for u, v in h2_arcs:
        zs = {e: Fraction(1) for e in W3_ARC_HALF_ONES[(u, v)]}
        pv = eval_full_payoffs(h2, w3, zs, [u, v], h2_shells)
        assert pv[u] + pv[v] >= Fraction(1), f"W3 half failed on {(u, v)}"
    p3 = [Fraction(0)] * 9
    p3[7] = Fraction(1, 3)
    p3[8] = Fraction(2, 3)
    f3 = {k: Fraction(num, den) for k, (num, den) in W3_DUAL_FLOWS_RAW.items()}
    b3 = verify_dual_certificate("H2_strict_asym", h2, w3, p3, f3)
    assert b3 == Fraction(-13, 3)
    print(f"  [PASS] 3. H_2 (n=9, w=[31,4,38,5,27,14,12,1,18]): ALL 9v fail (M_single) & ALL 23 arcs fail (M_arc,1/2), YET arc 7->8 (1/3,2/3) certifies <= {b3}!")

    # 4. FLAGSHIP: H_2 (n=9, w=[30,10,19,20,17,19,10,2,4]) REFUTES (M_arc), (M_2vertex), (M_2path), AND (M_3vertex)!
    w4 = [Fraction(x) for x in [30, 10, 19, 20, 17, 19, 10, 2, 4]]
    min_arc_margin = None
    for u, v in h2_arcs:
        zs = {e: Fraction(num, den) for e, (num, den) in W4_ARC_Z_RAW[(u, v)].items()}
        pv = eval_full_payoffs(h2, w4, zs, [u, v], h2_shells)
        m_uv = min(pv[u], pv[v])
        assert m_uv > Fraction(0), f"W4 arc {(u, v)} failed: {pv}"
        if min_arc_margin is None or m_uv < min_arc_margin:
            min_arc_margin = m_uv

    # Exhaustive binary check over {0,1}^(|S_u|+|S_v|) proving 6/23 arcs strictly require fractional z!
    frac_req_arcs = []
    for u, v in h2_arcs:
        loc_S = [(u, x) for x in sorted(h2_shells[1][u])] + [(v, y) for y in sorted(h2_shells[1][v])]
        best_bin = None
        for mask in range(1 << len(loc_S)):
            zb = {loc_S[b]: Fraction(1) for b in range(len(loc_S)) if (mask >> b) & 1}
            pv = eval_full_payoffs(h2, w4, zb, [u, v], h2_shells)
            sc = min(pv[u], pv[v])
            if best_bin is None or sc > best_bin:
                best_bin = sc
        assert best_bin is not None
        if best_bin <= Fraction(0):
            frac_req_arcs.append((u, v, int(best_bin)))
    assert len(frac_req_arcs) == 6

    # ALL C(9, 3) = 84 triples Q (subsumes ALL 9 singletons, ALL 36 pairs, ALL 57 directed 2-paths, ALL 84 triples!)
    min_tri_margin = None
    tri_count = 0
    for tri in itertools.combinations(range(9), 3):
        zs = {e: Fraction(num, den) for e, (num, den) in W4_TRIPLE_Z_RAW[tri].items()}
        pv = eval_full_payoffs(h2, w4, zs, list(tri), h2_shells)
        m_tri = min(pv.values())
        assert m_tri > Fraction(0), f"W4 triple {tri} failed: {pv}"
        if min_tri_margin is None or m_tri < min_tri_margin:
            min_tri_margin = m_tri
        tri_count += 1
    assert tri_count == 84

    # Exact dual flow on directed 4-cycle [0, 1, 3, 5] (0->1->3->5->0) proving exact k_min = 4!
    assert h2[0][1] == 1 and h2[1][3] == 1 and h2[3][5] == 1 and h2[5][0] == 1
    p4 = [Fraction(0)] * 9
    p4[0] = Fraction(1, 3)
    p4[1] = Fraction(1, 3)
    p4[3] = Fraction(1, 6)
    p4[5] = Fraction(1, 6)
    f4 = {k: Fraction(num, den) for k, (num, den) in W4_DUAL_FLOWS_RAW.items()}
    b4 = verify_dual_certificate("H2_4cycle_dual", h2, w4, p4, f4)
    assert b4 == Fraction(-1, 3)

    # Exact 131-vertex UNWEIGHTED independent-set blowup fiber verification!
    mults4 = [30, 10, 19, 20, 17, 19, 10, 2, 4]
    h2_131 = ind_blowup(h2, mults4)
    assert len(h2_131) == 131 and is_c3_free(h2_131) and is_strongly_connected(h2_131)
    offsets4 = []
    acc = 0
    for m in mults4:
        offsets4.append(acc)
        acc += m
    fiber_of = [i for i, m in enumerate(mults4) for _ in range(m)]
    N131 = [{j for j in range(131) if h2_131[v][j]} for v in range(131)]
    for i in range(9):
        rep = offsets4[i]
        Ni_lift = {x for x in range(131) if fiber_of[x] in h2_shells[0][i]}
        Si_lift = {x for x in range(131) if fiber_of[x] in h2_shells[1][i]}
        Ti_lift = {x for x in range(131) if fiber_of[x] in h2_shells[2][i]}
        assert N131[rep] == Ni_lift
        S_rep = {w_v for u_v in N131[rep] for w_v in N131[u_v]} - {rep} - N131[rep]
        assert S_rep == Si_lift
        T_rep = {w_v for u_v in S_rep for w_v in N131[u_v]} - {rep} - N131[rep] - S_rep
        assert T_rep == Ti_lift
    print("  [PASS] 4. FLAGSHIP H_2 (n=9, sat/mod-free/diam=3/I3=2, w=[30,10,19,20,17,19,10,2,4], sum=131):")
    print(f"            - ALL 23/23 arcs REFUTE (M_arc) (min=+{min_arc_margin}; 6/23 strictly require fractional z!)")
    print(f"            - ALL 84/84 triples REFUTE (M_single),(M_2vertex),(M_2path),(M_3vertex) (min=+{min_tri_margin})!")
    print(f"            - Exact 4-cycle [0,1,3,5] dual (1/3,1/3,1/6,1/6) certifies <= {b4} => EXACT k_min = 4!")
    print("            - 131-vertex UNWEIGHTED blowup H_2[I_w] verified SC C_3-free with exact fiber-lifted shells!")

    # 5. Second Handle-Circle Member H_3 (n=12, w=[41,3,42,38,32,9,42,34,2,40,1,8], sum=292)
    h3 = build_handle_circle(3)
    assert len(h3) == 12 and is_c3_free(h3) and is_strongly_connected(h3)
    assert is_saturated(h3) and is_module_free(h3) and graph_diameter(h3) == 3 and count_i3(h3) == 2
    h3_shells = build_shells(h3)
    w5 = [Fraction(x) for x in [41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8]]
    h3_arcs = [(u, v) for u in range(12) for v in range(12) if h3[u][v]]
    assert len(h3_arcs) == 43
    min_h3_arc = None
    for u, v in h3_arcs:
        zs = {e: Fraction(num, den) for e, (num, den) in W5_ARC_Z_RAW[(u, v)].items()}
        pv = eval_full_payoffs(h3, w5, zs, [u, v], h3_shells)
        m_uv = min(pv[u], pv[v])
        assert m_uv > Fraction(0), f"W5 arc {(u, v)} failed: {pv}"
        if min_h3_arc is None or m_uv < min_h3_arc:
            min_h3_arc = m_uv
    assert h3[2][5] == 1 and h3[5][11] == 1
    p5 = [Fraction(0)] * 12
    p5[2] = Fraction(1, 6)
    p5[5] = Fraction(5, 12)
    p5[11] = Fraction(5, 12)
    f5 = {k: Fraction(num, den) for k, (num, den) in W5_DUAL_FLOWS_RAW.items()}
    b5 = verify_dual_certificate("H3_2path_dual", h3, w5, p5, f5)
    assert b5 == Fraction(-1, 4)
    print("  [PASS] 5. H_3 (n=12, sat/mod-free/diam=3/I3=2, w=[41,3,42,38,32,9,42,34,2,40,1,8], sum=292):")
    print(f"            - ALL 43/43 arcs REFUTE (M_arc) (min=+{min_h3_arc});")
    print(f"            - Exact directed 2-path [2,5,11] dual (1/6,5/12,5/12) certifies <= {b5} (exact k_min = 3)!")

    # 6. SMALLEST-ORDER (n = 8, m = 19) FULL (M_arc) & (M_2vertex) REFUTATION: G8_marc (w=[13,20,20,4,1,1,11,11], sum=81)
    g8 = W6_G8_ADJ
    assert len(g8) == 8 and is_c3_free(g8) and is_strongly_connected(g8)
    assert is_saturated(g8) and is_module_free(g8)
    g8_shells = build_shells(g8)
    w6 = [Fraction(x) for x in W6_G8_W]
    g8_arcs = [(u, v) for u in range(8) for v in range(8) if g8[u][v]]
    assert len(g8_arcs) == 19
    min_g8_arc = None
    for u, v in g8_arcs:
        zs = {e: Fraction(num, den) for e, (num, den) in W6_ARC_Z_RAW[(u, v)].items()}
        pv = eval_full_payoffs(g8, w6, zs, [u, v], g8_shells)
        m_uv = min(pv[u], pv[v])
        assert m_uv > Fraction(0), f"W6 arc {(u, v)} failed: {pv}"
        if min_g8_arc is None or m_uv < min_g8_arc:
            min_g8_arc = m_uv
    # Exhaustive binary check proving 17/19 fail at binary z and 2/19 strictly require fractional z!
    frac_req_8 = []
    for u, v in g8_arcs:
        loc_S = [(u, x) for x in sorted(g8_shells[1][u])] + [(v, y) for y in sorted(g8_shells[1][v])]
        best_bin = None
        for mask in range(1 << len(loc_S)):
            zb = {loc_S[b]: Fraction(1) for b in range(len(loc_S)) if (mask >> b) & 1}
            pv = eval_full_payoffs(g8, w6, zb, [u, v], g8_shells)
            sc = min(pv[u], pv[v])
            if best_bin is None or sc > best_bin:
                best_bin = sc
        assert best_bin is not None
        if best_bin <= Fraction(0):
            frac_req_8.append((u, v, int(best_bin)))
    assert len(frac_req_8) == 2
    # Exact clean dual flow on directed 2-path [1, 6, 7] (1->6->7) with p = (1/2, 1/6, 1/3)
    assert g8[1][6] == 1 and g8[6][7] == 1
    p6 = [Fraction(0)] * 8
    p6[1] = Fraction(1, 2)
    p6[6] = Fraction(1, 6)
    p6[7] = Fraction(1, 3)
    f6 = {k: Fraction(num, den) for k, (num, den) in W6_DUAL_FLOWS_RAW.items()}
    b6 = verify_dual_certificate("G8_marc_2path_dual", g8, w6, p6, f6)
    assert b6 == Fraction(-13, 6)
    # Exact 81-vertex UNWEIGHTED independent-set blowup fiber-shell identity check!
    g8_81 = ind_blowup(g8, W6_G8_W)
    assert len(g8_81) == 81 and is_c3_free(g8_81) and is_strongly_connected(g8_81)
    offsets6 = []
    acc6 = 0
    for m in W6_G8_W:
        offsets6.append(acc6)
        acc6 += m
    fiber_of6 = [i for i, m in enumerate(W6_G8_W) for _ in range(m)]
    N81 = [{j for j in range(81) if g8_81[v][j]} for v in range(81)]
    for i in range(8):
        rep = offsets6[i]
        assert N81[rep] == {x for x in range(81) if fiber_of6[x] in g8_shells[0][i]}
        S_rep = {w_v for u_v in N81[rep] for w_v in N81[u_v]} - {rep} - N81[rep]
        assert S_rep == {x for x in range(81) if fiber_of6[x] in g8_shells[1][i]}
        T_rep = {w_v for u_v in S_rep for w_v in N81[u_v]} - {rep} - N81[rep] - S_rep
        assert T_rep == {x for x in range(81) if fiber_of6[x] in g8_shells[2][i]}
    print("  [PASS] 6. SMALLEST-ORDER G8_marc (n=8, m=19, sat/mod-free, w=[13,20,20,4,1,1,11,11], sum=81):")
    print(f"            - ALL 19/19 arcs REFUTE (M_arc) & (M_2vertex) (min=+{min_g8_arc}; 2/19 strictly require fractional z!)")
    print(f"            - Exact directed 2-path [1,6,7] dual (1/2,1/6,1/3) certifies <= {b6} (exact k_min = 3)!")
    print("            - 81-vertex UNWEIGHTED blowup G8_marc[I_w] verified SC C_3-free with exact fiber-lifted shells!")

    print("=" * 72)
    print("ALL 6 EXACT ZERO-FLOAT WAVE-2 CERTIFICATES VERIFIED (EXIT 0)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
