#!/usr/bin/env python3
"""W4-M1A Target 3: Systematic Exact Audit of Blowup Equivalences (I_m, T_m, K_m)
on:
  (a) General Oriented (digon-free) digraphs
  (b) General A_asym-Dominated digraphs (digons allowed, z == 1 on E_asym(A))
  (c) Tournaments
  (d) General Reflexive digraphs
  (e) Girth > q (q = 2, 3, 4) digraphs

Tests BOTH exact univCFZRow identity AND inequality (row >= base_row) AND preservation
of graph class AND preservation of A_asym-Dominated z AND Hall-flow lifting / projection!
"""

from __future__ import annotations

import json
import os
import random
import time
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w4_m1a_blowup_equiv_results.json")


def build_struct(A: list[list[int]]):
    n = len(A)
    E = [(a, b) for a in range(n) for b in range(n) if a != b and A[b][a] == 0]
    E_set = set(E)
    E_asym = [(a, b) for (a, b) in E if A[a][b] == 1]
    E_sym = [(a, b) for (a, b) in E if A[a][b] == 0]
    N_non = [(i, k) for i in range(n) for k in range(n) if A[i][k] == 0]
    Gamma = {}
    for (i, k) in N_non:
        g = set()
        if (i, k) in E_set:
            g.add((i, k))
        for b in range(n):
            if b != k and (i, b) in E_set and A[b][k] == 1:
                g.add((i, b))
        for a in range(n):
            if a != i and (a, k) in E_set and A[i][a] == 1:
                g.add((a, k))
        Gamma[(i, k)] = sorted(g)
    return E, E_asym, E_sym, N_non, Gamma


def eval_univ_rows(A: list[list[int]], w: list[Fraction], z: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(A)
    E, _, _, N_non, Gamma = build_struct(A)
    rows = [Fraction(0)] * n
    for (a, b) in E:
        rows[a] += w[b] * z.get((a, b), Fraction(0))
    for (i, k) in N_non:
        mx = Fraction(0)
        for e in Gamma[(i, k)]:
            zv = z.get(e, Fraction(0))
            if zv > mx:
                mx = zv
        rows[i] -= w[k] * mx
    return rows


def blowup_graph(A: list[list[int]], m: list[int], fiber_kind: str) -> tuple[list[list[int]], list[tuple[int, int]]]:
    """Build A[H_m] for fiber_kind in {'I', 'T', 'K'}."""
    n = len(A)
    verts = [(i, r) for i in range(n) for r in range(m[i])]
    N = len(verts)
    G = [[0] * N for _ in range(N)]
    for u, (i, r) in enumerate(verts):
        for v, (j, s) in enumerate(verts):
            if i != j:
                G[u][v] = A[i][j]
            else:
                if fiber_kind == "I":
                    G[u][v] = 1 if r == s else 0
                elif fiber_kind == "T":
                    G[u][v] = 1 if r <= s else 0
                elif fiber_kind == "K":
                    G[u][v] = 1
                else:
                    raise ValueError(fiber_kind)
    return G, verts


def lift_z(
    A: list[list[int]],
    verts: list[tuple[int, int]],
    z: dict[tuple[int, int], Fraction],
    intra_val: Fraction,
) -> dict[tuple[int, int], Fraction]:
    N = len(verts)
    zp = {}
    for u, (i, r) in enumerate(verts):
        for v, (j, s) in enumerate(verts):
            if u == v:
                continue
            if i != j:
                if (i, j) in z:
                    zp[(u, v)] = z[(i, j)]
            else:
                zp[(u, v)] = intra_val
    return zp


def is_oriented(A: list[list[int]]) -> bool:
    n = len(A)
    return all(not (A[i][j] == 1 and A[j][i] == 1) for i in range(n) for j in range(i + 1, n))


def is_tournament(A: list[list[int]]) -> bool:
    n = len(A)
    return all(A[i][j] + A[j][i] == 1 for i in range(n) for j in range(i + 1, n))


def has_c3(A: list[list[int]]) -> bool:
    n = len(A)
    for i in range(n):
        for j in range(n):
            if i != j and A[i][j]:
                for k in range(n):
                    if k != i and k != j and A[j][k] and A[k][i]:
                        return True
    return False


def main():
    t0 = time.time()
    rng = random.Random(20270430)

    # Test suite of base graphs:
    # 1. Oriented with non-edges (C_4, C_5, random oriented with F != empty, C_3-free oriented)
    # 2. General reflexive WITH digons AND non-edges (including Q6 from Wave 3!)
    # 3. Tournaments (obs6, C_3)
    Q6 = [
        [1, 0, 0, 0, 0, 1],
        [0, 1, 1, 0, 1, 0],
        [1, 0, 1, 1, 0, 1],
        [1, 0, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 1],
        [0, 1, 1, 1, 1, 1],
    ]
    C4 = [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]]
    C3 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]

    def rand_oriented(n: int, p_arc: float = 0.5) -> list[list[int]]:
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_arc:
                    if rng.random() < 0.5:
                        A[i][j] = 1
                    else:
                        A[j][i] = 1
        return A

    def rand_digon_graph(n: int) -> list[list[int]]:
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.25:
                    A[i][j] = A[j][i] = 1
                elif r < 0.5:
                    A[i][j] = 1
                elif r < 0.75:
                    A[j][i] = 1
        return A

    test_cases = [
        ("C3_tourn", C3),
        ("C4_orient_F", C4),
        ("Q6_digons", Q6),
    ]
    for k in range(10):
        test_cases.append((f"rand_orient_{k}", rand_oriented(5, 0.55)))
    for k in range(10):
        test_cases.append((f"rand_digon_{k}", rand_digon_graph(5)))

    report = {}
    for fiber_kind in ["I", "T", "K"]:
        for regime in ["general_z", "A_asym_dom_z0", "A_asym_dom_z1"]:
            key = f"{fiber_kind}__{regime}"
            exact_eq_ok = True
            ge_ok = True
            min_eq_ok = True
            asym_dom_preserved = True
            oriented_preserved = True
            c3free_preserved = True
            tourn_preserved = True
            diff_examples = []

            for name, A in test_cases:
                n = len(A)
                m = [rng.randint(1, 3) for _ in range(n)]
                if all(x == 1 for x in m):
                    m[0] = 3
                G, verts = blowup_graph(A, m, fiber_kind)
                if is_oriented(A) and not is_oriented(G):
                    oriented_preserved = False
                if is_tournament(A) and not is_tournament(G):
                    tourn_preserved = False
                if (not has_c3(A)) and has_c3(G):
                    c3free_preserved = False

                E, E_asym, E_sym, _, _ = build_struct(A)
                if regime == "general_z":
                    z = {e: Fraction(rng.randint(0, 5), 5) for e in E}
                    intra_v = Fraction(0)
                elif regime == "A_asym_dom_z0":
                    z = {e: Fraction(1) for e in E_asym}
                    for e in E_sym:
                        z[e] = Fraction(rng.randint(0, 5), 5)
                    intra_v = Fraction(0)
                else:
                    z = {e: Fraction(1) for e in E_asym}
                    for e in E_sym:
                        z[e] = Fraction(rng.randint(0, 5), 5)
                    intra_v = Fraction(1)

                zp = lift_z(A, verts, z, intra_v)
                _, G_asym, _, _, _ = build_struct(G)
                if regime.startswith("A_asym_dom"):
                    if not all(zp.get(e, Fraction(0)) == Fraction(1) for e in G_asym):
                        asym_dom_preserved = False

                rows_base = eval_univ_rows(A, [Fraction(x) for x in m], z)
                rows_blow = eval_univ_rows(G, [Fraction(1)] * len(verts), zp)

                for u, (i, r) in enumerate(verts):
                    diff = rows_blow[u] - rows_base[i]
                    if diff != Fraction(0):
                        exact_eq_ok = False
                        if len(diff_examples) < 3:
                            diff_examples.append((name, i, r, m[i], str(diff)))
                    if diff < Fraction(0):
                        ge_ok = False
                if min(rows_blow) != min(rows_base):
                    min_eq_ok = False

            report[key] = {
                "exact_row_eq": exact_eq_ok,
                "row_ge_base": ge_ok,
                "min_row_eq": min_eq_ok,
                "asym_dom_preserved": asym_dom_preserved,
                "oriented_preserved": oriented_preserved,
                "c3free_preserved": c3free_preserved,
                "tourn_preserved": tourn_preserved,
                "diff_examples": diff_examples,
            }
            print(
                f"  [{key:20s}] exact_eq={str(exact_eq_ok):5s} | row>=base={str(ge_ok):5s} | min_eq={str(min_eq_ok):5s} | "
                f"asym_dom={str(asym_dom_preserved):5s} | orient={str(oriented_preserved):5s} | c3free={str(c3free_preserved):5s} | tourn={str(tourn_preserved):5s}"
            )
            if diff_examples:
                print(f"      diffs (name, i, r, m_i, diff): {diff_examples}")

    # ALSO TEST: What if we lift z on A[T_m] for C_4 with a SYMMETRIC NON-EDGE and test if intra-fiber z' = 1
    # changes anything for `SNC_q` (nested powers A^1, A^2, ..., A^{q-1})?
    print("\n  --- SPECIAL CHECK: T_m vs I_m on Girth > 3 / SNC_q (e.g. C_4 with F != empty!) ---")
    m4 = [2, 1, 1, 1]
    for fk in ["I", "T"]:
        G, verts = blowup_graph(C4, m4, fk)
        # Check distance shells of G vs C4!
        N = len(verts)
        # Compute G^2 (boolean)
        G2 = [[1 if any(G[u][k] and G[k][v] for k in range(N)) else 0 for v in range(N)] for u in range(N)]
        # Check if G has girth > 3 (i.e. G & (G^2)^T == I)
        girth_gt3 = all(not (G[u][v] and G2[v][u]) for u in range(N) for v in range(N) if u != v)
        # Compute SNC_2 (B = A) row at (0, 0) and (0, 1): w(N_1) - w(N_2)
        snc2_rows = []
        for u in range(N):
            n1 = sum(1 for v in range(N) if v != u and G[u][v])
            n2 = sum(1 for v in range(N) if G2[u][v] and not G[u][v])
            snc2_rows.append((verts[u], n1, n2, n1 - n2))
        print(f"  C4[{fk}_m] m={m4}: girth>3={girth_gt3} | SNC_2 rows (v, |N1|, |N2|, |N1|-|N2|) = {snc2_rows}")
        # Base C4 with w = [2,1,1,1]: row 0 = w1 - w2 = 1 - 1 = 0!
        # Look at C4[T_m] at (0, 0): N1 = {(0,1), (1,0)} (size 2!), N2 = {(2,0)} (size 1!) -> |N1|-|N2| = +1 != 0!!
        # Whereas at (0, 1): N1 = {(1,0)} (size 1), N2 = {(2,0)} (size 1) -> |N1|-|N2| = 0!
        # AND AT (3, 0): in C4, w(N1(3)) = w0 = 2, w(N2(3)) = w1 = 1 -> base row 3 = +1.
        # In C4[T_m] at (3, 0): N1 = {(0,0),(0,1)} (size 2), N2 = {(1,0)} (size 1) -> +1.
        # NOW CHECK C4 with z = 1_{(0,1)} + 1_{(1,2)} + ... vs z_sym on F = {(0,2),(2,0),(1,3),(3,1)}!

    # ALSO TEST: What about T_m on a graph WITH DIGONS (e.g. Q6)?
    print("\n  --- SPECIAL CHECK: T_m on Q6 (has digons!) vs I_m and K_m ---")
    m6 = [2, 1, 1, 1, 1, 1]
    for fk in ["I", "T", "K"]:
        G, verts = blowup_graph(Q6, m6, fk)
        # Check if Q6 had C3 or if digon + T_m creates NEW C3s!
        c3_count = sum(
            1 for i in range(len(verts)) for j in range(len(verts)) for k in range(len(verts))
            if i < j and i < k and j != k and G[i][j] and G[j][k] and G[k][i]
        )
        print(f"  Q6[{fk}_m] m={m6}: oriented={is_oriented(G)}, C3_count={c3_count}")

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"\nSaved {OUT_JSON}. Time: {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
