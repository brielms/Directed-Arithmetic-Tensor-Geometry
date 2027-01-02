#!/usr/bin/env python3
"""W3-M1-BLUE Exploration 1: Theorem 0 Verification, Exact Hall-Flow Dual Polytope
P_univ(A, w), Structured Flow Relaxations, Support Sizes, & Saddle Geometry!

Strictly isolated under cloud_ch_closure/scripts/w3_m1_blue_*.
Run with venv python -B.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Graph Builders (Reflexive adjacency matrices A with A[i, i] == 1)
# ---------------------------------------------------------------------------

def refl(adj_strict: list[list[int]]) -> np.ndarray:
    n = len(adj_strict)
    A = np.array(adj_strict, dtype=int)
    for i in range(n):
        A[i, i] = 1
    return A


def build_obs6() -> np.ndarray:
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    return obs6


def build_circ_tournament(n: int) -> np.ndarray:
    assert n % 2 == 1
    A = np.eye(n, dtype=int)
    half = (n - 1) // 2
    for i in range(n):
        for s in range(1, half + 1):
            A[i, (i + s) % n] = 1
    return A


def build_paley_tournament(p: int) -> np.ndarray:
    qr = {(x * x) % p for x in range(1, p)}
    A = np.eye(p, dtype=int)
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                A[i, j] = 1
    return A


def build_g6_bip() -> np.ndarray:
    g = np.eye(6, dtype=int)
    for h in range(3):
        g[h, 3 + h] = 1
        g[h, 3 + (h + 1) % 3] = 1
        g[3 + (h + 2) % 3, h] = 1
    return g


def build_g8_marc() -> np.ndarray:
    raw = [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 1, 0, 0],
    ]
    return refl(raw)


def build_handle_circle(r: int) -> np.ndarray:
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
    return refl(adj)


def build_circulant_girth_gt_q(q: int, r: int) -> np.ndarray:
    """Circulant C_{q*r + 1}(1, 2, ..., r): girth = q + 1 > q!"""
    n = q * r + 1
    A = np.eye(n, dtype=int)
    for i in range(n):
        for s in range(1, r + 1):
            A[i, (i + s) % n] = 1
    return A


def build_random_tournament(n: int, rng: random.Random) -> np.ndarray:
    A = np.eye(n, dtype=int)
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < 0.5:
                A[i, j] = 1
            else:
                A[j, i] = 1
    return A


def build_random_reflexive(n: int, rng: random.Random, p_arc: float = 0.4, p_dig: float = 0.15) -> np.ndarray:
    A = np.eye(n, dtype=int)
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < p_dig:
                A[i, j] = A[j, i] = 1
            elif r < p_dig + p_arc / 2:
                A[i, j] = 1
            elif r < p_dig + p_arc:
                A[j, i] = 1
    return A


# ---------------------------------------------------------------------------
# Core Universal Coupled CFZ Structures & Hall-Flow LP
# ---------------------------------------------------------------------------

def build_univ_struct(A: np.ndarray):
    """Return E_compat, e_idx, N_non, n_idx, Gamma_edges (list of (k_idx, e_idx, ftype)).
    ftype:
      0 = self-match (a == i and b == k, symmetric non-edge)
      1 = Type-1 (a == i, b != k, A[b, k] == 1)
      2 = Type-2 (b == k, a != i, A[i, a] == 1)
    Note: for (i, k) in N_non, a == i and b == k cannot simultaneously satisfy b != k or a != i,
    so the three types are strictly disjoint!
    """
    n = A.shape[0]
    E = []
    e_idx = {}
    for a in range(n):
        for b in range(n):
            if a != b and A[b, a] == 0:
                e_idx[(a, b)] = len(E)
                E.append((a, b))
    N_non = []
    n_idx = {}
    for i in range(n):
        for k in range(n):
            if A[i, k] == 0:
                n_idx[(i, k)] = len(N_non)
                N_non.append((i, k))
    edges = []  # (nk_i, e_i, ftype)
    Gamma_map = {p: [] for p in N_non}
    for nk_i, (i, k) in enumerate(N_non):
        seen = set()
        # Type 0: self-match if (i, k) in E (symmetric non-edge)
        if (i, k) in e_idx:
            ei = e_idx[(i, k)]
            edges.append((nk_i, ei, 0))
            Gamma_map[(i, k)].append(ei)
            seen.add(ei)
        # Type 1: e = (i, b) in E with b != k and A[b, k] == 1
        for b in range(n):
            if b != k and (i, b) in e_idx and A[b, k] == 1:
                ei = e_idx[(i, b)]
                if ei not in seen:
                    edges.append((nk_i, ei, 1))
                    Gamma_map[(i, k)].append(ei)
                    seen.add(ei)
        # Type 2: e = (a, k) in E with a != i and A[i, a] == 1
        for a in range(n):
            if a != i and (a, k) in e_idx and A[i, a] == 1:
                ei = e_idx[(a, k)]
                if ei not in seen:
                    edges.append((nk_i, ei, 2))
                    Gamma_map[(i, k)].append(ei)
                    seen.add(ei)
    return E, e_idx, N_non, n_idx, edges, Gamma_map


def check_theorem_0():
    """Verify exact identity UnivCFZ(A, z^{(q)}; w) = (1/(q-1)) (M_q w) on girth > q graphs."""
    print("=" * 80)
    print("CHECK 0: THEOREM 0 — Universal Coupled CFZ => Weighted SNC_q & CH(q) (ALL q >= 2)")
    print("=" * 80)
    rng = random.Random(20270301)
    for q in [2, 3, 4, 5, 6]:
        for r in [1, 2]:
            A = build_circulant_girth_gt_q(q, r)
            n = A.shape[0]
            # Also test a random subgraph by deleting some arcs (preserves girth > q!)
            for variant in ["circulant", "subdigraph"]:
                M = A.copy()
                if variant == "subdigraph":
                    for i in range(n):
                        for j in range(n):
                            if i != j and M[i, j] == 1 and rng.random() < 0.25:
                                M[i, j] = 0
                # Compute powers M^0, M^1, ..., M^q (boolean)
                pows = [np.eye(n, dtype=int)]
                for step in range(1, q + 1):
                    pows.append((pows[-1] @ M > 0).astype(int))
                # Verify girth > q <=> M & (M^{q-1})^T == I
                compat_ok = np.array_equal(M & pows[q - 1].T, np.eye(n, dtype=int))
                assert compat_ok, f"Expected girth > {q}!"
                # Shells N_j(i) = pows[j] \ pows[j-1]
                shells = [pows[j] - pows[j - 1] for j in range(1, q + 1)]
                # Exact Fraction weights
                w = [Fraction(rng.randint(1, 20)) for _ in range(n)]
                # Build exact z^{(q)} on E_compat(M)
                E, e_idx, N_non, n_idx, edges, Gamma_map = build_univ_struct(M)
                z = {}
                for (a, b) in E:
                    val = Fraction(0)
                    for j in range(1, q):
                        if shells[j - 1][a, b] == 1:
                            val = Fraction(q - j, q - 1)
                            break
                    z[(a, b)] = val
                # Verify univCFZRow(M, w, z, i) == (1/(q-1)) * ((q-1) w(N_1) - sum_{j=2}^q w(N_j))
                for i in range(n):
                    term1 = sum((w[b] * z[(i, b)] for b in range(n) if (i, b) in e_idx), Fraction(0))
                    term2 = Fraction(0)
                    for k in range(n):
                        if M[i, k] == 0:
                            g = Gamma_map[(i, k)]
                            mx = max((z[E[ei]] for ei in g), default=Fraction(0))
                            term2 += w[k] * mx
                    lhs = term1 - term2
                    wN = [sum((w[u] for u in range(n) if shells[j - 1][i, u] == 1), Fraction(0)) for j in range(1, q + 1)]
                    rhs = Fraction(1, q - 1) * ((q - 1) * wN[0] - sum(wN[1:], Fraction(0)))
                    assert lhs == rhs, f"Mismatch at q={q}, r={r}, {variant}, i={i}: {lhs} != {rhs}"
        print(f"  [EXACT PASS] q={q} (r=1,2, circulant & random subdigraphs): UnivCFZ(z^(q)) == (M_q w)/(q-1) identically!")


def solve_hall_flow(
    A: np.ndarray,
    w: np.ndarray,
    *,
    allowed_types: tuple[int, ...] = (0, 1, 2),
    force_self0: bool = False,
    fixed_p: np.ndarray | None = None,
    support_subset: list[int] | None = None,
    factorize_type2: bool = False,
    eulerian_type2: bool = False,
    objective_mode: str = "min_defect",
):
    """Solve the exact Hall-flow dual LP (or restricted sub-polytope):
    Minimize sum_e u_e  (defect >= 0; feasible with defect == 0 <=> certificate exists!)
    Variables:
      p_0..p_{n-1} >= 0, sum p_i = 1 (or fixed_p)
      f_edge >= 0 for each allowed edge in G_bip
      u_e >= 0 for each e in E_compat (defect)
    Special modes:
      - force_self0: force f_0(i, k) == p_i w_k on every symmetric non-edge (i, k)
      - factorize_type2: replace f_2(i->a; k) by h(i, a) * w_k for h >= 0 on A^circ
      - eulerian_type2: factorize_type2 AND sum_a h(i, a) = sum_a h(a, i) = p_i
      - objective_mode == "max_min_p": minimize -t s.t. p_i >= t and u == 0 (find interior p!)
    """
    n = A.shape[0]
    E, e_idx, N_non, n_idx, edges, Gamma_map = build_univ_struct(A)
    m_E = len(E)
    m_N = len(N_non)

    # Identify strict arcs for factorize_type2
    arcs = [(i, a) for i in range(n) for a in range(n) if i != a and A[i, a] == 1]
    arc_idx = {arc: idx for idx, arc in enumerate(arcs)}

    # Active flow edges (excluding type 2 if factorize_type2)
    act_edges = []
    for (nk_i, ei, ft) in edges:
        if ft not in allowed_types:
            continue
        if factorize_type2 and ft == 2:
            continue
        act_edges.append((nk_i, ei, ft))
    m_F = len(act_edges)
    m_H = len(arcs) if factorize_type2 else 0

    # Variable layout:
    # [0 .. n-1]: p_i
    # [n .. n+m_F-1]: f_idx
    # [n+m_F .. n+m_F+m_H-1]: h_arc (if factorize_type2)
    # [n+m_F+m_H .. n+m_F+m_H+m_E-1]: u_e
    off_p = 0
    off_f = n
    off_h = n + m_F
    off_u = n + m_F + m_H
    nv = off_u + m_E

    # Build sparse A_ub, b_ub and A_eq, b_eq
    ub_rows, ub_cols, ub_vals = [], [], []
    b_ub = []
    row_ub = 0

    # 1. Supply constraints for each (i, k) in N_non:
    #    sum_{e} f(ik, e) + [if factorize_type2: w_k * sum_{a: A[i,a], (a,k) in E} h(i, a)] - p_i w_k <= 0
    nk_to_f = [[] for _ in range(m_N)]
    e_to_f = [[] for _ in range(m_E)]
    self0_f_map = {}
    for fi, (nk_i, ei, ft) in enumerate(act_edges):
        nk_to_f[nk_i].append(fi)
        e_to_f[ei].append(fi)
        if ft == 0:
            self0_f_map[nk_i] = fi

    for nk_i, (i, k) in enumerate(N_non):
        ub_rows.append(row_ub); ub_cols.append(off_p + i); ub_vals.append(-float(w[k]))
        for fi in nk_to_f[nk_i]:
            ub_rows.append(row_ub); ub_cols.append(off_f + fi); ub_vals.append(1.0)
        if factorize_type2:
            for a in range(n):
                if a != i and A[i, a] == 1 and (a, k) in e_idx:
                    ai = arc_idx[(i, a)]
                    ub_rows.append(row_ub); ub_cols.append(off_h + ai); ub_vals.append(float(w[k]))
        b_ub.append(0.0)
        row_ub += 1

    # 2. Demand constraints for each e = (a, b) in E:
    #    p_a w_b - sum f(ik, e) - [if factorize_type2: w_b * sum_{i: A[i,a], A[i,b]==0} h(i, a)] - u_e <= 0
    for ei, (a, b) in enumerate(E):
        ub_rows.append(row_ub); ub_cols.append(off_p + a); ub_vals.append(float(w[b]))
        for fi in e_to_f[ei]:
            ub_rows.append(row_ub); ub_cols.append(off_f + fi); ub_vals.append(-1.0)
        if factorize_type2:
            for i in range(n):
                if i != a and A[i, a] == 1 and A[i, b] == 0:
                    ai = arc_idx[(i, a)]
                    ub_rows.append(row_ub); ub_cols.append(off_h + ai); ub_vals.append(-float(w[b]))
        ub_rows.append(row_ub); ub_cols.append(off_u + ei); ub_vals.append(-1.0)
        b_ub.append(0.0)
        row_ub += 1

    # Equalities
    eq_rows, eq_cols, eq_vals = [], [], []
    b_eq = []
    row_eq = 0

    # sum p_i = 1
    for i in range(n):
        eq_rows.append(row_eq); eq_cols.append(off_p + i); eq_vals.append(1.0)
    b_eq.append(1.0)
    row_eq += 1

    if force_self0:
        for nk_i, fi in self0_f_map.items():
            i, k = N_non[nk_i]
            eq_rows.append(row_eq); eq_cols.append(off_f + fi); eq_vals.append(1.0)
            eq_rows.append(row_eq); eq_cols.append(off_p + i); eq_vals.append(-float(w[k]))
            b_eq.append(0.0)
            row_eq += 1

    if eulerian_type2:
        assert factorize_type2
        for i in range(n):
            # sum_a h(i, a) - p_i = 0
            eq_rows.append(row_eq); eq_cols.append(off_p + i); eq_vals.append(-1.0)
            for a in range(n):
                if (i, a) in arc_idx:
                    eq_rows.append(row_eq); eq_cols.append(off_h + arc_idx[(i, a)]); eq_vals.append(1.0)
            b_eq.append(0.0)
            row_eq += 1
            # sum_u h(u, i) - p_i = 0
            eq_rows.append(row_eq); eq_cols.append(off_p + i); eq_vals.append(-1.0)
            for u in range(n):
                if (u, i) in arc_idx:
                    eq_rows.append(row_eq); eq_cols.append(off_h + arc_idx[(u, i)]); eq_vals.append(1.0)
            b_eq.append(0.0)
            row_eq += 1

    bounds = []
    for i in range(n):
        if fixed_p is not None:
            bounds.append((float(fixed_p[i]), float(fixed_p[i])))
        elif support_subset is not None and i not in support_subset:
            bounds.append((0.0, 0.0))
        else:
            bounds.append((0.0, 1.0))
    bounds.extend([(0.0, None)] * (m_F + m_H))
    if objective_mode == "min_defect":
        bounds.extend([(0.0, None)] * m_E)
        c = np.zeros(nv)
        c[off_u : off_u + m_E] = 1.0
    else:
        raise ValueError(objective_mode)

    A_ub_sp = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(row_ub, nv))
    A_eq_sp = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(row_eq, nv))
    res = linprog(c, A_ub=A_ub_sp, b_ub=np.array(b_ub), A_eq=A_eq_sp, b_eq=np.array(b_eq), bounds=bounds, method="highs")
    if not res.success:
        return None
    x = res.x
    p_sol = x[off_p : off_p + n]
    f_sol = x[off_f : off_f + m_F]
    h_sol = x[off_h : off_h + m_H] if factorize_type2 else None
    u_sol = x[off_u : off_u + m_E]
    return {
        "defect": float(np.sum(u_sol)),
        "p": p_sol,
        "f": f_sol,
        "h": h_sol,
        "act_edges": act_edges,
        "E": E,
        "N_non": N_non,
        "arcs": arcs,
    }


def min_support_size(A: np.ndarray, w: np.ndarray, max_k: int = 4):
    """Find minimum support size k <= max_k of a valid p in P_univ(A, w)."""
    n = A.shape[0]
    for k in range(1, min(max_k, n) + 1):
        for comb in itertools.combinations(range(n), k):
            r = solve_hall_flow(A, w, support_subset=list(comb))
            if r is not None and r["defect"] < 1e-9:
                return k, list(comb), r["p"]
    r_full = solve_hall_flow(A, w)
    if r_full is not None and r_full["defect"] < 1e-9:
        supp = [i for i in range(n) if r_full["p"][i] > 1e-7]
        return len(supp), supp, r_full["p"]
    return -1, [], None


def compute_bipartisan_q(A: np.ndarray) -> np.ndarray:
    """Unweighted Fisher / bipartisan equilibrium q in Delta(V): M q <= 0 where M = A_asym - A_asym^T."""
    n = A.shape[0]
    M = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            if A[i, j] == 1 and A[j, i] == 0:
                M[i, j] = 1.0
                M[j, i] = -1.0
    # Minimize 0 s.t. M q <= 0, sum q = 1, q >= 0
    # Actually find max-entropy/analytic-center-ish or just a feasible q
    res = linprog(
        np.zeros(n),
        A_ub=M,
        b_ub=np.zeros(n),
        A_eq=np.ones((1, n)),
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * n,
        method="highs",
    )
    return res.x if res.success else np.ones(n) / n


def compute_weighted_bipartisan_p(A: np.ndarray, w: np.ndarray) -> np.ndarray:
    """Solve skew-symmetric game S x <= 0 with S_{ij} = w_i w_j (A_asym(i,j) - A_asym(j,i))?
    Wait: S x <= 0 <=> sum_j w_j (1_{i->j} - 1_{j->i}) x_j <= 0!
    Wait: that means with p_j = x_j * w_j / Z, sum_j (1_{i->j} - 1_{j->i}) p_j <= 0 (just unweighted q!).
    What about solving: sum_j (A_asym(i,j) w_j - A_asym(j,i) w_j) ... wait:
    Consider Fisher's weighted tournament game: M_w[i, j] = w_j if i->j else -w_j if j->i.
    Wait: M_w is NOT skew-symmetric, so min_p max_i (M_w^T p)_i = ?
    Notice (M_w^T p)_j = w_j (p(N^-(j)) - p(N^+(j)))! Its sign doesn't depend on w_j!
    Whereas (M_w p)_i = sum_{j in N^+(i)} w_j p_j - sum_{j in N^-(i)} w_j p_j = sum_j (1_{i->j} - 1_{j->i}) (w_j p_j),
    so setting r_j = w_j p_j gives r = q_bip => p_j prop q_bip[j] / w_j!!
    WHOA!! CHECK p_j prop q_bip[j] / w_j!!"""
    q = compute_bipartisan_q(A)
    p = q / np.maximum(w, 1e-12)
    return p / p.sum()


def compute_polytope_extrema(A: np.ndarray, w: np.ndarray):
    """Inspect coordinate ranges [min p_i, max p_i] over P_univ(A, w), plus center p."""
    n = A.shape[0]
    E, e_idx, N_non, n_idx, edges, _ = build_univ_struct(A)
    m_E = len(E)
    m_N = len(N_non)
    m_F = len(edges)
    off_p = 0
    off_f = n
    nv = n + m_F

    ub_rows, ub_cols, ub_vals = [], [], []
    b_ub = []
    row_ub = 0
    nk_to_f = [[] for _ in range(m_N)]
    e_to_f = [[] for _ in range(m_E)]
    for fi, (nk_i, ei, ft) in enumerate(edges):
        nk_to_f[nk_i].append(fi)
        e_to_f[ei].append(fi)
    for nk_i, (i, k) in enumerate(N_non):
        ub_rows.append(row_ub); ub_cols.append(off_p + i); ub_vals.append(-float(w[k]))
        for fi in nk_to_f[nk_i]:
            ub_rows.append(row_ub); ub_cols.append(off_f + fi); ub_vals.append(1.0)
        b_ub.append(0.0); row_ub += 1
    for ei, (a, b) in enumerate(E):
        ub_rows.append(row_ub); ub_cols.append(off_p + a); ub_vals.append(float(w[b]))
        for fi in e_to_f[ei]:
            ub_rows.append(row_ub); ub_cols.append(off_f + fi); ub_vals.append(-1.0)
        b_ub.append(0.0); row_ub += 1

    A_ub_sp = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(row_ub, nv))
    A_eq_sp = csc_matrix(([1.0] * n, ([0] * n, list(range(n)))), shape=(1, nv))
    b_eq = np.array([1.0])
    bounds = [(0.0, 1.0)] * n + [(0.0, None)] * m_F

    ranges = []
    for i in range(n):
        c_min = np.zeros(nv); c_min[i] = 1.0
        r1 = linprog(c_min, A_ub=A_ub_sp, b_ub=np.array(b_ub), A_eq=A_eq_sp, b_eq=b_eq, bounds=bounds, method="highs")
        c_max = np.zeros(nv); c_max[i] = -1.0
        r2 = linprog(c_max, A_ub=A_ub_sp, b_ub=np.array(b_ub), A_eq=A_eq_sp, b_eq=b_eq, bounds=bounds, method="highs")
        if not r1.success or not r2.success:
            return None
        ranges.append((float(r1.x[i]), float(r2.x[i])))
    return ranges


def main():
    t0 = time.time()
    check_theorem_0()

    print("\n" + "=" * 80)
    print("CHECK 1: EXACT HALL-FLOW POLYTOPE & RELAXATION BENCHMARK ON KEY HOSTS")
    print("=" * 80)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    T5 = build_circ_tournament(5)
    P7 = build_paley_tournament(7)
    G6 = build_g6_bip()
    G8 = build_g8_marc()
    H2 = build_handle_circle(2)

    benchmarks = [
        ("obs6 (unif)", obs6, np.ones(6)),
        ("obs6^op (14,9,4,3,11,4)", obs6_op, np.array([14, 9, 4, 3, 11, 4], dtype=float)),
        ("obs6 (14,9,4,3,11,4)", obs6, np.array([14, 9, 4, 3, 11, 4], dtype=float)),
        ("T5 (1,2,3,4,5)", T5, np.array([1, 2, 3, 4, 5], dtype=float)),
        ("T5 (1,10,2,20,3)", T5, np.array([1, 10, 2, 20, 3], dtype=float)),
        ("Paley_7 (1..7)", P7, np.array([1, 2, 3, 4, 5, 6, 7], dtype=float)),
        ("Paley_7 (1,9,2,8,3,7,4)", P7, np.array([1, 9, 2, 8, 3, 7, 4], dtype=float)),
        ("G6_bip (3,3,3,1,1,1)", G6, np.array([3, 3, 3, 1, 1, 1], dtype=float)),
        ("G8_marc (W6)", G8, np.array([13, 20, 20, 4, 1, 1, 11, 11], dtype=float)),
        ("H_2 (flagship)", H2, np.array([30, 10, 19, 20, 17, 19, 10, 2, 4], dtype=float)),
    ]

    for name, A, w in benchmarks:
        w = w / w.sum()
        r_full = solve_hall_flow(A, w)
        r_t1 = solve_hall_flow(A, w, allowed_types=(0, 1))
        r_t2 = solve_hall_flow(A, w, allowed_types=(0, 2))
        r_s0 = solve_hall_flow(A, w, force_self0=True)
        r_f2 = solve_hall_flow(A, w, factorize_type2=True)
        r_eu = solve_hall_flow(A, w, factorize_type2=True, eulerian_type2=True)
        kmin, supp, pmin = min_support_size(A, w, max_k=4)
        q_bip = compute_bipartisan_q(A)
        p_wbip = compute_weighted_bipartisan_p(A, w)
        r_qbip = solve_hall_flow(A, w, fixed_p=q_bip)
        r_pwbip = solve_hall_flow(A, w, fixed_p=p_wbip)
        r_pw = solve_hall_flow(A, w, fixed_p=w)
        p_inv = (1.0 / w) / np.sum(1.0 / w)
        r_pinv = solve_hall_flow(A, w, fixed_p=p_inv)
        print(f"\n[{name}] (n={A.shape[0]})")
        print(
            f"  full={r_full['defect']:.2e} | T1_only={r_t1['defect']:.2e} | T2_only={r_t2['defect']:.2e} | "
            f"self0={r_s0['defect']:.2e} | factT2={r_f2['defect']:.2e} | eulerT2={r_eu['defect']:.2e}"
        )
        print(
            f"  min_supp={kmin} {supp} p={np.round(pmin, 4).tolist() if pmin is not None else None}"
        )
        print(
            f"  fixed_p defects: q_bip={r_qbip['defect']:.2e} | q_bip/w={r_pwbip['defect']:.2e} | "
            f"p=w={r_pw['defect']:.2e} | p=1/w={r_pinv['defect']:.2e}"
        )
        ranges = compute_polytope_extrema(A, w)
        if ranges is not None:
            rstr = ", ".join(f"[{lo:.3f},{hi:.3f}]" for lo, hi in ranges)
            print(f"  P_univ coord ranges: {rstr}")

    print("\n" + "=" * 80)
    print("CHECK 2: RANDOM TOURNAMENTS (60) & RANDOM REFLEXIVE GRAPHS (60), n=4..8")
    print("=" * 80)
    rng = random.Random(20270302)
    for family in ["tournament", "oriented", "digon_rich"]:
        stats = {
            "total": 0,
            "full_fail": 0,
            "t1_fail": 0,
            "t2_fail": 0,
            "factT2_fail": 0,
            "eulerT2_fail": 0,
            "qbip_fail": 0,
            "qwbip_fail": 0,
            "kmin_hist": {},
            "max_kmin": 0,
            "hardest_factT2": None,
        }
        for trial in range(60):
            n = rng.choice([4, 5, 6, 7, 8])
            if family == "tournament":
                A = build_random_tournament(n, rng)
            elif family == "oriented":
                A = build_random_reflexive(n, rng, p_arc=0.6, p_dig=0.0)
            else:
                A = build_random_reflexive(n, rng, p_arc=0.45, p_dig=0.2)
            # Harsh exponential weights!
            sc = rng.choice([0.0, 1.5, 3.0, 5.0])
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()

            r_full = solve_hall_flow(A, w)
            r_t1 = solve_hall_flow(A, w, allowed_types=(0, 1))
            r_t2 = solve_hall_flow(A, w, allowed_types=(0, 2))
            r_f2 = solve_hall_flow(A, w, factorize_type2=True)
            r_eu = solve_hall_flow(A, w, factorize_type2=True, eulerian_type2=True)
            q_bip = compute_bipartisan_q(A)
            p_wbip = compute_weighted_bipartisan_p(A, w)
            r_qb = solve_hall_flow(A, w, fixed_p=q_bip)
            r_qwb = solve_hall_flow(A, w, fixed_p=p_wbip)

            stats["total"] += 1
            if r_full is None or r_full["defect"] > 1e-7:
                stats["full_fail"] += 1
                print(f"  !!! FULL FAIL in {family} n={n} defect={None if r_full is None else r_full['defect']} !!!")
            if r_t1 is None or r_t1["defect"] > 1e-7:
                stats["t1_fail"] += 1
            if r_t2 is None or r_t2["defect"] > 1e-7:
                stats["t2_fail"] += 1
            if r_f2 is None or r_f2["defect"] > 1e-7:
                stats["factT2_fail"] += 1
                if r_f2 is not None and (stats["hardest_factT2"] is None or r_f2["defect"] > stats["hardest_factT2"][0]):
                    stats["hardest_factT2"] = (r_f2["defect"], n, A.tolist(), w.tolist())
            if r_eu is None or r_eu["defect"] > 1e-7:
                stats["eulerT2_fail"] += 1
            if r_qb is None or r_qb["defect"] > 1e-7:
                stats["qbip_fail"] += 1
            if r_qwb is None or r_qwb["defect"] > 1e-7:
                stats["qwbip_fail"] += 1

            if n <= 7:
                km, _, _ = min_support_size(A, w, max_k=3)
                stats["kmin_hist"][km] = stats["kmin_hist"].get(km, 0) + 1
                stats["max_kmin"] = max(stats["max_kmin"], km)

        print(
            f"  [{family:12s}] total={stats['total']} | full_fail={stats['full_fail']} | "
            f"T1_fail={stats['t1_fail']} | T2_fail={stats['t2_fail']} | "
            f"factT2_fail={stats['factT2_fail']} | eulerT2_fail={stats['eulerT2_fail']} | "
            f"qbip_fail={stats['qbip_fail']} | q/w_fail={stats['qwbip_fail']} | kmin(n<=7)={stats['kmin_hist']}"
        )

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
