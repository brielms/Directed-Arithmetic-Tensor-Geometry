#!/usr/bin/env python3
"""M2-BLUE:
Part 1: Test Coupled Compatible Pairs (Mechanism 3 & Mechanism 1 Black-Box Obstruction!):
  Does exists i, CFZ_i(A, B0; w) + CFZ_i(A, B1; w) <= 0 hold for:
    - Regime A: arbitrary compatible (A, B0) and (A, B1) (same A)
    - Regime B: nested B0 <= B1 with A cap B1^T = Delta
    - Regime C: nested A <= B0 <= B1 with A cap B1^T = Delta (NO B1 <= A^2, NO C_3-free!)
    - Regime C2: nested A <= B0 <= B1 with A C_3-free and A cap B1^T = Delta (NO B1 <= A^2!)
    - Regime D: nested A <= B0 <= B1 <= A^2 (Statement M!)
Part 2: Exact CP-SAT test of Mechanism 1 (unprojected compatible lift on C4 x L and C5 x L)!
"""

from __future__ import annotations

import math
import random
import time

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog

from mission2_adaptive_b import is_c3_free


def cfz_matrix(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Return n x n matrix M such that (M w)_i = w(A(i)) + w(B(i)) - w((AB U BA)(i)) - w_i.
    Assumes A, B are 0/1 reflexive matrices.
    """
    n = A.shape[0]
    AB = ((A @ B) > 0).astype(int)
    BA = ((B @ A) > 0).astype(int)
    C = np.maximum(AB, BA)
    M = A.astype(float) + B.astype(float) - C.astype(float) - np.eye(n)
    return M


def check_positive_w(M: np.ndarray) -> tuple[float, np.ndarray | None]:
    """Solve max_{w >= 1e-5, sum w = 1} min_i (M w)_i."""
    n = M.shape[0]
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_ub = np.zeros((n, 1 + n))
    A_ub[:, 0] = 1.0
    A_ub[:, 1:] = -M
    A_eq = np.zeros((1, 1 + n))
    A_eq[0, 1:] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=[(None, None)] + [(1e-5, 1.0)] * n, method="highs")
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1:]


def check_compat(A: np.ndarray, B: np.ndarray) -> bool:
    n = A.shape[0]
    for i in range(n):
        if A[i, i] != 1 or B[i, i] != 1:
            return False
        for j in range(n):
            if i != j and A[i, j] and B[j, i]:
                return False
    return True


def random_regime(regime: str, n: int, rng: random.Random):
    """Generate random reflexive compatible triple (A, B0, B1) in specified regime."""
    I = np.eye(n, dtype=int)
    if regime in ("A", "B", "C"):
        # Random oriented graph A (no digons)
        A = I.copy()
        pA = rng.uniform(0.15, 0.85)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < pA / 2:
                    A[i, j] = 1
                elif r < pA:
                    A[j, i] = 1
        # Allowed edges for B compatible with A: (i, j) such that A[j, i] == 0
        allowed = [(i, j) for i in range(n) for j in range(n) if i != j and A[j, i] == 0]
        if regime == "A":
            B0 = I.copy()
            B1 = I.copy()
            p0 = rng.uniform(0.1, 0.9)
            p1 = rng.uniform(0.1, 0.9)
            for i, j in allowed:
                if rng.random() < p0:
                    B0[i, j] = 1
                if rng.random() < p1:
                    B1[i, j] = 1
        elif regime == "B":
            B0 = I.copy()
            B1 = I.copy()
            p0 = rng.uniform(0.1, 0.7)
            p1 = rng.uniform(0.2, 1.0)
            for i, j in allowed:
                if rng.random() < p1:
                    B1[i, j] = 1
                    if rng.random() < p0:
                        B0[i, j] = 1
        elif regime == "C":
            # A <= B0 <= B1, compatible with A (automatic for A since A is oriented!)
            B0 = A.copy()
            B1 = A.copy()
            extra = [(i, j) for i, j in allowed if A[i, j] == 0]
            p0 = rng.uniform(0.0, 0.7)
            p1 = rng.uniform(0.2, 1.0)
            for i, j in extra:
                if rng.random() < p1:
                    B1[i, j] = 1
                    if rng.random() < p0:
                        B0[i, j] = 1
        return A, B0, B1
    elif regime == "C2":
        # A is C_3-free! A <= B0 <= B1, A cap B1^T = Delta (NO B1 <= A^2!)
        adj = [[0] * n for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        rng.shuffle(pairs)
        pA = rng.uniform(0.4, 1.0)
        for u, v in pairs:
            if rng.random() > pA:
                continue
            if adj[v][u]:
                continue
            if any(adj[v][w] and adj[w][u] for w in range(n)):
                continue
            adj[u][v] = 1
        A = np.array(adj, dtype=int) + I
        allowed = [(i, j) for i in range(n) for j in range(n) if i != j and A[j, i] == 0 and A[i, j] == 0]
        B0 = A.copy()
        B1 = A.copy()
        p0 = rng.uniform(0.0, 0.6)
        p1 = rng.uniform(0.3, 1.0)
        for i, j in allowed:
            if rng.random() < p1:
                B1[i, j] = 1
                if rng.random() < p0:
                    B0[i, j] = 1
        return A, B0, B1
    raise ValueError(regime)


def test_coupled_regimes():
    rng = random.Random(20270111)
    print("=" * 82, flush=True)
    print("PART 1: COUPLED COMPATIBLE PAIRS TEST — DOES CFZ(A,B0) + CFZ(A,B1) <= 0 HOLD?", flush=True)
    print("=" * 82, flush=True)
    for regime, desc in [
        ("A", "General compatible (A,B0), (A,B1) [same A]"),
        ("B", "Nested B0 <= B1, A cap B1^T = Delta"),
        ("C", "Nested A <= B0 <= B1, A cap B1^T = Delta (NO C3-free, NO B1<=A^2)"),
        ("C2", "C_3-free A <= B0 <= B1, A cap B1^T = Delta (NO B1<=A^2)"),
    ]:
        hits = 0
        best_val = -1e9
        best_ex = None
        for trial in range(1500):
            n = rng.choice([4, 5, 6, 7, 8])
            A, B0, B1 = random_regime(regime, n, rng)
            assert check_compat(A, B0) and check_compat(A, B1)
            M0 = cfz_matrix(A, B0)
            M1 = cfz_matrix(A, B1)
            # Check equal average 0.5 M0 + 0.5 M1 AND random convex combination!
            alpha = 0.5 if trial % 2 == 0 else rng.uniform(0.1, 0.9)
            M = alpha * M0 + (1.0 - alpha) * M1
            val, w = check_positive_w(M)
            if val > best_val:
                best_val = val
                best_ex = (n, alpha, val, A, B0, B1, w, M0, M1)
            if val > 1e-6:
                hits += 1
        print(f"\nRegime {regime} ({desc}):", flush=True)
        print(f"  Hits (>0) = {hits} / 1500 | max val = {best_val:+.6f}", flush=True)
        if best_val > 1e-6:
            n, alpha, val, A, B0, B1, w, M0, M1 = best_ex
            # Check individual CFZ values for sanity!
            v0, _ = check_positive_w(M0)
            v1, _ = check_positive_w(M1)
            print(f"  COUNTEREXAMPLE FOUND! n={n}, alpha={alpha:.3f}, val={val:+.6f} (indiv max CFZ: M0={v0:+.4f}, M1={v1:+.4f})", flush=True)
            print(f"    w = {np.round(w, 4)}", flush=True)
            print(f"    A =\n{A}", flush=True)
            print(f"    B0 =\n{B0}", flush=True)
            print(f"    B1 =\n{B1}", flush=True)
            print(f"    M0@w = {np.round(M0 @ w, 4)}", flush=True)
            print(f"    M1@w = {np.round(M1 @ w, 4)}", flush=True)
            print(f"    (aM0+(1-a)M1)@w = {np.round((alpha*M0+(1-alpha)*M1) @ w, 4)}", flush=True)


def test_cpsat_unprojected_lift(base_n: int, M_layers: int):
    """Exact CP-SAT test: Does there exist ANY compatible reflexive pair (At, Bt) on Z_{base_n} x {0..M-1}
    (ZERO projection assumptions! Arbitrary edges between ANY fibers!) with uniform weights 1/M
    such that for EVERY (i, l) in Z_{base_n} x {0..M-1}, there exists gamma_{i,l} > 0 with:
       CFZ_{(i,l)}(At, Bt, w) >= gamma_{i,l} * (w_{i+1} - 0.5 w_{i+2} - 0.5 w_{i+3})  for ALL w >= 0 ?!
    Note: for uniform layer weights (each vertex has weight w_i / M), the coefficient of w_j in CFZ_{(i,l)} is
       c_{(i,l), j} = (1/M) * [ sum_{l'} At[(i,l),(j,l')] + sum_{l'} Bt[(i,l),(j,l')] - sum_{l'} Ct[(i,l),(j,l')] - delta_{i,j} ].
    So in integer units (scaled by M):
       - For j = i+1: C_num(i,l, i+1) >= 1 (since gamma_{i,l} > 0, and C_num is integer -> >= 1!)
       - For j = i+2: 2 * C_num(i,l, i+2) >= - C_num(i,l, i+1)
       - For j = i+3: 2 * C_num(i,l, i+3) >= - C_num(i,l, i+1)
       - For all other j (including j = i, and j = i+4 for C5): C_num(i,l, j) >= 0!
    """
    V = base_n * M_layers
    def vid(i, l):
        return i * M_layers + l

    model = cp_model.CpModel()
    A = [[model.NewBoolVar(f"A_{u}_{v}") for v in range(V)] for u in range(V)]
    B = [[model.NewBoolVar(f"B_{u}_{v}") for v in range(V)] for u in range(V)]
    C = [[model.NewBoolVar(f"C_{u}_{v}") for v in range(V)] for u in range(V)]

    # Reflexive + compatible
    for u in range(V):
        model.Add(A[u][u] == 1)
        model.Add(B[u][u] == 1)
        for v in range(V):
            if u != v:
                model.Add(A[u][v] + B[v][u] <= 1)

    # C = AB U BA:
    # For each u, v, k: C[u][v] >= A[u][k] & B[k][v], and C[u][v] >= B[u][k] & A[k][v]
    # Also C[u][v] <= sum_k (ab[u,k,v] + ba[u,k,v]) so solver cannot bloat C unnecessarily
    # Wait: making C LARGER only HURTS our lower bound on CFZ = A + B - C - I!
    # So we ONLY need the lower-bound constraints C[u][v] >= A[u][k] + B[k][v] - 1 and C[u][v] >= B[u][k] + A[k][v] - 1!
    # (If feasible with C >= AB U BA, then it is also feasible with C == AB U BA!)
    for u in range(V):
        for v in range(V):
            for k in range(V):
                model.Add(C[u][v] >= A[u][k] + B[k][v] - 1)
                model.Add(C[u][v] >= B[u][k] + A[k][v] - 1)

    # Fiberwise inequalities!
    for i in range(base_n):
        for l in range(M_layers):
            u = vid(i, l)
            # Compute integer coefficient C_num(u, j) for each j in 0..base_n-1
            c_j = []
            for j in range(base_n):
                expr = sum(A[u][vid(j, l2)] + B[u][vid(j, l2)] - C[u][vid(j, l2)] for l2 in range(M_layers))
                if j == i:
                    expr = expr - 1
                c_j.append(expr)
            j1 = (i + 1) % base_n
            j2 = (i + 2) % base_n
            j3 = (i + 3) % base_n
            model.Add(c_j[j1] >= 1)
            model.Add(2 * c_j[j2] >= -c_j[j1])
            model.Add(2 * c_j[j3] >= -c_j[j1])
            for j in range(base_n):
                if j not in (j1, j2, j3):
                    model.Add(c_j[j] >= 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 15.0
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    status_name = solver.StatusName(status)
    print(f"  CP-SAT unprojected lift C_{base_n} x L (|L|={M_layers}, |V|={V}): {status_name} ({solver.WallTime():.2f}s)", flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print("    UNEXPECTED SOLUTION FOUND!! Inspecting...", flush=True)
        for u in range(V):
            i, l = divmod(u, M_layers)
            a_set = [(v // M_layers, v % M_layers) for v in range(V) if solver.Value(A[u][v])]
            b_set = [(v // M_layers, v % M_layers) for v in range(V) if solver.Value(B[u][v])]
            print(f"      ({i},{l}): A={a_set} | B={b_set}", flush=True)


def main():
    test_coupled_regimes()
    print("\n" + "=" * 82, flush=True)
    print("PART 2: CP-SAT EXACT SEARCH FOR UNPROJECTED FIBERWISE LIFT ON C4 x L AND C5 x L", flush=True)
    print("=" * 82, flush=True)
    test_cpsat_unprojected_lift(4, 2)
    test_cpsat_unprojected_lift(4, 3)
    test_cpsat_unprojected_lift(5, 2)


if __name__ == "__main__":
    main()
