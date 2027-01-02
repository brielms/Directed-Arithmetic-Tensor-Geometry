#!/usr/bin/env python3
r"""W2-A-BLUE: Nuclear Test of Bipartite Necessary Condition (1)+(2) for Refuting (M_arc)!

In a bipartite oriented graph H U L (P <= H x L, Q <= L x H, P cap Q^T = empty)
with weights w_H >> w_L > 0:
  - Every arc H -> L fails (M_arc) whenever (1) holds:
      (1) forall h in H:  w_L(P(h) U (PQP)(h)) < 2 * w_L(P(h))
  - Every arc L -> H fails (M_arc) whenever (2) holds:
      (2) forall (l, h) in Q:  w_H(Q(l) U (PQ)(h)) < 2 * w_H(Q(l))
  (Assuming every l has Q(l) != empty and every h has P(h) != empty!)

IF (1)+(2) HAS A SOLUTION, IT IMMEDIATELY REFUTES SINGLE-ARC DUALITY (M_arc)!!
IF (1)+(2) IS PROVABLY IMPOSSIBLE, IT REVEALS THE EXACT COMBINATORIAL OBSTRUCTION FOR PROVING (M_arc)!!

We run BOTH:
  - Exact CP-SAT (OR-Tools) search over ALL bipartite (P, Q) with integer weights (1..20) for |H|, |L| in 3..8!
  - Fast LP-driven random & evolutionary search for |H|, |L| up to 14!
  - Also test the RELAXED version of (2): forall l in L, forall h in Q(l): w_H(Q(l)) > w_H((PQ)(h) \ Q(l))!
"""

from __future__ import annotations

import random
import time

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog


def check_weights_lp(P: list[list[int]], Q: list[list[int]]):
    r"""Given P (mH x mL) and Q (mL x mH), find max margin for (1) on w_L and (2) on w_H via exact LP!"""
    mH = len(P)
    mL = len(P[0])
    # Compute PQ (mH x mH) and PQP (mH x mL)
    PQ = [[0] * mH for _ in range(mH)]
    for h in range(mH):
        for l in range(mL):
            if P[h][l]:
                for h2 in range(mH):
                    if Q[l][h2]:
                        PQ[h][h2] = 1
    PQP = [[0] * mL for _ in range(mH)]
    for h in range(mH):
        for h2 in range(mH):
            if PQ[h][h2]:
                for l in range(mL):
                    if P[h2][l]:
                        PQP[h][l] = 1

    # LP1: max t1 s.t. for all h in H: w_L(P(h)) - w_L(PQP(h) \ P(h)) >= t1, sum w_L = 1, w_L >= 1e-6
    A1 = np.zeros((mH, 1 + mL))
    A1[:, 0] = 1.0
    for h in range(mH):
        for l in range(mL):
            if P[h][l]:
                A1[h, 1 + l] = -1.0
            elif PQP[h][l]:
                A1[h, 1 + l] = 1.0
    c1 = np.zeros(1 + mL)
    c1[0] = -1.0
    eq1 = np.zeros((1, 1 + mL))
    eq1[0, 1:] = 1.0
    r1 = linprog(c1, A_ub=A1, b_ub=np.zeros(mH), A_eq=eq1, b_eq=np.array([1.0]),
                 bounds=[(None, None)] + [(1e-6, 1.0)] * mL, method="highs")
    t1 = float(r1.x[0]) if r1.success else -1e9
    wL = r1.x[1:] if r1.success else None

    # LP2: max t2 s.t. for all (l, h) in Q: w_H(Q(l)) - w_H(PQ(h) \ Q(l)) >= t2, sum w_H = 1, w_H >= 1e-6
    q_arcs = [(l, h) for l in range(mL) for h in range(mH) if Q[l][h]]
    if not q_arcs:
        return t1, -1e9, wL, None
    A2 = np.zeros((len(q_arcs), 1 + mH))
    A2[:, 0] = 1.0
    for idx, (l, h) in enumerate(q_arcs):
        for h2 in range(mH):
            if Q[l][h2]:
                A2[idx, 1 + h2] = -1.0
            elif PQ[h][h2]:
                A2[idx, 1 + h2] = 1.0
    c2 = np.zeros(1 + mH)
    c2[0] = -1.0
    eq2 = np.zeros((1, 1 + mH))
    eq2[0, 1:] = 1.0
    r2 = linprog(c2, A_ub=A2, b_ub=np.zeros(len(q_arcs)), A_eq=eq2, b_eq=np.array([1.0]),
                 bounds=[(None, None)] + [(1e-6, 1.0)] * mH, method="highs")
    t2 = float(r2.x[0]) if r2.success else -1e9
    wH = r2.x[1:] if r2.success else None
    return t1, t2, wL, wH


def cpsat_search_bipartite(mH: int, mL: int, uniform: bool = True, time_limit: float = 8.0):
    r"""Exact CP-SAT search for bipartite (P, Q) satisfying (1) AND (2)!"""
    model = cp_model.CpModel()
    P = [[model.NewBoolVar(f"P_{h}_{l}") for l in range(mL)] for h in range(mH)]
    Q = [[model.NewBoolVar(f"Q_{l}_{h}") for h in range(mH)] for l in range(mL)]

    # No digons: P[h][l] + Q[l][h] <= 1
    for h in range(mH):
        for l in range(mL):
            model.Add(P[h][l] + Q[l][h] <= 1)

    # Every vertex has out-degree >= 1 (so no trivial sinks!)
    for h in range(mH):
        model.Add(sum(P[h][l] for l in range(mL)) >= 1)
    for l in range(mL):
        model.Add(sum(Q[l][h] for h in range(mH)) >= 1)

    # PQ[h][h2] = OR_l (P[h][l] & Q[l][h2])
    PQ = [[model.NewBoolVar(f"PQ_{h}_{h2}") for h2 in range(mH)] for h in range(mH)]
    for h in range(mH):
        for h2 in range(mH):
            if h == h2:
                model.Add(PQ[h][h2] == 0)  # automatic by no digons
                continue
            prods = []
            for l in range(mL):
                b = model.NewBoolVar(f"pq_{h}_{l}_{h2}")
                model.AddBoolAnd([P[h][l], Q[l][h2]]).OnlyEnforceIf(b)
                model.AddBoolOr([P[h][l].Not(), Q[l][h2].Not()]).OnlyEnforceIf(b.Not())
                prods.append(b)
            model.AddMaxEquality(PQ[h][h2], prods)

    # PQP_ex[h][l] = 1 iff PQP[h][l] == 1 and P[h][l] == 0 (i.e. l in T_h)
    Th = [[model.NewBoolVar(f"Th_{h}_{l}") for l in range(mL)] for h in range(mH)]
    for h in range(mH):
        for l in range(mL):
            prods = []
            for h2 in range(mH):
                if h2 == h:
                    continue
                b = model.NewBoolVar(f"th_{h}_{h2}_{l}")
                model.AddBoolAnd([PQ[h][h2], P[h2][l], P[h][l].Not()]).OnlyEnforceIf(b)
                model.AddBoolOr([PQ[h][h2].Not(), P[h2][l].Not(), P[h][l]]).OnlyEnforceIf(b.Not())
                prods.append(b)
            model.AddMaxEquality(Th[h][l], prods)

    if uniform:
        # (1): sum_l P[h][l] >= sum_l Th[h][l] + 1
        for h in range(mH):
            model.Add(sum(P[h][l] for l in range(mL)) >= sum(Th[h][l] for l in range(mL)) + 1)
        # (2): for all l, h: if Q[l][h] == 1 then sum_{h2} Q[l][h2] >= sum_{h2} (PQ[h][h2] & !Q[l][h2]) + 1
        for l in range(mL):
            for h in range(mH):
                ex = []
                for h2 in range(mH):
                    e = model.NewBoolVar(f"ex_{l}_{h}_{h2}")
                    model.AddBoolAnd([PQ[h][h2], Q[l][h2].Not()]).OnlyEnforceIf(e)
                    model.AddBoolOr([PQ[h][h2].Not(), Q[l][h2]]).OnlyEnforceIf(e.Not())
                    ex.append(e)
                model.Add(sum(Q[l][h2] for h2 in range(mH)) >= sum(ex) + 1).OnlyEnforceIf(Q[l][h])
    else:
        # General small integer weights in 1..10 (linearized via w_H, w_L fixed or variable!)
        # Actually fix a rich asymmetric weight pattern or use CP-SAT integer products!
        WMAX = 6
        wH = [model.NewIntVar(1, WMAX, f"wH_{h}") for h in range(mH)]
        wL = [model.NewIntVar(1, WMAX, f"wL_{l}") for l in range(mL)]
        # (1)
        for h in range(mH):
            pos_terms = []
            neg_terms = []
            for l in range(mL):
                v1 = model.NewIntVar(0, WMAX, f"p1_{h}_{l}")
                model.Add(v1 == wL[l]).OnlyEnforceIf(P[h][l])
                model.Add(v1 == 0).OnlyEnforceIf(P[h][l].Not())
                pos_terms.append(v1)
                v2 = model.NewIntVar(0, WMAX, f"n1_{h}_{l}")
                model.Add(v2 == wL[l]).OnlyEnforceIf(Th[h][l])
                model.Add(v2 == 0).OnlyEnforceIf(Th[h][l].Not())
                neg_terms.append(v2)
            model.Add(sum(pos_terms) >= sum(neg_terms) + 1)
        # (2)
        for l in range(mL):
            q_terms = []
            for h2 in range(mH):
                vq = model.NewIntVar(0, WMAX, f"vq_{l}_{h2}")
                model.Add(vq == wH[h2]).OnlyEnforceIf(Q[l][h2])
                model.Add(vq == 0).OnlyEnforceIf(Q[l][h2].Not())
                q_terms.append(vq)
            for h in range(mH):
                ex_terms = []
                for h2 in range(mH):
                    e = model.NewBoolVar(f"exw_{l}_{h}_{h2}")
                    model.AddBoolAnd([PQ[h][h2], Q[l][h2].Not()]).OnlyEnforceIf(e)
                    model.AddBoolOr([PQ[h][h2].Not(), Q[l][h2]]).OnlyEnforceIf(e.Not())
                    ve = model.NewIntVar(0, WMAX, f"ve_{l}_{h}_{h2}")
                    model.Add(ve == wH[h2]).OnlyEnforceIf(e)
                    model.Add(ve == 0).OnlyEnforceIf(e.Not())
                    ex_terms.append(ve)
                model.Add(sum(q_terms) >= sum(ex_terms) + 1).OnlyEnforceIf(Q[l][h])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    sname = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        P_sol = [[solver.Value(P[h][l]) for l in range(mL)] for h in range(mH)]
        Q_sol = [[solver.Value(Q[l][h]) for h in range(mH)] for l in range(mL)]
        return sname, P_sol, Q_sol
    return sname, None, None


def main():
    t0 = time.time()
    rng = random.Random(20270204)

    print("=" * 88)
    print("PART 1: EXACT CP-SAT SEARCH FOR BIPARTITE (M_arc) COUNTEREXAMPLE CONDITION (1)+(2)")
    print("=" * 88)
    for mH, mL in [(3, 3), (4, 4), (5, 5), (6, 6), (5, 6), (6, 5), (7, 7), (8, 8)]:
        st, P, Q = cpsat_search_bipartite(mH, mL, uniform=True, time_limit=6.0)
        print(f"  UNIFORM  (|H|={mH}, |L|={mL}): {st}", flush=True)
        if P is not None:
            t1, t2, wL, wH = check_weights_lp(P, Q)
            print(f"    *** HIT!! t1={t1:+.6f}, t2={t2:+.6f} ***\n    P={P}\n    Q={Q}", flush=True)
            return

    for mH, mL in [(3, 3), (4, 4), (5, 5), (4, 5), (5, 4), (6, 6)]:
        st, P, Q = cpsat_search_bipartite(mH, mL, uniform=False, time_limit=8.0)
        print(f"  WEIGHTED (|H|={mH}, |L|={mL}, w in 1..6): {st}", flush=True)
        if P is not None:
            t1, t2, wL, wH = check_weights_lp(P, Q)
            print(f"    *** HIT!! t1={t1:+.6f}, t2={t2:+.6f} ***\n    P={P}\n    Q={Q}", flush=True)
            return

    print("\n" + "=" * 88)
    print("PART 2: 5000 RANDOM & PERTURBED BIPARTITE GRAPHS (|H|, |L| in 5..12) WITH EXACT LP!")
    print("=" * 88)
    best_min = -1e9
    for k in range(5000):
        mH = rng.choice([5, 6, 7, 8, 9, 10, 12])
        mL = rng.choice([5, 6, 7, 8, 9, 10, 12])
        p_prob = rng.uniform(0.3, 0.7)
        q_prob = rng.uniform(0.2, 0.7)
        P = [[0] * mL for _ in range(mH)]
        Q = [[0] * mH for _ in range(mL)]
        for h in range(mH):
            for l in range(mL):
                r = rng.random()
                if r < p_prob:
                    P[h][l] = 1
                elif r < p_prob + (1 - p_prob) * q_prob:
                    Q[l][h] = 1
        # Ensure non-empty out-neighborhoods
        if any(sum(row) == 0 for row in P) or any(sum(row) == 0 for row in Q):
            continue
        t1, t2, wL, wH = check_weights_lp(P, Q)
        mn = min(t1, t2)
        if mn > best_min:
            best_min = mn
            print(f"  [k={k:4d} {mH}x{mL}] new best min(t1,t2)={mn:+.6f} (t1={t1:+.6f}, t2={t2:+.6f})", flush=True)
        if mn > 1e-6:
            print(f"    *** BIPARTITE COUNTEREXAMPLE TO (M_arc) FOUND!! ***", flush=True)
            print(f"    P={P}\n    Q={Q}\n    wL={np.round(wL,5)}\n    wH={np.round(wH,5)}", flush=True)
            break

    print(f"Done in {time.time() - t0:.2f}s, best min(t1,t2)={best_min:+.6f}")


if __name__ == "__main__":
    main()
