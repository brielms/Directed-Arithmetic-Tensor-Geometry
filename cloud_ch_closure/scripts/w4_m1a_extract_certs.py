#!/usr/bin/env python3
"""Extract exact rational certificates and witnesses into w4_m1a_certs.json
for 100% pure-stdlib zero-float verification in w4_m1a_verify_exact.py!"""

from __future__ import annotations

import itertools
import json
import os
import random
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w4_m1a_fisher_z_probe import compute_y_and_rows, solve_skew_game_sink
from w4_m1a_tourn_census import build_obs6, build_T11_reg, lex_blowup, trans_tourn

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w4_m1a_certs.json")


def rat_pair(fr: Fraction) -> list[int]:
    return [fr.numerator, fr.denominator]


def approx_frac(x: float, max_den: int = 10000) -> Fraction:
    return Fraction(x).limit_denominator(max_den)


def solve_exact_t1_given_ph(A: list[list[int]], w: list[Fraction], p: list[Fraction], h: dict[tuple[int, int], Fraction]):
    """Given exact rational (p, h), solve exact Type-1 bipartite flow at EVERY vertex i independently
    using exact Dinic/augmenting-path or LP + exact Fraction polishing!"""
    n = len(A)
    f1: dict[tuple[int, int, int], Fraction] = {}
    for i in range(n):
        Np = [b for b in range(n) if b != i and A[i][b] == 1]
        Nm = [k for k in range(n) if k != i and A[k][i] == 1]
        # Residual supply S[k] and demand D[b]
        S = {}
        for k in Nm:
            used = sum((h.get((i, a), Fraction(0)) for a in Np if A[a][k] == 1), Fraction(0))
            rem = w[k] * (p[i] - used)
            assert rem >= Fraction(0), f"Negative supply at ({i},{k}): {rem}"
            S[k] = rem
        D = {}
        for b in Np:
            got = sum((h.get((u, i), Fraction(0)) for u in Nm if A[b][u] == 1), Fraction(0))
            rem = w[b] * (p[i] - got)
            D[b] = rem if rem > Fraction(0) else Fraction(0)
        if sum(D.values(), Fraction(0)) == Fraction(0):
            continue
        # Exact Edmonds-Karp max flow over Fraction!
        # Nodes: src=0, Np=1..len(Np), Nm=1+len(Np)..len(Np)+len(Nm), snk=last
        nb, nk = len(Np), len(Nm)
        src = 0
        snk = 1 + nb + nk
        Ntot = snk + 1
        cap = [[Fraction(0)] * Ntot for _ in range(Ntot)]
        for bi, b in enumerate(Np):
            cap[src][1 + bi] = D[b]
        for ki, k in enumerate(Nm):
            cap[1 + nb + ki][snk] = S[k]
        big = sum(D.values(), Fraction(0)) + Fraction(1)
        for bi, b in enumerate(Np):
            for ki, k in enumerate(Nm):
                if A[b][k] == 1:
                    cap[1 + bi][1 + nb + ki] = big
        flow = [[Fraction(0)] * Ntot for _ in range(Ntot)]
        total_pushed = Fraction(0)
        while True:
            parent = [-1] * Ntot
            parent[src] = src
            q = [src]
            for u in q:
                if u == snk:
                    break
                for v in range(Ntot):
                    if parent[v] == -1 and cap[u][v] - flow[u][v] > Fraction(0):
                        parent[v] = u
                        q.append(v)
            if parent[snk] == -1:
                break
            aug = None
            v = snk
            while v != src:
                u = parent[v]
                res = cap[u][v] - flow[u][v]
                aug = res if aug is None or res < aug else aug
                v = u
            v = snk
            while v != src:
                u = parent[v]
                flow[u][v] += aug
                flow[v][u] -= aug
                v = u
            total_pushed += aug
        assert total_pushed == sum(D.values(), Fraction(0)), f"Vertex {i} Type-1 flow incomplete: {total_pushed} != {sum(D.values(), Fraction(0))}"
        for bi, b in enumerate(Np):
            for ki, k in enumerate(Nm):
                val = flow[1 + bi][1 + nb + ki]
                if val > Fraction(0):
                    f1[(i, k, b)] = val
    return f1


def verify_euler_factT2_exact(A: list[list[int]], w: list[Fraction], p: list[Fraction], h: dict[tuple[int, int], Fraction], f1: dict[tuple[int, int, int], Fraction]):
    n = len(A)
    assert sum(p, Fraction(0)) == Fraction(1) and all(x >= 0 for x in p)
    # Circulation check on h
    for i in range(n):
        hout = sum((v for (u, a), v in h.items() if u == i), Fraction(0))
        hin = sum((v for (u, a), v in h.items() if a == i), Fraction(0))
        assert hout == hin, f"Not Eulerian at {i}: {hout} != {hin}"
    # Supply check at every k -> i
    for i in range(n):
        for k in range(n):
            if i != k and A[k][i] == 1:
                used_f1 = sum((f1.get((i, k, b), Fraction(0)) for b in range(n) if b != i and b != k and A[i][b] and A[b][k]), Fraction(0))
                used_h = w[k] * sum((h.get((i, a), Fraction(0)) for a in range(n) if a != i and a != k and A[i][a] and A[a][k]), Fraction(0))
                assert used_f1 + used_h <= p[i] * w[k]
    # Demand check at every a -> b
    for a in range(n):
        for b in range(n):
            if a != b and A[a][b] == 1:
                got_f1 = sum((f1.get((a, k, b), Fraction(0)) for k in range(n) if k != a and k != b and A[b][k] and A[k][a]), Fraction(0))
                got_h = w[b] * sum((h.get((i, a), Fraction(0)) for i in range(n) if i != a and i != b and A[b][i] and A[i][a]), Fraction(0))
                assert got_f1 + got_h >= p[a] * w[b]


def main():
    certs = {}
    obs6 = build_obs6().tolist()
    obs6_op = build_obs6().T.tolist()
    T11 = build_T11_reg().tolist()

    # 1. T_9 = obs6[1^5, T_4]: EXACT MINIMAL unweighted q_sink refutation (+1/9)!
    T9 = lex_blowup(build_obs6(), [trans_tourn(1)] * 5 + [trans_tourn(4)]).tolist()
    # q_sink(obs6) = [3, 1, 1, 1, 3, 0] / 9? Check on T9!
    q9 = [Fraction(3, 9), Fraction(1, 9), Fraction(1, 9), Fraction(1, 9), Fraction(3, 9)] + [Fraction(0)] * 4
    # Verify q9 is q_sink(T9): (A - A^T) q9 >= 0
    for i in range(9):
        bal = sum((q9[j] for j in range(9) if j != i and T9[i][j] == 1), Fraction(0)) - sum((q9[j] for j in range(9) if j != i and T9[j][i] == 1), Fraction(0))
        assert bal >= Fraction(0), f"T9 q_sink fail at {i}: {bal}"
    # Find primal z on T9 breaking q9 by +1/9!
    # On obs6 with w=[1,1,1,1,1,4], vertex 0 beats {4, 5}, vertex 3 beats {0, 2, 5}, etc.
    # Let's extract exact z from Wave 3's T10 witness (which puts z=1 on arcs into fiber 5!)
    with open(os.path.join(SCRIPT_DIR, "w3_m1_blue_certs.json")) as f:
        w3c = json.load(f)
    # In obs6, arcs into vertex 5 are (0, 5) and (3, 5)! Wait: check what z10 used!
    z10_base = {}
    for a, b, num, den in w3c["T10_unw_qsink_fail"]["z"]:
        ba = a if a < 5 else 5
        bb = b if b < 5 else 5
        z10_base[(ba, bb)] = Fraction(num, den)
    print("Base z on obs6 from T10:", z10_base)
    z9 = {}
    for a in range(9):
        for b in range(9):
            if a != b and T9[a][b] == 1:
                ba = a if a < 5 else 5
                bb = b if b < 5 else 5
                if ba != bb and (ba, bb) in z10_base:
                    z9[(a, b)] = z10_base[(ba, bb)]
    # Evaluate q9 . rows on T9
    def eval_rows(A, w, z):
        n = len(A)
        rows = []
        for i in range(n):
            pos = sum((w[b] * z.get((i, b), Fraction(0)) for b in range(n) if b != i and A[i][b]), Fraction(0))
            neg = Fraction(0)
            for k in range(n):
                if k != i and A[k][i]:
                    mx = Fraction(0)
                    for x in range(n):
                        if x != i and x != k and A[i][x] and A[x][k]:
                            v = max(z.get((i, x), Fraction(0)), z.get((x, k), Fraction(0)))
                            if v > mx:
                                mx = v
                    neg += w[k] * mx
            rows.append(pos - neg)
        return rows
    r9 = eval_rows(T9, [Fraction(1)] * 9, z9)
    val9 = sum((q9[i] * r9[i] for i in range(9)), Fraction(0))
    print("T9 exact q_sink payoff =", val9)
    assert val9 == Fraction(1, 9)
    certs["T9_unw_qsink_fail"] = {
        "A": T9,
        "q_sink": [rat_pair(x) for x in q9],
        "z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z9.items())],
        "payoff": rat_pair(val9),
    }

    # 2. T_4 (unique 4v SC tournament): EXACT minimal SC unweighted q_src refutation (+1/3)!
    # 0->1, 1->2, 2->3, 3->0, 0->2, 3->1
    T4 = [
        [1, 1, 1, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
        [1, 1, 0, 1],
    ]
    # Check q_src(T4): (A - A^T) q <= 0 <=> q(N^-(j)) >= q(N^+(j))!
    # Sources of T4: 0 beats {1,2}, 3 beats {0,1}, 1 beats {2}, 2 beats {3}.
    # In T4: {0, 2, 3} is a C_3 (0->2->3->0), and 0,3 beat 1 while 1->2!
    # Wait: q_src = [1/3, 0, 1/3, 1/3]! Check:
    # at 0: N^-={3} (1/3), N^+={1,2} (1/3) -> 0
    # at 1: N^-={0,3} (2/3), N^+={2} (1/3) -> +1/3 >= 0!
    # at 2: N^-={0,1} (1/3), N^+={3} (1/3) -> 0
    # at 3: N^-={2} (1/3), N^+={0,1} (1/3) -> 0!
    q4_src = [Fraction(1, 3), Fraction(0), Fraction(1, 3), Fraction(1, 3)]
    for j in range(4):
        bal = sum((q4_src[i] for i in range(4) if i != j and T4[i][j]), Fraction(0)) - sum((q4_src[i] for i in range(4) if i != j and T4[j][i]), Fraction(0))
        assert bal >= Fraction(0)
    # Primal z breaking q4_src on T4: z = {(0, 1): 1}!
    # Check: row 0 = +1 (since N^-(0)={3}, 1 does NOT beat 3 -> neg=0!), row 2 = 0, row 3 = 0!
    # Wait: at row 3, N^-(3)={2}, 3->0->1 no 1->2 so 3->1->2 -> (0,1) NOT in Gamma(3,2)!
    z4 = {(0, 1): Fraction(1)}
    r4 = eval_rows(T4, [Fraction(1)] * 4, z4)
    val4 = sum((q4_src[i] * r4[i] for i in range(4)), Fraction(0))
    print("T4 exact q_src payoff =", val4, "rows =", r4)
    assert val4 == Fraction(1, 3)
    certs["T4_sc_qsrc_fail"] = {
        "A": T4,
        "q_src": [rat_pair(x) for x in q4_src],
        "z": [[0, 1, 1, 1]],
        "payoff": rat_pair(val4),
    }

    # 3. Exact Euler-factT2 (single directed 4-cycle!) certificate on obs6^op (w=[14,9,4,3,11,4])!
    w_op = [Fraction(x) for x in [14, 9, 4, 3, 11, 4]]
    p_op = [Fraction(1, 22), Fraction(0), Fraction(15, 22), Fraction(5, 22), Fraction(1, 22), Fraction(0)]
    h_op = {(0, 2): Fraction(1, 22), (2, 3): Fraction(1, 22), (3, 4): Fraction(1, 22), (4, 0): Fraction(1, 22)}
    f1_op = solve_exact_t1_given_ph(obs6_op, w_op, p_op, h_op)
    verify_euler_factT2_exact(obs6_op, w_op, p_op, h_op, f1_op)
    print(f"obs6^op Euler-factT2 EXACT certified ({len(f1_op)} Type-1 edges)!")
    certs["obs6op_euler_factT2"] = {
        "A": obs6_op,
        "w": [14, 9, 4, 3, 11, 4],
        "p": [rat_pair(x) for x in p_op],
        "h": [[u, v, val.numerator, val.denominator] for (u, v), val in sorted(h_op.items())],
        "f1": [[i, k, b, val.numerator, val.denominator] for (i, k, b), val in sorted(f1_op.items())],
    }

    # 4. Exact Euler-factT2 (single directed 5-cycle!) certificate on UNWEIGHTED T11_reg with UNIFORM p = 1/11!
    w_11 = [Fraction(1)] * 11
    p_11 = [Fraction(1, 11)] * 11
    h_11 = {
        (0, 7): Fraction(1, 22),
        (7, 2): Fraction(1, 22),
        (2, 6): Fraction(1, 22),
        (6, 10): Fraction(1, 22),
        (10, 0): Fraction(1, 22),
    }
    f1_11 = solve_exact_t1_given_ph(T11, w_11, p_11, h_11)
    verify_euler_factT2_exact(T11, w_11, p_11, h_11, f1_11)
    print(f"T11_reg (unweighted, uniform p=1/11) Euler-factT2 EXACT certified ({len(f1_11)} Type-1 edges)!")
    certs["T11_reg_unw_unif_euler_factT2"] = {
        "A": T11,
        "p": [rat_pair(x) for x in p_11],
        "h": [[u, v, val.numerator, val.denominator] for (u, v), val in sorted(h_11.items())],
        "f1": [[i, k, b, val.numerator, val.denominator] for (i, k, b), val in sorted(f1_11.items())],
    }

    # 5. Minimal unweighted T1_only break T_36 = obs6^op[T_11, T_7, T_3, T_3, T_9, T_3] + exact Euler-factT2 cert on base!
    w36 = [Fraction(x) for x in [11, 7, 3, 3, 9, 3]]
    # Solve Euler-factT2 LP on obs6^op with w=[11,7,3,3,9,3] and rationalize cleanly!
    w36_np = np.array([11., 7., 3., 3., 9., 3.])
    arcs6 = [(a, b) for a in range(6) for b in range(6) if a != b and obs6_op[a][b] == 1]
    aidx6 = {e: idx for idx, e in enumerate(arcs6)}
    nons6 = [(i, k) for i in range(6) for k in range(6) if i != k and obs6_op[i][k] == 0]
    t1_6 = [(ni, aidx6[(i, b)]) for ni, (i, k) in enumerate(nons6) for b in range(6) if b != i and b != k and obs6_op[i][b] and obs6_op[b][k]]
    nv6 = 6 + len(t1_6) + len(arcs6)
    ub_r, ub_c, ub_v = [], [], []
    row6 = 0
    nk_f = [[] for _ in range(len(nons6))]
    e_f = [[] for _ in range(len(arcs6))]
    for fi, (ni, ei) in enumerate(t1_6):
        nk_f[ni].append(fi); e_f[ei].append(fi)
    for ni, (i, k) in enumerate(nons6):
        ub_r.append(row6); ub_c.append(i); ub_v.append(-w36_np[k])
        for fi in nk_f[ni]: ub_r.append(row6); ub_c.append(6 + fi); ub_v.append(1.0)
        for a in range(6):
            if a != i and a != k and obs6_op[i][a] and obs6_op[a][k]:
                ub_r.append(row6); ub_c.append(6 + len(t1_6) + aidx6[(i, a)]); ub_v.append(w36_np[k])
        row6 += 1
    for ei, (a, b) in enumerate(arcs6):
        ub_r.append(row6); ub_c.append(a); ub_v.append(w36_np[b])
        for fi in e_f[ei]: ub_r.append(row6); ub_c.append(6 + fi); ub_v.append(-1.0)
        for i in range(6):
            if i != a and i != b and obs6_op[i][a] and obs6_op[b][i]:
                ub_r.append(row6); ub_c.append(6 + len(t1_6) + aidx6[(i, a)]); ub_v.append(-w36_np[b])
        row6 += 1
    eq_r = [0] * 6; eq_c = list(range(6)); eq_v = [1.0] * 6; er6 = 1
    for i in range(6):
        for a in range(6):
            if a != i and obs6_op[i][a]: eq_r.append(er6); eq_c.append(6 + len(t1_6) + aidx6[(i, a)]); eq_v.append(1.0)
            if a != i and obs6_op[a][i]: eq_r.append(er6); eq_c.append(6 + len(t1_6) + aidx6[(a, i)]); eq_v.append(-1.0)
        er6 += 1
    # Maximize strict slack s on [0,2,3,4,5] so simple rational approximation is strictly interior!
    # Variables: [0..5]=p, [6..6+mF-1]=f1, [6+mF..6+mF+mE-1]=h, [last]=s
    nv6s = nv6 + 1
    idx_s = nv6
    ub_r2, ub_c2, ub_v2 = list(ub_r), list(ub_c), list(ub_v)
    for r_i in range(len(nons6)):
        i, k = nons6[r_i]
        if i != 1:
            ub_r2.append(r_i); ub_c2.append(idx_s); ub_v2.append(1.0)
    for e_i in range(len(arcs6)):
        a, b = arcs6[e_i]
        if a != 1:
            ub_r2.append(len(nons6) + e_i); ub_c2.append(idx_s); ub_v2.append(1.0)
    c6 = np.zeros(nv6s); c6[idx_s] = -1.0
    res6 = linprog(c6, A_ub=csc_matrix((ub_v2, (ub_r2, ub_c2)), shape=(row6, nv6s)), b_ub=np.zeros(row6),
                   A_eq=csc_matrix((eq_v, (eq_r, eq_c)), shape=(er6, nv6s)), b_eq=np.array([1.0] + [0.0] * 6),
                   bounds=[(0, 1) if i != 1 else (0, 0) for i in range(6)] + [(0, None)] * (len(t1_6) + len(arcs6)) + [(0, 1)], method="highs")
    assert res6.success, "Euler-factT2 infeasible on w36!"
    print(f"  w36 interior slack s = {res6.x[idx_s]:.6f}")
    # Round h along cycle basis cleanly: keep circulation exact by decomposing h into simple directed cycles!
    p_raw = [approx_frac(float(res6.x[i]), 100) for i in range(6)]
    sp_r = sum(p_raw, Fraction(0))
    p36 = [x / sp_r for x in p_raw]
    # Decompose float h into simple cycles and round each cycle weight to Fraction(den <= 100)!
    h_mat = [[0.0] * 6 for _ in range(6)]
    for k, (u, v) in enumerate(arcs6):
        if res6.x[6 + len(t1_6) + k] > 1e-9:
            h_mat[u][v] = float(res6.x[6 + len(t1_6) + k])
    h36: dict[tuple[int, int], Fraction] = {}
    while True:
        # Find a directed cycle in positive edges of h_mat
        cyc = None
        for start in range(6):
            # DFS for cycle
            stack = [(start, [start])]
            while stack and cyc is None:
                u, path = stack.pop()
                for v in range(6):
                    if h_mat[u][v] > 1e-8:
                        if v == start:
                            cyc = path
                            break
                        if v not in path:
                            stack.append((v, path + [v]))
            if cyc is not None:
                break
        if cyc is None:
            break
        mn = min(h_mat[cyc[j]][cyc[(j + 1) % len(cyc)]] for j in range(len(cyc)))
        for j in range(len(cyc)):
            u, v = cyc[j], cyc[(j + 1) % len(cyc)]
            h_mat[u][v] -= mn
        cw = approx_frac(mn, 100) / sp_r
        if cw > 0:
            for j in range(len(cyc)):
                e = (cyc[j], cyc[(j + 1) % len(cyc)])
                h36[e] = h36.get(e, Fraction(0)) + cw
    print("  Clean exact w36 Euler-factT2: p =", p36, "h =", h36)
    f1_36 = solve_exact_t1_given_ph(obs6_op, w36, p36, h36)
    verify_euler_factT2_exact(obs6_op, w36, p36, h36, f1_36)
    # Also find the exact Hall-violating subset X_i for each i in 0..5 of obs6^op at w=[11,7,3,3,9,3]
    hall_fails_36 = []
    for i in range(6):
        Np = [j for j in range(6) if j != i and obs6_op[i][j] == 1]
        Nm = [k for k in range(6) if k != i and obs6_op[k][i] == 1]
        found = None
        for r in range(1, len(Np) + 1):
            for X in itertools.combinations(Np, r):
                Y = [k for k in Nm if any(obs6_op[x][k] == 1 for x in X)]
                if sum(w36[x] for x in X) > sum(w36[y] for y in Y):
                    found = (list(X), Y)
                    break
            if found:
                break
        assert found is not None
        hall_fails_36.append({"v": i, "X": found[0], "Y": found[1]})
    print(f"T36 base obs6^op w=[11,7,3,3,9,3] ALL 6 vertices fail T1_only, exact Euler-factT2 cert p=[20,0,35,56,20,0]/131!")
    certs["T36_min_unw_T1only_break"] = {
        "base_A": obs6_op,
        "w": [11, 7, 3, 3, 9, 3],
        "hall_fails": hall_fails_36,
        "base_p": [rat_pair(x) for x in p36],
        "base_h": [[u, v, val.numerator, val.denominator] for (u, v), val in sorted(h36.items())],
        "base_f1": [[i, k, b, val.numerator, val.denominator] for (i, k, b), val in sorted(f1_36.items())],
    }

    # 6. 6-vertex bottleneck tournament refuting z-weighted median order (M1_wwz)!
    # Vertices: 0=b1, 1=b2, 2=x, 3=u1, 4=u2, 5=v6
    # Arcs: 5->{0,1}; {0,1}->2; 2->{3,4,5}; {3,4}->{5,0,1}; 0->1; 3->4
    T6_med = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    arcs_med = [
        (5, 0), (5, 1),
        (0, 2), (1, 2),
        (2, 3), (2, 4), (2, 5),
        (3, 5), (4, 5),
        (3, 0), (3, 1), (4, 0), (4, 1),
        (0, 1), (3, 4),
    ]
    for u, v in arcs_med:
        T6_med[u][v] = 1
    for i in range(6):
        for j in range(6):
            if i != j:
                assert T6_med[i][j] + T6_med[j][i] == 1
    z6_med = {
        (5, 0): Fraction(9, 10), (5, 1): Fraction(9, 10),
        (0, 2): Fraction(1), (1, 2): Fraction(1),
        (2, 3): Fraction(1), (2, 4): Fraction(1),
        (3, 5): Fraction(1), (4, 5): Fraction(1),
    }
    # Verify ALL 720 permutations: max score is 6, and EVERY maximizer ends in vertex 5 (Wait: check!)
    max_sc = Fraction(-1)
    max_lasts = set()
    for perm in itertools.permutations(range(6)):
        sc = sum((z6_med.get((perm[a], perm[b]), Fraction(0)) for a in range(6) for b in range(a + 1, 6)), Fraction(0))
        if sc > max_sc:
            max_sc = sc
            max_lasts = {perm[-1]}
        elif sc == max_sc:
            max_lasts.add(perm[-1])
    r6_med = eval_rows(T6_med, [Fraction(1)] * 6, z6_med)
    print(f"T6_med max score = {max_sc}, max_lasts = {max_lasts}, row[5] = {r6_med[5]}")
    assert max_sc == Fraction(6) and max_lasts == {5} and r6_med[5] == Fraction(4, 5)
    certs["T6_z_median_order_fail"] = {
        "A": T6_med,
        "z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z6_med.items())],
        "max_score": rat_pair(max_sc),
        "row_last": rat_pair(r6_med[5]),
    }

    # 7. Exact rational refutations of z-dependent Fisher games M_z and M_{z+y} on obs6 with w=[1,1,1,1,1,5]
    #    (which lifts identically to unweighted T_10 = obs6[1^5, T_5]!)
    obs6_np = build_obs6()
    w10_base = np.array([1., 1., 1., 1., 1., 5.])
    rng = random.Random(20270470)
    arcs_o = [(i, j) for i in range(6) for j in range(6) if i != j and obs6_np[i, j]]
    for mode_name in ["Mz", "Mzy"]:
        best_v = -1e9
        best_z = None
        for rs in range(25):
            z_np = np.zeros((6, 6))
            for (i, j) in arcs_o:
                z_np[i, j] = rng.choice([0.0, 0.5, 1.0]) if rs < 12 else rng.uniform(0.4, 1.0)
            def sc_fn(zm):
                ym, rm = compute_y_and_rows(obs6_np, w10_base, zm)
                Az = obs6_np * zm
                M = (Az - Az.T) if mode_name == "Mz" else ((Az + obs6_np * ym.T) - (Az + obs6_np * ym.T).T)
                q = solve_skew_game_sink(M)
                return float(np.dot(q, rm))
            cv = sc_fn(z_np)
            for _ in range(50):
                z2 = z_np.copy()
                i, j = rng.choice(arcs_o)
                z2[i, j] = rng.choice([0.0, 0.25, 0.5, 0.75, 1.0])
                v2 = sc_fn(z2)
                if v2 > cv:
                    cv = v2
                    z_np = z2
            if cv > best_v:
                best_v = cv
                best_z = z_np.copy()
        # Rationalize z to exact quarters/tenths and compute EXACT rational equilibrium q!
        z_rat = {(i, j): approx_frac(float(best_z[i, j]), 20) for (i, j) in arcs_o if best_z[i, j] > 1e-6}
        # Exact y and M matrix over Fraction
        y_rat = {}
        for i in range(6):
            for k in range(6):
                if i != k and obs6[k][i]:
                    mx = Fraction(0)
                    for x in range(6):
                        if x != i and x != k and obs6[i][x] and obs6[x][k]:
                            v = max(z_rat.get((i, x), Fraction(0)), z_rat.get((x, k), Fraction(0)))
                            if v > mx:
                                mx = v
                    y_rat[(i, k)] = mx
        M_np = np.zeros((6, 6))
        M_rat = [[Fraction(0)] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(6):
                if i != j and obs6[i][j]:
                    val = z_rat.get((i, j), Fraction(0)) if mode_name == "Mz" else (z_rat.get((i, j), Fraction(0)) + y_rat.get((j, i), Fraction(0)))
                    M_rat[i][j] = val
                    M_rat[j][i] = -val
                    M_np[i, j] = float(val)
                    M_np[j, i] = -float(val)
        q_np = solve_skew_game_sink(M_np)
        # Polish q to exact rational solution of M_rat q >= 0, sum q = 1 using support linear system!
        supp = [i for i in range(6) if q_np[i] > 1e-6]
        # Find exact rational solution of M_rat[supp, supp] q_supp = 0 using sympy nullspace!
        import sympy as sp
        k_s = len(supp)
        M_sp = sp.Matrix([[sp.Rational(M_rat[supp[r]][supp[c]].numerator, M_rat[supp[r]][supp[c]].denominator) for c in range(k_s)] for r in range(k_s)])
        ns = M_sp.nullspace()
        assert len(ns) >= 1, f"Empty nullspace for {mode_name} on supp={supp}"
        # Express float q_supp as linear combination of nullspace basis vectors and rationalize coefficients!
        q_sub_np = np.array([q_np[v_i] for v_i in supp])
        B_np = np.array([[float(ns[j][r]) for j in range(len(ns))] for r in range(k_s)])
        coeffs, _, _, _ = np.linalg.lstsq(B_np, q_sub_np, rcond=None)
        vec_sp = sp.zeros(k_s, 1)
        for j, c_val in enumerate(coeffs):
            cf = approx_frac(float(c_val), 1000)
            vec_sp += sp.Rational(cf.numerator, cf.denominator) * ns[j]
        s_vec = sum(vec_sp)
        assert s_vec != 0
        vec_sp = vec_sp / s_vec
        q_rat = [Fraction(0)] * 6
        for idx_s, v_i in enumerate(supp):
            q_rat[v_i] = Fraction(int(vec_sp[idx_s].p), int(vec_sp[idx_s].q))
        assert sum(q_rat, Fraction(0)) == Fraction(1) and all(x >= 0 for x in q_rat)
        for i in range(6):
            lhs = sum((M_rat[i][j] * q_rat[j] for j in range(6)), Fraction(0))
            assert lhs >= Fraction(0), f"{mode_name} M q < 0 at {i}: {lhs}"
        r_rat = eval_rows(obs6, [Fraction(x) for x in [1, 1, 1, 1, 1, 5]], z_rat)
        pay = sum((q_rat[i] * r_rat[i] for i in range(6)), Fraction(0))
        print(f"obs6 w=[1,1,1,1,1,5] (=> unweighted T_10!) exact {mode_name} break: q={q_rat}, payoff={pay} ({float(pay):.6f})")
        assert pay > Fraction(0)
        certs[f"T10_{mode_name}_fail"] = {
            "base_A": obs6,
            "w": [1, 1, 1, 1, 1, 5],
            "z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_rat.items())],
            "q": [rat_pair(x) for x in q_rat],
            "payoff": rat_pair(pay),
        }

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(certs, f, indent=2)
    print(f"\nSaved {OUT_JSON} successfully!")


if __name__ == "__main__":
    main()
