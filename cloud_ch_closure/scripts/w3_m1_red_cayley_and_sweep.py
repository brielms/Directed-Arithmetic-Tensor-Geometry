#!/usr/bin/env python3
"""W3-M1-RED — Task 1A Part 2: Non-Abelian Cayley Graphs (D_5..D_8, A_4, Z_7 x| Z_3, S_4, SL_2(F_3)),
Digon+C3 Circulants (n = 8..16), and Oriented vs. Digon-Rich Random Reflexive Sweep (n = 8..16)!

Tests BOTH unconstrained Universal Coupled CFZ (V_nondeg) AND A_asym-fixed sub-regime (V_ageb, z=1 on E_1)!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_cayley_sweep_results.json")


def build_struct(A: np.ndarray):
    n = int(A.shape[0])
    E, e_idx, e1, e0 = [], {}, [], []
    for i in range(n):
        for j in range(n):
            if i != j and A[j, i] == 0:
                idx = len(E)
                e_idx[(i, j)] = idx
                E.append((i, j))
                (e1 if A[i, j] == 1 else e0).append(idx)
    Gamma, K_pairs = {}, []
    for i in range(n):
        for k in range(n):
            if A[i, k] == 1:
                continue
            g = set()
            for j in range(n):
                if A[i, j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A[j, k] == 1:
                    g.add(e_idx[(i, j)])
            gs = sorted(g)
            Gamma[(i, k)] = gs
            if gs:
                K_pairs.append((i, k))
    epi_r, epi_c, epi_v = [], [], []
    m = len(E)
    r = 0
    for pidx, pair in enumerate(K_pairs):
        yi = 1 + m + pidx
        for e in Gamma[pair]:
            epi_r += [r, r]
            epi_c += [1 + e, yi]
            epi_v += [1.0, -1.0]
            r += 1
    return (
        n,
        E,
        e1,
        K_pairs,
        np.array(epi_r, dtype=np.int32),
        np.array(epi_c, dtype=np.int32),
        np.array(epi_v, dtype=np.float64),
        r,
    )


def solve_lp(st, w: np.ndarray, ageb: bool = False) -> float:
    n, E, e1, K_pairs, epi_r, epi_c, epi_v, n_epi = st
    m, nk = len(E), len(K_pairs)
    if m == 0:
        return -1e9
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0
    tr = list(range(n))
    tc = [0] * n
    tv = [1.0] * n
    for idx, (i, j) in enumerate(E):
        tr.append(i)
        tc.append(1 + idx)
        tv.append(-float(w[j]))
    for pidx, (i, k) in enumerate(K_pairs):
        tr.append(i)
        tc.append(1 + m + pidx)
        tv.append(float(w[k]))
    rows = np.concatenate([np.array(tr, dtype=np.int32), epi_r + n])
    cols = np.concatenate([np.array(tc, dtype=np.int32), epi_c])
    vals = np.concatenate([np.array(tv, dtype=np.float64), epi_v])
    A_ub = csc_matrix((vals, (rows, cols)), shape=(n + n_epi, nv))
    b_ub = np.zeros(n + n_epi)
    if ageb:
        if not e1:
            return -1e9
        e1_set = set(e1)
        bounds = [(None, None)] + [(1.0, 1.0) if idx in e1_set else (0.0, 1.0) for idx in range(m)] + [(0.0, 1.0)] * nk
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    else:
        A_eq = csc_matrix((np.ones(m), (np.zeros(m, dtype=np.int32), np.arange(1, 1 + m, dtype=np.int32))), shape=(1, nv))
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=[(None, None)] + [(0.0, 1.0)] * (m + nk), method="highs")
    return float(res.x[0]) if res.success else -1e9


def quick_attack(A: np.ndarray, rng: random.Random, n_w: int = 8):
    st = build_struct(A)
    n = st[0]
    best_v = -1e9
    best_ag = -1e9
    for k in range(n_w):
        if k == 0:
            w = np.ones(n) / n
        else:
            sc = [1.5, 3.0, 6.0][k % 3]
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()
        v = solve_lp(st, w, ageb=False)
        if v > best_v:
            best_v = v
        va = solve_lp(st, w, ageb=True)
        if va > best_ag:
            best_ag = va
        if best_v > 1e-6:
            return best_v, best_ag, w.tolist()
    return best_v, best_ag, None


def cayley_from_table(mult, S):
    n = len(mult)
    A = np.eye(n, dtype=np.int8)
    for g in range(n):
        for s in S:
            A[g, mult[g][s]] = 1
    return A


def group_dihedral(m: int):
    n = 2 * m
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i in range(n):
        r1, f1 = i % m, i // m
        for j in range(n):
            r2, f2 = j % m, j // m
            p = ((r1 + (r2 if f1 == 0 else -r2)) % m) + m * (f1 ^ f2)
            mult[i][j] = p
            if p == 0:
                inv[i] = j
    return mult, inv


def group_z7_semi_z3():
    elems = [(a, b) for b in range(3) for a in range(7)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 21
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, (a, b) in enumerate(elems):
        for j, (c, d) in enumerate(elems):
            p = idx[((a + (1 << b) * c) % 7, (b + d) % 3)]
            mult[i][j] = p
            if p == 0:
                inv[i] = j
    return mult, inv


def group_perm(elems):
    idx = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, p in enumerate(elems):
        for j, q in enumerate(elems):
            r = idx[tuple(p[q[k]] for k in range(len(p)))]
            mult[i][j] = r
            if r == 0:
                inv[i] = j
    return mult, inv


def group_a4():
    return group_perm([p for p in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0])


def group_s4():
    return group_perm(list(itertools.permutations(range(4))))


def group_sl2_f3():
    mats = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3) if (a * d - b * c) % 3 == 1]
    mats.remove((1, 0, 0, 1))
    mats = [(1, 0, 0, 1)] + mats
    idx = {m: i for i, m in enumerate(mats)}
    n = len(mats)
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, (a1, b1, c1, d1) in enumerate(mats):
        for j, (a2, b2, c2, d2) in enumerate(mats):
            r = idx[((a1 * a2 + b1 * c2) % 3, (a1 * b2 + b1 * d2) % 3, (c1 * a2 + d1 * c2) % 3, (c1 * b2 + d1 * d2) % 3)]
            mult[i][j] = r
            if r == 0:
                inv[i] = j
    return mult, inv


def sample_gens(mult, inv, rng, allow_digons, target_deg):
    non_id = list(range(1, len(mult)))
    rng.shuffle(non_id)
    S = set()
    for g in non_id:
        if len(S) >= target_deg:
            break
        if not allow_digons and (inv[g] == g or inv[g] in S):
            continue
        S.add(g)
    return sorted(S)


def main():
    t0 = time.time()
    rng = random.Random(20270307)
    results = {"nonabelian_cayley": [], "circulants": [], "random_sweep": {}, "hits": []}

    print("=" * 90, flush=True)
    print("PART 1: NON-ABELIAN CAYLEY GRAPHS (D_5..D_8, A_4, Z_7 x| Z_3, S_4, SL_2(F_3))", flush=True)
    print("=" * 90, flush=True)
    groups = [
        ("D_5", group_dihedral(5), [3, 4]),
        ("D_6", group_dihedral(6), [4, 5]),
        ("D_7", group_dihedral(7), [5, 6]),
        ("D_8", group_dihedral(8), [5, 7]),
        ("A_4", group_a4(), [4, 5]),
        ("Z7_semi_Z3", group_z7_semi_z3(), [6, 8]),
        ("S_4", group_s4(), [6, 9]),
        ("SL2_F3", group_sl2_f3(), [6, 9]),
    ]
    for gname, (mult, inv), degs in groups:
        gn = len(mult)
        for allow_dig in (False, True):
            mode = "digon" if allow_dig else "oriented"
            mv, ma, hits, tested = -1e9, -1e9, 0, 0
            for d in degs:
                for tr in range(2):
                    S = sample_gens(mult, inv, rng, allow_dig, d)
                    if not S:
                        continue
                    A = cayley_from_table(mult, S)
                    tested += 1
                    nw = 6 if gn <= 16 else 3
                    v, va, wh = quick_attack(A, rng, n_w=nw)
                    mv = max(mv, v)
                    ma = max(ma, va)
                    if v > 1e-6:
                        hits += 1
                        results["hits"].append({"tag": f"Cayley_{gname}_{mode}_d{d}_{tr}", "n": gn, "val": float(v), "w": wh})
                        print(f"  !!! CAYLEY HIT: {gname} ({mode}, d={d}) val={v:+.6f} !!!", flush=True)
            print(f"  {gname:11s} (n={gn:2d}, {mode:8s}, x{tested}): maxV={mv:+.6f} | maxAgeb={ma:+.6f} | hits={hits} [{time.time()-t0:.1f}s]", flush=True)
            results["nonabelian_cayley"].append({"group": gname, "n": gn, "mode": mode, "tested": tested, "max_v": float(mv), "max_ageb": float(ma), "hits": hits})

    print("\n" + "=" * 90, flush=True)
    print("PART 2: DIGON+C3 CIRCULANTS & RANDOM REFLEXIVE SWEEP (n = 8..16)", flush=True)
    print("=" * 90, flush=True)
    for cname, cn, steps in [
        ("C8(1,7,2,3)", 8, [1, 7, 2, 3]),
        ("C8(1,2,3,5)", 8, [1, 2, 3, 5]),
        ("C10(1,9,2,3,4)", 10, [1, 9, 2, 3, 4]),
        ("C12(1,11,2,3,5)", 12, [1, 11, 2, 3, 5]),
        ("C14(1,13,2,3,5,6)", 14, [1, 13, 2, 3, 5, 6]),
        ("C16(1,15,2,3,5,7)", 16, [1, 15, 2, 3, 5, 7]),
    ]:
        A = np.eye(cn, dtype=np.int8)
        for i in range(cn):
            for s in steps:
                A[i, (i + s) % cn] = 1
        v, va, wh = quick_attack(A, rng, n_w=8)
        print(f"  {cname:20s} (n={cn:2d}): maxV={v:+.6f} | maxAgeb={va:+.6f}", flush=True)
        results["circulants"].append({"name": cname, "n": cn, "max_v": float(v), "max_ageb": float(va)})

    for mode, count, n_list in [
        ("oriented_c3", 120, [8, 9, 10, 11, 12, 14, 16]),
        ("digon_rich", 120, [8, 9, 10, 11, 12, 14, 16]),
    ]:
        mv, ma, hits, hits_ageb = -1e9, -1e9, 0, 0
        for k in range(count):
            nn = rng.choice(n_list)
            A = np.eye(nn, dtype=np.int8)
            if mode == "oriented_c3":
                p = rng.uniform(0.45, 0.95)
                for i in range(nn):
                    for j in range(i + 1, nn):
                        r = rng.random()
                        if r < p / 2.0:
                            A[i, j] = 1
                        elif r < p:
                            A[j, i] = 1
            else:
                pd = rng.uniform(0.15, 0.50)
                pa = rng.uniform(0.25, 0.70)
                for i in range(nn):
                    for j in range(i + 1, nn):
                        r = rng.random()
                        if r < pd:
                            A[i, j] = A[j, i] = 1
                        elif r < pd + pa / 2.0:
                            A[i, j] = 1
                        elif r < pd + pa:
                            A[j, i] = 1
            v, va, wh = quick_attack(A, rng, n_w=5)
            mv = max(mv, v)
            ma = max(ma, va)
            if v > 1e-6:
                hits += 1
                results["hits"].append({"tag": f"rand_{mode}_n{nn}_{k}", "n": nn, "val": float(v), "w": wh, "A": A.tolist()})
                print(f"  !!! RANDOM HIT [{mode}] n={nn} val={v:+.6f} !!!", flush=True)
            if va > 1e-6:
                hits_ageb += 1
        print(f"  Random [{mode:12s}] (x{count:3d}, n in {n_list}): maxV={mv:+.6f} (hits={hits}) | maxAgeb={ma:+.6f} (hits={hits_ageb}) [{time.time()-t0:.1f}s]", flush=True)
        results["random_sweep"][mode] = {"tested": count, "max_v": float(mv), "hits": hits, "max_ageb": float(ma), "hits_ageb": hits_ageb}

    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nDone in {time.time()-t0:.1f}s | Hits={len(results['hits'])} -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
