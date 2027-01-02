#!/usr/bin/env python3
"""M3-RED Attack 4:
1. Exhaustive enumeration of ALL strongly connected girth->3 digraphs on n = 4, 5, 6 (up to canonical
   invariants/isomorphism) testing:
   - Which ones admit ANY w > 0 with all-set f_3(X; w) >= 0?
   - Which ones admit ANY w > 0 with singleton M_3 w >= 0?
   - SLSQP maximization of Phi_w(R) - Phi_w(H) under BOTH all-set f_3 >= 0 AND singleton M_3 >= 0!
   - 1-parameter p_gamma = gamma*b_1 + b_2 under all-set f_3 >= 0!
2. Lazy-Cut CP-SAT Direct Hunter for ALL-SET f_3(X) >= 0 at unit weights (n = 6, 7, 8, 9)
   searching for (A, H, R) with:
   - A girth > 3 (both SC=True and SC=False runs!),
   - H maximal HHA-free, Phi(H) <= Phi(RA), AND Phi(R) >= Phi(H) + 1,
   - Lazy cutting planes adding exact f_3(X) >= 0 constraints for every violated subset X!
   Whenever a full all-set f_3 >= 0 solution is found, verifies global minimality of H* in exact Fraction!
"""

from __future__ import annotations

import itertools
import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog, minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from m3_red_attack2_cpsat import exact_global_min_H_cpsat
from mission3_residual import (
    b_j_cost,
    check_all_set_f3_nonneg,
    enumerate_HHA_extensions,
    is_HHA_free,
    is_girth_gt_3,
    left_galois_residual,
    make_reflexive,
    phi_cost,
    rel_mul,
    set_out,
)


def rel_masks(R):
    n = len(R)
    return [sum((1 << u) for u in range(n) if R[v][u]) for v in range(n)]


def is_sc(A) -> bool:
    n = len(A)
    P = A
    for _ in range(n):
        P = rel_mul(P, A)
    return all(P[i][j] for i in range(n) for j in range(n))


def check_singleton_M3(A, w: list[Fraction]) -> bool:
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m = rel_masks(A)
    A3_m = rel_masks(A3)
    for v in range(n):
        if 3 * b_j_cost(1 << v, A_m, w, n) - b_j_cost(1 << v, A3_m, w, n) < 0:
            return False
    return True


def canonical_form(strict):
    """Exact canonical form of a digraph on n <= 6 vertices under all n! permutations."""
    n = len(strict)
    best = None
    for perm in itertools.permutations(range(n)):
        bits = []
        for i in range(n):
            pi = perm[i]
            row = strict[pi]
            for j in range(n):
                bits.append(row[perm[j]])
        t = tuple(bits)
        if best is None or t < best:
            best = t
    return best


def enumerate_all_sc_girth_gt_3(n: int):
    """Use backtracking / CP-SAT to enumerate ALL non-isomorphic strongly connected girth->3 digraphs on n <= 6."""
    # For n = 4, 5, 6: use CP-SAT to find all maximal/arbitrary SC girth>3? Better: exact recursive backtracking
    # with girth>3 pruning and canonical deduplication!
    # Wait: for n=6, there are 15 unordered pairs, each has 3 choices (0, ->, <-) = 3^15 = 14M, too slow naively.
    # Instead, since SC girth>3 must contain a shortest cycle of length >= 4:
    # Fix a shortest directed cycle C_L (L in 4..n) on vertices 0 -> 1 -> ... -> L-1 -> 0!
    # For L=4, n=6: remaining pairs = 15 - 6 (within C_4: 4 arcs fixed, 2 diagonals forbidden? No, diagonals in C_4
    # are forbidden because 0->2 + 2->3->0 is a 3-cycle! Wait: YES, C_4 has NO chords!)
    # So within C_4 ALL 6 pairs are fixed! Only 9 remaining pairs (3^9 = 19,683)!!
    # For L=5, n=6: within C_5 (10 pairs), chords of step 2 create a 3-cycle (0->2->3? No, 2->3->4->0 is 4,
    # 0->2 + 2->3 is fine, 2->0 + 0->1->2 is 3-cycle!). So each of 5 chords has only 2 choices (0 or forward step 2)!
    # That's 2^5 = 32, times 3^5 = 243 -> 7,776!!
    # For L=6, n=6: C_6 has 9 chords, wait: if girth = 6, NO chords (1 graph: C_6)!
    # Total search space for ALL n=6 SC girth>3 graphs is < 30,000 states — EXACT ENUMERATION IN < 1 SECOND!!
    seen = set()
    graphs = []

    def backtrack_pairs(strict, pairs, idx):
        if idx == len(pairs):
            A = make_reflexive(strict)
            if is_sc(A):
                cf = canonical_form(strict)
                if cf not in seen:
                    seen.add(cf)
                    graphs.append([r[:] for r in strict])
            return
        u, v = pairs[idx]
        # Option 0: no edge
        backtrack_pairs(strict, pairs, idx + 1)
        # Option 1: u -> v (allowed iff no 2-path v -> w -> u)
        if not any(strict[v][w] and strict[w][u] for w in range(n)):
            strict[u][v] = 1
            backtrack_pairs(strict, pairs, idx + 1)
            strict[u][v] = 0
        # Option 2: v -> u (allowed iff no 2-path u -> w -> v)
        if not any(strict[u][w] and strict[w][v] for w in range(n)):
            strict[v][u] = 1
            backtrack_pairs(strict, pairs, idx + 1)
            strict[v][u] = 0

    # Every SC girth>3 digraph has girth L in {4, ..., n}!
    # Case L = 4..n: fix an induced directed L-cycle 0->1->...->L-1->0 (shortest cycle, so NO shorter cycle!)
    # Wait: if L is the GIRTH (shortest cycle length), then on {0..L-1}, NO chords can exist at all!
    # Wait: on C_5, can a chord 0->2 exist without creating a 3-cycle? 0->2->3->4->0 has length 4!
    # So if girth = L, there are NO chords on {0..L-1} at all!
    # Because any chord of a cycle of length L creates a cycle of length <= L-1 (unless it's a chord of length 2 in a 4-cycle -> 3-cycle;
    # wait: a forward chord of length d in C_L gives a cycle of length L - d + 1 < L, and a backward chord gives a cycle of length d + 1 < L!).
    # YES!! A SHORTEST DIRECTED CYCLE C_L IN ANY DIGRAPH IS ALWAYS INDUCED (ZERO CHORDS)!!
    for L in range(4, n + 1):
        strict = [[0] * n for _ in range(n)]
        for i in range(L):
            strict[i][(i + 1) % L] = 1
        # Remaining pairs: any pair not both in {0..L-1}!
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n) if not (u < L and v < L)]
        backtrack_pairs(strict, pairs, 0)
    return graphs


def part1_exhaustive_n456(rng: random.Random):
    print("=" * 78)
    print("PART 1: EXHAUSTIVE CLASSIFICATION OF ALL SC GIRTH->3 DIGRAPHS (n = 4, 5, 6)")
    print("=" * 78)
    sc_m3_viols = []
    sc_allf3_viols = []
    sc_gamma_viols = []
    all_f3_catalog = []

    for n in [4, 5, 6]:
        t0 = time.time()
        all_sc = enumerate_all_sc_girth_gt_3(n)
        n_m3_feas = 0
        n_allf3_feas = 0
        n_m3_only = 0
        n_non_blowup_f3 = 0

        for g_idx, strict in enumerate(all_sc):
            A = make_reflexive(strict)
            A2 = rel_mul(A, A)
            A3 = rel_mul(A2, A)
            A_m = rel_masks(A)
            A2_m = rel_masks(A2)
            A3_m = rel_masks(A3)

            M3 = np.array([[3.0 * A[i][j] - 1.0 * A3[i][j] if i != j else 0.0 for j in range(n)] for i in range(n)])
            f3_rows = []
            for mask in range(1, (1 << n) - 1):
                o1 = set_out(mask, A_m, n) & ~mask
                o3 = set_out(mask, A3_m, n) & ~mask
                f3_rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
            F3_neg = np.array(f3_rows)

            r_m3 = linprog(np.zeros(n), A_ub=-M3, b_ub=np.zeros(n), A_eq=np.ones((1, n)), b_eq=np.array([float(n)]), bounds=[(1e-3, float(n))] * n, method="highs")
            r_f3 = linprog(np.zeros(n), A_ub=F3_neg, b_ub=np.zeros(len(f3_rows)), A_eq=np.ones((1, n)), b_eq=np.array([float(n)]), bounds=[(1e-3, float(n))] * n, method="highs")
            if r_m3.success:
                n_m3_feas += 1
            if r_f3.success:
                n_allf3_feas += 1
            if r_m3.success and not r_f3.success:
                n_m3_only += 1

            if not r_m3.success:
                continue

            exts, _ = enumerate_HHA_extensions(A, max_exts=2000)
            assert len(exts) < 2000

            def pmat(Rel, gam=1.0):
                M = np.zeros((n, n))
                for v in range(n):
                    vm = sum((1 << u) for u in range(n) if Rel[v][u])
                    o1 = set_out(vm, A_m, n) & ~vm
                    o2 = set_out(vm, A2_m, n) & ~vm
                    for y in range(n):
                        if (o1 >> y) & 1:
                            M[v, y] += gam
                        if (o2 >> y) & 1:
                            M[v, y] += 1.0
                return M

            ext_mats = [pmat(H) for H in exts]
            # Check twins
            has_twin = False
            for u in range(n):
                for v in range(u + 1, n):
                    if all(strict[u][k] == strict[v][k] and strict[k][u] == strict[k][v] for k in range(n) if k != u and k != v):
                        has_twin = True
                        break
                if has_twin:
                    break
            if r_f3.success:
                arcs = sum(sum(r) for r in strict)
                if not has_twin:
                    n_non_blowup_f3 += 1
                all_f3_catalog.append((n, g_idx, arcs, has_twin, [round(float(x), 3) for x in r_f3.x], strict))

            # Attack under BOTH singleton M3 and all-set f3!
            for mode, A_ub, r0, check_fn, vlist in [
                ("M3", -M3, r_m3, lambda ww: check_singleton_M3(A, ww), sc_m3_viols),
                ("ALL_F3", F3_neg, r_f3, lambda ww: check_all_set_f3_nonneg(A, ww)[0], sc_allf3_viols),
            ]:
                if not r0.success:
                    continue
                w_cands = [r0.x]
                for _ in range(8):
                    c = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
                    rl = linprog(c, A_ub=A_ub, b_ub=np.zeros(len(A_ub)), A_eq=np.ones((1, n)), b_eq=np.array([float(n)]), bounds=[(1e-3, float(n))] * n, method="highs")
                    if rl.success:
                        w_cands.append(rl.x)
                # SLSQP on EVERY extension that is minimal at some w_cand!
                tested_h = set()
                for wc in w_cands[:4]:
                    p_f = [float(wc @ M @ wc) for M in ext_mats]
                    bi = int(np.argmin(p_f))
                    if bi in tested_h:
                        continue
                    tested_h.add(bi)
                    Q = pmat(left_galois_residual(A, exts[bi])) - ext_mats[bi]
                    ro = minimize(
                        lambda x: -float(x @ Q @ x),
                        wc,
                        jac=lambda x: -((Q + Q.T) @ x),
                        bounds=[(1e-3, float(n))] * n,
                        constraints=[
                            {"type": "ineq", "fun": lambda x: -(A_ub @ x)},
                            {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
                        ],
                        method="SLSQP",
                        options={"maxiter": 60, "ftol": 1e-9},
                    )
                    if ro.success and np.all(A_ub @ ro.x <= 1e-6):
                        w_cands.append(ro.x)

                for wv in w_cands:
                    pf = [float(wv @ M @ wv) for M in ext_mats]
                    gf = min(pf)
                    cidxs = [i for i, v in enumerate(pf) if v <= gf + 1e-5]
                    if not any(float(wv @ pmat(left_galois_residual(A, exts[i])) @ wv) > gf + 1e-5 for i in cidxs):
                        continue
                    wf = None
                    for den in [24, 120, 1000, 10000]:
                        cand = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in wv]
                        if check_fn(cand):
                            wf = cand
                            break
                    if wf is None:
                        continue
                    ep = [phi_cost(H, A_m, A2_m, wf) for H in exts]
                    gm = min(ep)
                    midxs = [i for i, p in enumerate(ep) if p == gm]
                    diffs = [(phi_cost(left_galois_residual(A, exts[i]), A_m, A2_m, wf) - gm, i) for i in midxs]
                    if any(d > 0 for d, _ in diffs):
                        mx_d, mx_i = max(diffs)
                        is_all = all(d > 0 for d, _ in diffs)
                        rec = {
                            "mode": mode,
                            "n": n,
                            "g_idx": g_idx,
                            "SC": True,
                            "all_f3_ok": check_all_set_f3_nonneg(A, wf)[0],
                            "all_mins": is_all,
                            "phi_H": str(gm),
                            "phi_R": str(gm + mx_d),
                            "diff": str(mx_d),
                            "A": A,
                            "w": [str(x) for x in wf],
                            "H": exts[mx_i],
                        }
                        vlist.append(rec)
                        print(f"  *** EXHAUSTIVE SC {mode} VIOLATION! n={n} g#{g_idx}, all_f3={rec['all_f3_ok']}, all_mins={is_all}, Phi(H)={gm} < Phi(R)={gm+mx_d} (+{mx_d}) ***")
                        break

                # If ALL_F3 feasible, also test gamma = 1/2 and gamma = 2 at r_f3.x!
                if mode == "ALL_F3":
                    wf = None
                    for den in [24, 120, 1000, 10000]:
                        cand = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in r0.x]
                        if check_all_set_f3_nonneg(A, cand)[0]:
                            wf = cand
                            break
                    if wf is not None:
                        for gam in [Fraction(1, 2), Fraction(2, 1)]:
                            ep = [phi_cost(H, A_m, A2_m, wf, gam) for H in exts]
                            gm = min(ep)
                            for i, p in enumerate(ep):
                                if p == gm:
                                    pR = phi_cost(left_galois_residual(A, exts[i]), A_m, A2_m, wf, gam)
                                    if pR > gm:
                                        sc_gamma_viols.append((n, g_idx, str(gam), str(gm), str(pR)))
                                        print(f"  *** EXHAUSTIVE SC GAMMA={gam} VIOLATION! n={n} g#{g_idx}: {gm} < {pR} ***")
                                        break

        print(
            f"  n={n}: total non-iso SC girth>3 = {len(all_sc)} ({time.time()-t0:.1f}s) | "
            f"M3_feas={n_m3_feas}, all_f3_feas={n_allf3_feas} (twin-free={n_non_blowup_f3}), M3_only={n_m3_only}"
        )

    print("\n  ALL-SET f_3>=0 STRONGLY CONNECTED CATALOG (n=4,5,6):")
    for n, gi, arcs, ht, w_ex, strict in all_f3_catalog:
        if not ht:
            print(f"    TWIN-FREE n={n} g#{gi}: arcs={arcs}, w_ex={w_ex}")
    print(f"  Total catalog entries: {len(all_f3_catalog)} (twin-free: {sum(1 for x in all_f3_catalog if not x[3])})")
    print(f"  EXHAUSTIVE n=4..6 SUMMARY: SC_M3_viols={len(sc_m3_viols)}, SC_ALLF3_viols={len(sc_allf3_viols)}, SC_gamma_viols={len(sc_gamma_viols)}")
    return sc_m3_viols, sc_allf3_viols, sc_gamma_viols, all_f3_catalog


def part2_lazy_cut_all_f3_cpsat():
    """LAZY-CUT CP-SAT Direct Hunter for ALL-SET f_3(X) >= 0 (unit weights, n = 6, 7, 8, 9)!
    Searches for girth->3 A (both SC=True and SC=False!) and maximal HHA-free H with:
      - Phi(H) <= Phi(RA) (necessary for global minimizer!)
      - Phi(R) >= Phi(H) + 1
      - ALL-SET f_3(X) >= 0 enforced via exact lazy cutting planes!
    """
    print("\n" + "=" * 78)
    print("PART 2: LAZY-CUT ALL-SET f_3(X) >= 0 CP-SAT HUNTER (n = 6..9, SC & NON-SC)")
    print("=" * 78)
    hits = []

    for force_sc in [True, False]:
        for n in [6, 7, 8, 9]:
            model = cp_model.CpModel()
            a = {(i, j): (model.NewConstant(1) if i == j else model.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
            h = {(i, j): (model.NewConstant(1) if i == j else model.NewBoolVar(f"h_{i}_{j}")) for i in range(n) for j in range(n)}
            for i in range(n):
                for j in range(n):
                    if i != j:
                        model.AddImplication(a[(i, j)], h[(i, j)])
            for i in range(n):
                for j in range(i + 1, n):
                    model.Add(h[(i, j)] + h[(j, i)] <= 1)
            for i in range(n):
                for k in range(n):
                    if i != k:
                        for j in range(n):
                            if j != i and j != k:
                                model.Add(h[(i, j)] + h[(j, k)] + a[(k, i)] <= 2)

            if force_sc:
                d_out = [model.NewIntVar(0 if i == 0 else 1, 0 if i == 0 else n - 1, f"do_{i}") for i in range(n)]
                d_in = [model.NewIntVar(0 if i == 0 else 1, 0 if i == 0 else n - 1, f"di_{i}") for i in range(n)]
                for v in range(1, n):
                    po = []
                    pi = []
                    for u in range(n):
                        if u == v:
                            continue
                        fo = model.NewBoolVar(f"po_{u}_{v}")
                        model.AddImplication(fo, a[(u, v)])
                        model.Add(d_out[v] >= d_out[u] + 1).OnlyEnforceIf(fo)
                        po.append(fo)
                        fi = model.NewBoolVar(f"pi_{v}_{u}")
                        model.AddImplication(fi, a[(v, u)])
                        model.Add(d_in[v] >= d_in[u] + 1).OnlyEnforceIf(fi)
                        pi.append(fi)
                    model.Add(sum(po) == 1)
                    model.Add(sum(pi) == 1)

            # A^2 and A^3 (reflexive)
            a2 = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        a2[(i, j)] = model.NewConstant(1)
                    else:
                        v = model.NewBoolVar(f"a2_{i}_{j}")
                        ps = [a[(i, j)]]
                        for k in range(n):
                            if k == i or k == j:
                                continue
                            p = model.NewBoolVar(f"p2_{i}_{k}_{j}")
                            model.AddBoolAnd([a[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                            model.AddBoolOr([a[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                            ps.append(p)
                        model.AddBoolOr(ps).OnlyEnforceIf(v)
                        for p in ps:
                            model.AddImplication(p, v)
                        a2[(i, j)] = v

            a3 = {}
            for i in range(n):
                for j in range(n):
                    if i == j:
                        a3[(i, j)] = model.NewConstant(1)
                    else:
                        v = model.NewBoolVar(f"a3_{i}_{j}")
                        ps = [a2[(i, j)]]
                        for k in range(n):
                            if k == i or k == j:
                                continue
                            p = model.NewBoolVar(f"p3_{i}_{k}_{j}")
                            model.AddBoolAnd([a2[(i, k)], a[(k, j)]]).OnlyEnforceIf(p)
                            model.AddBoolOr([a2[(i, k)].Not(), a[(k, j)].Not()]).OnlyEnforceIf(p.Not())
                            ps.append(p)
                        model.AddBoolOr(ps).OnlyEnforceIf(v)
                        for p in ps:
                            model.AddImplication(p, v)
                        a3[(i, j)] = v

            # Singleton M_3 1 >= 0
            for i in range(n):
                model.Add(3 * sum(a[(i, j)] for j in range(n) if j != i) - sum(a3[(i, j)] for j in range(n) if j != i) >= 0)

            # H maximal HHA-free
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    blks = [h[(i, j)], h[(j, i)]]
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        b1 = model.NewBoolVar(f"b1_{i}_{j}_{k}")
                        model.AddBoolAnd([h[(j, k)], a[(k, i)]]).OnlyEnforceIf(b1)
                        model.AddBoolOr([h[(j, k)].Not(), a[(k, i)].Not()]).OnlyEnforceIf(b1.Not())
                        blks.append(b1)
                        b2 = model.NewBoolVar(f"b2_{i}_{j}_{k}")
                        model.AddBoolAnd([h[(k, i)], a[(j, k)]]).OnlyEnforceIf(b2)
                        model.AddBoolOr([h[(k, i)].Not(), a[(j, k)].Not()]).OnlyEnforceIf(b2.Not())
                        blks.append(b2)
                    model.AddBoolOr(blks)

            # R = A \ H
            r = {}
            for v in range(n):
                for y in range(n):
                    if v == y:
                        r[(v, y)] = model.NewConstant(1)
                    else:
                        rv = model.NewBoolVar(f"r_{v}_{y}")
                        imps = []
                        for u in range(n):
                            imp = model.NewBoolVar(f"imp_{v}_{y}_{u}")
                            model.AddBoolOr([a[(u, v)].Not(), h[(u, y)]]).OnlyEnforceIf(imp)
                            model.AddImplication(a[(u, v)].Not(), imp)
                            model.AddImplication(h[(u, y)], imp)
                            imps.append(imp)
                        model.AddBoolAnd(imps).OnlyEnforceIf(rv)
                        model.AddBoolOr([x.Not() for x in imps]).OnlyEnforceIf(rv.Not())
                        r[(v, y)] = rv

            # RA = R * A
            ra = {}
            for v in range(n):
                for y in range(n):
                    if v == y:
                        ra[(v, y)] = model.NewConstant(1)
                    else:
                        rav = model.NewBoolVar(f"ra_{v}_{y}")
                        ps = []
                        for x in range(n):
                            p = model.NewBoolVar(f"rap_{v}_{x}_{y}")
                            model.AddBoolAnd([r[(v, x)], a[(x, y)]]).OnlyEnforceIf(p)
                            model.AddBoolOr([r[(v, x)].Not(), a[(x, y)].Not()]).OnlyEnforceIf(p.Not())
                            ps.append(p)
                        model.AddBoolOr(ps).OnlyEnforceIf(rav)
                        for p in ps:
                            model.AddImplication(p, rav)
                        ra[(v, y)] = rav

            def build_phi(rel_d, tag):
                terms = []
                for v in range(n):
                    for y in range(n):
                        if y == v:
                            continue
                        o1 = model.NewBoolVar(f"{tag}o1_{v}_{y}")
                        c1 = []
                        for x in range(n):
                            p = model.NewBoolVar(f"{tag}p1_{v}_{x}_{y}")
                            model.AddBoolAnd([rel_d[(v, x)], a[(x, y)]]).OnlyEnforceIf(p)
                            model.AddBoolOr([rel_d[(v, x)].Not(), a[(x, y)].Not()]).OnlyEnforceIf(p.Not())
                            c1.append(p)
                        model.AddBoolOr(c1).OnlyEnforceIf(o1)
                        for c in c1:
                            model.AddImplication(c, o1)
                        b1 = model.NewBoolVar(f"{tag}b1_{v}_{y}")
                        model.AddBoolAnd([o1, rel_d[(v, y)].Not()]).OnlyEnforceIf(b1)
                        model.AddBoolOr([o1.Not(), rel_d[(v, y)]]).OnlyEnforceIf(b1.Not())

                        o2 = model.NewBoolVar(f"{tag}o2_{v}_{y}")
                        c2 = []
                        for x in range(n):
                            p = model.NewBoolVar(f"{tag}p2_{v}_{x}_{y}")
                            model.AddBoolAnd([rel_d[(v, x)], a2[(x, y)]]).OnlyEnforceIf(p)
                            model.AddBoolOr([rel_d[(v, x)].Not(), a2[(x, y)].Not()]).OnlyEnforceIf(p.Not())
                            c2.append(p)
                        model.AddBoolOr(c2).OnlyEnforceIf(o2)
                        for c in c2:
                            model.AddImplication(c, o2)
                        b2 = model.NewBoolVar(f"{tag}b2_{v}_{y}")
                        model.AddBoolAnd([o2, rel_d[(v, y)].Not()]).OnlyEnforceIf(b2)
                        model.AddBoolOr([o2.Not(), rel_d[(v, y)]]).OnlyEnforceIf(b2.Not())
                        terms.append(b1)
                        terms.append(b2)
                return sum(terms)

            phi_H = build_phi(h, "H")
            phi_R = build_phi(r, "R")
            phi_RA = build_phi(ra, "RA")

            # NECESSARY FOR GLOBAL MINIMIZER: Phi(H) <= Phi(RA) AND Phi(R) >= Phi(H) + 1!
            model.Add(phi_H <= phi_RA)
            model.Add(phi_R >= phi_H + 1)

            # Lazy cutting-plane loop adding exact subset f_3(X) >= 0 cuts!
            added_masks = set()
            cuts_added = 0
            status_summary = "UNKNOWN"
            for it in range(40):
                solver = cp_model.CpSolver()
                solver.parameters.max_time_in_seconds = 10.0
                solver.parameters.num_search_workers = 4
                st = solver.Solve(model)
                if st == cp_model.INFEASIBLE:
                    status_summary = f"PROVED UNSAT after {cuts_added} lazy f_3 cuts!"
                    break
                if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                    status_summary = f"TIMEOUT after {cuts_added} lazy f_3 cuts"
                    break
                A = [[int(solver.Value(a[(i, j)])) for j in range(n)] for i in range(n)]
                H = [[int(solver.Value(h[(i, j)])) for j in range(n)] for i in range(n)]
                w1 = [Fraction(1)] * n
                ok_f3, worst = check_all_set_f3_nonneg(A, w1)
                if ok_f3:
                    # FOUND A TRUE ALL-SET f_3 >= 0 SOLUTION WITH Phi(H) <= Phi(RA) AND Phi(R) > Phi(H)!!
                    A2_m = rel_masks(rel_mul(A, A))
                    A_m = rel_masks(A)
                    R = left_galois_residual(A, H)
                    pH = phi_cost(H, A_m, A2_m, w1)
                    pR = phi_cost(R, A_m, A2_m, w1)
                    pRA = phi_cost(rel_mul(R, A), A_m, A2_m, w1)
                    H_opt, opt_ok = exact_global_min_H_cpsat(A, [1] * n, time_limit=6.0)
                    pH_opt = phi_cost(H_opt, A_m, A2_m, w1)
                    pR_opt = phi_cost(left_galois_residual(A, H_opt), A_m, A2_m, w1)
                    print(
                        f"  !!! ALL-SET f_3>=0 HIT (SC={force_sc}, n={n}, it={it}): "
                        f"maxH Phi(H)={pH} <= Phi(RA)={pRA} < Phi(R)={pR} | GMIN: Phi(H*)={pH_opt}, Phi(R*)={pR_opt} !!!"
                    )
                    hits.append({
                        "force_sc": force_sc,
                        "n": n,
                        "SC": is_sc(A),
                        "A": A,
                        "H": H,
                        "phi_H": str(pH),
                        "phi_RA": str(pRA),
                        "phi_R": str(pR),
                        "gmin_H": str(pH_opt),
                        "gmin_R": str(pR_opt),
                    })
                    if pR_opt > pH_opt:
                        status_summary = f"*** GLOBAL MINIMIZER COUNTEREXAMPLE FOUND! Phi(H*)={pH_opt} < Phi(R*)={pR_opt} ***"
                        break
                    # Forbid this exact A to keep hunting for a true global-minimizer violation!
                    lits = [a[(i, j)].Not() if A[i][j] else a[(i, j)] for i in range(n) for j in range(n) if i != j]
                    model.AddBoolOr(lits)
                    continue

                # Add ALL violated subsets (up to 6 per iteration) as exact CP-SAT cuts!
                A_m = rel_masks(A)
                A3_m = rel_masks(rel_mul(rel_mul(A, A), A))
                viol_masks = []
                for mask in range(1, (1 << n) - 1):
                    if mask in added_masks:
                        continue
                    b1 = bin(set_out(mask, A_m, n) & ~mask).count("1")
                    b3 = bin(set_out(mask, A3_m, n) & ~mask).count("1")
                    if 3 * b1 - b3 < 0:
                        viol_masks.append((3 * b1 - b3, mask))
                viol_masks.sort()
                for _, mask in viol_masks[:6]:
                    added_masks.add(mask)
                    cuts_added += 1
                    X = [i for i in range(n) if (mask >> i) & 1]
                    comp = [j for j in range(n) if not ((mask >> j) & 1)]
                    o1_vars = []
                    o3_vars = []
                    for y in comp:
                        u1 = model.NewBoolVar(f"c{cuts_added}_o1_{y}")
                        l1 = [a[(x, y)] for x in X]
                        model.AddBoolOr(l1).OnlyEnforceIf(u1)
                        for lv in l1:
                            model.AddImplication(lv, u1)
                        o1_vars.append(u1)

                        u3 = model.NewBoolVar(f"c{cuts_added}_o3_{y}")
                        l3 = [a3[(x, y)] for x in X]
                        model.AddBoolOr(l3).OnlyEnforceIf(u3)
                        for lv in l3:
                            model.AddImplication(lv, u3)
                        o3_vars.append(u3)
                    model.Add(3 * sum(o1_vars) - sum(o3_vars) >= 0)
            else:
                status_summary = f"ITER_LIMIT after {cuts_added} lazy f_3 cuts"
            print(f"  SC={str(force_sc):5s} n={n}: {status_summary}")
    return hits


def main():
    t0 = time.time()
    rng = random.Random(20270117)
    sc_m3, sc_f3, sc_gam, cat = part1_exhaustive_n456(rng)
    hits = part2_lazy_cut_all_f3_cpsat()
    out = {
        "sc_m3_viols_n456": sc_m3,
        "sc_allf3_viols_n456": sc_f3,
        "sc_gamma_viols_n456": sc_gam,
        "lazy_cut_hits": hits,
    }
    (Path(__file__).resolve().parent / "m3_red_attack4_results.json").write_text(json.dumps(out, indent=2))
    print(f"\nM3-RED Attack 4 finished in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
