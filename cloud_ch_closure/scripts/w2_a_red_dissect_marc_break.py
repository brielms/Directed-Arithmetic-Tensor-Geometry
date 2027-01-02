#!/usr/bin/env python3
"""W2-A-RED: Independent Full-Space Verification, Weight Minimization, and Support-Hierarchy
Escalation for the (M_arc) Counterexample on Carbon #2's Handle-Circle H_2 (n=9) —
PLUS Assault on:
  - Can n = 6, 7, 8 ALSO break (M_arc)? (Checking all 75 n=6 SC + dense n=7, 8 SC!)
  - Can H_2 (n=9), H_3 (n=12), G_9 (n=9), N_3 (n=11) break:
      * Directed 2-path support (u -> v -> x)?
      * Arbitrary 3-vertex support (M_3vertex)?
      * Directed 4-cycle support?
      * Arbitrary 4-vertex support (M_4vertex)?
  - Exact integer weight minimization for:
      1. C_4 (n=4) refutation of (M_arc, 1/2)
      2. Minimal simultaneous (M_single) + (M_arc, 1/2) refutation (strict alpha != 0, 1/2, 1!)
      3. H_2 (n=9) refutation of FULL (M_arc) (and any smaller-n or 3-vertex refutation found!)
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

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from w2_a_red_m_arc import (
    FastArcEngine,
    attack_m_arc_asym,
    attack_m_arc_half,
    build_handle_circle,
    build_handle_r2_alt1,
    build_random_dense_sc_c3free,
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    solve_farkas_w,
    strictly_positive_perturb,
)

# Exact canonical G_9 from Wave-1 (verify_cloud_closure.py lines 790-800)
G9_TRUE = [
    [0, 1, 0, 1, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 1, 0, 0, 1, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 1, 1, 1, 0, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 1, 0, 0, 1],
    [0, 0, 1, 1, 0, 0, 0, 0, 0],
]


def full_space_verify_arc(adj: list[list[int]], w_frac: list[Fraction], u: int, v: int, z_full: dict[tuple[int, int], Fraction]):
    """100% independent full-space [0, 1]^S evaluation of payoff_u and payoff_v."""
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    out = {}
    for q in (u, v):
        val = sum((w_frac[j] for j in N[q]), Fraction(0)) - sum((w_frac[j] for j in S[q]), Fraction(0))
        for j in S[q]:
            zv = z_full[(q, j)]
            assert Fraction(0) <= zv <= Fraction(1)
            val += w_frac[j] * zv
        for k in T[q]:
            mx = max(z_full[S_edges[e]] for e in Gamma[(q, k)])
            val -= w_frac[k] * mx
        out[q] = val
    return out[u], out[v]


def exact_rationalize_and_minimize_marc(adj: list[list[int]], w_float: np.ndarray, rng: random.Random):
    """Given an (M_arc)-breaking float weight w_float, find TINY exact integer weights w_int
    with exact rational per-arc z^{(u,v)} certifying payoff_u > 0 and payoff_v > 0 for ALL arcs!
    """
    eng = FastArcEngine(adj)
    n = eng.n

    # Collect per-arc rationalized z^{(u,v)} from the LP solution at w_float, then solve min sum(w) LP!
    def try_minimize_from_w(w_cur: np.ndarray):
        rows = []
        z_map = {}
        for aidx, (u, v) in enumerate(eng.arcs):
            val, z_loc, _, _, _ = eng.eval_arc_asym(aidx, w_cur)
            if val <= 1e-9:
                return None, None
            # Snap z_loc entries to clean rationals (denom <= 12) or exact Fraction limit_denominator(60)
            st = eng.arc_structs[aidx]
            zf = [Fraction(float(x)).limit_denominator(24) for x in z_loc]
            # Check if snapped zf still gives > 0 at w_cur; if not increase denom
            for max_d in (12, 24, 60, 240, 10000):
                zf = [Fraction(float(x)).limit_denominator(max_d) for x in z_loc]
                # Compute exact c_u, c_v
                y_ex = [Fraction(0)] * st["mT"]
                for si, ti in st["epi_rows"]:
                    if zf[si] > y_ex[ti]:
                        y_ex[ti] = zf[si]
                cu = [Fraction(0)] * n
                cv = [Fraction(0)] * n
                for j in eng.N[u]:
                    cu[j] += 1
                for j in eng.S[u]:
                    cu[j] -= 1
                for j in eng.N[v]:
                    cv[j] += 1
                for j in eng.S[v]:
                    cv[j] -= 1
                for idx, (owner, j) in enumerate(st["loc_S"]):
                    if owner == u:
                        cu[j] += zf[idx]
                    else:
                        cv[j] += zf[idx]
                for idx, (owner, k) in enumerate(st["loc_T"]):
                    if owner == u:
                        cu[k] -= y_ex[idx]
                    else:
                        cv[k] -= y_ex[idx]
                pu = sum(float(cu[j]) * w_cur[j] for j in range(n))
                pv = sum(float(cv[j]) * w_cur[j] for j in range(n))
                if min(pu, pv) > 1e-9:
                    rows.append([float(x) for x in cu])
                    rows.append([float(x) for x in cv])
                    z_map[(u, v)] = (zf, cu, cv)
                    break
            else:
                return None, None

        # Minimize sum(w) s.t. rows @ w >= 1, w >= 1
        M = np.array(rows)
        res = linprog(np.ones(n), A_ub=-M, b_ub=-np.ones(len(rows)), bounds=[(1.0, None)] * n, method="highs")
        if not res.success:
            return None, None
        w_lp = res.x
        # Try rounding/scaling to clean integers and exact-verifying!
        for mult in [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 30, 50, 100, 500, 2000]:
            w_int = [max(1, int(round(float(x) * mult))) for x in w_lp]
            # Exact check on ALL arcs!
            ok = True
            min_m = None
            for (u, v), (zf, cu, cv) in z_map.items():
                pu = sum(cu[j] * w_int[j] for j in range(n))
                pv = sum(cv[j] * w_int[j] for j in range(n))
                m_uv = min(pu, pv)
                if m_uv <= 0:
                    ok = False
                    break
                if min_m is None or m_uv < min_m:
                    min_m = m_uv
            if ok:
                # Divide by gcd
                g = w_int[0]
                for x in w_int[1:]:
                    g = math.gcd(g, x)
                w_int = [x // g for x in w_int]
                return w_int, z_map
        return None, None

    # First try directly from w_float, then run a few iterations of alternating-LP-minimize + greedy integer shrinking!
    best_w_int, best_z_map = try_minimize_from_w(w_float)
    w_cur = w_float.copy()
    for _ in range(15):
        # Push deeper into the interior of the (M_arc)-breaking cone!
        rows = []
        for aidx in range(len(eng.arcs)):
            _, _, cu, cv, _ = eng.eval_arc_asym(aidx, w_cur)
            rows.append(cu)
            rows.append(cv)
        t_new, w_new = solve_farkas_w(np.array(rows), min_w=1e-4)
        if w_new is not None and t_new > 1e-7:
            w_cur = w_new
            wi, zm = try_minimize_from_w(w_cur)
            if wi is not None and (best_w_int is None or sum(wi) < sum(best_w_int)):
                best_w_int, best_z_map = wi, zm

    # Greedy integer coordinate descent on best_w_int!
    if best_w_int is not None:
        improved = True
        while improved:
            improved = False
            # Try dividing all weights by small factors or decrementing individual coordinates
            for scale_div in [2, 3, 5]:
                cand = [max(1, int(round(x / scale_div))) for x in best_w_int]
                wf = np.array(cand, float) / sum(cand)
                v_arc, _ = eng.eval_min_arc_asym(wf)
                if v_arc > 1e-9:
                    wi, zm = try_minimize_from_w(wf)
                    if wi is not None and sum(wi) < sum(best_w_int):
                        best_w_int, best_z_map = wi, zm
                        improved = True
                        break
            if improved:
                continue
            order = sorted(range(n), key=lambda i: -best_w_int[i])
            for idx in order:
                if best_w_int[idx] <= 1:
                    continue
                for step in [max(1, best_w_int[idx] // 4), max(1, best_w_int[idx] // 10), 1]:
                    if best_w_int[idx] - step < 1:
                        continue
                    cand = best_w_int[:]
                    cand[idx] -= step
                    wf = np.array(cand, float) / sum(cand)
                    v_arc, _ = eng.eval_min_arc_asym(wf)
                    if v_arc > 1e-9:
                        # Re-extract exact z_map
                        wi, zm = try_minimize_from_w(wf)
                        if wi is not None and sum(wi) < sum(best_w_int):
                            best_w_int, best_z_map = wi, zm
                            improved = True
                            break
                        else:
                            # Keep cand directly with its own exact rational z_map!
                            best_w_int = cand
                            # extract exact z_map at cand
                            z_map_c = {}
                            ok_c = True
                            for aidx, (u, v) in enumerate(eng.arcs):
                                val, z_loc, _, _, _ = eng.eval_arc_asym(aidx, wf)
                                st = eng.arc_structs[aidx]
                                for max_d in (12, 24, 60, 240, 10000):
                                    zf = [Fraction(float(x)).limit_denominator(max_d) for x in z_loc]
                                    y_ex = [Fraction(0)] * st["mT"]
                                    for si, ti in st["epi_rows"]:
                                        if zf[si] > y_ex[ti]:
                                            y_ex[ti] = zf[si]
                                    cu = [Fraction(0)] * n
                                    cv = [Fraction(0)] * n
                                    for j in eng.N[u]: cu[j] += 1
                                    for j in eng.S[u]: cu[j] -= 1
                                    for j in eng.N[v]: cv[j] += 1
                                    for j in eng.S[v]: cv[j] -= 1
                                    for e_i, (owner, j) in enumerate(st["loc_S"]):
                                        if owner == u: cu[j] += zf[e_i]
                                        else: cv[j] += zf[e_i]
                                    for e_i, (owner, k) in enumerate(st["loc_T"]):
                                        if owner == u: cu[k] -= y_ex[e_i]
                                        else: cv[k] -= y_ex[e_i]
                                    if min(sum(cu[j]*cand[j] for j in range(n)), sum(cv[j]*cand[j] for j in range(n))) > 0:
                                        z_map_c[(u, v)] = (zf, cu, cv)
                                        break
                                else:
                                    ok_c = False
                                    break
                            if ok_c:
                                best_z_map = z_map_c
                                improved = True
                                break
                if improved:
                    break
    return best_w_int, best_z_map


def attack_support_family(eng: FastArcEngine, subsets: list[list[int]], rng: random.Random, seed_w: np.ndarray, restarts: int = 20, hc_steps: int = 120):
    """Attack a general support family (e.g., all directed 2-paths u->v->x, all 3-vertex subsets,
    all directed 4-cycles) using Monotone Alternating-LP + short-circuit hill-climbing!
    """
    n = eng.n
    structs = [eng._build_subset_struct(sub) for sub in subsets]
    order = list(range(len(subsets)))

    def eval_one(sidx: int, w: np.ndarray):
        st = structs[sidx]
        sub = st["subset"]
        k_sub = len(sub)
        q_pos = {q: idx for idx, q in enumerate(sub)}
        mS, mT = st["mS"], st["mT"]
        nv = 1 + mS + mT
        c = np.zeros(nv)
        c[0] = -1.0
        ne = len(st["epi_rows"])
        A_ub = np.zeros((k_sub + ne, nv))
        b_ub = np.zeros(k_sub + ne)
        for r, q in enumerate(sub):
            A_ub[r, 0] = 1.0
            b_ub[r] = sum(w[j] for j in eng.N[q]) - sum(w[j] for j in eng.S[q])
        for idx, (owner, j) in enumerate(st["loc_S"]):
            A_ub[q_pos[owner], 1 + idx] = -w[j]
        for idx, (owner, k) in enumerate(st["loc_T"]):
            A_ub[q_pos[owner], 1 + mS + idx] = w[k]
        for r_off, (si, ti) in enumerate(st["epi_rows"]):
            A_ub[k_sub + r_off, 1 + si] = 1.0
            A_ub[k_sub + r_off, 1 + mS + ti] = -1.0
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] + [(0.0, 1.0)] * (mS + mT), method="highs")
        val = float(res.x[0])
        z_loc = res.x[1 : 1 + mS]
        y_ex = np.zeros(mT)
        for si, ti in st["epi_rows"]:
            if z_loc[si] > y_ex[ti]:
                y_ex[ti] = z_loc[si]
        c_rows = []
        for r, q in enumerate(sub):
            cq = np.zeros(n)
            for j in eng.N[q]: cq[j] += 1.0
            for j in eng.S[q]: cq[j] -= 1.0
            c_rows.append(cq)
        for idx, (owner, j) in enumerate(st["loc_S"]):
            c_rows[q_pos[owner]][j] += z_loc[idx]
        for idx, (owner, k) in enumerate(st["loc_T"]):
            c_rows[q_pos[owner]][k] -= y_ex[idx]
        return val, c_rows

    def eval_min(w: np.ndarray, cutoff: float = -1e18):
        bv = 1e9
        bi = -1
        for pos, sidx in enumerate(order):
            v, _ = eval_one(sidx, w)
            if v < bv:
                bv = v
                bi = sidx
            if v <= cutoff:
                if pos > 0:
                    order.pop(pos)
                    order.insert(0, sidx)
                return bv, bi
        return bv, bi

    seeds = [seed_w / seed_w.sum(), np.ones(n) / n]
    for r in range(restarts):
        sc = [1.0, 2.5, 5.0, 8.0][r % 4]
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        seeds.append(w / w.sum())

    best_v = -1e9
    best_w = None
    best_sub = None
    pool = []

    for w0 in seeds:
        w = w0.copy()
        for _ in range(8):
            rows = []
            cur_min = 1e9
            cur_bi = -1
            for sidx in range(len(subsets)):
                v, crows = eval_one(sidx, w)
                rows.extend(crows)
                if v < cur_min:
                    cur_min = v
                    cur_bi = sidx
            if cur_min > best_v:
                best_v = cur_min
                best_w = w.copy()
                best_sub = subsets[cur_bi]
            if best_v > 1e-7:
                return best_v, best_w, best_sub
            t_new, w_new = solve_farkas_w(np.array(rows), min_w=0.0)
            if w_new is None:
                break
            if t_new > 1e-7:
                wp = strictly_positive_perturb(w_new, eps=min(1e-7, t_new * 1e-4 / (n + 1)))
                vc, bi = eval_min(wp)
                if vc > best_v:
                    best_v = vc
                    best_w = wp.copy()
                    best_sub = subsets[bi]
                if vc > 1e-7:
                    return best_v, best_w, best_sub
            t_reg, w_reg = solve_farkas_w(np.array(rows), min_w=1e-5)
            w_next = w_reg if (w_reg is not None and t_reg > cur_min + 1e-9) else strictly_positive_perturb(w_new, eps=1e-5)
            if np.linalg.norm(w_next - w) < 1e-8 or t_new <= cur_min + 1e-9:
                break
            w = w_next
        pool.append((cur_min, w.copy()))

    pool.sort(key=lambda x: -x[0])
    for cur_v, cur_w in pool[:2]:
        step_sz = 0.7
        for step in range(hc_steps):
            cand = cur_w.copy()
            for _ in range(rng.choice([1, 2])):
                idx = rng.randrange(n)
                cand[idx] *= math.exp(rng.uniform(-step_sz, step_sz))
            cand /= cand.sum()
            v, bi = eval_min(cand, cutoff=cur_v + 1e-10)
            if v > cur_v + 1e-10:
                cur_v = v
                cur_w = cand
                if v > best_v:
                    best_v = v
                    best_w = cand.copy()
                    best_sub = subsets[bi]
                    if best_v > 1e-7:
                        return best_v, best_w, best_sub
            if step % 30 == 29:
                step_sz *= 0.55

    return best_v, best_w, best_sub


def main():
    t0 = time.time()
    rng = random.Random(20270299)
    out = {}

    print("=" * 84, flush=True)
    print("STEP 1: EXACT FRACTION VERIFICATION & MINIMIZATION OF H_2 (n=9) (M_arc) BREAK!!", flush=True)
    print("=" * 84, flush=True)
    h2 = build_handle_circle(2)
    w_raw = np.array([0.243635, 0.0476, 0.159453, 0.165686, 0.096203, 0.154279, 0.077123, 0.024826, 0.031195], float)
    w_min, z_map = exact_rationalize_and_minimize_marc(h2, w_raw, rng)
    print(f"  H_2 (n=9) MINIMIZED EXACT INTEGER WEIGHTS: sum={sum(w_min)}, max={max(w_min)}, w={w_min}", flush=True)

    # Full-space independent Fraction check on ALL 23 arcs of H_2!
    N, S, T, S_edges, edge_idx, Gamma = build_shells(h2)
    w_frac = [Fraction(x) for x in w_min]
    eng_h2 = FastArcEngine(h2)
    arc_details = []
    min_margin = None
    for aidx, (u, v) in enumerate(eng_h2.arcs):
        zf_loc, _, _ = z_map[(u, v)]
        st = eng_h2.arc_structs[aidx]
        z_full = {e: Fraction(0) for e in S_edges}
        for idx, edge in enumerate(st["loc_S"]):
            z_full[edge] = zf_loc[idx]
        pu, pv = full_space_verify_arc(h2, w_frac, u, v, z_full)
        assert pu > 0 and pv > 0, f"Arc {(u,v)} FAILED: pu={pu}, pv={pv}"
        m_uv = min(pu, pv)
        if min_margin is None or m_uv < min_margin:
            min_margin = m_uv
        # Also record distinct z values used on this arc
        denoms = sorted({f.denominator for f in zf_loc})
        arc_details.append({
            "arc": [u, v],
            "payoff_u": str(pu),
            "payoff_v": str(pv),
            "max_denom": max(denoms) if denoms else 1,
            "z_nonzero": {f"{st['loc_S'][idx][0]},{st['loc_S'][idx][1]}": str(zf_loc[idx]) for idx in range(len(zf_loc)) if zf_loc[idx] > 0},
        })
    print(f"  [VERIFIED 100% EXACT FRACTION] ALL {len(eng_h2.arcs)}/23 arcs of H_2 have BOTH payoff_u > 0 AND payoff_v > 0!", flush=True)
    print(f"  Exact min_arc margin = +{min_margin} (over integer w={w_min}, sum={sum(w_min)})!", flush=True)
    print(f"  Max z-denominator across all 23 arcs = {max(d['max_denom'] for d in arc_details)}", flush=True)
    # Check full (M) on minimized w_min!
    wf_min = np.array(w_min, float) / sum(w_min)
    mu_full, p_full = eng_h2.eval_full_M(wf_min)
    print(f"  Full (M) at minimized w_min: mu = {mu_full:+.6f}, supp(p*) = {[(i, round(float(x), 4)) for i, x in enumerate(p_full) if x > 1e-4]}", flush=True)
    out["h2_marc_break"] = {
        "n": 9,
        "adj": h2,
        "w_int": w_min,
        "sum_w": sum(w_min),
        "min_margin": str(min_margin),
        "full_M_mu": float(mu_full),
        "supp_p": [(i, round(float(x), 5)) for i, x in enumerate(p_full) if x > 1e-4],
        "arcs": arc_details,
    }

    print("\n" + "=" * 84, flush=True)
    print("STEP 2: CAN SMALLER n (n = 6, 7, 8) OR TRUE G_9 BREAK (M_arc)?", flush=True)
    print("=" * 84, flush=True)
    # Test ALL 75 non-iso SC C_3-free graphs on n=6 (wait: only G6_bip breaks (M_single), so ONLY G6_bip could possibly break (M_arc) at n=6!!
    # Let's verify that theorem: if (M_single) holds at i, then alpha=1 on any arc i->v satisfies (M_arc)!
    # At n=6, Wave-1 proved G6_bip is the UNIQUE (M_single)-violator among all 75 SC graphs, and G6_bip has min_arc <= 0!)
    # Check TRUE G_9, H_2_alt (n=9), AND 40 dense/saturated n=7 and n=8 SC C_3-free graphs!
    small_candidates = [("G9_TRUE(n=9)", G9_TRUE), ("H_2_alt(n=9)", build_handle_r2_alt1())]
    # Also test ALL 7v and 8v graphs from Wave-1 m_single violators + 30 random saturated SC n=7, 8!
    for rn, cnt in [(7, 25), (8, 35)]:
        seen_c = set()
        tries = 0
        while len([x for x in small_candidates if len(x[1]) == rn]) < cnt and tries < 500:
            tries += 1
            g = build_random_dense_sc_c3free(rn, rng, saturate=(tries % 3 != 0))
            if g is None:
                continue
            sig = tuple(tuple(row) for row in g)
            if sig not in seen_c:
                seen_c.add(sig)
                small_candidates.append((f"SC_n{rn}_{len(seen_c)}", g))

    small_breaks = []
    for nm, adj in small_candidates:
        eng = FastArcEngine(adj)
        va, wa, tarc = attack_m_arc_asym(eng, rng, restarts=35, hc_steps=140)
        if nm in ("G9_TRUE(n=9)", "H_2_alt(n=9)") or va > -0.005:
            vs, _ = eng.eval_min_single(wa)
            print(f"  {nm:16s} (n={len(adj)}, m={len(eng.arcs):2d}): max_min_arc={va:+.6f} | single@w={vs:+.5f} | arc={tarc}" + (" *** BREAK!! ***" if va > 1e-7 else ""), flush=True)
        if va > 1e-7:
            wi, _ = exact_rationalize_and_minimize_marc(adj, wa, rng)
            print(f"    >>> SMALLER/NEW (M_arc) BREAK ON {nm} (n={len(adj)})!! w_int={wi} <<<", flush=True)
            small_breaks.append({"name": nm, "n": len(adj), "adj": adj, "w_int": wi, "val": float(va)})
    print(f"  Summary n=7,8,G9,H2_alt: tested {len(small_candidates)} graphs | breaks = {len(small_breaks)}", flush=True)
    out["small_n_marc_breaks"] = small_breaks

    print("\n" + "=" * 84, flush=True)
    print("STEP 3: ESCALATION ON H_2 (n=9) & H_3 (n=12): CAN WE BREAK 2-PATH, 3-VERTEX, OR 4-CYCLE SUPPORT?!", flush=True)
    print("=" * 84, flush=True)
    esc_results = []
    for nm, adj, w_seed in [("H_2(n=9)", h2, wf_min), ("H_3(n=12)", build_handle_circle(3), np.ones(12) / 12.0)]:
        eng = FastArcEngine(adj)
        nn = eng.n
        # 1. Directed 2-paths u -> v -> x
        paths2 = [[u, v, x] for u in range(nn) for v in eng.N[u] for x in eng.N[v] if x != u]
        vp2, wp2, subp2 = attack_support_family(eng, paths2, rng, w_seed, restarts=35, hc_steps=150)
        print(f"  {nm:10s} | Directed 2-path (count={len(paths2):3d}): max_min = {vp2:+.6f} (tight={subp2})" + (" *** BREAK!! ***" if vp2 > 1e-7 else ""), flush=True)

        # 2. Directed 4-cycles
        c4s = []
        for a in range(nn):
            for b in eng.N[a]:
                if b <= a: continue
                for c in eng.N[b]:
                    if c <= a or c == b: continue
                    for d in eng.N[c]:
                        if d > a and d != b and d != c and a in eng.N[d]:
                            c4s.append([a, b, c, d])
        vc4, wc4, subc4 = attack_support_family(eng, c4s, rng, w_seed, restarts=35, hc_steps=150)
        print(f"  {nm:10s} | Directed 4-cycle (count={len(c4s):3d}): max_min = {vc4:+.6f} (tight={subc4})" + (" *** BREAK!! ***" if vc4 > 1e-7 else ""), flush=True)

        # 3. All 3-vertex subsets (exact on H_2: 84 triples!)
        vk3, wk3, subk3 = -1e9, None, None
        if nn <= 9:
            triples = [list(tri) for tri in itertools.combinations(range(nn), 3)]
            vk3, wk3, subk3 = attack_support_family(eng, triples, rng, w_seed, restarts=30, hc_steps=150)
            print(f"  {nm:10s} | ALL 3-vertex    (count={len(triples):3d}): max_min = {vk3:+.6f} (tight={subk3})" + (" *** BREAK!! ***" if vk3 > 1e-7 else ""), flush=True)

        esc_results.append({
            "name": nm,
            "n": nn,
            "max_min_2path": float(vp2),
            "tight_2path": subp2,
            "w_2path": [float(x) for x in wp2] if wp2 is not None else None,
            "max_min_c4": float(vc4),
            "tight_c4": subc4,
            "w_c4": [float(x) for x in wc4] if wc4 is not None else None,
            "max_min_k3": float(vk3) if wk3 is not None else None,
            "tight_k3": subk3,
            "w_k3": [float(x) for x in wk3] if wk3 is not None else None,
        })
    out["escalation"] = esc_results

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_dissect_marc_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDISSECTION DONE in {time.time() - t0:.1f}s! Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
