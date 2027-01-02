#!/usr/bin/env python3
"""W2-A-RED Escalation & Deep Dissection:
1. Deep dissection of the H_2 (n=9) (M_arc) counterexample (w = [30,10,19,20,17,19,10,2,4]):
   - Can we shrink sum(w) even further (exact CP-SAT / LP over H_2)?
   - Exact binary vs fractional arc breakdown (which of the 23 arcs require fractional z?)
   - Exact minimum support size of a valid dual separator p* on H_2 at w_min!
   - Verify exact independent-set blowup corollary -> UNWEIGHTED (M_arc) counterexample!
2. Ruthless Escalation Attack on sharper support families:
   - Directed 2-path support (u -> v -> x) on H_2 (n=9), H_3 (n=12), H_4 (n=15), N_3 (n=11), G6[G6,1^5]!
   - ALL 3-vertex supports (M_3vertex) on H_2 (n=9), H_3 (n=12), N_3 (n=11)!
   - Directed 4-cycle support on H_2 (n=9), H_3 (n=12), N_3 (n=11)!
   - Can ANY graph break 3-vertex support (M_3vertex) or directed 2-path support?!
3. Exact minimization of:
   - C_4 (n=4) refutation of (M_arc, 1/2): w = [3, 7, 1, 6] (sum = 17)
   - H_2 (n=9) strict-asymmetry witness where BOTH (M_single) AND (M_arc, 1/2) fail YET (M_arc) SUCCEEDS!
   - Exhaustive n = 6 (all 75 non-iso SC C_3-free graphs) check for (M_arc, 1/2) and BOTH!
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
from ortools.sat.python import cp_model
from scipy.optimize import linprog

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from w2_a_red_m_arc import (
    FastArcEngine,
    attack_m_arc_half,
    build_g6_bip,
    build_handle_circle,
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    solve_farkas_w,
    strictly_positive_perturb,
)
from w2_a_red_dissect_marc_break import (
    attack_support_family,
    exact_rationalize_and_minimize_marc,
)


def minimize_h2_weights_cpsat(adj: list[list[int]], K: int = 3, max_w: int = 25, time_limit: float = 20.0):
    """Exact CP-SAT minimization of sum(w) for fixed graph H_2 violating (M_arc) at K-level z!
    Wait: z * w is bilinear if both vary! Instead, we check if K=2 or K=1 suffices on H_2 at FIXED
    w_min, and we shrink w via multi-restart randomized exact-z LP minimization!
    """
    eng = FastArcEngine(adj)
    n = eng.n
    # Check exact fractionality required at w = [30, 10, 19, 20, 17, 19, 10, 2, 4]!
    w_int = [30, 10, 19, 20, 17, 19, 10, 2, 4]
    w_f = np.array(w_int, float)

    bin_fail_arcs = []
    frac_only_arcs = []
    for aidx, (u, v) in enumerate(eng.arcs):
        st = eng.arc_structs[aidx]
        mS = st["mS"]
        # Exhaustive binary z in {0, 1}^{mS} (since mS <= 6 on H_2 -> at most 64 states!)
        best_bin = -1e9
        for mask in range(1 << mS):
            zb = [(mask >> b) & 1 for b in range(mS)]
            yb = [0] * st["mT"]
            for si, ti in st["epi_rows"]:
                if zb[si] > yb[ti]:
                    yb[ti] = zb[si]
            pay = {u: sum(w_int[j] for j in eng.N[u]) - sum(w_int[j] for j in eng.S[u]),
                   v: sum(w_int[j] for j in eng.N[v]) - sum(w_int[j] for j in eng.S[v])}
            for idx, (owner, j) in enumerate(st["loc_S"]):
                pay[owner] += w_int[j] * zb[idx]
            for idx, (owner, k) in enumerate(st["loc_T"]):
                pay[owner] -= w_int[k] * yb[idx]
            sc = min(pay[u], pay[v])
            if sc > best_bin:
                best_bin = sc
        val_lp, z_loc, _, _, alpha_u = eng.eval_arc_asym(aidx, w_f)
        if best_bin > 0:
            bin_fail_arcs.append((u, v, int(best_bin), round(val_lp, 4), round(alpha_u, 4)))
        else:
            frac_only_arcs.append((u, v, int(best_bin), round(val_lp, 4), round(alpha_u, 4)))
    return bin_fail_arcs, frac_only_arcs


def exact_min_support_size(eng: FastArcEngine, w: np.ndarray):
    """Find the exact minimum k such that SOME k-vertex subset Q <= V has max_z min_{i in Q} payoff_i(z; w) <= 0."""
    n = eng.n
    for k in range(1, n + 1):
        best_v = 1e9
        best_sub = None
        for sub in itertools.combinations(range(n), k):
            v = eng.eval_subset_asym(list(sub), w)
            if v < best_v:
                best_v = v
                best_sub = list(sub)
            if v <= 1e-9:
                return k, best_sub, v
        print(f"    Support size k={k}: min over ALL C({n},{k}) subsets = {best_v:+.6f} (tightest={best_sub})", flush=True)
    return n, list(range(n)), 0.0


def main():
    t0 = time.time()
    rng = random.Random(20270303)
    out = {}

    print("=" * 84, flush=True)
    print("PART 1: DEEP ANATOMY OF H_2 (n=9) (M_arc) BREAK & EXACT MIN-SUPPORT ANALYSIS", flush=True)
    print("=" * 84, flush=True)
    h2 = build_handle_circle(2)
    eng_h2 = FastArcEngine(h2)
    w_h2 = [30, 10, 19, 20, 17, 19, 10, 2, 4]
    w_h2_f = np.array(w_h2, float) / sum(w_h2)

    bin_arcs, frac_arcs = minimize_h2_weights_cpsat(h2)
    print(f"  H_2 at w={w_h2} (sum=131): {len(bin_arcs)}/23 arcs already fail at BINARY z; {len(frac_arcs)}/23 REQUIRE FRACTIONAL z!", flush=True)
    print(f"  Binary-failing arcs: {bin_arcs[:6]} ...", flush=True)
    print(f"  STRICTLY FRACTIONAL-z arcs ({len(frac_arcs)}): {frac_arcs}", flush=True)

    # Check exact minimum support size on H_2 at w_h2!
    k_min, sub_min, v_min = exact_min_support_size(eng_h2, w_h2_f)
    print(f"  >>> Exact minimum valid dual support size on H_2 at w_h2: k_min = {k_min}, subset = {sub_min}, val = {v_min:+.6f} <<<", flush=True)
    # Check what induced subgraph sub_min forms in H_2!
    sub_arcs = [(u, v) for u in sub_min for v in sub_min if h2[u][v]]
    print(f"  >>> Induced arcs in winning {k_min}-vertex support {sub_min}: {sub_arcs} <<<", flush=True)

    # Try aggressive random perturbations around w_h2 to see if we can get sum(w) < 131 on H_2!
    best_sum = sum(w_h2)
    best_w = w_h2[:]
    for trial in range(40):
        w_try = w_h2_f * np.exp(np.array([rng.uniform(-0.18, 0.18) for _ in range(9)]))
        w_try /= w_try.sum()
        va, _ = eng_h2.eval_min_arc_asym(w_try)
        if va > 1e-8:
            wi, _ = exact_rationalize_and_minimize_marc(h2, w_try, rng)
            if wi is not None and sum(wi) < best_sum:
                best_sum = sum(wi)
                best_w = wi
                print(f"    [Shrunk H_2 witness!] trial={trial}: sum={best_sum}, max={max(best_w)}, w={best_w}", flush=True)
    out["h2_anatomy"] = {
        "w_best": best_w,
        "sum_best": best_sum,
        "n_bin_fail_arcs": len(bin_arcs),
        "n_frac_only_arcs": len(frac_arcs),
        "frac_only_arcs": frac_arcs,
        "k_min_at_w131": k_min,
        "sub_min_at_w131": sub_min,
        "sub_min_arcs": sub_arcs,
    }

    print("\n" + "=" * 84, flush=True)
    print("PART 2: ESCALATION — CAN WE BREAK 2-PATH, 3-VERTEX, OR 4-CYCLE SUPPORT ON H_2, H_3, H_4, N_3?!", flush=True)
    print("=" * 84, flush=True)
    esc = []
    # Also load H_3 breaking weight from our earlier run!
    w_h3_seed = np.array([0.138342, 0.002143, 0.148289, 0.133475, 0.02264, 0.125741, 0.140165, 0.07141, 0.063097, 0.144523, 0.0001, 0.010176], float)
    w_h3_seed /= w_h3_seed.sum()
    n3 = circulant(11, [1, 2, 4])
    w_n3_seed = np.array([4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], float) / 73.0
    g6 = build_g6_bip()
    i1 = [[0]]
    g6_g6 = lex_blowup(g6, [g6, i1, i1, i1, i1, i1])

    # First minimize H_3 (n=12) exact (M_arc) integer weights!
    h3 = build_handle_circle(3)
    w_h3_int, _ = exact_rationalize_and_minimize_marc(h3, w_h3_seed, rng)
    print(f"  H_3 (n=12) MINIMIZED EXACT (M_arc) INTEGER WEIGHTS: sum={sum(w_h3_int) if w_h3_int else None}, w={w_h3_int}", flush=True)
    out["h3_marc_w_int"] = w_h3_int

    for nm, adj, w_seed in [
        ("H_2(n=9)", h2, np.array(best_w, float) / sum(best_w)),
        ("H_3(n=12)", h3, w_h3_seed),
        ("N_3=C11(1,2,4)", n3, w_n3_seed),
        ("G6[G6,1^5](n=11)", g6_g6, np.ones(11) / 11.0),
    ]:
        eng = FastArcEngine(adj)
        nn = eng.n
        # Directed 2-paths u -> v -> x
        paths2 = [[u, v, x] for u in range(nn) for v in eng.N[u] for x in eng.N[v] if x != u]
        # Directed 4-cycles
        c4s = []
        for a in range(nn):
            for b in eng.N[a]:
                if b <= a: continue
                for c in eng.N[b]:
                    if c <= a or c == b: continue
                    for d in eng.N[c]:
                        if d > a and d != b and d != c and a in eng.N[d]:
                            c4s.append([a, b, c, d])
        re_p2 = 25 if len(paths2) <= 80 else 10
        hc_p2 = 120 if len(paths2) <= 80 else 45
        vp2, wp2, subp2 = attack_support_family(eng, paths2, rng, w_seed, restarts=re_p2, hc_steps=hc_p2)
        print(
            f"  {nm:18s} | 2-path  ({len(paths2):3d}): max_min={vp2:+.6f} (tight={subp2})"
            + (" *** 2-PATH BREAK!! ***" if vp2 > 1e-7 else ""),
            flush=True,
        )
        re_c4 = 25 if len(c4s) <= 60 else 10
        hc_c4 = 120 if len(c4s) <= 60 else 45
        vc4, wc4, subc4 = attack_support_family(eng, c4s, rng, w_seed, restarts=re_c4, hc_steps=hc_c4)
        print(
            f"  {nm:18s} | 4-cycle ({len(c4s):3d}): max_min={vc4:+.6f} (tight={subc4})"
            + (" *** 4-CYCLE BREAK!! ***" if vc4 > 1e-7 else ""),
            flush=True,
        )
        vk3, wk3, subk3 = None, None, None
        if nn <= 12:
            triples = [list(tri) for tri in itertools.combinations(range(nn), 3)]
            # Only triples that induce at least one arc (non-arcs already fail whenever M_single fails;
            # wait for exact M_3vertex include ALL triples, or filter? On n=9 only 84 triples, on n=11 165, on n=12 220!)
            re_k3 = 20 if len(triples) <= 100 else 8
            hc_k3 = 100 if len(triples) <= 100 else 35
            vk3, wk3, subk3 = attack_support_family(eng, triples, rng, w_seed, restarts=re_k3, hc_steps=hc_k3)
            print(
                f"  {nm:18s} | 3-vert  ({len(triples):3d}): max_min={vk3:+.6f} (tight={subk3})"
                + (" *** 3-VERTEX BREAK!! ***" if vk3 > 1e-7 else ""),
                flush=True,
            )
            if vk3 > 1e-7:
                # Test 4-vertex support immediately!
                quads = [list(q) for q in itertools.combinations(range(nn), 4)]
                vq4 = min(eng.eval_subset_asym(q, wk3) for q in quads)
                mu_f, p_f = eng.eval_full_M(wk3)
                print(
                    f"    >>> AT 3-VERT BREAK ON {nm}: min_4vertex={vq4:+.6f}, full_M={mu_f:+.6f}, "
                    f"|supp(p*)|={sum(1 for x in p_f if x > 1e-4)} <<<",
                    flush=True,
                )
        esc.append({
            "name": nm,
            "n": nn,
            "max_min_2path": float(vp2),
            "tight_2path": subp2,
            "w_2path": [float(x) for x in wp2] if wp2 is not None else None,
            "max_min_c4": float(vc4),
            "tight_c4": subc4,
            "w_c4": [float(x) for x in wc4] if wc4 is not None else None,
            "max_min_k3": float(vk3) if vk3 is not None else None,
            "tight_k3": subk3,
            "w_k3": [float(x) for x in wk3] if wk3 is not None else None,
        })
    out["escalation"] = esc

    print("\n" + "=" * 84, flush=True)
    print("PART 3: MINIMIZE STRICT-ASYMMETRY (M_single FAIL + M_arc,1/2 FAIL + M_arc PASS) WITNESS ON H_2!", flush=True)
    print("=" * 84, flush=True)
    # Find tiny integer weights on H_2 where min_single > 0, min_arc_half > 0, AND min_arc_asym < 0!
    w_asym = [67, 9, 83, 11, 57, 27, 25, 1, 46]
    # Shrink greedily!
    cur = w_asym[:]
    for _ in range(15):
        changed = False
        for div in (2, 3):
            cand = [max(1, int(round(x / div))) for x in cur]
            wf = np.array(cand, float) / sum(cand)
            if eng_h2.eval_min_single(wf)[0] > 1e-7 and eng_h2.eval_min_arc_half(wf)[0] > 1e-7 and eng_h2.eval_min_arc_asym(wf)[0] < -1e-5:
                cur = cand
                changed = True
                break
        if changed:
            continue
        for idx in sorted(range(9), key=lambda i: -cur[i]):
            if cur[idx] <= 1:
                continue
            for step in (max(1, cur[idx] // 4), 1):
                if cur[idx] - step < 1:
                    continue
                cand = cur[:]
                cand[idx] -= step
                wf = np.array(cand, float) / sum(cand)
                if eng_h2.eval_min_single(wf)[0] > 1e-7 and eng_h2.eval_min_arc_half(wf)[0] > 1e-7 and eng_h2.eval_min_arc_asym(wf)[0] < -1e-5:
                    cur = cand
                    changed = True
                    break
            if changed:
                break
        if not changed:
            break
    wf_cur = np.array(cur, float) / sum(cur)
    vs_c, _ = eng_h2.eval_min_single(wf_cur)
    vh_c, _ = eng_h2.eval_min_arc_half(wf_cur)
    va_c, aidx_c = eng_h2.eval_min_arc_asym(wf_cur)
    _, _, _, _, alpha_c = eng_h2.eval_arc_asym(aidx_c, wf_cur)
    print(
        f"  MINIMIZED STRICT-ASYM WITNESS ON H_2: w={cur} (sum={sum(cur)}, max={max(cur)}) | "
        f"min_single={vs_c:+.6f} (>0), min_arc_half={vh_c:+.6f} (>0), "
        f"min_arc_asym={va_c:+.6f} (<0) at arc={eng_h2.arcs[aidx_c]} (alpha_u={alpha_c:.4f})",
        flush=True,
    )
    out["strict_asym_h2_min"] = {
        "w_int": cur,
        "sum": sum(cur),
        "min_single": float(vs_c),
        "min_arc_half": float(vh_c),
        "min_arc_asym": float(va_c),
        "best_arc": list(eng_h2.arcs[aidx_c]),
        "alpha_u": float(alpha_c),
    }

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_escalate_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nESCALATION DONE in {time.time() - t0:.1f}s! Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
