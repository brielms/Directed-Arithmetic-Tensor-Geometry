#!/usr/bin/env python3
"""W2-A-RED Nuclear Strike on Handle-Circle Family H_r (r=2..6) & 4-Cycle / M_4vertex Barrier!

1. Test whether the ENTIRE Handle-Circle family H_r (r = 2, 3, 4, 5, 6; n = 9, 12, 15, 18, 21)
   breaks (M_arc) using handle-light template seeds + Monotone Alternating-LP!
2. Deep 100-restart + Nelder-Mead assault on DIRECTED 4-CYCLES (15 cycles on H_2!) and M_4vertex
   on H_2 (n=9) and H_3 (n=12) — can we push min valid dual support size to k_min >= 5?!
3. Check base circles C_{3r+1}(1..r) WITHOUT the handle (r = 2, 3, 4) for (M_single) & (M_arc),
   proving the exact role of Carbon #2's 2-vertex handle u -> v!
4. Also test targeted (M_single)-seeded (M_arc) attack on N_3, N_4, Bip_K77_Paley!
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
from scipy.optimize import linprog, minimize

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from w2_a_red_m_arc import (
    FastArcEngine,
    attack_m_arc_asym,
    build_handle_circle,
    build_paley_bip,
    circulant,
    solve_farkas_w,
    strictly_positive_perturb,
)
from w2_a_red_dissect_marc_break import (
    attack_support_family,
    exact_rationalize_and_minimize_marc,
)


def make_handle_light_seeds(r: int, rng: random.Random, count: int = 35) -> list[np.ndarray]:
    """Generate handle-light seeds modeled on the H_2 & H_3 breaking profiles:
    handle vertices (u=3r+1, v=3r+2) and vertex 1 light, circle vertices heavy with modulations.
    """
    m = 3 * r + 1
    n = m + 2
    seeds = []
    for k in range(count):
        w = np.ones(n, float)
        for i in range(m):
            w[i] = rng.uniform(15.0, 45.0)
        # Vertex 1 is the special skipped vertex in N^-(u) and targeted by v!
        w[1] = rng.uniform(0.5, 12.0)
        # Optional valley vertices around r+1..3r
        if k % 2 == 0:
            for _ in range(r - 1):
                w[rng.randrange(2, m)] = rng.uniform(1.0, 12.0)
        # Handle u, v light!
        w[m] = rng.uniform(0.05, 3.0)
        w[m + 1] = rng.uniform(0.5, 10.0)
        seeds.append(w / w.sum())
    # Also add deterministic smooth template
    w_det = np.array([35.0] * m + [1.0, 5.0], float)
    w_det[1] = 3.0
    seeds.insert(0, w_det / w_det.sum())
    return seeds


def main():
    t0 = time.time()
    rng = random.Random(20270555)
    out = {"Hr_family": [], "base_circles": [], "h2_4cycle_assault": {}, "other_seeded": []}

    print("=" * 84, flush=True)
    print("PART 1: HANDLE-CIRCLE INFINITE FAMILY H_r (r = 2, 3, 4, 5, 6) — HANDLE-LIGHT ATTACK!", flush=True)
    print("=" * 84, flush=True)
    for r in [2, 3, 4, 5, 6]:
        adj = build_handle_circle(r)
        eng = FastArcEngine(adj)
        seeds = make_handle_light_seeds(r, rng, count=(30 if r <= 4 else 14))
        va, wa, tarc = attack_m_arc_asym(
            eng, rng, restarts=len(seeds), hc_steps=(80 if r <= 4 else 35), seed_weights=seeds
        )
        vs, _ = eng.eval_min_single(wa)
        vf, pf = eng.eval_full_M(wa)
        supp = sum(1 for x in pf if x > 1e-4)
        flag = " *** (M_arc) BREAK!! ***" if va > 1e-7 else ""
        print(
            f"  H_{r} (n={len(adj):2d}, m={len(eng.arcs):3d}): max_min_arc={va:+.6f} | "
            f"single@w={vs:+.5f} | full_M@w={vf:+.5f} (|supp|={supp:2d}) | arc={tarc}{flag}",
            flush=True,
        )
        entry = {
            "r": r,
            "n": len(adj),
            "m": len(eng.arcs),
            "max_min_arc": float(va),
            "single_at_w": float(vs),
            "full_M_at_w": float(vf),
            "supp_full": int(supp),
            "tight_arc": list(tarc),
            "w": [float(x) for x in wa],
        }
        if va > 1e-7 and r <= 5:
            # Verify exact rational integer weights (fast limit_denominator!)
            wi, _ = exact_rationalize_and_minimize_marc(adj, wa, rng) if r <= 4 else (None, None)
            if wi is not None:
                print(f"    -> H_{r} EXACT INTEGER (M_arc) WITNESS: sum={sum(wi)}, max={max(wi)}, w={wi}", flush=True)
                entry["w_int"] = wi
            elif r == 5:
                # Just certify clean integer scaling!
                for mult in [500, 2000, 10000]:
                    w_i = [max(1, int(round(float(x) * mult))) for x in wa]
                    wf = np.array(w_i, float) / sum(w_i)
                    vc, _ = eng.eval_min_arc_asym(wf)
                    if vc > 1e-7:
                        print(f"    -> H_{r} INTEGER (M_arc) WITNESS (mult={mult}): sum={sum(w_i)}, min_arc={vc:+.6f}", flush=True)
                        entry["w_int"] = w_i
                        break
        out["Hr_family"].append(entry)

    print("\n" + "=" * 84, flush=True)
    print("PART 2: BASE CIRCLES C_{3r+1}(1..r) WITHOUT HANDLE (r = 2, 3, 4)", flush=True)
    print("=" * 84, flush=True)
    for r in [2, 3, 4]:
        m = 3 * r + 1
        base = circulant(m, list(range(1, r + 1)))
        eng = FastArcEngine(base)
        # Check (M_single) and (M_arc)
        best_s = -1e9
        w_s = None
        for k in range(40):
            sc = [1.0, 3.0, 6.0, 10.0][k % 4]
            w = np.ones(m) / m if k == 0 else np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(m)])
            w /= w.sum()
            for _ in range(8):
                rows = []
                cm = 1e9
                for i in range(m):
                    v, zs = eng.eval_single_vertex(i, w)
                    st = eng.single_structs[i]
                    ys = np.zeros(st["mT"])
                    for si, ti in st["epi_rows"]:
                        if zs[si] > ys[ti]: ys[ti] = zs[si]
                    cs = np.zeros(m)
                    for j in eng.N[i]: cs[j] += 1.0
                    for j in eng.S[i]: cs[j] -= 1.0
                    for idx, (_, j) in enumerate(st["loc_S"]): cs[j] += zs[idx]
                    for idx, (_, kk) in enumerate(st["loc_T"]): cs[kk] -= ys[idx]
                    rows.append(cs)
                    if v < cm: cm = v
                if cm > best_s:
                    best_s = cm
                    w_s = w.copy()
                if best_s > 1e-6:
                    break
                tn, wn = solve_farkas_w(np.array(rows), min_w=0.0)
                if wn is None or tn <= cm + 1e-9:
                    break
                if tn > 1e-6:
                    wp = strictly_positive_perturb(wn, eps=min(1e-6, tn * 1e-3 / (m + 1)))
                    vs2, _ = eng.eval_min_single(wp)
                    if vs2 > best_s:
                        best_s = vs2
                        w_s = wp.copy()
                    if vs2 > 1e-6:
                        break
                w = strictly_positive_perturb(wn, eps=1e-5)
            if best_s > 1e-6:
                break
        va = -1e9
        if best_s > 1e-6:
            va, _, _ = attack_m_arc_asym(eng, rng, restarts=25, hc_steps=70, seed_weights=[w_s])
        print(f"  Base C_{m}(1..{r}) (NO handle): max_single={best_s:+.6f} | max_min_arc={va if best_s>1e-6 else best_s:+.6f}", flush=True)
        out["base_circles"].append({"r": r, "n": m, "max_single": float(best_s), "max_min_arc": float(va if best_s > 1e-6 else best_s)})

    print("\n" + "=" * 84, flush=True)
    print("PART 3: DEEP ASSAULT ON ALL 15 DIRECTED 4-CYCLES OF H_2 (n=9) — CAN k_min REACH 5?!", flush=True)
    print("=" * 84, flush=True)
    h2 = build_handle_circle(2)
    eng2 = FastArcEngine(h2)
    c4s = []
    for a in range(9):
        for b in eng2.N[a]:
            if b <= a: continue
            for c in eng2.N[b]:
                if c <= a or c == b: continue
                for d in eng2.N[c]:
                    if d > a and d != b and d != c and a in eng2.N[d]:
                        c4s.append([a, b, c, d])
    w_h2 = np.array([30, 10, 19, 20, 17, 19, 10, 2, 4], float) / 131.0
    vc4, wc4, subc4 = attack_support_family(eng2, c4s, rng, w_h2, restarts=60, hc_steps=260)
    # Also Nelder-Mead polish on the 15 4-cycles!
    structs_c4 = [eng2._build_subset_struct(sub) for sub in c4s]
    def eval_min_c4(ww):
        return min(eng2.eval_subset_asym(sub, ww) for sub in c4s)
    x0 = np.log(np.maximum(wc4, 1e-8))
    x0 -= x0.mean()
    res_nm = minimize(
        lambda x: -eval_min_c4(np.exp(np.clip(x - np.mean(x), -14.0, 14.0)) / np.sum(np.exp(np.clip(x - np.mean(x), -14.0, 14.0)))),
        x0,
        method="Nelder-Mead",
        options={"maxiter": 250, "xatol": 1e-4, "fatol": 1e-7},
    )
    w_nm = np.exp(np.clip(res_nm.x - np.mean(res_nm.x), -14.0, 14.0))
    w_nm /= w_nm.sum()
    v_nm = eval_min_c4(w_nm)
    if v_nm > vc4:
        vc4, wc4 = v_nm, w_nm
    print(
        f"  H_2 ALL 15 Directed 4-Cycles (60 restarts + 260 HC + 250 NM): max_min_c4 = {vc4:+.7f}"
        + (" *** 4-CYCLE BREAK!! ***" if vc4 > 1e-7 else " (4-cycles SURVIVE!)"),
        flush=True,
    )
    print(f"    Best w for 4-cycles = {np.round(wc4, 5).tolist()}", flush=True)
    # Also check ALL 84 triples & ALL 126 4-subsets at wc4!
    min_k3_at_wc4 = min(eng2.eval_subset_asym(list(tri), wc4) for tri in itertools.combinations(range(9), 3))
    min_k4_at_wc4 = min(eng2.eval_subset_asym(list(q), wc4) for q in itertools.combinations(range(9), 4))
    print(f"    At wc4: min_k3={min_k3_at_wc4:+.6f}, min_k4={min_k4_at_wc4:+.6f}", flush=True)
    out["h2_4cycle_assault"] = {
        "max_min_c4": float(vc4),
        "w": [float(x) for x in wc4],
        "min_k3_at_w": float(min_k3_at_wc4),
        "min_k4_at_w": float(min_k4_at_wc4),
    }

    # Also test H_3 (n=12) on M_3vertex specifically seeded from H_3's (M_arc) break weight!
    h3 = build_handle_circle(3)
    eng3 = FastArcEngine(h3)
    w_h3 = np.array([41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8], float) / 292.0
    # Check current min over all 220 triples at w_h3!
    tri_h3 = [list(t) for t in itertools.combinations(range(12), 3)]
    v3_h3 = min(eng3.eval_subset_asym(t, w_h3) for t in tri_h3)
    print(f"  H_3 at w_h3 (sum=292): min over all 220 triples = {v3_h3:+.6f}", flush=True)

    # PART 4: Check if N_3 or Paley K_{7,7} can break (M_arc) with heavy restarts!
    print("\n" + "=" * 84, flush=True)
    print("PART 4: HEAVY TARGETED (M_arc) ATTACK ON N_3=C_11(1,2,4) & Bip_K77_Paley", flush=True)
    print("=" * 84, flush=True)
    for nm, adj, s0 in [
        ("N_3=C11(1,2,4)", circulant(11, [1, 2, 4]), np.array([4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], float)),
        ("Bip_K77_Paley", build_paley_bip(7), np.array([3]*7 + [1]*7, float)),
    ]:
        eng = FastArcEngine(adj)
        va, wa, tarc = attack_m_arc_asym(eng, rng, restarts=40, hc_steps=120, seed_weights=[s0])
        vs, _ = eng.eval_min_single(wa)
        print(f"  {nm:18s}: max_min_arc={va:+.6f} | single@w={vs:+.5f} | arc={tarc}" + (" *** BREAK!! ***" if va > 1e-7 else ""), flush=True)
        out["other_seeded"].append({"name": nm, "max_min_arc": float(va), "single_at_w": float(vs), "tight_arc": list(tarc)})

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_nuclear_hr_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nNUCLEAR HR STRIKE DONE in {time.time() - t0:.1f}s! Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
