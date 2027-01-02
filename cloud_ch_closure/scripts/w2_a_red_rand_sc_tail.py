#!/usr/bin/env python3
"""W2-A-RED Fast Random Dense SC C_3-Free Sweep (n = 10..20) + H_2 1-Arc Perturbation Robustness Check."""

from __future__ import annotations

import json
import os
import random
import sys
import time

import numpy as np

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from w2_a_red_m_arc import (
    FastArcEngine,
    attack_m_arc_asym,
    build_handle_circle,
    build_random_dense_sc_c3free,
    is_c3_free,
    is_strongly_connected,
)


def main():
    t0 = time.time()
    rng = random.Random(20270999)
    out = {"rand_sc_n10_20": [], "h2_1arc_deletions": []}

    print("=" * 80, flush=True)
    print("PART 1: RANDOM DENSE / SATURATED SC C_3-FREE SWEEP (n = 10..20)", flush=True)
    print("=" * 80, flush=True)
    breaks = 0
    for rn in [10, 11, 12, 14, 16, 18, 20]:
        cnt = 3 if rn <= 14 else 2
        for k in range(cnt):
            g = build_random_dense_sc_c3free(rn, rng, saturate=(k % 2 == 0))
            if g is None:
                continue
            eng = FastArcEngine(g)
            re = 12 if len(eng.arcs) <= 45 else 6
            hc = 35 if len(eng.arcs) <= 45 else 20
            va, wa, tarc = attack_m_arc_asym(eng, rng, restarts=re, hc_steps=hc)
            vs, _ = eng.eval_min_single(wa)
            vf, pf = eng.eval_full_M(wa)
            tag = "sat" if k % 2 == 0 else "dns"
            flag = " *** (M_arc) BREAK!! ***" if va > 1e-7 else ""
            if va > 1e-7:
                breaks += 1
            print(
                f"  RandSC_{tag}_n{rn:2d}_{k} (m={len(eng.arcs):3d}): max_min_arc={va:+.6f} | "
                f"single@w={vs:+.5f} | full_M@w={vf:+.5f} | arc={tarc}{flag}",
                flush=True,
            )
            out["rand_sc_n10_20"].append({
                "name": f"RandSC_{tag}_n{rn}_{k}",
                "n": rn,
                "m": len(eng.arcs),
                "max_min_arc": float(va),
                "single_at_w": float(vs),
                "full_M_at_w": float(vf),
                "tight_arc": list(tarc),
            })

    print("\n" + "=" * 80, flush=True)
    print("PART 2: H_2 (n=9) 1-ARC DELETION ROBUSTNESS AT w=[30,10,19,20,17,19,10,2,4]", flush=True)
    print("=" * 80, flush=True)
    h2 = build_handle_circle(2)
    w_h2 = np.array([30, 10, 19, 20, 17, 19, 10, 2, 4], float) / 131.0
    h2_arcs = [(u, v) for u in range(9) for v in range(9) if h2[u][v]]
    del_breaks = 0
    for u, v in h2_arcs:
        g = [row[:] for row in h2]
        g[u][v] = 0
        if not is_strongly_connected(g):
            continue
        eng = FastArcEngine(g)
        va_same, _ = eng.eval_min_arc_asym(w_h2)
        va_opt, _, tarc = attack_m_arc_asym(eng, rng, restarts=8, hc_steps=20, seed_weights=[w_h2])
        if va_opt > 1e-7:
            del_breaks += 1
        out["h2_1arc_deletions"].append({
            "deleted_arc": [u, v],
            "val_at_w_h2": float(va_same),
            "val_opt": float(va_opt),
        })
    print(
        f"  Tested {len(out['h2_1arc_deletions'])}/23 SC 1-arc deletions of H_2: "
        f"{del_breaks} STILL break (M_arc)!",
        flush=True,
    )

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_rand_sc_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"DONE in {time.time()-t0:.1f}s | RandSC breaks={breaks} | Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
