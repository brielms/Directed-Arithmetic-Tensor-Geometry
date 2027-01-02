#!/usr/bin/env python3
"""M2-BLUE: Targeted check whether 2-vertex arc support (|supp(p)| <= 2) breaks on N3 or Circ13!"""

from __future__ import annotations

import math
import random
from fractions import Fraction

import numpy as np

from mission2_adaptive_b import build_shells, circulant
from m2_blue_probe1 import min_single_max, solve_dual_detailed
from m2_blue_support_and_bcct import best_support2_value


def main():
    rng = random.Random(20270118)
    n3 = circulant(11, [1, 2, 4])
    N, S, T, _, _, _ = build_shells(n3)

    # Start from N3_t1fail and run Nelder-Mead / multi-coord hill-climb on best_support2_value!
    best_global = -1e9
    best_w = None
    seeds = [np.array([46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85], float)]
    for _ in range(10):
        seeds.append(np.array([math.exp(rng.uniform(-4, 4)) for _ in range(11)]))

    for sidx, w0 in enumerate(seeds):
        cur_w = w0 / w0.sum()
        cur_v, _ = best_support2_value(n3, cur_w)
        for step in range(400):
            scale = 0.6 * (0.992 ** step)
            cand = cur_w.copy()
            k_chg = rng.choice([1, 2, 3])
            for _ in range(k_chg):
                idx = rng.randrange(11)
                cand[idx] = max(1e-7, cand[idx] * math.exp(rng.uniform(-scale, scale)))
            cand /= cand.sum()
            v, _ = best_support2_value(n3, cand)
            if v > cur_v + 1e-10:
                cur_v, cur_w = v, cand
                if v > best_global:
                    best_global = v
                    best_w = cand.copy()
            if cur_v > 0.005:
                break
        if sidx == 0 or cur_v > 1e-5:
            print(f"  seed {sidx}: cur_v={cur_v:+.7f}", flush=True)
        if best_global > 0.005:
            break

    print(f"\nBest support-2 value on N3: {best_global:+.7f}", flush=True)
    if best_w is not None:
        s1, _ = min_single_max(11, N, S, T, best_w)
        da = solve_dual_detailed(n3, best_w, "all")
        print(f"  w = {np.round(best_w, 5)}")
        print(f"  s1 (min single_max) = {s1:+.6f}")
        print(f"  s2 (best 2v arc)    = {best_global:+.6f}")
        print(f"  mu(all)             = {da['val']:+.6f}")
        print(f"  supp(p*)            = {[(i, round(float(x), 4)) for i, x in enumerate(da['p']) if x > 1e-4]}")

        if best_global > 1e-5:
            # Verify with exact positive rational weights (rounding to denom 10000)!
            w_ints = [max(1, int(round(float(x) * 10000))) for x in best_w]
            w_rat = np.array(w_ints, float) / sum(w_ints)
            s2_rat, arc_rat = best_support2_value(n3, w_rat)
            da_rat = solve_dual_detailed(n3, w_rat, "all")
            print(f"  [RATIONAL w_ints={w_ints}]: s2={s2_rat:+.6f} | mu(all)={da_rat['val']:+.6f} | supp(p*)={[(i, round(float(x), 4)) for i, x in enumerate(da_rat['p']) if x > 1e-4]}")


if __name__ == "__main__":
    main()
