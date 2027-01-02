#!/usr/bin/env python3
"""W2-A-BLUE: Fast Focused Attack on Fixed alpha=1/2 Single-Arc Duality (C2)
and Decoupled Single-Arc Bound (C1), plus Exact Check of C_5 / G_9 / Random SC / Hard Graphs!
"""

from __future__ import annotations

import math
import random
import time

import numpy as np

from mission2_adaptive_b import (
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
)
from w2_a_blue_marc_anatomy import arc_exact_lp, single_vertex_exact


def fast_min_alpha_half(adj, w: np.ndarray, shells=None):
    """Exact min_{u->v} max_z (payoff_u(z) + payoff_v(z)) (i.e. 2 * alpha=1/2 value)."""
    if shells is None:
        shells = build_shells(adj)
    N, S, T, _, _, _ = shells
    n = len(adj)
    w = np.asarray(w, float)
    w = w / np.sum(w)
    best = 1e9
    best_e = (-1, -1)
    for u in range(n):
        for v in N[u]:
            val = 2.0 * arc_exact_lp(N, S, T, w, u, v, fixed_alpha=0.5)[0]
            if val < best:
                best = val
                best_e = (u, v)
                if best <= -1e-6:
                    # Wait: for hill-climb we want exact min, NOT early exit!
                    pass
    return best, best_e


def hillclimb_alpha_half(name: str, adj, rng: random.Random, restarts: int = 8, steps: int = 90):
    n = len(adj)
    shells = build_shells(adj)
    N, S, T, _, _, _ = shells
    best_global = -1e9
    best_w = None

    for r in range(restarts):
        if r == 0:
            w = np.ones(n) / n
        else:
            w = np.array([math.exp(rng.uniform(-5.0, 5.0)) for _ in range(n)])
            w /= w.sum()
        cur_v, _ = fast_min_alpha_half(adj, w, shells)
        if cur_v > best_global:
            best_global, best_w = cur_v, w.copy()
        for step in range(steps):
            scale = 0.8 * (0.97 ** step)
            cand = w.copy()
            for _ in range(rng.choice([1, 2])):
                i = rng.randrange(n)
                cand[i] = max(1e-7, cand[i] * math.exp(rng.uniform(-scale, scale)))
            cand /= cand.sum()
            v, _ = fast_min_alpha_half(adj, cand, shells)
            if v > cur_v + 1e-10:
                cur_v, w = v, cand
                if cur_v > best_global:
                    best_global, best_w = cur_v, w.copy()
                if best_global > 1e-4:
                    break
        if best_global > 1e-4:
            break

    # Also check C3 (variable alpha) and min_s1 at best_w!
    s1 = min(single_vertex_exact(n, N, S, T, best_w, i)[0] for i in range(n))
    c3 = min(arc_exact_lp(N, S, T, best_w, u, v, fixed_alpha=None)[0] for u in range(n) for v in N[u])
    return best_global, c3, s1, best_w


def main():
    t0 = time.time()
    rng = random.Random(20270207)

    G9 = [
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
    G6 = [[0] * 6 for _ in range(6)]
    for h in range(3):
        G6[h][3 + h] = G6[h][3 + (h + 1) % 3] = G6[3 + (h + 2) % 3][h] = 1
    C5 = circulant(5, [1])
    C6 = circulant(6, [1])
    C7 = circulant(7, [1, 2])
    N2 = circulant(8, [1, 3])
    N3 = circulant(11, [1, 2, 4])

    print("=" * 90)
    print("ATTACKING FIXED alpha=1/2 SINGLE-ARC DUALITY (C2) ON STRUCTURED + RANDOM SC HOSTS")
    print("=" * 90)
    targets = [
        ("C5", C5),
        ("C6", C6),
        ("G6_bip", G6),
        ("Circ7_12", C7),
        ("N2_8_13", N2),
        ("G9", G9),
        ("N3_11_124", N3),
    ]
    for name, g in targets:
        c2, c3, s1, bw = hillclimb_alpha_half(name, g, rng, restarts=8, steps=80)
        tag = " *** ALPHA=1/2 BROKEN!! ***" if c2 > 1e-6 else ""
        print(f"  {name:12s}: max C2(0.5)={c2:+.6f} | C3(M_arc)={c3:+.6f} | s1={s1:+.5f}{tag}", flush=True)
        if c2 > 1e-6:
            print(f"     w = {np.round(bw, 5)}", flush=True)

    # 30 random SC graphs n=6..10
    breaks = 0
    max_c2 = -1e9
    for k in range(30):
        n = rng.choice([6, 7, 8, 9, 10])
        g = random_c3_free_subset(n, rng.uniform(0.5, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        c2, c3, s1, bw = hillclimb_alpha_half(f"R_{n}_{k}", g, rng, restarts=5, steps=60)
        if c2 > max_c2:
            max_c2 = c2
        if c2 > 1e-6:
            breaks += 1
            print(f"  [RAND BREAK #{breaks} n={n} k={k}]: C2(0.5)={c2:+.6f} | C3(M_arc)={c3:+.6f} | s1={s1:+.5f}", flush=True)
            print(f"     w = {np.round(bw, 5)}", flush=True)
            if breaks <= 2:
                print(f"     adj = {g}", flush=True)
    print(f"\nRandom SC summary: breaks={breaks}/30, max_c2={max_c2:+.6f} ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
