#!/usr/bin/env python3
"""W3-M2 Dense High-Girth (g >= 5, 6) Hunter for (M_4vertex) / (M_5vertex) & All-r H_r Universal Cycle Check.

Key insight from initial Part 2A scan:
  Sparse 2-regular girth-5 circulants C_11(1,3), C_13(1,3), C_14(1,4) have |N_i| = 2 < 3 = |S_i| = |T_i|,
  so even (M_single) has universal slack -1/n!
  To break (M_4vertex) on girth >= 5 (and (M_5vertex) on girth >= 6), we need DENSE girth >= 5/6 hosts
  where |N_i| >= |S_i| ~ |T_i| (transitive triangles & diamonds are ALLOWED in girth >= 5!):
    - Dense girth-5 circulants: C_{4r+1}(1..r) = C_9(1,2), C_13(1,2,3), C_17(1,2,3,4), plus C_10(1,2), C_14(1,2,3), C_15(1,2,3)
    - Dense girth-6 circulants: C_{5r+1}(1..r) = C_11(1,2), C_16(1,2,3), plus C_12(1,2)
    - Girth-5 & girth-6 Handle-Circles: attaching 1 or 2 handle vertices (with maximal girth-preserving arcs)
      to C_9(1,2), C_10(1,2), C_11(1,2), C_13(1,2,3)
    - Dense asymmetric blowups of C_5 and C_6 (e.g. C_5[T_2, T_2, ...], 5-partite asymmetric dense girth-5)
    - Evolutionary dense girth-5 (n=9..14) and girth-6 (n=11..15) graphs maximizing min_{|Q|=4} v(Q; w)!

Also checks:
  - All-r Handle-Circle H_r (r = 2, 3, 4, 5, 6) universal (w-independent!) base-circle step-r Hamilton cycle!
  - Whether ANY dense girth-5 host breaks (M_single), (M_arc), (M_3vertex), AND (M_4vertex) (k_min >= 5)!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w3_m2_euler_crucible import (
    build_handle_circle,
    build_shells,
    circulant,
    directed_girth,
    is_c3_free,
    is_strongly_connected,
    solve_euler_support_given_w,
    solve_full_M_given_w,
    test_euler_bound_opt_w,
)
from w3_m2_high_girth import (
    FastSubsetEngine,
    hunt_family_break,
)


def lex_blowup(base: list[list[int]], fibers: list[list[list[int]]]) -> list[list[int]]:
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += len(f)
    adj = [[0] * tot for _ in range(tot)]
    nb = len(base)
    for i in range(nb):
        fi = len(fibers[i])
        oi = offsets[i]
        for a in range(fi):
            for b in range(fi):
                adj[oi + a][oi + b] = fibers[i][a][b]
        for j in range(nb):
            if base[i][j]:
                fj = len(fibers[j])
                oj = offsets[j]
                for a in range(fi):
                    for b in range(fj):
                        adj[oi + a][oj + b] = 1
    return adj


def add_maximal_girth_arcs(base_adj: list[list[int]], min_girth: int, rng: random.Random) -> list[list[int]]:
    """Greedily add arcs to base_adj in random order while preserving directed girth >= min_girth."""
    n = len(base_adj)
    adj = [row[:] for row in base_adj]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not adj[u][v] and not adj[v][u]]
    rng.shuffle(pairs)
    for u, v in pairs:
        if adj[v][u]:
            continue
        # Check if dist(v, u) <= min_girth - 2
        dist = [-1] * n
        dist[v] = 0
        q = [v]
        for x in q:
            if dist[x] >= min_girth - 2:
                continue
            for y in range(n):
                if adj[x][y] and dist[y] == -1:
                    dist[y] = dist[x] + 1
                    q.append(y)
        if dist[u] == -1:
            adj[u][v] = 1
    return adj


def build_girth_handle(base: list[list[int]], min_girth: int, n_handle: int, rng: random.Random) -> list[list[int]] | None:
    """Attach n_handle vertices (forming a directed path u_0 -> ... -> u_{h-1}) to base,
    then greedily add maximal girth-preserving arcs between handle and base!
    """
    nb = len(base)
    n = nb + n_handle
    for _ in range(100):
        adj = [[0] * n for _ in range(n)]
        for i in range(nb):
            for j in range(nb):
                adj[i][j] = base[i][j]
        for h in range(n_handle - 1):
            adj[nb + h][nb + h + 1] = 1
        adj = add_maximal_girth_arcs(adj, min_girth, rng)
        if is_strongly_connected(adj) and directed_girth(adj) >= min_girth:
            return adj
    return None


def build_5partite_asym(rng: random.Random) -> list[list[int]]:
    """5-partite orientation on 10 vertices (2 per part) with forward edges + transitive/cross edges preserving girth 5."""
    c5 = circulant(5, [1])
    T2 = [[0, 1], [0, 0]]
    I2 = [[0, 0], [0, 0]]
    # Start from C_5[T2, T2, T2, T2, T2] (n=10, girth 5!) and drop/perturb a few arcs to break twin modules
    base = lex_blowup(c5, [T2, T2, T2, T2, T2])
    # Drop 2-3 random arcs keeping SC and girth 5
    adj = [row[:] for row in base]
    arcs = [(u, v) for u in range(10) for v in range(10) if adj[u][v]]
    rng.shuffle(arcs)
    dropped = 0
    for u, v in arcs:
        if dropped >= 5:
            break
        adj[u][v] = 0
        if is_strongly_connected(adj):
            dropped += 1
        else:
            adj[u][v] = 1
    return adj


def verify_Hr_universal_cycle(r: int) -> tuple[bool, list[int]]:
    """Verify whether the step-r base-circle Hamilton cycle i -> (i+r) mod (3r+1) inside H_r
    has EXACT coefficient <= 0 on EVERY vertex x in V(H_r) (proving Statement (M) for ALL w >= 0!).
    """
    adj = build_handle_circle(r)
    m = 3 * r + 1
    n = m + 2
    N, S, T, _, _, _, _, _ = build_shells(adj)
    # Check cycle edges (i, (i+r) % m) for i = 0..m-1
    coeffs = [0] * n
    for i in range(m):
        v = (i + r) % m
        assert adj[i][v] == 1
        for x in N[i]:
            coeffs[x] += 1
        for x in (S[v] & T[i]):
            coeffs[x] -= 1
    ok = all(c <= 0 for c in coeffs)
    return ok, coeffs


def check_host_ladder(name: str, adj: list[list[int]], rng: random.Random, budget_q4: float = 8.0):
    """Test ladder (M_single) -> (M_arc) -> (M_3vertex) -> (M_4vertex) on a girth >= 5 host!"""
    n = len(adj)
    m = sum(sum(r) for r in adj)
    g = directed_girth(adj)
    eng = FastSubsetEngine(adj)
    singles = [(i,) for i in range(n)]
    v1, w1, _ = hunt_family_break(eng, singles, "arb", rng, restarts=10, max_iters=18, time_budget=2.5)
    if v1 <= 1e-6:
        print(f"  {name:22s} (n={n:2d}, m={m:2d}, g={g}): M_single={v1:+.5f} (survives -> stop)", flush=True)
        return None
    arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
    v2, w2, _ = hunt_family_break(eng, arcs, "arb", rng, restarts=14, max_iters=24, time_budget=4.0)
    if v2 <= 1e-6:
        print(f"  {name:22s} (n={n:2d}, m={m:2d}, g={g}): M_single={v1:+.5f} | M_arc={v2:+.5f}", flush=True)
        return None
    # Broke (M_arc) on girth >= 5!! Escalate to (M_3vertex) and (M_4vertex)!
    triples = list(itertools.combinations(range(n), 3))
    v3, w3, _ = hunt_family_break(eng, triples, "arb", rng, restarts=16, max_iters=28, time_budget=6.0)
    print(f"  {name:22s} (n={n:2d}, m={m:2d}, g={g}): M_1={v1:+.5f} | M_arc={v2:+.5f} | M_3v={v3:+.5f}!", flush=True)
    if v3 <= 1e-6:
        return {"name": name, "level": 2, "n": n, "m": m, "g": g, "v2": v2, "w2": w2.tolist(), "adj": adj}
    quads = list(itertools.combinations(range(n), 4))
    v4, w4, _ = hunt_family_break(eng, quads, "arb", rng, restarts=22, max_iters=35, time_budget=budget_q4)
    print(f"  *** {name:20s} (n={n:2d}, m={m:2d}, g={g}): M_4vertex = {v4:+.6f} ***", flush=True)
    if v4 > 1e-6:
        # Also check full (M) and minimal k!
        vm, _, pm = solve_full_M_given_w(adj, w4)
        ves, _, _, _, lames = solve_euler_support_given_w(adj, w4)
        print(f"      >>> BROKE (M_4vertex) ON GIRTH {g}!! full(M)={vm:+.6f}, V_euler_supp={ves:+.6f}, |supp(p*)|={int(np.sum(pm>1e-5))}!", flush=True)
        return {"name": name, "level": 4, "n": n, "m": m, "g": g, "v4": v4, "w4": w4.tolist(), "adj": adj}
    return {"name": name, "level": 3, "n": n, "m": m, "g": g, "v3": v3, "w3": w3.tolist(), "adj": adj}


def main():
    t0 = time.time()
    rng = random.Random(2027010204)
    print("=" * 80)
    print("W3-M2 DENSE HIGH-GIRTH (g >= 5, 6) HUNTER & ALL-r H_r UNIVERSAL CYCLE CHECK")
    print("=" * 80, flush=True)

    # 1. Check All-r H_r Universal Cycle Theorem!
    print("\n[1] ALL-r HANDLE-CIRCLE H_r UNIVERSAL (w-INDEPENDENT!) BASE-CIRCLE STEP-r CYCLE CHECK:")
    for r in [2, 3, 4, 5, 6, 7]:
        ok, coeffs = verify_Hr_universal_cycle(r)
        print(f"  H_{r} (n={3*r+3:2d}): universal step-{r} cycle valid={ok} | coeffs={coeffs}", flush=True)

    # 2. Dense Girth >= 5 and Girth >= 6 Structured + Handle + Blowup Hosts!
    print("\n[2] DENSE GIRTH >= 5 & GIRTH >= 6 HOSTS LADDER ((M_single) -> (M_arc) -> (M_3v) -> (M_4v)):")
    c9 = circulant(9, [1, 2])
    c10 = circulant(10, [1, 2])
    c11_6 = circulant(11, [1, 2])
    c12_6 = circulant(12, [1, 2])
    c13 = circulant(13, [1, 2, 3])
    c14 = circulant(14, [1, 2, 3])
    c15 = circulant(15, [1, 2, 3])
    c16_6 = circulant(16, [1, 2, 3])

    hosts: list[tuple[str, list[list[int]]]] = [
        ("C_9(1,2)", c9),
        ("C_10(1,2)", c10),
        ("C_11(1,2)[g6]", c11_6),
        ("C_12(1,2)[g6]", c12_6),
        ("C_13(1,2,3)", c13),
        ("C_14(1,2,3)", c14),
        ("C_15(1,2,3)", c15),
    ]
    # Add girth-5 handles on C_9(1,2) (n=10, 11) and C_10(1,2) (n=11, 12) and C_13(1,2,3) (n=14, 15)!
    for k in range(6):
        h = build_girth_handle(c9, 5, 1, rng)
        if h is not None:
            hosts.append((f"C9_1h_{k}", h))
    for k in range(8):
        h = build_girth_handle(c9, 5, 2, rng)
        if h is not None:
            hosts.append((f"C9_2h_{k}", h))
    for k in range(6):
        h = build_girth_handle(c10, 5, 2, rng)
        if h is not None:
            hosts.append((f"C10_2h_{k}", h))
    for k in range(6):
        h = build_girth_handle(c11_6, 6, 2, rng)
        if h is not None:
            hosts.append((f"C11g6_2h_{k}", h))
    for k in range(4):
        hosts.append((f"C5_T2_pert_{k}", build_5partite_asym(rng)))

    # Also build maximal girth-5 graphs seeded from C_5[T2, T2, ...] with random transitive arcs!
    # And maximal girth-5 graphs on n = 10, 11, 12 starting from random Hamilton cycles!
    for nr in [10, 11, 12]:
        for k in range(6):
            # Seed with C_5 blowup or cycle then saturate!
            base = [[0] * nr for _ in range(nr)]
            for i in range(nr):
                base[i][(i + 1) % nr] = 1
            g = add_maximal_girth_arcs(base, 5, rng)
            if is_strongly_connected(g) and directed_girth(g) >= 5:
                hosts.append((f"MaxG5_n{nr}_{k}", g))

    hits = []
    for name, adj in hosts:
        res = check_host_ladder(name, adj, rng, budget_q4=10.0)
        if res is not None:
            hits.append(res)

    # Save any hits!
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "w3_m2_girth5_hits.json")
    with open(out_path, "w") as f:
        json.dump(hits, f, indent=2)
    print(f"\nFound {len(hits)} hits (level>=2), {sum(1 for h in hits if h['level']>=4)} level-4 hits! Saved to {out_path} in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
