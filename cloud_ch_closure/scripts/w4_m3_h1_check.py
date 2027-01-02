#!/usr/bin/env python3
"""W4-M3 2-second check: (1) Repair p on A6_54; (2) Test H1 (Weak(q,A,w) & SC => Hall-Circ)
on q=2 (all SC n=4 + random n=5) and q=3 (random SC C_3-free n=7,8 + A6_31/A6_54)."""

from __future__ import annotations

import itertools
import random

from w4_m3_probe1 import (
    Mq_rows,
    check_hall_circ,
    check_weak_all_subsets,
    circulant,
    directed_girth,
    enumerate_sc_c3free_noniso,
    is_strongly_connected,
    transpose_mat,
)
from w4_m3_probe2 import adj_to_edges, is_prime_digraph, rational_approx
from w4_m3_probe3 import cutting_plane_lp, test_weak_breaks_hall_circ
from w4_m3_microscope import check_p_in_P_univ


def main():
    # 1. Repair p on A6_54 at w = [3, 1, 2, 3, 1, 2]
    g6 = enumerate_sc_c3free_noniso(6)
    A6_54 = g6[54]
    w54 = [3, 1, 2, 3, 1, 2]
    print("=== 1. REPAIR p ON A6_54 (w = [3,1,2,3,1,2]) ===")
    for cyc in ([0, 1, 2, 3], [0, 5, 4, 3], [0, 5, 2, 3], [0, 1, 5, 2, 3]):
        p = [1 if i in cyc else 0 for i in range(6)]
        ok, gap = check_p_in_P_univ(A6_54, w54, p)
        print(f"  p supported on {cyc}: in P_univ = {ok} (gap={gap})")
    # Also test p = [1, 0, 1, 1, 1, 0] or weighted on 0->5->4->3->0
    for p in ([2, 0, 0, 2, 1, 1], [1, 1, 0, 1, 1, 0], [3, 0, 2, 3, 0, 2], [2, 0, 1, 2, 1, 2], [1, 0, 0, 1, 1, 1]):
        ok, gap = check_p_in_P_univ(A6_54, w54, p)
        if ok:
            print(f"  REPAIR HIT p={p}: in P_univ = True!")
    # Try exact small-weight search on 4-cycle 0->5->4->3->0 or 0->1->2->3->0 or 0->5->2->3->0
    for p in itertools.product((0, 1, 2), repeat=6):
        if sum(p) == 0 or sum(p) > 6:
            continue
        ok, _ = check_p_in_P_univ(A6_54, w54, list(p))
        if ok:
            print(f"  MINIMAL REPAIR p={list(p)} (sum={sum(p)}): in P_univ = True!")
            break

    # 2. Test H1 for q = 2 on ALL oriented SC n = 4 + random oriented SC n = 5, 6!
    print("\n=== 2. TEST H1 FOR q = 2 (ORIENTED SC n = 4, 5, 6) ===")
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    h1_q2_n4 = 0
    feas_q2_n4 = 0
    for ch in itertools.product((0, 1, 2), repeat=len(pairs4)):
        adj = [[0] * 4 for _ in range(4)]
        for (u, v), c in zip(pairs4, ch):
            if c == 1:
                adj[u][v] = 1
            elif c == 2:
                adj[v][u] = 1
        if not is_strongly_connected(adj):
            continue
        st, _, _ = cutting_plane_lp(adj, 2, [0.0] * 4)
        if st != "optimal":
            continue
        feas_q2_n4 += 1
        hit, info = test_weak_breaks_hall_circ(adj, 2)
        if hit:
            h1_q2_n4 += 1
            if h1_q2_n4 == 1:
                w_int = rational_approx(info[1], 100)
                print(f"  [H1 q=2 n=4 HIT!] edges={adj_to_edges(adj)} w={w_int} Z={info[2]}")
    print(f"  q=2 n=4 SC: feas={feas_q2_n4}, H1_hits={h1_q2_n4}")

    rng = random.Random(2027)
    for n in (5, 6):
        feas = 0
        hits = 0
        for _ in range(400):
            p_e = rng.choice([0.4, 0.6, 0.8, 1.0])
            adj = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < p_e:
                        if rng.random() < 0.5:
                            adj[i][j] = 1
                        else:
                            adj[j][i] = 1
            if not is_strongly_connected(adj):
                continue
            st, _, _ = cutting_plane_lp(adj, 2, [0.0] * n)
            if st != "optimal":
                continue
            feas += 1
            hit, info = test_weak_breaks_hall_circ(adj, 2)
            if hit:
                hits += 1
                if hits == 1:
                    w_int = rational_approx(info[1], 200)
                    wk, _, _ = check_weak_all_subsets(adj, w_int, 2)
                    hc, hd, hZ = check_hall_circ(adj, w_int)
                    print(f"  [H1 q=2 n={n} HIT!] edges={adj_to_edges(adj)} w={w_int} wk={wk} HC={hc}(def={hd},Z={hZ})")
        print(f"  q=2 n={n} random SC (400 trials): feas={feas}, H1_hits={hits}")

    # 3. Test H1 for q = 3 on targeted n = 7 SC C_3-free (perturbations of C_4/C_5 blowups + C_7(1,2))
    print("\n=== 3. TEST H1 FOR q = 3 ON n = 7 SC C_3-FREE ===")
    c4_b = [[1 if (j in (2, 3, 4) and i == 1) or (i in (2, 3, 4) and j == 5) else 0 for j in range(7)] for i in range(7)]
    # Generate 150 diverse SC C_3-free n=7 graphs by starting from C_4[2,2,2,1], C_5[2,2,1,1,1], C_7(1,2)
    feas7 = 0
    hits7 = 0
    dw_hits7 = 0
    for trial in range(250):
        n = 7
        # Pick a random C_4/C_5/C_6/C_7 base and add random C_3-free arcs
        L = rng.choice([4, 5, 6, 7])
        adj = [[0] * n for _ in range(n)]
        for i in range(L):
            adj[i][(i + 1) % L] = 1
        # Attach remaining vertices to form SC C_3-free
        for v in range(L, n):
            k = rng.randrange(L)
            adj[(k - 1) % L][v] = 1
            adj[v][(k + 1) % L] = 1
        for _a in range(rng.randint(0, 6)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and adj[u][v] == 0 and adj[v][u] == 0:
                adj[u][v] = 1
                if directed_girth(adj) < 4:
                    adj[u][v] = 0
        if not is_strongly_connected(adj) or directed_girth(adj) < 4:
            continue
        st, _, _ = cutting_plane_lp(adj, 3, [0.0] * n)
        if st != "optimal":
            continue
        feas7 += 1
        hit, info = test_weak_breaks_hall_circ(adj, 3, doubly=False)
        if hit:
            hits7 += 1
            w_int = rational_approx(info[1], 500)
            wk, _, _ = check_weak_all_subsets(adj, w_int, 3)
            wkT, _, _ = check_weak_all_subsets(transpose_mat(adj), w_int, 3)
            hc, hd, hZ = check_hall_circ(adj, w_int)
            if hits7 <= 2:
                print(f"  [H1 q=3 n=7 HIT!] prime={is_prime_digraph(adj)} wk={wk} wkT={wkT} HC={hc}(def={hd},Z={hZ}) w={w_int} edges={adj_to_edges(adj)}")
            if wk and wkT and not hc:
                dw_hits7 += 1
    print(f"  q=3 n=7 SC (250 trials): feas={feas7}, H1_hits={hits7}, DW_H1_hits={dw_hits7}")


if __name__ == "__main__":
    main()
