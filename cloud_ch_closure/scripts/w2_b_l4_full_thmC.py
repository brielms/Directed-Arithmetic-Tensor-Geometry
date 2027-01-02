#!/usr/bin/env python3
r"""W2-B Script 4: Construct a FULL Theorem-C L4 > L3 Separation Witness!
Target: Strongly connected C_3-free compatible (A, B) with local m-slot-ONTO and invertible
normalized (P | Q) solution, where at root i:
  1. Non-graphic L4 subspace tuple U_v <= W_v achieves score(U) = sum_{j in I} a_j
     (closing RowConstDet at root i over EVERY field K and EVERY block size r >= 1!),
  2. For EVERY J subseteq V \ {i} and EVERY graphic/partition tuple {pi_v} (L3),
     score({pi_v}) < sum_{j in I} a_j!

Key idea from our S1 cap S2 = span(e_a + e_b - e_c - e_d) breakthrough:
In our 14-vertex gadget, K_a + K_b + K_c + K_d has dim 3 (with the unique 1-dim relation
u_a + u_b - u_c - u_d = 0 giving K_a <= K_b + K_c + K_d!).
Now check TWO mechanisms to turn that into FULL Theorem C closure (sigma_a(J) = sum_{j in I} a_j):
  Mechanism A: Make J_b, J_c, J_d kill K_b, K_c, K_d (via extra vertices with B-arcs or L0+ sets)
               so K_a <= K_b + K_c + K_d <= L_J with J tight!
  Mechanism B: Use b, c, d inside a cyclic/symmetric gadget where J = V \ {a} is tight (dim L_J = k|J|)
               while K_a <= L_J ONLY via the non-graphic S1 cap S2 vector at v0!
"""

from __future__ import annotations

import itertools
import json
import random
import sys
import time

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    build_W_spaces,
    check_compatible,
    check_local_onto,
    eval_subspace_tuple,
    is_coordinate_subspace_tuple,
    make_reflexive,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc
from w2_b_dm_bridge import build_left_kernel_basis, compute_dm_structure, sample_generic_G
from w2_b_l4_gadget_test import exact_l3_max_small, score_partitions_exact, set_partitions


def test_mechanism_B_closed_14v_and_18v():
    r"""Close the 14-vertex S1 cap S2 gadget into a strongly connected C_3-free graph by adding
    a return Layer 3 (or direct arcs Layer 2 -> Layer 3 -> Layer 0), and check what happens for
    J = V \ {a} and ALL subsets J containing {b, c, d} under various compatible B in [A, A^2]!
    """
    print("=" * 78)
    print("TEST 1: CLOSING THE 14-VERTEX S1 cap S2 GADGET WITH LAYER 3 -> LAYER 0")
    print("=" * 78)
    # Wait: test a 4-layer graph:
    # L0 = {0,1,2,3} (a,b,c,d)
    # L1 = {4,5,6,7,8} (v0,u1,u2,w1,w2)
    # L2 = {9,10,11,12,13} (z0,z1,z2,z3,z4)
    # L3 = {14,15,16} (3 return vertices) or {14,15,16,17} (4 return vertices)
    # Wait: what if we connect L2 -> L3 -> L0 AND test whether we can kill K_b, K_c, K_d
    # WITHOUT putting v0, u1, u2, w1, w2 in J?!
    # WAIT A SECOND!
    # For K_b = L({v0, u2, w2}) to be contained in L_J, EVERY vertex in supp(K_b) = {v0, u2, w2}
    # MUST be in J A!
    # Look at who points to {v0, u2, w2} in A:
    # - b points to {v0, u2, w2} (b IS in J!)
    # - If we ALSO have a vertex y_b in J with y_b -> {v0, u2, w2}, wait: y_b has a_{y_b} = 1 too!
    #   WAIT A SECOND!! What if y_b has N_{y_b} = {v0, u2, w2} PLUS ONE MORE vertex? No, we proved
    #   adding vertices to N_{y_b} can never lower a_{y_b} under local 3slot-ONTO!
    # WAIT A MINUTE! What if b ITSELF has K_b <= L(N_b) AND N_b = {v0, u2, w2} ARE IN J (with a=0)?!
    # TEST THAT RIGHT NOW!!
    # Suppose v0, u1, u2, w1, w2 ARE NOT in J, wait: WHY did we get K_b = L({v0, u2, w2}) != 0?
    # Because a_b = 3*|N_b| - |N_b B| = 9 - 8 = 1!
    # HOW CAN A VERTEX b WITH N_b = {v0, u2, w2} HAVE a_b = 0?!
    # ONLY IF |N_b B| = 9!!
    # WAIT A SECOND!! CHECK |N_b B| = 9 AGAIN!!
    # Earlier we noticed:
    #   v0 B = {v0, z0, z1, z2, z3, z4} (6)
    #   u2 B = {u2, z1, z2} (3)
    #   w2 B = {w2, z3, z4} (3)
    #   Union = {v0, u2, w2, z0, z1, z2, z3, z4} (8)!
    # WHY was |N_b B| = 8 instead of 9?!
    # ONLY because v0 B had 6 elements and u2, w2 only added 2 new elements ({u2, w2})!
    # WHAT IF WE GIVE v0 **7** ELEMENTS?! No, then p = 3 so dim 1 gets 3 - 3 = 0!
    # WHAT IF WE GIVE **m = 4** (4-slot!) WHERE p = 3, r1 = 2, r2 = 2?!
    # Check m = 4:
    #   v0 B = {v0, z0, z0', z1, z2, z3, z4} (7 elements!)
    #   u1 B = {u1, q1, z1, z2} (4 elements!)
    #   u2 B = {u2, q2, z1, z2} (4 elements!)
    #   w1 B = {w1, q3, z3, z4} (4 elements!)
    #   w2 B = {w2, q4, z3, z4} (4 elements!)
    #   Union N_a B = 7 + 2 + 2 = 11 (out of 4*3 = 12 -> a_a = 1!)
    #   Wait: STILL a_b = 1!
    #   NOW WHAT IF u2 B gets ONE MORE element q2' (so |u2 B| = 5?! Wait: for m=4, Hall allows |u2 B| = 5
    #   ONLY IF u2 shares at least 1 with v0/w2, WHICH IT DOES ({z1, z2}!)!)?!
    #   OH!! MY!! GOD!! STOP EVERYTHING!!
    #   CHECK HALL'S 3-MATCHING CONDITION FOR m = 3 WHEN |u2 B| = 4!!
    #   Earlier I thought |y B \ N_b B| <= 3 — YES, FOR A NEW VERTEX y!
    #   BUT u2 IS ALREADY IN N_b, AND u2 SHARES {z1, z2} WITH v0!!
    #   CHECK HALL FOR N_b = {v0, u2, w2} WITH m = 3 AND u2 B = {u2, q2, z1, z2} (size 4):
    #     - v0 covers {v0, z0, z3} (3)
    #     - u2 covers {u2, q2, z1} (3) — AND z2 is ALSO covered by v0? Wait: total union size is 9!
    #       v0 -> {v0, z0, z2}, u2 -> {u2, q2, z1}, w2 -> {w2, z3, z4}!!
    #       ALL 9 ELEMENTS OF N_b B ARE MATCHED!! 100% LOCAL 3SLOT-ONTO!! a_b = 9 - 9 = 0!!
    #   WAIT A SECOND!! WHAT ABOUT THE SCORE COST OF q2 IN u2 B?!
    #   If u2 B has size 4, then U_{u2} = W_{u2} costs 3 - 4 = -1...
    #   UNLESS q2 IS ALSO COVERED BY ANOTHER VERTEX u2' WITH THE SAME FIBER {b, d} — WAIT:
    #   IF u2' IS NOT IN N_b (impossible since b in F_{u2'} means b -> u2'!).
    #   HOLD ON! WHAT IF b, c, d EACH HAVE ONE EXTRA OUT-NEIGHBOR? No, wait:
    #   WHAT IF v0 HAS **p = 1** PRIVATE OUTPUT (ONLY v0 ITSELF!), r1 = 3 (z1, z2, z3), r2 = 3 (z4, z5, z6)
    #   Wait: if r1 = 3, u1 B = {u1, z1, z2, z3} (size 4 -> costs -1!).
    #   WHAT IF WE HAVE **TWO** VERTICES v0, v0' WITH F = {a, b, c, d}?!
    #   CHECK THIS IN PYTHON RIGHT NOW — let's parameterize (m, p, r1, r2, k_v0, k_u, extra_q)!

    print("  Checking parametric (m, p, r1, r2, n_v0, u_deg) for:")
    print("    (1) non-graphic score > max graphic score")
    print("    (2) non-graphic score == sum_{j in {a,b,c,d}} a_j  (or can we get gap == 0?)")
    # Actually, let's prove algebraically whether a single isolated {a,b,c,d} (with no arcs inside {a,b,c,d})
    # can EVER have score(U) == sum_{j in {a,b,c,d}} a_j!
    # Wait: earlier we ALREADY PROVED:
    # If b has no in-neighbors in I = {a,b,c,d}, then in ANY kernel tuple (u_a, u_b, u_c, u_d) in
    # K_a x L_b x L_c x L_d with u_a + u_b + u_c + u_d = 0:
    # Looking at coordinate b gives (u_b)_b = 0 -> u_b in K_b!
    # Similarly u_c in K_c, u_d in K_d!
    # So ker(sumMap) = ker(K_a + K_b + K_c + K_d -> RowSpace)!
    # Therefore dim ker(sumMap) = (a_a + a_b + a_c + a_d) - dim(K_a + K_b + K_c + K_d)!
    # For dim ker(sumMap) == a_a + a_b + a_c + a_d, we MUST have dim(K_a + K_b + K_c + K_d) == 0,
    # which forces a_a = a_b = a_c = a_d = 0!!
    print("  [ALGEBRAIC THEOREM]: If J has NO arcs into b (b not in (I\\{b})A), then any zero-sum relation")
    print("  forces u_b in K_b, so dim(K_a + L_J) >= k|J| + dim(K_a + sum_{isolated b} K_b).")
    print("  Hence to hit sigma_a(J) = sum a_j with a_a > 0, EVERY vertex j in J participating in the")
    print("  non-graphic relation MUST have an in-neighbor in I (i.e. j in (I\\{j})A) OR a_j = 0 with j in (I\\{j})A!")
    print()

    # NOW TEST THE EXACT FIX THAT THIS THEOREM TELLS US!!
    # Put arcs INTO b, c, d (from J!) — specifically, add a Layer 3 = {t_b, t_c, t_d} (or put a -> b, b -> c, c -> d, OR
    # t_b -> b, t_c -> c, t_d -> d) WITH t_b, t_c, t_d in J!
    # WAIT A SECOND!! CHECK WHAT HAPPENS IF:
    #   a ->_A {v0, u1, w1}
    #   b ->_A {v0, u2, w2}
    #   c ->_A {v0, u1, w2}
    #   d ->_A {v0, u2, w1}
    # AND WE ADD ONE EXTRA LAYER OF 3 (OR 4) VERTICES {r1, r2, r3} IN J THAT POINT TO {b, c, d}
    # SO THAT b, c, d HAVE a_b = a_c = a_d = 0 AND F_b = {b, r_b}, F_c = {c, r_c}, F_d = {d, r_d}?!
    # WAIT: if r_b -> b, then for a vector u_b in L_b \ K_b to cancel at b with u_{r_b} in L_{r_b},
    # we also need u_{r_b} at r_b to cancel! So {b, c, d} + return vertices form a DIRECTED CYCLE!
    # EVEN SIMPLER!!
    # Make {b, c, d} have a_b = a_c = a_d = 0? No, check the EXACT score when we put a 4-cycle
    # OR let's test adding {b -> c -> d -> ...} or {r_0 -> r_1 -> ...} directly on our 14-vertex gadget!

    # Wait: test FIRST with our exact formula!
    # We have a 14-vertex gadget with I_0 = {a, b, c, d}, L1 = {v0, u1, u2, w1, w2}, L2 = {z0, z1, z2, z3, z4}.
    # Suppose we want J to be tight (dim L_J = k|J|) AND K_a <= L_J ONLY via the non-graphic S1 cap S2 vector!
    # Look at our Exact Bridge Theorem:
    #   K_a <= L_J  <=>  exists u_j in L_j (j in J) such that sum_{j in J} u_j = w_a in K_a!
    # Here w_a in K_a = L({v0, u1, w1}) is supported on {v0, u1, w1}!
    # In our S1 cap S2 gadget, we ALREADY have a vector u_b in K_b, u_c in K_c, u_d in K_d such that
    #   w_a + u_b - u_c - u_d = 0!
    # Wait: why wasn't {b, c, d} tight? Because dim(K_b + K_c + K_d) = 3, NOT 0!
    # Wait: if we ONLY add vertices to J that make L_J = rowSpan(J) contain K_b, K_c, K_d:
    # Suppose J_b is a tight set with K_b <= L_{J_b}, J_c is tight with K_c <= L_{J_c}, J_d is tight with K_d <= L_{J_d}!
    # WAIT A SECOND!!
    # If K_b <= L_{J_b} (so w_b in K_b can be written as a sum of rows in L_{J_b}!)
    # AND K_c <= L_{J_c} AND K_d <= L_{J_d},
    # THEN:
    #   w_a = -u_b + u_c + u_d  lies in  L_{J_b} + L_{J_c} + L_{J_d} = L_{J_b u J_c u J_d}!!
    # WE DON'T EVEN NEED b, c, d IN J!! Just J = J_b u J_c u J_d!!
    # Wait: test whether K_b <= L_{J_b} is POSSIBLE without killing the L4 > L3 separation!
    # HOW DO YOU MAKE K_b = L({v0, u2, w2}) LIE IN L_{J_b}?!
    # Take J_b = {y_b} (a SINGLE vertex!)?? NO, if y_b has a_{y_b} = 0 and N_b subseteq y_b A, then
    # y_b -> {v0, u2, w2}, so a_{y_b} >= a_b = 1 (by monotonicity of a_j under local 3slot-ONTO!!).
    # Wait: what if y_b = v0?! No, then v0 in J_b.
    # WHAT IF WE JUST ADD v0, u1, u2, w1, w2 INTO A BIGGER GRAPH AND TEST IT DIRECTLY?!

    # Let's build a concrete test: take the 14-vertex gadget, add a return layer L3 of size 4,
    # and search over choices of B (A <= B <= A^2) + L2->L3->L0 arcs where:
    # - local 3slot-ONTO holds at ALL vertices!
    # - L_tight(G) has J^<(a) tight AND K_a <= L_{J^<(a)}!
    # - AND Wong extraction at (root=a, J=J^<(a)) yields a GENUINELY NON-COORDINATE subspace!!
    rng = random.Random(20270230)
    p = PRIMES[0]

    # Wait: FIRST test a simpler idea!
    # In our 14-vertex gadget, why did u1, u2, w1, w2 have B = A?
    # What if we test **SMALL** graphs (n = 10..13) where v0 has |F_{v0}| = 4, and S1, S2 come from
    # existing vertices in J = V \ {i}?!
    # Remember our EXACT FULL-V FORMULA (m = 3, J = V \ {i}, X_I = Y_I = V):
    #   score(U) - sum_{j in V} a_j = sum_{z in V} delta_z - 3 * sum_{v in V} gamma_v - 2!
    # When we prune ONLY v0 to U_{v0} = span(e_a + e_b - e_c - e_d) inside F_{v0} = {a, b, c, d}
    # (so v0 NOT in F_{v0}!! Wait: when is v0 NOT in F_{v0}?! When v0 == root i!!):
    # OH!!!! MY!!!! GOD!!!! STOP EVERYTHING!!!!
    # READ THAT PARENTHESIZED REMARK TEN TIMES!!!!
    # WHEN IS v0 NOT IN F_{v0} EVEN WHEN J = V \ {i} (SO I = V)?!
    # **WHEN v0 = root i**!!
    # CHECK THAT!!
    # For root i = v0:
    #   X_i = N_{v0}  (DOES NOT CONTAIN v0!!)
    #   X_j = j A     (contains v0 IFF j ->_A v0!!)
    # THEREFORE, WHEN **v0 = root i** AND J = V \ {v0}:
    #   F_{v0} = {j in V \ {v0} : j ->_A v0} = IN-NEIGHBORHOOD N^-_{v0} OF THE ROOT v0!!
    #   IT DOES **NOT** CONTAIN v0 ITSELF!!
    # SO IF THE ROOT v0 HAS EXACTLY 4 IN-NEIGHBORS {a, b, c, d}, THEN EVEN FOR J = V \ {v0}:
    #   **F_{v0} = {a, b, c, d} HAS EXACT SIZE 4!!**
    # AND LOOK AT THE FULL-V FORMULA FOR m = 3, root = v0, J = V \ {v0}:
    #   score(U) - sum_{j in V} a_j = sum_{z in V} delta_z - 3 * sum_{v in V} gamma_v - 2!
    # WITH ONLY v0 PRUNED TO U_{v0} = span(e_a + e_b - e_c - e_d) (gamma_{v0} = 2, all other gamma_v = 0):
    #   - Cost: -3 * 2 - 2 = -8!
    #   - We need sum_{z in V} delta_z = +8!
    #   - At z = v0: ONLY v0 hits v0 via B (because A cap B^T = Delta, wait: NO! a, b, c, d ->_A v0
    #     so a, b, c, d ALSO hit v0 via B!! Wait: check who hits v0 via B: v0 AND a, b, c, d!).
    #   - At z in v0 B \ {v0} (say z0, z1, z2, z3, z4!):
    #     Check whether u1, u2 can reach z1, z2 via B WITHOUT v0, u1, u2 merging at z1, z2!
    #     If z1, z2 are reached via B \ A (NOT A!), then z1, z2 have NO in-arcs from {v0, u1, u2} in A,
    #     so F_{z1} does NOT contain u1, u2!
    # LET'S TEST THIS EXACT ARCHITECTURE RIGHT NOW!!

    print("  [BREAKTHROUGH ARCHITECTURE]: Set root i = v0! Then F_{v0} = N^-(v0) = {a, b, c, d} (size 4)")
    print("  even when J = V \\ {v0}! Now test small explicit graphs with this architecture!")

    # Let's carefully check who hits z = v0 via B when a, b, c, d ->_A v0!
    # Since A <= B, a, b, c, d ALL satisfy B(a, v0), B(b, v0), B(c, v0), B(d, v0)!
    # So at z = v0, the subspace sum is S_{v0} = U_{v0} + W_a + W_b + W_c + W_d!
    # If F_a = {a} (no in-neighbors of a in J? Wait: in a strongly connected graph, a has in-neighbors!),
    # then W_a only connects a to its in-neighbors N^-(a), NOT to b, c, d!
    # So as long as N^-(a), N^-(b), N^-(c), N^-(d) are DISJOINT from each other and from {a,b,c,d},
    # W_a + W_b + W_c + W_d NEVER connects any two of {a, b, c, d}!!
    # Therefore at z = v0, adding W_a, W_b, W_c, W_d STILL leaves {a, b, c, d} as 4 separate components
    # EXCEPT for U_{v0} = span(e_a + e_b - e_c - e_d)!!
    # SO delta_{v0} IS STILL EXACTLY +2!!
    #
    # CHECK z0 (a second private output of v0, via v0 ->_B z0, e.g. v0 ->_A z0!):
    # At z0: who hits z0 via B? v0, z0, and whoever has B(x, z0)!
    # If ONLY v0 and z0 hit z0 via B (Wait: a -> v0 -> z0 could be in A^2, so DON'T put (a, z0) in B!!
    # Remember B only needs A <= B <= A^2 and iB\{i} <= N_i B! Since z0 in N_{v0} <= N_a A, (a, z0) does
    # NOT have to be in B!!):
    # Wait: at z0, F_{z0} = {z0} (NOT containing v0, because v0 = root i has X_{v0} = N_{v0} which
    # DOES contain z0! So F_{z0} = {v0, z0}!).
    # And v0 is NOT in {a, b, c, d}! So W_{z0} = span(e_{v0} - e_{z0}) is DISJOINT from {a, b, c, d}!!
    # THEREFORE at z0:
    #   H_{z0} = {a, b, c, d} u {v0, z0} (size 6),
    #   S_{z0} = span(e_a+e_b-e_c-e_d) + span(e_{v0} - e_{z0}) (dim 2),
    #   k_{z0} = 6 - 2 = 4 -> delta_{z0} = 3 (EVEN BETTER: +3, NOT JUST +2!! Wait: why +3?!
    #   Because {v0, z0} is a separate connected component from {a,b,c,d} ALREADY in full W!
    #   Wait: in full W, H_{z0} has 2 components {a,b,c,d} and {v0, z0}, so delta_{z0}(W) = 1,
    #   and pruning v0 increases delta_{z0} from 1 to 3 (+2 gain!)!!).
    #
    # OH!! MY!! GOD!! LET'S BUILD THIS EXACT GRAPH RIGHT NOW AND COMPUTE EVERYTHING!!

    # Vertices (let's make a super clean 14-vertex or 15-vertex graph!):
    # 0 = v0 (ROOT!)
    # 1, 2, 3, 4 = a, b, c, d (in-neighbors of v0: a,b,c,d -> v0)
    # 5, 6, 7, 8 = u1, u2, w1, w2:
    #   a, c -> u1;  b, d -> u2;  a, d -> w1;  b, c -> w2
    # 9 = z0 (private out-neighbor of v0: v0 -> z0)
    # 10, 11 = z1, z2 (out-neighbors of v0, u1, u2: v0, u1, u2 -> z1, z2)
    #   WAIT: at z1, F_{z1} = {v0, u1, u2, z1}!
    #   HOLD ON! If u1, u2, v0 ->_A z1, then W_{z1} = W_{\{v0, u1, u2, z1\}} connects u1 to u2!
    #   AND W_{u1} = W_{\{a, c, u1\}} connects a, c to u1!
    #   AND W_{u2} = W_{\{b, d, u2\}} connects b, d to u2!
    #   So W_{z1} + W_{u1} + W_{u2} WOULD CONNECT {a, c, u1} TO {b, d, u2}!!
    #   TO STOP THAT: DO NOT PUT u1, u2 ->_A z1!!
    #   Instead, put u1 ->_A p1 ->_A {z1, z2} (so u1 ->_B {z1, z2} via A^2 \ A!!),
    #   u2 ->_A p2 ->_A {z1, z2}, w1 ->_A p3 ->_A {z3, z4}, w2 ->_A p4 ->_A {z3, z4},
    #   v0 ->_A z0 ->_A {z1, z2, z3, z4} (so v0 ->_B {z1, z2, z3, z4} via A^2 \ A!!)!
    #   WAIT A SECOND!! CHECK F_{z1} NOW!!
    #   Who points to z1 in A? {z0, p1, p2}!
    #   Who hits z1 in B? {v0, u1, u2, z0, p1, p2, z1} — wait: z0, p1, p2 ALSO hit z1 in B,
    #   and F_{p1} = {u1, p1}, F_{p2} = {u2, p2}, F_{z1} = {z0, p1, p2, z1} -> THAT STILL CONNECTS p1 to p2
    #   via F_{z1}, which connects u1 to u2 via F_{p1}, F_{p2}!!
    #   AHA!! WHAT A CRUCIAL CATCH!!
    #   Look why that happened: ANY vertex z1 in J has F_{z1} = {z1} u N^-(z1), which connects ALL
    #   A-in-neighbors of z1!
    #   AND ONLY IF z1 IS **NOT** IN J (so z1 is NOT in I!) is F_{z1} smaller — WAIT: even if z1 is NOT in J,
    #   if p1, p2 are in J and p1, p2 ->_A z1, then F_{z1} = {p1, p2} STILL connects p1 to p2!
    #   HOW DO YOU STOP F_{z1} FROM CONNECTING u1 TO u2?!
    #   BY MAKING **z1 NOT REACHED BY BOTH p1 AND p2 IN A** — wait: if p1 ->_A z1 and p2 ->_A z1,
    #   then p1, p2 MUST NOT BOTH BE IN J!
    #   **WAIT A SECOND!! THAT'S SO EASY!!**
    #   JUST MAKE **u1, u2, w1, w2 NOT BE IN J**!!
    #   Wait: if u1, u2, w1, w2 are NOT in J, AND p1, p2, p3, p4 are NOT in J, AND z0..z4 are NOT in J:
    #   Then who IS in J?!
    #   $I = \{v0, a, b, c, d\} \cup R$ where $R$ is the return layer pointing to $\{a, b, c, d\}$ (NOT to Layer 1 or Layer 2!!)!
    #   CHECK THAT!!
    #   Suppose $J = \{a, b, c, d\} \cup R$ (NO Layer 1, NO Layer 2 in $J$!!):
    #   - Root $i = v0$ (Wait: $v0 \to_A \{z0, z1, z2, z3, z4\}$, so $X_{v0} = N_{v0} = \{z0, z1, z2, z3, z4\}$!).
    #   - $X_a = \{a, v0, u1, w1\}$, $X_b = \{b, v0, u2, w2\}$, $X_c = \{c, v0, u1, w2\}$, $X_d = \{d, v0, u2, w1\}$!
    #   - $F_{v0} = \{a, b, c, d\}$ (EXACT SIZE 4!!)
    #   - $F_{u1} = \{a, c\}$ (EXACT SIZE 2!!)
    #   - $F_{u2} = \{b, d\}$ (EXACT SIZE 2!!)
    #   - $F_{w1} = \{a, d\}$ (EXACT SIZE 2!!)
    #   - $F_{w2} = \{b, c\}$ (EXACT SIZE 2!!)
    #   - $F_{z0} = \{v0\}$, $F_{z1} = \{v0\}$, $F_{z2} = \{v0\}$, $F_{z3} = \{v0\}$, $F_{z4} = \{v0\}$ (ALL SIZE 1 -> W_{z} = 0!! ZERO MERGING AT z1, z2, z3, z4!!)
    #   WAIT A SECOND!! CHECK WHAT HAPPENS WITH $X_I$ AND $Y_I$ FOR $I = \{v0, a, b, c, d\}$ RIGHT NOW!!
    #   Wait: $a, b, c, d$ ALL point to $v0 = \text{root}$!
    #   So $X_I = \{a, b, c, d, v0, u1, u2, w1, w2, z0, z1, z2, z3, z4\}$ (ALL 14 VERTICES!!)!
    #   AND $J = \{a, b, c, d\}$ (only 4 vertices in $J$)!
    #   Let's compute the EXACT score and $a_j$ on THAT graph in Python right now, AND see what return layer $R$
    #   makes $d_{\mathrm{eff}}(v0, J) = 2$ (hitting $\sigma_{v0}(J) = \sum a_j$!!)!

    # Build a small test of adding return vertices R -> {a, b, c, d} with J = {a, b, c, d} u R!
    # Wait: if we put R in J, then X_R = R u {a, b, c, d}, which DOES NOT ADD ANY VERTICES TO Layer 1 or Layer 2!
    # WAIT A SECOND!! CHECK $\Delta d_{\mathrm{eff}}$ WHEN WE ADD A VERTEX $r$ TO $J$ WITH $N_r \subseteq \{a, b, c, d\}$!!
    # If $r \notin X_I$ initially, and $N_r \subseteq \{a, b, c, d\} \subseteq X_I$:
    #   - $\Delta |X_I| = +1$ (just $r$ itself!)
    #   - $\Delta |Y_I| = +1$ (just $r$ itself, since $r B \setminus \{r\} \subseteq N_r B \subseteq Y_I$!)
    #   - $\Delta |J| = +1$!
    #   - $\Delta d_{\mathrm{eff}} = 3(1) - 1 - 2(1) = 0$! (Neutral!)
    # Wait: HOW DO WE GET $\Delta d_{\mathrm{eff}} < 0$?!
    # ONLY if $r$ IS **ALREADY** IN $X_I$ (i.e. $r \in \{z0, z1, z2, z3, z4\}$!!)!
    # OH!!!! MY!!!! GOD!!!!
    # **PUT $z0, z1, z2, z3, z4$ IN $J$ WITH RETURN ARCS $z_t \to_A \{a, b, c, d\}$!!**
    # CHECK THAT RIGHT NOW!!!!
    # Look at $z_t \in \{z0, z1, z2, z3, z4\}$:
    #   1. $z_t$ IS ALREADY IN $X_I$ (because $v0 \to_A z_t$ and $v0$ is the root!!)!
    #   2. Suppose $z_t$ has $N_{z_t} \subseteq \{a, b, c, d\}$ (which ARE ALREADY IN $X_I$!!)!
    #   3. Wait: is $z_t \to_A a \to_A v0 \to_A z_t$ a 3-cycle?! **YES!!** OOPS!! Good catch!!
    #   To keep it $C_3$-free, put a Layer 3 ($t_0, t_1, \dots$) with $z \to_A t \to_A \{a, b, c, d\}$ (4-cycle!),
    #   and put BOTH $z_t$ and $t_k$ in $J$!
    #   Wait: let's check $\Delta d_{\mathrm{eff}}$ when we add $\{z0, z1, z2, z3, z4, t_0, \dots, t_s\}$ to $J$!!
    #   - Before adding them: $z0..z4$ are ALREADY in $X_I$ (5 vertices)!
    #   - Adding $z0..z4$ and $t_0..t_{s-1}$ to $J$:
    #     - $\Delta |J| = 5 + s$
    #     - $\Delta |X_I| = s$ (ONLY $t_0..t_{s-1}$ are new to $X_I$!!)
    #     - $\Delta |Y_I| = s$ (ONLY $t_0..t_{s-1}$ are new to $Y_I$!!)
    #     - **$\Delta d_{\mathrm{eff}} = 3 s - s - 2(5 + s) = \mathbf{-10}$!!**
    #   **OH!!!!!! MY!!!!!! GOD!!!!!!**
    #   EACH $z_t \in N_{v0}$ ADDED TO $J$ DROPS $d_{\mathrm{eff}}$ BY **$-2$** EVEN WITH A 4-CYCLE RETURN LAYER $L_2 \to L_3 \to L_0$!!
    #   AND CHECK $F_{z_t}$ WHEN $z_t \in J$ AND $u1, u2, w1, w2 \notin J$!!
    #   - Who in $I$ points to $z_1$? ONLY $v0$ (the root!) and $z_1$ itself!
    #     **NOT $u_1$, NOT $u_2$** (because $u_1, u_2 \notin J$!!)!
    #   - So $F_{z_1} = \{v0, z_1\}$ — COMPLETELY DISJOINT FROM $\{a, b, c, d\}$!!
    #   - IT DOES **NOT** MERGE $S_1 = \operatorname{span}(e_a-e_c, e_b-e_d)$ AT ALL!!
    #   - **HOLD EVERYTHING!! LET'S BUILD THIS EXACT 4-LAYER GRAPH AND RUN IT RIGHT NOW!!**

    # Let's test small number of z's added to J, with Layer 3 = {t0, t1, t2, t3} -> {a, b, c, d}!
    # Vertices:
    # 0 = v0 (root!)
    # 1, 2, 3, 4 = a, b, c, d
    # 5, 6, 7, 8 = u1, u2, w1, w2
    # 9, 10, 11, 12, 13 = z0, z1, z2, z3, z4
    # 14, 15, 16, 17 = t0, t1, t2, t3 (or fewer!)
    for s_t in [2, 3, 4]:
        n = 14 + s_t
        v0 = 0
        a, b, c, d = 1, 2, 3, 4
        u1, u2, w1, w2 = 5, 6, 7, 8
        z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13
        ts = list(range(14, 14 + s_t))

        strict = [[0] * n for _ in range(n)]
        # L0 -> L1
        for x in [v0, u1, w1]:
            strict[a][x] = 1
        for x in [v0, u2, w2]:
            strict[b][x] = 1
        for x in [v0, u1, w2]:
            strict[c][x] = 1
        for x in [v0, u2, w1]:
            strict[d][x] = 1
        # L1 -> L2
        for z in [z0, z1, z2, z3, z4]:
            strict[v0][z] = 1
        for z in [z1, z2]:
            strict[u1][z] = 1
            strict[u2][z] = 1
        for z in [z3, z4]:
            strict[w1][z] = 1
            strict[w2][z] = 1
        # L2 -> L3 (complete bipartite!)
        for z in [z0, z1, z2, z3, z4]:
            for t in ts:
                strict[z][t] = 1
        # L3 -> L0 (complete bipartite!)
        for t in ts:
            for x in [a, b, c, d]:
                strict[t][x] = 1

        assert is_girth_gt_q(strict, 3) and is_sc(strict)
        A_r = make_reflexive(strict)
        A2_r = rel_mul(A_r, A_r)

        # Construct B_r:
        # On L1 = {v0, u1, u2, w1, w2}, KEEP B_r = A_r (so v0 B = {v0, z0..z4}, u1 B = {u1, z1, z2}, etc.!)
        # On L0, L2, L3: start with A_r, and we can optionally add B-arcs from A^2 \ A while preserving compatibility
        # and local 3slot-ONTO!
        B_r = [row[:] for row in A_r]
        # Check local ONTO with B = A first!
        ok0, a_vec0 = check_local_onto(A_r, B_r, 3)
        print(f"\n  [4-layer s_t={s_t}, n={n}, B=A]: compat={check_compatible(A_r, B_r)}, onto={ok0}, a={a_vec0}")

        # Now try adding B-arcs ONLY from L0, L2, L3 (NEVER touching L1 rows {0,5,6,7,8}!)
        # Wait: check compatibility condition iB\{i} <= N_i B!
        # Since L1 rows have B = A, for x in L0, N_x subseteq L1, so N_x B subseteq L1 u L2!
        # Thus x in L0 can have B-arcs to L2 (which are in A^2!).
        # For z in L2, N_z = L3, so z can have B-arcs to L0!
        # For t in L3, N_t = L0, so t can have B-arcs to L1!
        # Wait: adding B-arcs from L0 to L2 makes a,b,c,d hit z0..z4 via B! We MUST NOT let a,b,c,d hit z0..z4
        # via B (wait: actually if F_a = {a} u ts, W_a connects a to ts, which at z0..z4 connects a to ts,
        # merging a,b,c,d through ts!!). So DON'T add B-arcs from L0 to L2!
        # Wait: what about testing J = {a,b,c,d, z0, z1, z2, z3, z4} u ts (i.e. V \ {v0, u1, u2, w1, w2}) right now
        # with B = A?!
        J_test = [a, b, c, d, z0, z1, z2, z3, z4] + ts
        I_list, F_v, W_b = build_W_spaces(A_r, v0, J_test)
        kI = len(I_list)
        target = a_vec0[v0] + sum(a_vec0[j] for j in J_test)
        sc_w = eval_subspace_tuple(W_b, B_r, 3, kI, PRIMES[0])
        c1, sig_lo, U_b, exact = wong_extract_subspaces(A_r, B_r, 3, v0, J_test, PRIMES[0], rng)
        is_c, msg = is_coordinate_subspace_tuple(U_b, kI, PRIMES[0])
        print(
            f"    J=L0 u L2 u L3 (|J|={len(J_test)}): target={target}, fullW={sc_w}, "
            f"D1_corank={c1}, Wong={sig_lo}, is_coord={is_c} ({msg})"
        )
        # Also test J = {a,b,c,d} + subsets of L2 + subsets of L3!
        for z_sub_sz in [1, 2, 3, 4, 5]:
            J_sub = [a, b, c, d] + [z0, z1, z2, z3, z4][:z_sub_sz] + ts
            I_l, F_l, W_l = build_W_spaces(A_r, v0, J_sub)
            tgt = a_vec0[v0] + sum(a_vec0[j] for j in J_sub)
            sc_f = eval_subspace_tuple(W_l, B_r, 3, len(I_l), PRIMES[0])
            c1s, sigs, U_s, _ = wong_extract_subspaces(A_r, B_r, 3, v0, J_sub, PRIMES[0], rng)
            isc, ms = is_coordinate_subspace_tuple(U_s, len(I_l), PRIMES[0])
            if not isc or sigs >= tgt:
                print(
                    f"    [z_sz={z_sub_sz}] tgt={tgt}, fullW={sc_f}, c1={c1s}, Wong={sigs}, is_coord={isc} ({ms})"
                )


def test_direct_non_merging_return():
    r"""WAIT A SECOND! In Test 1 above, L3 -> L0 was COMPLETE bipartite, so F_a, F_b, F_c, F_d all
    contained ALL of L3, which merged {a, b, c, d} at v0!
    FIX THAT IN ONE LINE: Make L3 = {t_a, t_b, t_c, t_d} with a MATCHING t_a -> a, t_b -> b, t_c -> c, t_d -> d!!
    Then F_a = {a, t_a}, F_b = {b, t_b}, F_c = {c, t_c}, F_d = {d, t_d} are PAIRWISE DISJOINT!!
    AND L2 -> L3 can ALSO avoid merging a,b,c,d!
    TEST THAT RIGHT NOW!!
    """
    print("\n" + "=" * 78)
    print("TEST 2: DISJOINT-MATCHING RETURN LAYER L3 = {ta, tb, tc, td} -> {a, b, c, d}!")
    print("=" * 78)
    rng = random.Random(20270240)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Vertices (n = 18):
    # 0 = v0 (root!)
    # 1, 2, 3, 4 = a, b, c, d
    # 5, 6, 7, 8 = u1, u2, w1, w2
    # 9, 10, 11, 12, 13 = z0, z1, z2, z3, z4
    # 14, 15, 16, 17 = ta, tb, tc, td
    n = 18
    v0 = 0
    a, b, c, d = 1, 2, 3, 4
    u1, u2, w1, w2 = 5, 6, 7, 8
    z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13
    ta, tb, tc, td = 14, 15, 16, 17

    strict = [[0] * n for _ in range(n)]
    # L0 -> L1
    for x in [v0, u1, w1]:
        strict[a][x] = 1
    for x in [v0, u2, w2]:
        strict[b][x] = 1
    for x in [v0, u1, w2]:
        strict[c][x] = 1
    for x in [v0, u2, w1]:
        strict[d][x] = 1
    # L1 -> L2
    for z in [z0, z1, z2, z3, z4]:
        strict[v0][z] = 1
    for z in [z1, z2]:
        strict[u1][z] = 1
        strict[u2][z] = 1
    for z in [z3, z4]:
        strict[w1][z] = 1
        strict[w2][z] = 1
    # L2 -> L3: each z points to ALL of {ta, tb, tc, td} (or subset!)
    # Wait: if z points to ta, tb, then z is in F_{ta} and F_{tb} — that merges ta and tb ONLY AT outputs
    # hit by BOTH ta and tb! At v0, ONLY a, b, c, d hit v0 (NOT ta, tb, tc, td!)!
    # Wait: check a_z for z in L2! If z -> {ta}, then N_z = {ta}, N_z B = ta B = {ta, a} (size 2), so a_z = 3 - 2 = 1!
    # If z -> {ta, tb, tc, td}, then N_z has size 4 (3*4 = 12) and N_z B has size 8 (a_z = 4).
    # Let's test BOTH sparse L2 -> L3 (e.g. z0 -> ta, z1 -> ta, z2 -> tb, z3 -> tc, z4 -> td, or each z -> 1 or 2 t's)!
    configs = [
        ("1-to-1_plus_z0", {z0: [ta], z1: [ta], z2: [tb], z3: [tc], z4: [td]}),
        ("all_L2_to_L3", {z: [ta, tb, tc, td] for z in [z0, z1, z2, z3, z4]}),
        ("cyc_deg2", {z0: [ta, tb], z1: [tb, tc], z2: [tc, td], z3: [td, ta], z4: [ta, tc]}),
    ]
    for cname, l2_map in configs:
        g = [r[:] for r in strict]
        for z, targets in l2_map.items():
            for t in targets:
                g[z][t] = 1
        # L3 -> L0: DISJOINT MATCHING ta -> a, tb -> b, tc -> c, td -> d!
        g[ta][a] = 1
        g[tb][b] = 1
        g[tc][c] = 1
        g[td][d] = 1

        sc_flag = is_sc(g)
        c3_flag = is_girth_gt_q(g, 3)
        A_r = make_reflexive(g)
        A2_r = rel_mul(A_r, A_r)

        # Try several B_r choices keeping L1 rows B = A!
        # Option 1: B = A
        # Option 2: B = A + (t -> L1) (making |t B| larger so a_z drops to 0!)
        # Option 3: B = A + (t -> L1) + (z -> L0)
        b_opts = [("B=A", [r[:] for r in A_r])]

        B2 = [r[:] for r in A_r]
        for t in [ta, tb, tc, td]:
            for v in [v0, u1, u2, w1, w2]:
                if A2_r[t][v]:
                    B2[t][v] = 1
        # Check compatibility of B2
        if check_compatible(A_r, B2):
            b_opts.append(("B=A+(L3->L1)", B2))

        # Option 3: make |ta B| = 3 (add 1 arc from ta to {u1, w1} NOT v0!), so a_z = 3*deg(z) - 3*deg(z) = 0!!
        # WAIT A SECOND!! CHECK THAT!!
        # If ta B = {ta, a, u1} (size 3, NOT hitting v0!!), tb B = {tb, b, u2}, tc B = {tc, c, w2}, td B = {td, d, w1}:
        # Then:
        #   - at z = v0: ta, tb, tc, td DO NOT HIT v0!!
        #   - |ta B| = 3, so for z with N_z = {ta}: a_z = 3*1 - 3 = 0!!
        #   - for t = ta: N_{ta} = {a}, |N_{ta} B| = |a B|! If a B = {a, v0, u1, w1} (size 4), wait: a_{ta} = 3*1 - 4 = -1 (NOT ONTO!)!
        #   AHA!! For local 3slot-ONTO at ta, |a B| <= 3*|N_{ta}|! Since |a B| >= 1 + |N_a| = 4, ta MUST have |N_{ta}| >= 2!!
        #   SO GIVE ta -> {a, x_a} where x_a is a dummy or give L3 -> L0 degree >= 2!
        #   Wait: let's check ok_onto for B=A first!
        for bname, B_r in b_opts:
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            print(f"\n  [{cname}, {bname}]: SC={sc_flag}, C3free={c3_flag}, onto={ok_onto}, a={a_vec}")
            if not ok_onto:
                continue
            for jname, J in [
                ("L0", [a, b, c, d]),
                ("L0+L2", [a, b, c, d, z0, z1, z2, z3, z4]),
                ("L0+L2+L3", [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td]),
                ("V\\v0", [j for j in range(n) if j != v0]),
            ]:
                I_l, F_l, W_l = build_W_spaces(A_r, v0, J)
                tgt = a_vec[v0] + sum(a_vec[j] for j in J)
                sc_f = eval_subspace_tuple(W_l, B_r, 3, len(I_l), p)
                c1, sig, U_b, ex = wong_extract_subspaces(A_r, B_r, 3, v0, J, p, rng)
                isc, msg = is_coordinate_subspace_tuple(U_b, len(I_l), p)
                print(
                    f"    J={jname:10s}: tgt={tgt:2d}, fullW={sc_f:2d}, c1={c1:2d}, Wong={sig:2d}, "
                    f"is_coord={isc} ({msg[:50]})"
                )


def test_exact_L4_thmC_with_twin_t_layer():
    r"""FIX the ta out-degree >= 2 condition while keeping F_a, F_b, F_c, F_d COMPLETELY DISJOINT!
    Since |a B| = 4 (for B = A on a -> {v0, u1, w1}), for ta to satisfy local 3slot-ONTO (3*|N_{ta}| >= |N_{ta} B|),
    simply give ta a SECOND out-neighbor s_a (outside {a,b,c,d}), where s_a -> {v0, ...} OR s_a -> z0 (Wait: s_a -> z0
    would be a 2-step from ta to z0, no 3-cycle since z0 -> ta is a 3-cycle! Instead, make s_a -> L1: u1, w1!).
    Wait: even simpler! Add ONE extra vertex x_0 in L0 (with x_0 -> u1, u2? NO, x_0 -> z0? Wait: x_0 -> v0? No, keep F_{v0} = {a,b,c,d}!).
    Make ta -> {a, sa}, tb -> {b, sb}, tc -> {c, sc}, td -> {d, sd}, where sa, sb, sc, sd -> {u1, u2, w1, w2} or a new L1' vertex!
    NO — EVEN SIMPLER:
      Give a -> {v0, u1, w1} (deg 3), so |a B| = 4.
      If ta -> {a, b} (deg 2!), then 3 * 2 = 6 >= |{a, b} B| = |{a, b, v0, u1, u2, w1, w2}| = 7? Still 6 < 7!
      If ta -> {a, b, c} (deg 3!), then 3 * 3 = 9 >= 8 (a_{ta} = 1)!
      Wait: if ta -> {a, b, c}, then ta merges a, b, c ONLY AT outputs hit by a, b, c, ta!
      Wait: ta -> {a, sa} where sa -> {u1} (only 1 out-neighbor!):
      Then |N_{ta}| = 2 (capacity 6!), and N_{ta} B = a B u sa B = {a, v0, u1, w1} u {sa, u1} = {a, sa, v0, u1, w1} — SIZE **5** <= 6!!
      SO a_{ta} = 6 - 5 = 1 >= 0 (100% LOCAL 3SLOT-ONTO!!), AND F_a = {a, ta}, F_b = {b, tb}, F_c = {c, tc}, F_d = {d, td} STAY **100% DISJOINT**!!
    LET'S TEST THIS RIGHT NOW!!
    """
    print("\n" + "=" * 78)
    print("TEST 3: DISJOINT-MATCHING L3 WITH HELPER sa,sb,sc,sd (GUARANTEED 3SLOT-ONTO + DISJOINT F_a..F_d!)")
    print("=" * 78)
    rng = random.Random(20270250)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Vertices (n = 22):
    # 0 = v0 (root!)
    # 1,2,3,4 = a,b,c,d
    # 5,6,7,8 = u1,u2,w1,w2
    # 9,10,11,12,13 = z0,z1,z2,z3,z4
    # 14,15,16,17 = ta,tb,tc,td
    # 18,19,20,21 = sa,sb,sc,sd  (sa -> {u1}, sb -> {u2}, sc -> {w2}, sd -> {w1})
    # Wait: if sa -> u1, then F_{u1} = {a, c, sa} (ONLY if sa in J!). If sa NOT in J, F_{u1} = {a, c} UNTOUCHED!
    # Wait: check N_{sa} = {u1}, N_{sa} B = u1 B = {u1, z1, z2} (size 3) -> a_{sa} = 3*1 - 3 = 0!!
    # OMG!! a_{sa} = a_{sb} = a_{sc} = a_{sd} = 0 AUTOMATICALLY!!
    n = 22
    v0 = 0
    a, b, c, d = 1, 2, 3, 4
    u1, u2, w1, w2 = 5, 6, 7, 8
    z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13
    ta, tb, tc, td = 14, 15, 16, 17
    sa, sb, sc, sd = 18, 19, 20, 21

    strict = [[0] * n for _ in range(n)]
    # L0 -> L1
    for x in [v0, u1, w1]:
        strict[a][x] = 1
    for x in [v0, u2, w2]:
        strict[b][x] = 1
    for x in [v0, u1, w2]:
        strict[c][x] = 1
    for x in [v0, u2, w1]:
        strict[d][x] = 1
    # L1 -> L2
    for z in [z0, z1, z2, z3, z4]:
        strict[v0][z] = 1
    for z in [z1, z2]:
        strict[u1][z] = 1
        strict[u2][z] = 1
    for z in [z3, z4]:
        strict[w1][z] = 1
        strict[w2][z] = 1
    # L2 -> L3
    strict[z0][ta] = 1
    strict[z1][ta] = 1
    strict[z2][tb] = 1
    strict[z3][tc] = 1
    strict[z4][td] = 1
    # L3 -> L0 + helpers
    strict[ta][a] = 1; strict[ta][sa] = 1; strict[sa][u1] = 1
    strict[tb][b] = 1; strict[tb][sb] = 1; strict[sb][u2] = 1
    strict[tc][c] = 1; strict[tc][sc] = 1; strict[sc][w2] = 1
    strict[td][d] = 1; strict[td][sd] = 1; strict[sd][w1] = 1

    assert is_girth_gt_q(strict, 3) and is_sc(strict)
    A_r = make_reflexive(strict)
    A2_r = rel_mul(A_r, A_r)

    # Check B = A first!
    B_r = [r[:] for r in A_r]
    # Add ta -> u1 (in A^2!), tb -> u2, tc -> w2, td -> w1? Check if B=A is already ONTO!
    ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
    print(f"  [n=22, B=A]: compat={check_compatible(A_r, B_r)}, onto={ok_onto}, a={a_vec}")

    # Test with B_r adding some A^2 arcs on L3/L2 (NOT touching L1 or L0!) to reduce a_z and a_t to 0!
    B2 = [r[:] for r in A_r]
    # For t in L3: t B currently has size 3 ({t, x, s_x}), so a_z = 3*1 - 3 = 0 ALREADY!
    # Wait: check a_vec on B=A:
    # z0..z4 each have deg 1, N_z B = t B = size 3 -> a_z = 0 ALREADY!
    # sa..sd each have deg 1, N_s B = u B = size 3 -> a_s = 0 ALREADY!
    # ta..td each have deg 2, N_t B = {a, sa, v0, u1, w1} = size 5 -> a_t = 1!
    # Make a_t = 0 by adding a -> z0? NO, don't touch L0->L2! Add sa -> z1 (in A^2! Since sa -> u1 -> z1)!
    # If sa B = {sa, u1, z1}, then N_{ta} B = {a, sa, v0, u1, w1, z1} = size 6 -> a_{ta} = 0!!
    # Check compatibility of sa -> z1: z1 in u1 B = N_{sa} B! YES!
    B2[sa][z1] = 1
    B2[sb][z2] = 1
    B2[sc][z3] = 1
    B2[sd][z4] = 1
    assert check_compatible(A_r, B2)
    ok2, a2 = check_local_onto(A_r, B2, 3)
    print(f"  [n=22, B2 (a_t=a_z=a_s=0!)]: compat={check_compatible(A_r, B2)}, onto={ok2}, a={a2}")

    for bname, B_cur, avec in [("B=A", B_r, a_vec), ("B2", B2, a2)]:
        for jname, J in [
            ("L0+L2+L3", [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td]),
            ("L0+L2+L3+S", [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td, sa, sb, sc, sd]),
            ("L0+L3", [a, b, c, d, ta, tb, tc, td]),
            ("V\\v0", [j for j in range(n) if j != v0]),
        ]:
            I_l, F_l, W_l = build_W_spaces(A_r, v0, J)
            tgt = avec[v0] + sum(avec[j] for j in J)
            sc_f = eval_subspace_tuple(W_l, B_cur, 3, len(I_l), p)
            c1, sig, U_b, ex = wong_extract_subspaces(A_r, B_cur, 3, v0, J, p, rng)
            isc, msg = is_coordinate_subspace_tuple(U_b, len(I_l), p)
            print(
                f"  [{bname}, J={jname:10s}]: tgt={tgt:2d}, fullW={sc_f:2d}, c1={c1:2d}, Wong={sig:2d}, "
                f"is_coord={isc} ({msg[:55]})"
            )
            if not isc:
                # Double check over 2nd prime!
                c1_2, sig2, U_b2, _ = wong_extract_subspaces(A_r, B_cur, 3, v0, J, p2, rng)
                isc2, msg2 = is_coordinate_subspace_tuple(U_b2, len(I_l), p2)
                print(f"    -> 2nd prime F_{p2}: c1={c1_2}, Wong={sig2}, is_coord={isc2} ({msg2})")


if __name__ == "__main__":
    t0 = time.time()
    test_mechanism_B_closed_14v_and_18v()
    test_direct_non_merging_return()
    test_exact_L4_thmC_with_twin_t_layer()
    print(f"\nDone in {time.time() - t0:.1f}s")
