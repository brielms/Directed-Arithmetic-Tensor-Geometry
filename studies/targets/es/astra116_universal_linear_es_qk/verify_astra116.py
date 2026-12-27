#!/usr/bin/env python3
"""Exact finite checks for DATG 116. No computation is a proof for arbitrary order."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def universe(rows):
    return (1 << len(rows)) - 1


def reverse(rows):
    result = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            result[j] |= 1 << i
    return tuple(result)


def union(rows, vertices):
    result = 0
    for v in bits(vertices):
        result |= rows[v]
    return result


def closed(pred, part, seeds):
    return (seeds | union(pred, seeds)) & part


def twice(pred, part, seeds):
    return closed(pred, part, closed(pred, part, seeds))


def quasi(pred, part, seeds):
    return not (seeds & ~part or union(pred, seeds) & seeds) and (
        twice(pred, part, seeds) == part
    )


def dags(pred):
    """All acyclic masks by the source recurrence, including the empty mask."""
    ok = bytearray(1 << len(pred))
    ok[0] = 1
    for mask in range(1, len(ok)):
        for v in bits(mask):
            if not pred[v] & mask and ok[mask ^ (1 << v)]:
                ok[mask] = 1
                break
    return ok


def optimal_colors(red_pred, blue_pred, part):
    red_ok, blue_ok = dags(red_pred), dags(blue_pred)
    red_size = max(m.bit_count() for m in subsets(part) if red_ok[m])
    pairs = ((r, b) for r in subsets(part) if red_ok[r] and r.bit_count() == red_size
             for b in subsets(part ^ r) if blue_ok[b])
    red, blue = max(pairs, key=lambda rb: rb[1].bit_count())
    holes = part ^ (red | blue)
    loops = sum(bool(red_pred[v] & (1 << v)) for v in bits(part))
    assert 2 * holes.bit_count() <= loops
    return red, blue, holes


def maximal_orientations(pred):
    # Dropping more arcs can only increase the best secondary cardinality.
    out = reverse(pred)
    base = [row & ~out[i] for i, row in enumerate(pred)]
    pairs = [(a, b) for a, b in combinations(range(len(pred)), 2)
             if pred[a] & out[a] & (1 << b)]
    for choices in product((0, 1), repeat=len(pairs)):
        rows = base.copy()
        for (a, b), flip in zip(pairs, choices):
            if flip:
                a, b = b, a
            rows[a] |= 1 << b
        yield tuple(rows)


def hole_audit():
    counts = []
    for n in range(1, 5):
        options = [m for m in range(1 << n) if m.bit_count() <= 2]
        total = exceptional = 0
        for pred in product(options, repeat=n):
            for blue_pred in maximal_orientations(pred):
                _, _, holes = optimal_colors(pred, blue_pred, universe(pred))
                exceptional += bool(holes)
                total += 1
        counts.append((total, exceptional))
    assert counts == [(2, 0), (20, 0), (560, 2), (29376, 94)]
    print("Two-color lemma, all red graphs and maximal blue choices (cases, with holes)",
          counts)


def oriented(n):
    pairs = list(combinations(range(n), 2))
    for choices in product((0, 1, 2), repeat=len(pairs)):
        rows = [0] * n
        for (a, b), c in zip(pairs, choices):
            if c == 1:
                rows[a] |= 1 << b
            elif c == 2:
                rows[b] |= 1 << a
        yield tuple(rows)


def mask_of(values, wanted):
    return sum(1 << i for i, v in enumerate(values) if v == wanted)


def check_heavy(out, weights):
    """Check contraction and (9), allowing arbitrary exterior coverage of K."""
    all_v = universe(out)
    pred = reverse(out)
    two, three, four = (mask_of(weights, i) for i in (2, 3, 4))
    assert all_v == two | three | four
    assert all((out[i] & pred[i]) == 0 and pred[i].bit_count() + weights[i] <= 4
               for i in bits(all_v))
    # Independent cycle detection by forward reachability inside the threes.
    cyclic = 0
    for v in bits(three):
        reach = out[v] & three
        while (new := reach | (union(out, reach) & three)) != reach:
            reach = new
        if reach & (1 << v):
            cyclic |= 1 << v
    free = three ^ cyclic
    remaining = all_v ^ cyclic
    raw = tuple(row & two for row in pred)
    red_pred = [0] * len(out)
    for v in bits(two):
        for parent in bits(pred[v]):
            path = 1 << parent
            while path & free:
                path = union(pred, path)
            red_pred[v] |= path & two
    red, blue, holes = optimal_colors(red_pred, raw, two)
    assert 4 * holes.bit_count() <= free.bit_count()
    k0 = red | free | four
    ok = dags(pred)
    assert ok[k0] and ok[blue]
    assert k0.bit_count() == max(m.bit_count() for m in subsets(remaining) if ok[m])
    # Delete one vertex per pure cycle and exhaust all compatible projections.
    k = k0
    rest = cyclic
    while rest:
        start = rest & -rest
        rest ^= start
        step = union(out, start) & cyclic
        while step != start:
            assert step and step.bit_count() == 1 and step & rest
            k |= step
            rest ^= step
            step = union(out, step) & cyclic
    assert ok[k]
    loss = sum(w - 1 for w in weights)
    checked = 0
    for selected in subsets(all_v):
        hit = union(pred, selected)
        if selected & hit:
            continue
        necessary = k | selected | hit
        for missed in subsets(all_v ^ necessary):
            covered = all_v ^ missed
            direct = covered ^ selected
            e = sum(weights[i] - 1 for i in bits(covered))
            assert (direct & k0).bit_count() >= (missed & blue).bit_count()
            assert 6 * e + 5 * direct.bit_count() + hit.bit_count() >= 5 * loss
            checked += 1
    return checked, bool(holes)


def heavy_audit():
    instances = projections = 0
    for n in range(1, 5):
        for out in oriented(n):
            choices = [range(2, 5 - m.bit_count()) for m in reverse(out)]
            for weights in product(*choices):
                tested, _ = check_heavy(out, weights)
                instances += 1
                projections += tested
    # A directed triangle on roots, each with a private returning path of length 3.
    # The auxiliary graph has three loops. It cannot color all vertices.
    out = [0] * 9
    for i in range(3):
        out[i] = (1 << ((i + 1) % 3)) | (1 << (3 + 2 * i))
        out[3 + 2 * i] = 1 << (4 + 2 * i)
        out[4 + 2 * i] = 1 << i
    tested, has_hole = check_heavy(out, (2, 2, 2) + (3,) * 6)
    assert has_hole
    print("Heavy graphs through order four", instances, "projections", projections,
          "nine-vertex loop example", tested)
    rng = Random(116)
    for i in range(300):
        n = 5 + i % 5
        weights = rng.choices((2, 3, 4), (6, 4, 1), k=n)
        rows = [0] * n
        for v in rng.sample(range(n), n):
            choices = list(bits(universe(rows) & ~rows[v] & ~(1 << v)))
            for u in rng.sample(choices, min(4 - weights[v], len(choices))):
                rows[u] |= 1 << v
        check_heavy(rows, weights)
    print("Seeded heavy graphs through order nine", 300)


def minimum_sets(pred):
    vertices = universe(pred)
    for size in range(len(pred) + 1):
        found = []
        for c in combinations(range(len(pred)), size):
            q = sum(1 << i for i in c)
            if quasi(pred, vertices, q):
                found.append(q)
        if found:
            return found
    raise AssertionError("no quasi-kernel")


def check_exchange(out):
    pred = reverse(out)
    full = universe(out)
    d = max((row.bit_count() for row in pred), default=1)
    assert all(out) and 1 <= d <= 5
    minima = minimum_sets(pred)
    count = shrunk = max_load = 0
    for q in minima:
        assert 2 * q.bit_count() <= len(out)
        a = union(pred, q)
        f = full ^ (q | a)
        for p in subsets(q):
            if union(pred, p) != a or any(union(pred, p ^ (1 << v)) == a
                                         for v in bits(p)):
                continue
            x = q ^ p
            delta = a.bit_count() - p.bit_count()
            assert delta >= 0 and not union(out, x) & ~f
            for exits in product(*(list(bits(out[v])) for v in bits(x))):
                w = [exits.count(v) for v in range(len(out))]
                max_load = max(max_load, max(w, default=0))
                t = sum(1 << i for i in set(exits))
                z = f ^ t
                y = z.bit_count() + delta
                assert len(out) - 2 * q.bit_count() == y - (len(exits) - t.bit_count())
                for v in bits(t):
                    if w[v] >= 2:
                        assert pred[v] & p
                        assert (pred[v] & f).bit_count() <= d - 1 - w[v]
                for r0 in subsets(f):
                    if not quasi(pred, f, r0):
                        continue
                    direct = t & union(pred, r0)
                    covered = direct | (t & r0)
                    e = sum(w[v] - 1 for v in bits(covered))
                    tau = direct.bit_count()
                    sigma = (t & union(pred, t & r0)).bit_count()
                    assert sum(w[v] for v in bits(covered)) <= r0.bit_count()
                    assert d * y >= (d + 1) * e + d * tau + sigma
                    # Enumerate every inclusion-minimal pruned choice, independently
                    # computing disabled A and the vertices needing new paths.
                    feasible = []
                    for sub in subsets(r0 & z):
                        r = sub | (r0 & t)
                        if covered & ~closed(pred, f, r):
                            continue
                        u = p & union(pred, r)
                        enabled = a & union(pred, p ^ u)
                        disabled = f & ~union(pred, enabled)
                        assert disabled.bit_count() <= d * (delta + u.bit_count())
                        if disabled & ~twice(pred, f, r):
                            continue
                        new = (p ^ u) | (x & ~twice(pred, full, r)) | r
                        assert quasi(pred, full, new) and new.bit_count() >= q.bit_count()
                        feasible.append((r, u.bit_count(), disabled.bit_count()))
                    assert feasible
                    for r, u_size, need in feasible:
                        if any(s != r and not s & ~r for s, _, _ in feasible):
                            continue
                        cost = (r & z).bit_count()
                        assert e + tau + u_size <= cost <= tau - sigma + need
                        count += 1
                        shrunk += r != r0
    return count, shrunk, max_load


def private_exits(w):
    # p -> t -> a_0 -> p. All a_i point to p, each z_i points to a_i.
    # The w private sources point to t. One minimum is p plus all sources.
    n = 3 * w + 4
    rows = [0] * n
    rows[0] = 2
    rows[1] = 4
    for i in range(w + 1):
        rows[2 + i] = 1
        rows[w + 3 + i] = 1 << (2 + i)
    for i in range(2 * w + 4, n):
        rows[i] = 2
    return tuple(rows)


def pruning_audit():
    graphs = checked = reduced = 0
    for n in range(5):
        choices = [[m for m in range(1, 1 << n) if not m & (1 << v)]
                   for v in range(n)]
        for out in product(*choices):
            c, s, _ = check_exchange(out)
            checked += c
            reduced += s
            graphs += 1
    directed_count = graphs
    for out in oriented(5):
        if all(out):
            c, s, _ = check_exchange(out)
            checked += c
            reduced += s
            graphs += 1
    assert directed_count == 2430
    print("Sink-free digraphs through order four", directed_count,
          "sink-free orientations of order five", graphs - directed_count)
    print("Minimum-Q pruning cases", checked, "strict prunings", reduced)
    for w in (2, 3, 4):
        c, _, load = check_exchange(private_exits(w))
        assert c > 0 and load == w
    # Require a genuine reduction on an additional example with an extra component.
    base = private_exits(2)
    extra = base + (1 << (len(base) + 1), 1 << len(base))
    _, strict, peak = check_exchange(extra)
    assert strict > 0 and peak == 2
    print("Constructed minimum-Q cases exercise loads 2, 3 and 4")


def membership_audit():
    # Pair positions on six colors. Vertex color is 0, hostile colors are 1..k.
    orders = list(permutations(range(6)))
    probs = []
    for k in range(4):
        successes = 0
        for order in orders:
            earlier = order[:2 * (order.index(0) // 2)]
            successes += not any(1 <= i <= k for i in earlier)
        p = Fraction(successes, len(orders))
        expected = sum((Fraction(comb(5 - k, 2 * i), 3 * comb(5, 2 * i))
                        for i in range(3)), Fraction())
        assert p == expected
        probs.append(p)
    assert min(probs) == Fraction(11, 30)
    assert 1 - min(probs) == Fraction(19, 30) < Fraction(23, 35)
    # Enumerate all labeled regular 7-tournaments by choosing outgoing arcs
    # to higher labels and requiring final outdegree three at each step.
    regular = 0

    def visit(rows, i):
        nonlocal regular
        if i == 7:
            regular += 1
            incidence = [0] * 7
            for triple in combinations(range(7), 3):
                mask = sum(1 << v for v in triple)
                if any((rows[v] & mask).bit_count() == 2 for v in triple):
                    for v in triple:
                        incidence[v] += 1
            assert incidence == [9] * 7
            return
        need = 3 - rows[i].bit_count()
        if not 0 <= need <= 6 - i:
            return
        for wins in combinations(range(i + 1, 7), need):
            new = rows.copy()
            for v in range(i + 1, 7):
                if v in wins:
                    new[i] |= 1 << v
                else:
                    new[v] |= 1 << i
            visit(new, i + 1)

    visit([0] * 7, 0)
    assert regular == 2640
    print("Six-color probabilities", *(str(p) for p in probs),
          "regular tournaments", regular)


def snc_audit():
    out = (2, 4, 1)
    pred = reverse(out)
    all_v = universe(out)
    assert [q for q in range(8) if quasi(pred, all_v, q)] == [1, 2, 4]
    for m in (2, 3, 7, 19, 100, 10**12):
        mass = (m * m, 1, m)
        total = sum(mass)
        witnesses = []
        numerators = []
        for v in range(3):
            first = sum(mass[i] for i in bits(pred[v]))
            second_mask = twice(pred, all_v, 1 << v) & ~(pred[v] | (1 << v))
            second = sum(mass[i] for i in bits(second_mask))
            if second >= first:
                witnesses.append(v)
            numerators.append(2 * first + mass[v])
            assert numerators[-1] == total - second + first
        assert witnesses == [2] and sum(numerators) == 3 * total
        assert Fraction(numerators[2], 2 * total) < Fraction(1, m)
        assert Fraction(numerators[1], 2 * total) > Fraction(1, 2)
    print("Unique SNC witness on the directed triangle, exact rational tests passed")


def strong(rows):
    for graph in (rows, reverse(rows)):
        reached = 1
        while (new := reached | union(graph, reached)) != reached:
            reached = new
        if reached != universe(rows):
            return False
    return True


def prime(rows):
    # The smallest module containing a pair must include every vertex
    # distinguishing its current members, in either direction.
    pred = reverse(rows)
    for i, j in combinations(range(len(rows)), 2):
        closure = (1 << i) | (1 << j)
        todo = 1 << j
        while todo:
            v = (todo & -todo).bit_length() - 1
            todo ^= 1 << v
            diff = ((rows[i] ^ rows[v]) | (pred[i] ^ pred[v])) & ~closure
            todo |= diff
            closure |= diff
        if closure != universe(rows):
            return False
    return True


def prime_extension(rows):
    n = len(rows)
    portal = n
    a, b, c, e = range(n + 1, n + 5)
    new = [row | ((1 << portal) if row & 1 else 0) for row in rows]
    new.append(rows[0] | (1 << a))
    new.extend([(1 << b) | (1 << c) | (1 << e), 1 << c, 1 << e,
                ((1 << (n + 1)) - 1) << (n + 5)])
    new.extend(1 << v for v in range(n + 1))
    return tuple(new)


def all_qks(rows):
    pred = reverse(rows)
    full = universe(rows)

    def visit(todo, chosen):
        if not todo:
            if twice(pred, full, chosen) == full:
                yield chosen
            return
        v = (todo & -todo).bit_length() - 1
        todo ^= 1 << v
        yield from visit(todo, chosen)
        yield from visit(todo & ~(rows[v] | pred[v]), chosen | (1 << v))

    return set(visit(full, 0))


def prime_audit():
    checked = lifted = 0
    for n in range(2, 5):
        options = [[m for m in range(1, 1 << n) if not m & (1 << v)]
                   for v in range(n)]
        for rows in product(*options):
            if not strong(rows):
                continue
            new = prime_extension(rows)
            assert len(new) == 2 * n + 6 and strong(new) and prime(new)
            orig_pred, new_pred = reverse(rows), reverse(new)
            if all(not a & b for a, b in zip(rows, orig_pred)):
                assert all(not a & b for a, b in zip(new, new_pred))
            full = universe(rows)
            orig = all_qks(rows)
            exact = set()
            for q in all_qks(new):
                assert not q & (1 << (n + 1))
                restriction = q & full
                projection = restriction | ((q >> n) & 1)
                assert projection in orig
                assert union(new_pred, q) & full == union(orig_pred, projection)
                if projection == restriction:
                    exact.add(projection)
                lifted += 1
            assert exact == orig
            checked += 1
    print("Strong inputs of orders 2 to 4", checked, "extended QK traces", lifted)


def layer_audit():
    """Check the orientation, lift and record decoding on all four-point digraphs."""
    graphs = sequences = 0
    options = [[m for m in range(16) if not m & (1 << v)] for v in range(4)]
    for out in product(*options):
        graphs += 1
        pred = reverse(out)
        full = universe(out)
        records = set()
        layers = []
        blocks = []

        def walk(part, used):
            nonlocal sequences
            if not part:
                return
            for q in subsets(part):
                if not quasi(pred, part, q):
                    continue
                block = closed(pred, part, q)
                if (block | union(out, q)) & part != part:
                    continue
                assert not q & used
                layers.append(q)
                blocks.append(block)
                new = used | q
                assert new not in records
                records.add(new)
                sequences += 1
                # Each subunion decodes its constituent layers in order.
                for index_set in range(1, 1 << len(layers)):
                    pending = union(layers, index_set)
                    for index in bits(index_set):
                        sources = sum(1 << v for v in bits(pending)
                                      if not pred[v] & pending)
                        assert sources == layers[index]
                        pending ^= sources
                    assert pending == 0
                # Reconstruct a global QK and check both kinds of coverage.
                lifted = q
                for earlier in reversed(layers[:-1]):
                    lifted |= earlier & ~union(pred, lifted)
                assert quasi(pred, full, lifted)
                assert not (new | block) & ~closed(pred, full, lifted)
                # Every layer sample hitting a witness by an incoming arc
                # yields its last hit at this very layer.
                for i, layer in enumerate(layers):
                    for v in bits(layer):
                        assert not any(pred[v] & later for later in blocks[i + 1:])
                walk(part ^ block, new)
                blocks.pop()
                layers.pop()

        walk(full, 0)
    assert graphs == 4096
    print("Maximal-QK deletion prefixes on all four-vertex digraphs", sequences)


def main():
    hole_audit()
    heavy_audit()
    pruning_audit()
    membership_audit()
    snc_audit()
    prime_audit()
    layer_audit()
    print("ALL PASSED")


if __name__ == "__main__":
    main()
