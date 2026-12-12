"""Independent stress tests. None of these results is read by Lean."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def check_four():
    def possible(row, pair):
        return any((pair >> i) & 1 and row & (7 ^ (1 << i)) == (7 ^ (1 << i))
                   for i in range(3))
    remaining = Counter()
    for a, b, c, d in product(range(8), repeat=4):
        if not (possible(a, c & d) or possible(b, c & d)
                or possible(c, a & b) or possible(d, a & b)):
            remaining[sum(x.bit_count() for x in (a, b, c, d))] += 1
    assert max(remaining) == 8
    print("4096 four-row patterns, counts without modeled exchange by weight",
          sorted(remaining.items()))


def check_six():
    es = list(combinations(range(6), 2))

    def tr(triple):
        return tuple(es.index(e) for e in combinations(sorted(triple), 2))
    parts = [(tr((0, a, b)), tr(set(range(1, 6)) - {a, b}))
             for a, b in combinations(range(1, 6), 2)]
    labels = [0] * 15
    counts = Counter()

    def rainbow(trip):
        i, j, k = trip
        return labels[i] != labels[j] and labels[i] != labels[k] and labels[j] != labels[k]

    def extend(pos, used):
        # Restricted growth strings, one per partition of the labelled edges.
        if pos == 15:
            counts[used] += 1
            assert any(rainbow(a) and rainbow(b) for a, b in parts)
            return
        if pos - used < 3:
            for v in range(used):
                labels[pos] = v
                extend(pos + 1, used)
        labels[pos] = used
        extend(pos + 1, used + 1)
    extend(0, 0)
    print("K6, complete enumeration up to colour names for >=12 colours", sorted(counts.items()))


def check_graph(n, edges, known=None, required=0):
    # None is a missing edge. Distinctness is tested afresh on each triple.
    tri = [[] for _ in range(n)]
    for triple in combinations(range(n), 3):
        c = {edges.get(e) for e in combinations(triple, 2)}
        if None not in c and len(c) == 3:
            tri[triple[0]].append(sum(1 << x for x in triple))

    @lru_cache(None)
    def has(mask, m):
        if m == 0:
            return True
        if mask.bit_count() < 3*m:
            return False
        v = (mask & -mask).bit_length()-1
        return (any(has(mask ^ b, m-1) for b in tri[v] if mask & b == b)
                or has(mask ^ (1 << v), m))
    all_vertices = (1 << n) - 1
    c = len(set(edges.values()))
    q = comb(n, 2) - len(edges)
    assert has(all_vertices, required)
    if known:
        m, target = known
        assert not q and c == target and not has(all_vertices, m)
    for m in range(1, n//3 + 1):
        if has(all_vertices, m):
            continue
        k = m-1
        b = m*n - comb(m+1, 2)
        if not q:
            assert c <= max(b, comb(3*m-1, 2) + n-3*m+1)
        else:
            alpha = next(i for i in range(n, 0, -1) if any(
                all(e not in edges for e in combinations(vs, 2))
                for vs in combinations(range(n), i)))
            cutoff = min(6*m-1, 5*m+alpha-1)
            assert c-q <= b + k*max(0, cutoff-n)
        break


def check_examples():
    num = 0
    for m in range(1, 5):
        p = 3*m-1
        for n in range(p, 5*m+2):
            es = list(combinations(range(n), 2))
            cover = {(x, y): (min(x, m-1), y) for x, y in es}
            clique = {(x, y): (y, x if y < p else 0) for x, y in es}
            check_graph(n, cover, (m, m*n-comb(m+1, 2)))
            check_graph(n, clique, (m, comb(p, 2)+n-p))
            num += 2
    print("Direct checks of the two lower constructions", num)
    # Only two rainbow triangles, sharing the same three colours.
    reuse = {(i+x, i+y): j for i in (0, 3)
             for j, (x, y) in enumerate(combinations(range(3), 2))}
    check_graph(6, reuse, required=2)
    rng = Random(7318053)
    trials = 0
    for n in range(5, 15):
        for _ in range(120):
            palette = rng.randrange(1, n*n)
            rate = rng.choice((0, 0.05, 0.2, 0.4, 0.75))
            graph = {e: rng.randrange(palette) for e in combinations(range(n), 2)
                     if rng.random() >= rate}
            check_graph(n, graph)
            trials += 1
    print("Additional random tests (seed 7318053)", trials)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_four()
    check_six()
    check_examples()
    print("PASS experimental checks only")
