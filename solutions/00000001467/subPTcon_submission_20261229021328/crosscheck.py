"""Second finite check for 00000001467, using only the standard library.

Compare every adjacency against the supporting hyperplanes of the vertex set.
Compute dimensions by chains of affine flats and diameters by Boolean powers.
All input points are in {0,1}^4. No floating-point geometry is used.
"""

from collections import Counter
from itertools import combinations

import check


VERTICES = range(16)
FULL = (1 << 16) - 1
POINTS = [tuple((v >> j) & 1 for j in range(4)) for v in VERTICES]


def det(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1])
            - a[1] * (b[0]*c[2] - b[2]*c[0])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def mask(indices):
    return sum(1 << j for j in indices)


def hyperplanes():
    """All hyperplanes spanned by four affinely independent cube vertices."""
    cuts = set()
    for a, b, c, d in combinations(POINTS, 4):
        rows = [tuple(y-x for x, y in zip(a, v)) for v in (b, c, d)]
        # Cofactors give a normal, zero exactly for dependent differences.
        normal = tuple((-1)**i * det(*(r[:i] + r[i+1:] for r in rows))
                       for i in range(4))
        if any(normal):
            values = [sum((y-x)*w for x, y, w in zip(a, p, normal)) for p in POINTS]
            assert all(values[POINTS.index(p)] == 0 for p in (a, b, c, d))
            zero = mask(i for i, t in enumerate(values) if t == 0)
            pos = mask(i for i, t in enumerate(values) if t > 0)
            cuts.add((zero, pos, FULL ^ (zero | pos)))
    return cuts


def dimensions(cuts):
    """Compute the maximum length of a strict chain of cuts containing S.

    Each strict cut drops dimension by at least one. An affine basis of S
    extends to an affine basis of the ambient space using cube vertices.
    Dropping the added points one by one by intersecting with the opposite
    hyperplanes of this simplex achieves a chain of length 4 - dim(S).
    """
    planes = {h for h, _, _ in cuts}
    rank = [4] * (FULL + 1)
    level = {FULL}
    for r in range(3, -1, -1):
        level = {h & f for h in planes for f in level if 0 < (h & f) < f}
        for f in level:
            # Enumerate all nonempty subsets of f.
            subset = f
            while subset:
                rank[subset] = r
                subset = (subset - 1) & f
    return rank


def is_edge(vertices, pair, planes):
    """Intersect the supporting hyperplanes containing both endpoints.

    A pair is an edge exactly when its minimal face has just two vertices.
    Every facet lies on a hyperplane from the list, even in lower dimension:
    extend a facet basis by one more vertex of the polytope, then extend to
    an ambient affine basis using cube vertices. Omitting that one vertex
    gives a hyperplane cutting out the original facet.
    """
    face = vertices
    for h, pos, neg in planes:
        if not (pos & vertices) or not (neg & vertices):
            face &= h
            if face == pair:
                break
    return face == pair


def diameter(vertices, neighbors):
    """Boolean powers of the adjacency matrix with identity added."""
    reached = {i: 1 << i for i in neighbors}
    for k in range(len(neighbors)):
        if all(row == vertices for row in reached.values()):
            return k
        for i, row in reached.items():
            for j, step in neighbors.items():
                if (row >> j) & 1:
                    reached[i] |= step
    raise AssertionError("Disconnected graph")


def main():
    cuts = hyperplanes()
    print("Distinct affine hyperplanes:", len({h for h, _, _ in cuts}))
    rank = dimensions(cuts)
    planes = {(i, j): [(h, p, q) for h, p, q in cuts if (h >> i) & (h >> j) & 1]
              for i, j in combinations(VERTICES, 2)}
    pairs, boxes = check.preprocess(4)
    counts = Counter()
    tests = edges = 0
    for m in range(1, FULL + 1):
        vertices = [i for i in VERTICES if (m >> i) & 1]
        neighbors = {i: 1 << i for i in vertices}
        for i, j in combinations(vertices, 2):
            edge = is_edge(m, (1 << i) | (1 << j), planes[i, j])
            assert edge == (not any(block & m == block for block in pairs[i, j]))
            tests += 1
            if edge:
                edges += 1
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
        d = diameter(m, neighbors)
        assert (rank[m], d) == check.audit(m, 4, pairs, boxes)
        assert d + rank[m] <= len(vertices) and 2**d <= len(vertices)
        counts[d] += 1
    assert tests == 120 * (1 << 14)
    print("Agreed on", tests, "pair tests including", edges, "edges.")
    print("All dimensions and diameters agreed:", dict(sorted(counts.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
