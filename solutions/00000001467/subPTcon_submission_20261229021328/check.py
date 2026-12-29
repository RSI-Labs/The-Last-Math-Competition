"""Exact independent audit for conjecture 00000001467, standard library only.

Enumerate every nonempty subset of the vertices of the four-dimensional cube.
Determine adjacency by paired certificates, then use rational affine ranks and
breadth-first search. This optional audit is independent of the Lean proof.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def indices(mask):
    """Indices of the set bits in a nonnegative integer."""
    while mask:
        digit = mask & -mask
        yield digit.bit_length() - 1
        mask ^= digit


def positive_solution(columns, k):
    """If the columns are independent, solve A*x = 1 by exact elimination."""
    n = len(columns)
    rows = [[Fraction((c >> i) & 1) for c in columns] + [Fraction(1)]
            for i in range(k)]
    for j in range(n):
        pivot = next((r for r in range(j, k) if rows[r][j]), None)
        if pivot is None:
            return False
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for r in range(k):
            if r != j and rows[r][j]:
                rows[r] = [a - rows[r][j] * b for a, b in zip(rows[r], rows[j])]
    if any(row[-1] for row in rows[n:]):
        return False
    x = [row[-1] for row in rows[:n]]
    if min(x) <= 0:
        return False
    assert sum(x) > 1
    for i in range(k):
        assert sum(t for t, c in zip(x, columns) if (c >> i) & 1) == 1
    return True


def certificates(k):
    """Classify each possible local box with endpoints 0 and all-ones.

    A positive solution puts a convex combination of other vertices inside
    the open diagonal. A zero-sum normal strictly negative on every other
    vertex exposes the diagonal. Coverage is checked, never assumed.
    """
    other = range(1, (1 << k) - 1)
    blocking = []
    for size in range(2, k + 1):
        for cols in combinations(other, size):
            if positive_solution(cols, k):
                blocking.append(cols)

    # Enumerate small integer supporting normals independently.
    negatives = set()
    for prefix in product(range(-5, 6), repeat=k - 1):
        normal = prefix + (-sum(prefix),)
        neg = sum(1 << (z - 1) for z in other
                  if sum(normal[i] for i in indices(z)) < 0)
        negatives.add(neg)
    blockers = [sum(1 << (z - 1) for z in cols) for cols in blocking]
    for pattern in range(1 << len(other)):
        blocked = any(mask & pattern == mask for mask in blockers)
        exposed = any(mask & pattern == pattern for mask in negatives)
        assert blocked != exposed, (k, pattern, blocked, exposed)
    return blocking


def preprocess(d):
    """Translate the local certificates to every pair of actual endpoints."""
    catalog = {k: certificates(k) for k in range(1, d + 1)}
    pairs = {}
    boxes = {}
    for x, y in combinations(range(1 << d), 2):
        axes = list(indices(x ^ y))
        k = len(axes)
        # Reflect around x, using just the coordinates on which x and y differ.
        local = [x ^ sum(1 << axes[i] for i in indices(z)) for z in range(1 << k)]
        assert local[0] == x and local[-1] == y
        pairs[x, y] = [sum(1 << local[z] for z in cols) for cols in catalog[k]]
        boxes[x, y] = boxes[y, x] = sum(1 << v for v in local)
    print("Paired edge certificates verified for",
          sum(1 << ((1 << k) - 2) for k in catalog), "local patterns.")
    return pairs, boxes


def dimension(vertices, d):
    """Rank over Q of the differences from the first vertex, without rounding."""
    anchor = vertices[0]
    basis = {}
    for v in vertices[1:]:
        row = [((v >> i) & 1) - ((anchor >> i) & 1) for i in range(d)]
        for i in range(d):
            if row[i] == 0:
                continue
            if i not in basis:
                basis[i] = row
                break
            pivot = basis[i]
            row = [pivot[i] * a - row[i] * b for a, b in zip(row, pivot)]
        if len(basis) == d:
            break
    return len(basis)


def audit(mask, d, pairs, boxes):
    vertices = list(indices(mask))
    n = len(vertices)
    dim = dimension(vertices, d)
    adj = [0] * (1 << d)
    for x, y in combinations(vertices, 2):
        if not any(mask & block == block for block in pairs[x, y]):
            adj[x] |= 1 << y
            adj[y] |= 1 << x

    diameter = 0
    for x in vertices:
        assert adj[x].bit_count() >= dim
        seen = frontier = 1 << x
        dist = 0
        while seen != mask:
            neighbors = 0
            for v in indices(frontier):
                neighbors |= adj[v]
            frontier = neighbors & ~seen
            assert frontier, (mask, x, "disconnected")
            seen |= frontier
            dist += 1
            for y in indices(frontier):
                assert 1 << dist <= (boxes[x, y] & mask).bit_count()
        diameter = max(diameter, dist)
        assert dist + adj[x].bit_count() <= n
    assert diameter + dim <= n
    assert 1 << diameter <= n
    return dim, diameter


def main():
    d = 4
    pairs, boxes = preprocess(d)
    counts = Counter()
    for mask in range(1, 1 << (1 << d)):
        dim, diam = audit(mask, d, pairs, boxes)
        counts[diam] += 1
        if mask == (1 << (1 << d)) - 1:
            assert (dim, diam) == (d, d)
        if mask == 1 | sum(1 << (1 << i) for i in range(d)):
            assert (dim, diam) == (d, 1)
    assert sum(counts.values()) == 65535
    print("All 65,535 nonempty vertex sets passed.")
    print("Counts by diameter:", dict(sorted(counts.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
