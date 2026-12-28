"""Independent finite checks for 00000009916 using only the Python standard library.

Use BFS on unweighted graphs and binary elimination on actual simplicial
boundary matrices. Neither the report nor the Lean proof requires this script.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations


def distance_matrix(a, b):
    """Shortest-path metric on K_{a,b}, with both parts nonempty."""
    n = a + b
    neighbors = [range(a, n) if i < a else range(a) for i in range(n)]
    matrix = []
    for start in range(n):
        dist = [-1] * n
        dist[start] = 0
        queue = deque([start])
        while queue:
            i = queue.popleft()
            for j in neighbors[i]:
                if dist[j] == -1:
                    dist[j] = dist[i] + 1
                    queue.append(j)
        assert min(dist) == 0
        matrix.append(dist)
    return matrix


def basis(columns):
    """A basis for the image over F_2. The set bits of a column are its rows."""
    pivots = {}
    for col in columns:
        while col:
            row = col.bit_length() - 1
            if row not in pivots:
                pivots[row] = col
                break
            col ^= pivots[row]
    return tuple(pivots.values())


def cycles(edges):
    """Kernel of the vertex-edge boundary, tracking edge combinations."""
    pivots = {}
    kernel = []
    for (i, j), edge in edges.items():
        col = (1 << i) | (1 << j)
        chain = edge
        while col:
            row = col.bit_length() - 1
            if row not in pivots:
                pivots[row] = col, chain
                break
            v, z = pivots[row]
            col ^= v
            chain ^= z
        else:
            kernel.append(chain)
    return tuple(kernel)


def stage(matrix, scale, closed):
    n = len(matrix)
    # The ambient edge coordinates are the same at all scales.
    edges = {}
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        d = matrix[i][j]
        if d < scale or (closed and d == scale):
            edges[i, j] = 1 << k
    triangles = (
        edges[i, j] ^ edges[i, k] ^ edges[j, k]
        for i, j, k in combinations(range(n), 3)
        if (i, j) in edges and (i, k) in edges and (j, k) in edges
    )
    return cycles(edges), basis(triangles)


def persistent_rank(earlier, later):
    """dim((Z_earlier + B_later)/B_later) in common edge coordinates."""
    z, _ = earlier
    _, boundaries = later
    return len(basis(boundaries + z)) - len(boundaries)


def check(a, b, closed):
    matrix = distance_matrix(a, b)
    target = (a - 1) * (b - 1)
    r = Fraction(9, 8)
    c = Fraction(5, 4)
    start, middle, end = [stage(matrix, t, closed) for t in (r, c*r, c*c*r)]
    rank = persistent_rank(start, end)
    assert rank == target
    assert persistent_rank(middle, middle) == target
    assert persistent_rank(stage(matrix, Fraction(7, 8), closed), end) == 0
    at_one = stage(matrix, 1, closed)
    assert persistent_rank(at_one, end) == (target if closed else 0)
    # At distance two, the full simplex kills every class once ties enter.
    cutoff = stage(matrix, 2, closed)
    assert persistent_rank(start, cutoff) == (0 if closed else target)
    if not closed:
        assert persistent_rank(start, stage(matrix, Fraction(17, 8), closed)) == 0
    return rank


def main():
    for closed in (True, False):
        for a in range(1, 7):
            for b in range(1, 7):
                check(a, b, closed)
        rank = check(34, 34, closed)
        budget = 4 * 68 / Fraction(1, 4)
        assert rank == 1089 and budget == 1088 and rank > budget
        convention = "closed" if closed else "open"
        print(f"{convention}: 36 small graphs passed, K(34,34) rank {rank} > {budget}")

    # Check the remaining rows in the report at the middle scale.
    for n, expected, excess in ((100, 2401, 801), (200, 9801, 6601)):
        matrix = distance_matrix(n // 2, n // 2)
        middle = stage(matrix, Fraction(45, 32), True)
        rank = persistent_rank(middle, middle)
        budget = 4 * n / Fraction(1, 4)
        assert rank == expected and rank - budget == excess
        print(f"n={n}: middle rank {rank}, bound {budget}, excess {excess}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all assertions.")
    main()
