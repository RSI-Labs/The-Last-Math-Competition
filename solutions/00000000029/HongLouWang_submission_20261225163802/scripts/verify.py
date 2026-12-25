#!/usr/bin/env python3
"""Independent checks for conjecture 00000000029 (cap sets in F_3^n).

This script does not prove anything; it double-checks, by exact computation, the
combinatorial facts and the arithmetic that the Lean proof relies on:

1. The cap-set numbers for n = 1, 2, 3 are 2, 4, 9 (exact branch and bound).  This is a
   sanity check that the notion "no three-term arithmetic progression" used in the Lean
   statement is the intended one.
2. Monomial count: m_d(n) := #{alpha in {0,1,2}^n : |alpha| <= d} satisfies
   m_d(n) * 3^d * 25^n <= 49^n * 5^d  for all n <= 60 and all 0 <= d <= 2n
   (this is m_d * (3/5)^d <= (1 + 3/5 + (3/5)^2)^n = (49/25)^n in integers).
3. The Ellenberg-Gijswijt bound cap(F_3^n) <= 3 m_{floor(2n/3)}(n) holds for n <= 3, and
   the resulting exponential bound 3 (49/25)^n (5/3)^floor(2n/3) is < 3^n for 13 <= n <= 399.
4. The single numeric inequality used in the Lean proof: 7^30 < 3^24 * 5^20, i.e.
   rho = 7^30 / (3^10 5^20) < 3^14, which gives  (3 rho)^(1/15) < 3.
5. Supermultiplicativity on the computed values: cap(3) >= cap(1) * cap(2).

Exit status 0 iff every check passes.
"""
import itertools
import math
import sys
import time

failures = []


def check(cond, msg):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        failures.append(msg)


# ---------------------------------------------------------------- 1. cap numbers
def is_cap(S):
    """S: iterable of tuples in F_3^n.  No three distinct points x, y, z with x+y+z = 0."""
    S = set(S)
    for x, y in itertools.combinations(S, 2):
        z = tuple((-a - b) % 3 for a, b in zip(x, y))
        if z in S:
            return False
    return True


def max_cap(n):
    """Exact maximum size of a cap set in F_3^n.

    Branch and bound for a maximum independent set in the 3-uniform hypergraph of
    non-trivial arithmetic progressions.  A set S is a cap iff for all distinct x, y in S
    the third point -(x+y) of the progression is not in S.

    Symmetry: translations and GL(n,3) act on caps, and the pair (0, e_1) can be mapped to
    any ordered pair of distinct points; so every cap with at least two points is
    equivalent to one containing 0 and e_1 = (1,0,...,0).  We only search those.
    """
    V = list(itertools.product(range(3), repeat=n))
    N = len(V)
    idx = {v: i for i, v in enumerate(V)}
    # third[x][y] = index of -(x + y)
    third = [[idx[tuple((-a - b) % 3 for a, b in zip(V[i], V[j]))] for j in range(N)]
             for i in range(N)]
    best = [0, None]

    def addable(w, R, Rmask):
        # can w be added to the cap R?
        for x in R:
            y = third[w][x]
            if y != x and (Rmask >> y) & 1:
                return False
        return True

    def bound_pairs(P, Pset, R):
        # greedy matching among pairs of candidates that cannot both be added given R
        used = set()
        matching = 0
        for a in P:
            if a in used:
                continue
            for x in R:
                b = third[a][x]
                if b != a and b in Pset and b not in used:
                    used.add(a)
                    used.add(b)
                    matching += 1
                    break
        return matching

    def search(R, Rmask, P):
        # R: current cap (list), P: candidates that may be added
        Pset = set(P)
        if len(R) + len(P) - bound_pairs(P, Pset, R) <= best[0]:
            return
        if not P:
            if len(R) > best[0]:
                best[0] = len(R)
                best[1] = list(R)
            return
        v = P[0]
        # branch 1: exclude v
        search(R, Rmask, P[1:])
        # branch 2: include v
        R.append(v)
        search(R, Rmask | (1 << v), [w for w in P[1:] if addable(w, R, Rmask | (1 << v))])
        R.pop()

    # every cap with >= 2 points contains, up to an affine symmetry, the pair (0, e_1)
    e1 = idx[tuple([1] + [0] * (n - 1))]
    R = [0, e1]
    Rmask = (1 << 0) | (1 << e1)
    search(R, Rmask, [w for w in range(N) if w not in (0, e1) and addable(w, R, Rmask)])
    return best[0]


check(is_cap([(0,), (1,)]), "F_3: {0,1} is a cap set")
check(not is_cap([(0,), (1,), (2,)]), "F_3: F_3 itself is not a cap set")
caps = {}
for n, expected in ((1, 2), (2, 4), (3, 9)):
    val = max_cap(n) if n >= 1 else 0
    caps[n] = val
    check(val == expected, f"cap(F_3^{n}) = {expected} (computed {val})")

# ------------------------------------------------- 2. monomial counting bound
def m_d(n, d):
    """#{alpha in {0,1,2}^n : |alpha| = sum alpha_i <= d}, with closed form
    sum_{j + 2k <= d} C(n, k) C(n - k, j)  (k coordinates equal to 2, j equal to 1),
    i.e. the coefficient-wise description of the generating function (1 + x + x^2)^n."""
    total = 0
    for k in range(min(n, d // 2) + 1):
        total += math.comb(n, k) * sum(math.comb(n - k, j) for j in range(min(d - 2 * k, n - k) + 1))
    return total


def m_d_bruteforce(n, d):
    return sum(1 for alpha in itertools.product(range(3), repeat=n) if sum(alpha) <= d)


check(all(m_d(n, d) == m_d_bruteforce(n, d) for n in range(0, 7) for d in range(0, 2 * n + 1)),
      "closed form m_d(n) = sum_{j+2k<=d} C(n,k) C(n-k,j) agrees with brute force for n <= 6")

ok = True
for n in range(0, 61):
    for d in range(0, 2 * n + 1):
        if m_d(n, d) * 3 ** d * 25 ** n > 49 ** n * 5 ** d:
            ok = False
check(ok, "m_d(n) * (3/5)^d <= (49/25)^n  [integers] for all n <= 60, d <= 2n")
check(m_d(6, 4) == 168, "m_4(6) = 168")
check(m_d(3, 2) == 10, "m_2(3) = 10")

# ------------------------------------- 3. Ellenberg-Gijswijt bound, numeric form
for n in (1, 2, 3):
    check(caps[n] <= 3 * m_d(n, (2 * n) // 3),
          f"EG bound cap(F_3^{n}) <= 3 m_floor(2n/3) = {3 * m_d(n, (2 * n) // 3)}")
ok = all(3 * 49 ** n * 5 ** ((2 * n) // 3) < 3 ** (n + (2 * n) // 3) * 25 ** n
         for n in range(13, 400))
check(ok, "3 (49/25)^n (5/3)^floor(2n/3) < 3^n for all 13 <= n <= 399")
check(not (3 * 49 ** 12 * 5 ** 8 < 3 ** 20 * 25 ** 12),
      "the same bound fails for n = 12 (hence the use of 15n in the Lean proof)")

# ------------------------------------------------------- 4. the key inequality
check(7 ** 30 < 3 ** 24 * 5 ** 20, "7^30 < 3^24 * 5^20   (rho < 3^14)")
rho = 7 ** 30 / (3 ** 10 * 5 ** 20)
bound = (3 * rho) ** (1 / 15)
check(bound < 3, f"(3 rho)^(1/15) = {bound:.6f} < 3")
check(abs(bound - 3 ** (1 / 15) * (49 / 25) * (5 / 3) ** (2 / 3)) < 1e-12,
      "(3 rho)^(1/15) = 3^(1/15) (49/25) (5/3)^(2/3)")
check(117649 == 7 ** 6 and 5625 == 3 ** 2 * 5 ** 4, "117649 = 7^6 and 5625 = 3^2 5^4")

# --------------------------------------------------------- 5. supermultiplic.
check(caps[3] >= caps[1] * caps[2], "cap(F_3^3) >= cap(F_3) * cap(F_3^2)")

print()
if failures:
    print(f"{len(failures)} check(s) FAILED")
    sys.exit(1)
print("all checks passed")
sys.exit(0)
