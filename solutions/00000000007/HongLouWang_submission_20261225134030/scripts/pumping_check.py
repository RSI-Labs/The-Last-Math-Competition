#!/usr/bin/env python3
"""Computational sanity checks for conjecture 00000000007 (see report.tex, Section 6).

The script mirrors the Lean development `lean/TLMC/P00000000007/*.lean` on small data:

* deterministic finite automata are implemented exactly as Mathlib's `DFA`
  (states, transition table, start state, accepting set), reading the base-`k`
  representation of a number most significant digit first;

* for several sparse automatic sets `A` we check that the automaton recognises exactly the
  intended elements, then run the pigeonhole/pumping argument of the proof on long accepted
  words and check that
    (i) every pumped word `u ++ v^m ++ t` (`m >= 1`) is accepted and has no leading zero,
    (ii) its value equals `C * B^m + D` with the rational numbers `C`, `D` and the
         integer ratio `B = k ^ |v|` of the closed form proved in `val_pumped`
         (`Pumping.lean`), and `C != 0`.

* finally, small-scale experiments illustrate the remarks of the report: the primes among
  the base-3 repunits, and the fact that integer geometric sequences `{c b^n + d}` hit the
  base-3 repunits only very rarely (the finiteness of the number of hits is an S-unit
  theorem and is *not* checked here; only the observed values are printed).

The script exits with status 0 iff all checks pass.
"""
from fractions import Fraction
import sys


# --------------------------------------------------------------------------- digits
def digits(n, k):
    """Base-`k` digits of `n`, most significant digit first (the empty word for 0)."""
    out = []
    while n > 0:
        out.append(n % k)
        n //= k
    return out[::-1]


def value(word, k):
    """Value of a digit word read most significant digit first (Horner evaluation)."""
    v = 0
    for a in word:
        v = k * v + a
    return v


# ------------------------------------------------------------------------- automata
class DFA:
    """Mathlib's `DFA α σ`: a transition table, a start state and a set of accepting states."""

    def __init__(self, name, k, trans, start, accept):
        self.name, self.k, self.trans, self.start, self.accept = name, k, trans, start, set(accept)

    def eval_from(self, q, word):
        for a in word:
            q = self.trans[(q, a)] if (q, a) in self.trans else self.trans[(q, None)]
        return q

    def accepts(self, word):
        return self.eval_from(self.start, word) in self.accept

    def accepts_number(self, n):
        return self.accepts(digits(n, self.k))

    def nstates(self):
        return len({q for (q, _) in self.trans} | set(self.trans.values()) | self.accept | {self.start})


def lpow(v, m):
    """`lpow v m` : the word `v` repeated `m` times."""
    return v * m


def pump(dfa, word):
    """The pigeonhole step: states after each prefix; return a repeated pair `i < j`."""
    states = [dfa.start]
    q = dfa.start
    for a in word:
        q = dfa.eval_from(q, [a])
        states.append(q)
    s = dfa.nstates()
    assert len(states) == len(word) + 1
    assert s <= len(word), "the word must be at least as long as the automaton has states"
    seen = {}
    for j, q in enumerate(states):
        if q in seen:
            return seen[q], j
        seen[q] = j
    raise AssertionError("no repeated state although length >= number of states")


def closed_form(dfa, u, v, t):
    """`C`, `D` and `B` with  value(u ++ v^m ++ t) = C * B^m + D  for all `m`."""
    k = dfa.k
    B = k ** len(v)
    C = Fraction(value(u, k) * k ** len(t)) + Fraction(value(v, k) * k ** len(t), B - 1)
    D = Fraction(value(t, k)) - Fraction(value(v, k) * k ** len(t), B - 1)
    return C, D, B


def check_set(dfa, member, bound, n_long=6, pump_depth=40):
    """Check that `dfa` recognises `{n : member(n)}` below `bound`, then run pumping."""
    k = dfa.k
    for n in range(bound):
        assert dfa.accepts_number(n) == member(n), (dfa.name, n)
    elements = [n for n in range(bound) if member(n)]
    assert elements, dfa.name
    # take long accepted words (at least `nstates` digits) and pump them
    long_elements = [n for n in elements if len(digits(n, k)) >= dfa.nstates()][-n_long:]
    assert long_elements, dfa.name
    for n in long_elements:
        w = digits(n, k)
        assert dfa.accepts(w)
        i, j = pump(dfa, w)
        u, v, t = w[:i], w[i:j], w[j:]
        assert v, "the loop must be nonempty"
        C, D, B = closed_form(dfa, u, v, t)
        assert C != 0
        assert B >= 2
        for m in range(1, pump_depth):
            wm = u + lpow(v, m) + t
            assert wm[0] != 0, "pumped word must have no leading zero"
            assert dfa.accepts(wm), (dfa.name, n, m)
            nm = value(wm, k)
            assert nm == C * B ** m + D, (dfa.name, n, m)
            # the pumped number is recognised by the automaton as a number
            assert digits(nm, k) == wm
            assert dfa.accepts_number(nm)
    print(f"  {dfa.name}: {len(elements)} elements below {bound} recognised; "
          f"pumping verified on {len(long_elements)} words, {pump_depth - 1} pumped words each "
          f"(example ratio B = {B}, C = {C}, D = {D})")


def main():
    print("[1] sparse automatic sets: recognition and pumping")
    # powers of two (base 2): words 1 0^j
    powers2 = DFA("powers of two {2^n}", 2,
                  {("s", 1): "a", ("a", 0): "a", ("s", None): "d", ("a", None): "d", ("d", None): "d"},
                  "s", {"a"})
    check_set(powers2, lambda n: n & (n - 1) == 0 and n > 0, bound=2 ** 14)
    # Mersenne numbers {2^n - 1, n >= 1} (base 2): words 1^j
    mersenne = DFA("Mersenne numbers {2^n - 1}", 2,
                   {("s", 1): "a", ("a", 1): "a", ("s", None): "d", ("a", None): "d", ("d", None): "d"},
                   "s", {"a"})
    check_set(mersenne, lambda n: n > 0 and n & (n + 1) == 0, bound=2 ** 14)
    # base-3 repunits {(3^n - 1)/2, n >= 1} (base 3): words 1^j
    rep3 = DFA("base-3 repunits {(3^n-1)/2}", 3,
               {("s", 1): "a", ("a", 1): "a", ("s", None): "d", ("a", None): "d", ("d", None): "d"},
               "s", {"a"})
    def is_rep3(n):
        r = 0
        while True:
            r = 3 * r + 1
            if r == n:
                return True
            if r > n:
                return False
    check_set(rep3, is_rep3, bound=3 ** 9)
    # decimal repunits {(10^n - 1)/9, n >= 1} (base 10): words 1^j
    rep10 = DFA("decimal repunits {(10^n-1)/9}", 10,
                {("s", 1): "a", ("a", 1): "a", ("s", None): "d", ("a", None): "d", ("d", None): "d"},
                "s", {"a"})
    check_set(rep10, lambda n: n > 0 and set(str(n)) == {"1"}, bound=10 ** 6)
    # base-4 numbers whose digits alternate 1 and 3 : words (13)^j (base 4)
    alt13 = DFA("base-4 words (13)^j", 4,
                {("s", 1): "x", ("x", 3): "y", ("y", 1): "x", ("y", None): "d",
                 ("s", None): "d", ("x", None): "d", ("d", None): "d"},
                "s", {"y"})
    def is_alt13(n):
        r = 0
        while True:
            r = 4 * r + 1
            if r == n:
                return False
            r = 4 * r + 3
            if r == n:
                return True
            if r > n:
                return False
    check_set(alt13, is_alt13, bound=4 ** 9)
    # binary words (10)^j or (10)^j 1, j >= 0 : besides 1 these are the two
    # rational-coefficient sequences {2(4^n - 1)/3} and {(4^(n+1) - 1)/3} (the latter are
    # the Jacobsthal numbers of even index)
    jac = DFA("base-2 words (10)^j, (10)^j 1 (j >= 0)", 2,
              {("s", 1): "x", ("x", 0): "y", ("y", 1): "x",
               ("s", None): "d", ("y", None): "d", ("x", None): "d", ("d", None): "d"},
              "s", {"y", "x"})
    def is_jac(n):
        if n == 1:
            return True
        a = 0
        while True:
            a = 4 * a + 2           # value of (10)^j, j >= 1
            if a == n or 2 * a + 1 == n:
                return True
            if 2 * a + 1 > n:
                return False
    check_set(jac, is_jac, bound=2 ** 14)

    print("[2] illustration (not an assertion): primes among the base-3 repunits (3^n - 1)/2")
    def is_prime(n):
        """Trial division (only used for n < 10^10 here)."""
        if n < 2:
            return False
        f = 2
        while f * f <= n:
            if n % f == 0:
                return False
            f += 1
        return True
    rep3_primes = [n for n in range(1, 21) if is_prime((3 ** n - 1) // 2)]
    print("    exponents n <= 20 with (3^n - 1)/2 prime:", rep3_primes,
          "=", [(3 ** n - 1) // 2 for n in rep3_primes])
    assert rep3_primes == [3, 7, 13]

    print("[3] illustration (not an assertion): hits of integer geometric sequences "
          "{c b^n + d} among the base-3 repunits")
    rep3_set = {(3 ** m - 1) // 2 for m in range(1, 41)}
    best = 0
    best_seq = None
    two_hits = []
    for c in range(1, 31):
        for b in range(2, 21):
            geom = [c * b ** n for n in range(0, 31)]
            for d in range(-50, 51):
                hitn = [n for n, g in enumerate(geom) if g + d in rep3_set]
                if len(hitn) > best:
                    best, best_seq = len(hitn), (c, b, d)
                if len(hitn) >= 2:
                    two_hits.append((c, b, d, hitn))
    print(f"    maximal number of hits found for 1<=c<=30, 2<=b<=20, -50<=d<=50, n<=30: "
          f"{best} (c,b,d)={best_seq}")
    print(f"    sequences (c, b, d) with >= 2 hits: {len(two_hits)}; the first few are")
    for s in two_hits[:8]:
        print("     ", s)
    # in the checked range no integer geometric sequence hits the repunits more than twice
    assert best <= 2, "unexpected: more than two hits of an integer geometric sequence"
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
