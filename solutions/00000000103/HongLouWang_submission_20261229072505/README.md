# Conjecture 00000000103

## Verdict

**Disproved.** The first-order theory of the all-prime valuation structure is undecidable. The Lean development uses the standard totalization
`V_p(0) = 0`. It proves `¬ ComputablePred TrueSentences` using an explicit Gödel numbering and Mathlib's first-order satisfaction relation.

`V_2` and `V_3` suffice. Finite sets are stored in binary/ternary digits, distinct row-column cells are obtained from least common multiples of powers of 2 and 3, and finite function tables encode primitive recursion. A bounded halting computation is then expressed by a first-order sentence. The final theorem is `TLMC.P00000000103.main`.

## Verify

```sh
cd lean
lake build
```

The build checks all modules imported by `Main.lean` and prints the dependencies of `TLMC.P00000000103.main`. They are only `propext`, `Classical.choice`, and `Quot.sound`.
