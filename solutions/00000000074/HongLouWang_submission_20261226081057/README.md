# Conjecture 00000000074 — disproved

The upper estimate fails as an almost-sure assertion. For arbitrarily large
integers n, the probability of a partial sum of modulus above n^(3/8) is at
least 1/24. This contradicts the estimate even with sample-dependent constants.

## Verify the proof

From `submission/` with the pinned Lean toolchain and Mathlib available:

```sh
cd lean && lake build
```

All definitions and proofs are in `lean/Main.lean`. From `submission/lean/`,
inspect the theorem and check its dependencies with:

```sh
printf 'import Main\n#print TLMC.P00000000074.main\n#print axioms TLMC.P00000000074.main\n' | lake env lean --stdin
```

The expected list is `propext`, `Classical.choice`, `Quot.sound`.
No numerical search or auxiliary scripts are required.

## Build the report

From `submission/`, run `latexmk -pdf report.tex`.
