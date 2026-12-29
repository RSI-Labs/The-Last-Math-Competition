# Conjecture 00000000123 — disproof modulo 3

“Even” refers to the least nonnegative remainder, so the target modulo 3 is `{0, 2}`. The denominator is the number of all gaps in the prefix. For every prefix of at least ten gaps, at least one of these two frequencies is at most `2/5`; they cannot both approach `1/2`. See `report.tex` for the argument and the distinction from classes with an even representative.

## Verify the proof

From `submission/`, with the pinned Lean toolchain and Mathlib available:

```sh
cd lean && lake build
```

All definitions and proofs are in `lean/Main.lean`. From `submission/lean/`, inspect the exported theorem and its dependencies:

```sh
printf '%s\n' 'import Main' '#print TLMC.P00000000123.main' '#print axioms TLMC.P00000000123.main' | lake env lean --stdin
```

Expected dependencies: `propext`, `Classical.choice`, `Quot.sound`. There is no auxiliary computation.

## Build the report

From `submission/`:

```sh
latexmk -pdf report.tex
```
