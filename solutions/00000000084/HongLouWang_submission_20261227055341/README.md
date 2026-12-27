# Conjecture 00000000084 — proved

For every prime `p ≥ 3`, a perfectly nonlinear function on the prime field is
`a*x² + b*x + c` with `a ≠ 0`. Input and output translations suffice to obtain
the Dembowski–Ostrom representative `a*x²`.

## Verify

From this directory, using the pinned Lean toolchain and Mathlib:

```sh
cd lean && lake build
```

The entire proof is in `lean/Main.lean`. To inspect the statement and its
dependencies, run the following from `lean/` after the build:

```sh
printf '%s\n' 'import Main' '#check TLMC.P00000000084.main' \
  '#print axioms TLMC.P00000000084.main' | lake env lean --stdin
```

The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
No separate computation is needed. From the directory containing `report.tex`,
compile the mathematical report with `latexmk -pdf report.tex`.
