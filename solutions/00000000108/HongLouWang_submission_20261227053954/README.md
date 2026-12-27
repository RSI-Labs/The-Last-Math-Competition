# Conjecture 00000000108

**Proved.** For each integer `a ≥ 2`, the sum of `1 / (a^n + 1)` over positive
integers `n` is irrational. `TLMC.P00000000108.main` in `lean/Main.lean` uses
`n = k + 1` with natural `k`. The theorem `from_zero` includes the extra term `1/2`.

## Verify the Lean proof

Run from `submission/` with the supplied Lean toolchain and Mathlib checkout.

```sh
cd lean && lake build
lake env lean --stdin <<'LEAN'
import Main
#check TLMC.P00000000108.main
#print axioms TLMC.P00000000108.main
#print axioms TLMC.P00000000108.from_zero
LEAN
```

Both proofs use only `propext`, `Classical.choice` and `Quot.sound`.
`Main/Series.lean` proves convergence and the alternating series identities.
`Main/Algebra.lean` gives the integral partial fractions. `Main/Arithmetic.lean`
clears the denominators and `Main/Bounds.lean` proves the nonvanishing and size estimates.

## Compile the report

From `submission/`, run `latexmk -pdf report.tex`. The proof uses no auxiliary computation.
