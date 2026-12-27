# Conjecture 00000000091

**Disproved.** The curve `y² = x³ − 36x` has a rational point `(12, 36)` of infinite order. Its rational abscissas have bounded arithmetic progression length. The common difference is required to be nonzero.

## Verify

From this directory, with the pinned Lean toolchain and Mathlib available, run

```sh
cd lean && lake build
```

The entry point is `TLMC.P00000000091.main` in `lean/Main.lean`. To display the formal statement and its dependencies from `lean/`, run

```sh
lake env lean --stdin <<'LEAN'
import Main
#print TLMC.P00000000091.Conjecture
#print TLMC.P00000000091.ArbitraryProgressions
#check TLMC.P00000000091.main
#print axioms TLMC.P00000000091.main
LEAN
```

The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`. All arithmetic and combinatorial arguments are checked by Lean. No auxiliary computations are needed.

To compile the mathematical report from the directory containing `report.tex`, run `latexmk -pdf report.tex`.
