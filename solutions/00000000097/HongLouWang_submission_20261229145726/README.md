# Conjecture 00000000097 — disproof

The counterexample is `y² = x³ − 3x² + x`. Its only rational points are infinity
and `(0,0)`. Every nonsingular reduction has even order greater than two.

## Verify

From this directory, with the pinned Lean toolchain and Mathlib available:

```sh
cd lean && lake build
printf 'import Main\n#print axioms TLMC.P00000000097.main\n' | lake env lean --stdin
```

`Main.lean` contains the complete formalization. `TLMC.P00000000097.main`
negates `TLMC.P00000000097.Conjecture`. The non-CM predicate uses the classical
list of rational CM j-invariants, not a formal development of CM theory. The
report explains this encoding and gives the descent and finite-field proofs.
No data files or auxiliary computation are required.

From the directory containing this README, build the report with:

```sh
latexmk -pdf report.tex
```
