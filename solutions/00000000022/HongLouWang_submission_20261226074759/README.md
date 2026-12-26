# Conjecture 00000000022 — disproved

Fix S₃ and its class of transpositions. The splitting fields of the pure cubics in `report.tex` give a common permanent bound for this class while the identity count is still zero at arbitrarily late cutoffs. This refutes the final comparison for both open and closed half-bands.

## Verify

From `submission/`:

```sh
cd lean && lake build
```

`Main.lean` imports the whole proof. `TLMC.P00000000022.main` negates the two comparisons for extended-real infima. `witnesses` gives the finite failure and the permanent bound; `real_witnesses` gives the real-infimum consequence under the usual pointwise Chebotarev convergence. No general Chebotarev theorem is assumed in `main`. Run `lake env lean Main.lean` in `lean/` for the dependency check. The only reported axioms are `propext`, `Classical.choice`, `Quot.sound`.

From `submission/`, build the report with `latexmk -pdf report.tex`. The project uses the pinned Mathlib version and needs no auxiliary computations.
