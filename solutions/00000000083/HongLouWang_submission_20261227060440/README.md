# Conjecture 00000000083

Disproved. The Lean theorem `TLMC.P00000000083.bound` gives `k < 6` for every realization. The theorem `TLMC.P00000000083.main` concludes that the set of such indices is not infinite.

From this directory, build the project with the pinned Lean and Mathlib versions.

```sh
cd lean && lake build
```

From `lean/`, verify the exported statement and its dependencies.

```sh
lake env lean --stdin <<'LEAN'
import Main
#check TLMC.P00000000083.main
#print axioms TLMC.P00000000083.main
LEAN
```

The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The proof is entirely in `lean/Main.lean` and needs no auxiliary computation.

From the directory containing this README, compile the mathematical report with `latexmk -pdf report.tex`.
