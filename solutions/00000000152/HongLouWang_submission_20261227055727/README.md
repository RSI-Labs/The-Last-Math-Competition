# Conjecture 00000000152 — disproved

Two positive nonincreasing radii tending to zero have convergent weighted prime series. The first gives infinitely many solutions for almost every real number; the second gives only finitely many for almost every real number.

## Verify

From `submission/`, with the pinned Lean toolchain and Mathlib:

```sh
cd lean && lake build
lake env lean --stdin <<'LEAN'
import Main
#check TLMC.P00000000152.main
#print axioms TLMC.P00000000152.main
LEAN
```

All proof declarations are in `lean/Main.lean`. The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The paired witnesses are proved in `TLMC.P00000000152.examples`. No auxiliary computation is required.

From `submission/`, compile the report with `latexmk -pdf report.tex`.
