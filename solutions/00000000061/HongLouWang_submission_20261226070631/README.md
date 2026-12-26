# Conjecture 00000000061 — proved

The prime frequencies together with zero cannot form an orthogonal basis on any measurable subset of the circle. The proof uses Parseval twice and a factorial gap between primes.

## Check the proof

From `submission/`, with the pinned Lean 4.37.1 toolchain and Mathlib dependency:

```sh
cd lean && lake build
```

`Main.lean` imports `TLMC/P00000000061/Analytic.lean` and prints the dependencies of `TLMC.P00000000061.main`. To check the public statement and dependencies separately from `submission/lean/` after building:

```sh
lake env lean --stdin <<'LEAN'
import Main
#check TLMC.P00000000061.main
#print axioms TLMC.P00000000061.main
LEAN
```

Expected dependencies: `propext`, `Classical.choice`, `Quot.sound`. No external computation is needed.

## Build the report

Run `latexmk -pdf report.tex` from `submission/`.
