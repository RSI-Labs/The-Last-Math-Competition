# Conjecture 00000000053 — proved

`TLMC.P00000000053.main` proves that log R(4,k) / log k tends to 3 and that for every real a < 3 and constant C, eventually R(4,k) > C k^a.

## Verify the proof

Run from `submission/` with the pinned Lean 4 and Mathlib project (v4.37.1):

```sh
cd lean && lake build
```

Then, from `submission/lean/`, check the statement and its dependencies:

```sh
printf '%s\n' 'import Main' '#check TLMC.P00000000053.main' '#print axioms TLMC.P00000000053.main' | lake env lean --stdin
```

Expected dependencies: `propext`, `Classical.choice`, `Quot.sound`. The two probabilistic existence arguments are finite sums checked in Lean. No additional computation is required.

`Main.lean` imports all proof modules. `Main/Ramsey.lean` defines the least Ramsey threshold and proves the upper bound. `Unital`, `Geometry`, `Random` and `Graph` construct a graph of secants and prove the clique and degree bounds. `Container` and `Sample` control the independent sets. `Main.lean` combines these results in `R4_lower` and uses `Growth` for the limit and optimality.

## Report

From `submission/`, run `latexmk -pdf report.tex`. The report gives the mathematical proof and explains the Lean definitions.
