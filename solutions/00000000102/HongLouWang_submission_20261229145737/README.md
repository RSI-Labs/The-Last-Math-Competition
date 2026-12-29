# Conjecture 00000000102 — proved

`TLMC.P00000000102.main` states `¬ ComputablePred Theory`. The predicate `Theory` in
`lean/Logic.lean` is the set of Gödel numbers of true closed first-order sentences
about the natural numbers with addition and primality. See `report.tex` for the
proof, the numbering, and the correspondence with the conjecture.

## Verify

From `submission/`, with the pinned Lean toolchain and Mathlib available:

```sh
cd lean && lake build
```

Then, still in `lean/`, check the statement and dependencies:

```sh
printf 'import Main\n#check TLMC.P00000000102.main\n#print axioms TLMC.P00000000102.main\n' | lake env lean --stdin
```

The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
No auxiliary computation is required. To typeset the report run `latexmk -pdf report.tex`
from `submission/`.
