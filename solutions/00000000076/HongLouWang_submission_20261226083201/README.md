# Conjecture 00000000076 — quantitative upper bound

`TLMC.P00000000076.main` proves that the prime-time mean minus the full-time
mean is O(N^(-1/2000) / log N) for every badly approximable circle rotation
and real Lipschitz observable. Both means use the cutoff N. The auxiliary
`uniform_bound` gives a bound uniform in the initial point. This replaces the
previous, incorrect interpretation as eventual equality.

## Verify

Run from the directory containing this README with the pinned Lean toolchain
and Mathlib dependencies:

```sh
cd lean && lake build
lake env lean --stdin <<'LEAN'
import Main
#check TLMC.P00000000076.main
#print axioms TLMC.P00000000076.main
LEAN
```

The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
There is no auxiliary computation. `Main.lean` imports all five proof modules.

To compile the report from the directory containing this README:

```sh
latexmk -pdf report.tex
```
