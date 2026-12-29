# Conjecture 00000000115 — disproved

The counterexample is the prime **2**. In fact, `TLMC.P00000000115.no_integer` rules out every integer greater than one as a pseudo-Anosov stretch factor.

## Verify the Lean proof

From `submission/`, using the pinned Lean toolchain and Mathlib:

```sh
cd lean && lake build
```

`lean/Main.lean` contains all definitions and proofs. Its final `#print axioms` command checks `TLMC.P00000000115.main`. The expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`. To repeat this check directly, run `lake env lean Main.lean` from `lean/`.

## Build the report

From `submission/`:

```sh
latexmk -pdf report.tex
```

The report explains the marked-surface and sign-cover definitions and the period argument. No auxiliary computation is needed.
