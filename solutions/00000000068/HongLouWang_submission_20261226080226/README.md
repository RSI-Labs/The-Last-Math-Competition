# Conjecture 00000000068: finite-field Kakeya asymptotics

The main theorem is `TLMC.P00000000068.main` in `lean/Main.lean`. In ambient dimension `n + 1`, `minCard n F` is the smallest cardinality of a Kakeya set over `F`. For fixed `n`, its ratio to `|F|^(n + 1)` tends to `1 / 2^n` uniformly over finite fields as `|F|` grows.

## Build and verify

From the directory containing this README, use the Lean toolchain and Mathlib revision pinned in `lean/`:

```sh
cd lean && lake build
```

If starting without prebuilt Mathlib artifacts, run `lake exe cache get` in `lean/` before `lake build`. No dependency update or auxiliary computation is needed.

After the build, run the following from `lean/` to inspect the statement and the axioms it uses:

```sh
lake env lean --stdin <<'LEAN'
import Main
#check TLMC.P00000000068.main
#print axioms TLMC.P00000000068.main
LEAN
```

The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Report

`report.pdf` contains the mathematical proof and explains the formalization. To rebuild it from the directory containing this README, run:

```sh
latexmk -pdf report.tex
```
