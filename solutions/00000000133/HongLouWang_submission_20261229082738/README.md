# Conjecture 00000000133 — disproved

`TLMC.P00000000133.main` negates the joint claim. The stronger result
`TLMC.P00000000133.no_limit` shows that the Zeckendorf term count divided by
the natural logarithm of the prime has no real limit. The empirical central
limit theorem alone is not disputed.

## Build and verify

From `submission/`, using the pinned Lean toolchain and Mathlib:

```sh
cd lean && lake build
```

From `submission/lean/`, inspect the statements and their dependencies:

```sh
lake env lean --stdin <<'EOF'
import Main
#check TLMC.P00000000133.main
#check TLMC.P00000000133.no_limit
#print axioms TLMC.P00000000133.main
#print axioms TLMC.P00000000133.no_limit
EOF
```

Both checks should list only `propext`, `Classical.choice`, and `Quot.sound`.
No auxiliary computations or scripts are required.

## Proof guide

- `Main.lean` defines the sequence, the empirical Gaussian limit, and the final theorems.
- `Main/Minor.lean` combines `Geom`, `Divisor`, `Vaughan`, `Convolution`, `TypeI`, and `TypeII` to bound exponential sums with von Mangoldt weights.
- `Main/Kernel.lean` and `Main/Primes.lean` bound from below the number of primes whose product with the golden ratio is close to an integer.
- `Main/Samples.lean` combines these bounds with `Trailing`, `Digits`, and `Scale` to produce two families of primes with different numbers of free digit positions.
- `Main/Obstruction.lean` shows that the two resulting moment inequalities are incompatible with pointwise convergence.

To compile the mathematical report, run `latexmk -pdf report.tex` from `submission/`.
