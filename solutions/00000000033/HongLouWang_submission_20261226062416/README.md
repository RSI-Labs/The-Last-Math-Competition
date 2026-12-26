# Conjecture 00000000033 — proved

For every prime field and every multiplicative subgroup of order `n` with
`n³ ≤ p²`, the sumset has at least `n^(3/2) / 72` elements. In particular,
the same constant works for every positive ε in the conjecture.

## Verification

From `submission/`, using the pinned Lean 4 and Mathlib versions:

```sh
cd lean && lake build
```

`Main.lean` imports `Indep.lean`, `Jets.lean` and `Roots.lean`. The final
command prints the dependencies of `TLMC.P00000000033.main`; the expected
list is `propext`, `Classical.choice`, `Quot.sound`. To inspect the statement
and repeat this check from `submission/lean/`:

```sh
lake env lean --stdin <<'EOF'
import Main
#check TLMC.P00000000033.main
#print axioms TLMC.P00000000033.main
EOF
```

To compile the mathematical report from `submission/`, run:

```sh
latexmk -pdf report.tex
```

The proof does not require a numerical search or an auxiliary script.
