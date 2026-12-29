# Conjecture 00000000110: proved

For every integer h >= 2 and real epsilon > 0, for all sufficiently large
natural N there is a B_h set of primes at most N of size at least
N^(1/h - epsilon). Sums are unordered and repetitions are allowed.

From this directory, build the Lean 4 project with the pinned Mathlib version:

```sh
cd lean && lake build
```

From `lean/`, check the statement, definition and dependencies:

```sh
lake env lean --stdin <<'EOF'
import Main
#check TLMC.P00000000110.main
#print TLMC.P00000000110.IsBh
#print axioms TLMC.P00000000110.main
EOF
```

The dependency list is `propext`, `Classical.choice`, `Quot.sound`.
`Main.lean` imports every proof module. `Basic` defines the multiset condition;
`Bose` and `Construct` prove the integer construction; `Average` transfers it
to primes; `Scale` selects the field size and `Density` bounds the prime count.
No auxiliary computation is needed.

To compile the mathematical report from the directory containing this README:

```sh
latexmk -pdf report.tex
```
