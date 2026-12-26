# Conjecture 00000000072 — full integral cokernel

Disproof of a **normalized limiting distribution** on finite abelian-group classes.
The upper triangle is i.i.d. uniform on `{0,1,2,3}` in every dimension. For any
fixed finite collection of classes, at least one of every sufficiently large
pair of adjacent dimensions assigns it probability at most `96/97`.
This does not rule out unnormalized pointwise limits or localized laws.

## Verify from `submission/`

```sh
cd lean && lake build
```

From `lean/`, check the theorem and its dependencies:

```sh
lake env lean --stdin <<'EOF'
import Main
#check TLMC.P00000000072.main
#print axioms TLMC.P00000000072.main
EOF
```

Expected dependencies: `propext`, `Classical.choice`, `Quot.sound`.
No auxiliary computation is needed. Compile the report from `submission/`
with `latexmk -pdf report.tex`.
