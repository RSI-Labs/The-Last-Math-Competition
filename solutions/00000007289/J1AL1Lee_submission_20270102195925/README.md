# Proof of conjecture 00000007289

For every `d ≥ 2` and `n`, repeatedly merging `d` equal parts `a` into one part `d * a`
has a unique final result, whatever the order of merging. This merging map is a bijection
from the partitions of `n` with no part divisible by `d` onto those with no part occurring
`d` or more times. Its inverse is the splitting map, so the two families are equinumerous.
For `d = 2` this is the source's statement about odd parts and distinct parts.

- `main.tex`, `main.pdf`: the report
- `lean/Main.lean`: the formalization; main theorem `Conjecture7289.conjecture_7289_true`
- `lean/Check.lean`: axiom audit
- `SOURCE.md`: the conjecture as filed

## Reproduction

Lean 4.33.1, Mathlib v4.33.1 (`0df444a360eaa60ab8c11dca51a86af692955474`). In `lean/`:

```text
lake exe cache get
lake build
lake env lean Check.lean
```

Warnings are treated as errors. The audited theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`. The report compiles with Tectonic.

## Scope

This is a classical theorem of Euler and Glaisher; no novelty is claimed. Mathlib already
proves the equality of counts by generating functions. That file is not imported: the proof
here is bijective, because the conjecture concerns the merging map itself.
Prepared with AI assistance (Claude).
