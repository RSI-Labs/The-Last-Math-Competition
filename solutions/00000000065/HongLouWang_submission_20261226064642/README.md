# 00000000065 — disproved

`TLMC.P00000000065.main : ¬ TLMC.P00000000065.Conjecture` is the main result.
For the irrational `α` defined by a recursion with prime denominators and `kcos t = cos(2πt)`,
the normalized sum is at most `−k/2` throughout `[Xₖ, 2ᵏXₖ]` for every `k ≥ 2`.
The same pair defeats all three readings: the literal deterministic law, a uniform cutoff
in `[X, 2X)`, and a uniform cutoff in `[1, X)`. The proof tests the distribution functions
at `−1`, a continuity point for every centered Gaussian, even with zero variance.

## Verification

From `submission/` with the pinned Lean and Mathlib versions (4.37.1):

```sh
cd lean && lake build
printf 'import Main\n#print axioms TLMC.P00000000065.main\n' | lake env lean --stdin
```

Expected dependencies: `[propext, Classical.choice, Quot.sound]`. Use the provided Mathlib
cache and manifest; no dependency update is required.

`lean/Main.lean` gives the statement, the counterexample and the distributional argument.
The imported files under `lean/TLMC/P00000000065/` give the fixed-modulus prime-counting
threshold (`Threshold.lean`), the definition and irrationality of `α` (`Liouville.lean`),
and the uniform estimate (`SumBound.lean`). No numerical evidence is needed for the proof.

From `submission/`, run `latexmk -pdf report.tex` to build the report. The optional
`./scripts/verify` checks a finite grid for a rational perturbation of `3/7` using Python 3.
It illustrates the estimate, not the actual infinite construction.
