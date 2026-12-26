# Conjecture 00000000060 — proved

The main theorem is `TLMC.P00000000060.main` in `lean/Main.lean`. It asserts convergence of the ordered partial sums for Lebesgue-almost every real argument, for each square-summable complex coefficient sequence. The prime enumeration starts at index zero.

## Verification

From `submission/` with the pinned Lean 4.37.1 toolchain and Mathlib dependencies:

```sh
cd lean && lake build
```

The first build compiles the included harmonic analysis library and may take several minutes. `Main.lean` ends with `#print axioms TLMC.P00000000060.main`. To display the check again from `lean/`, run `lake env lean Main.lean`. The dependencies are `propext`, `Classical.choice`, and `Quot.sound` only. Deprecation and linter warnings do not affect the proof.

Compile the report from `submission/` with `latexmk -pdf report.tex`.

## Proof map and attribution

- `Prime.lean` extends the coefficients by zero, uses the Fourier Hilbert basis, and identifies the prime partial sums with a subsequence of symmetric cutoffs.
- `TailBound.lean` and `LocalWeak.lean` use a finite interval and Chebyshev decay to bound the Lorentz input norm at exponent 3/2 by the square-integrable norm. This avoids the need for general Lorentz interpolation.
- `Square.lean` specializes the two-sided metric Carleson estimate and proves almost-everywhere convergence for square-integrable functions on the circle. `Main.lean` combines this with the prime reduction.

`lean/Carleson/` contains the required source modules from [the Carleson project](https://github.com/fpvandoorn/carleson/tree/88504dcdf4e449265e78c5ba303f6ce6b2977faa) by its contributors, adapted for Lean and Mathlib 4.37.1. Changes include porting the nonnegative-real measure and periodicity APIs, adjusting tactic rules, removing commented drafts, and retaining only the restricted and Lorentz estimates in `TwoSidedCarleson/RestrictedWeakType.lean`. The localization and approximation arguments in `LocalWeak.lean` and `Square.lean` adapt parts of the same project's `Classical/ControlApproximationEffect.lean` and `Classical/CarlesonHunt.lean`. See `lean/LICENSE-Carleson` for the Apache 2.0 license. No separate checkout of that library is needed.
