# Conjecture 00000000137 — Proof

**Verdict:** Proved (`TLMC.P00000000137.main`).

For Lebesgue-almost every real number `α : ℝ`, the subsequence `(a_{p_j}(α))_{j ≥ 0}` of regular continued-fraction partial quotients along the prime indices `2 = p_0 < p_1 < p_2 < ...` obeys the Gauss–Kuzmin distribution `P(k) = log₂(1 + 1 / (k(k + 2)))` for all `k ≥ 1`, and its geometric mean converges to Khinchin's constant `K = ∏_{r=1}^∞ (1 + 1 / (r(r + 2)))^(log₂ r)`.

## Build and Verify

Mathlib is prebuilt in the workspace; build the Lean 4 proof directly with:

```bash
cd lean && lake build
```

To inspect the main theorem and verify its axioms (`[propext, Classical.choice, Quot.sound]`):

```bash
cd lean && lake env lean --stdin << 'EOF'
import Main
#check @TLMC.P00000000137.main
#print axioms TLMC.P00000000137.main
EOF
```

## Auxiliary Verification and Report

Run the standalone numerical sanity check:

```bash
./scripts/verify
```

Compile the LaTeX report (`report.tex` → `report.pdf`):

```bash
latexmk -pdf report.tex && latexmk -c report.tex
```

## Project Layout

- `lean/Main/ContinuedFraction.lean` — Gauss map `T(x) = fract(1/x)`, open branches `J_k`, partial quotients via Mathlib's `GenContFract.IntFractPair.stream` and `GenContFract.of`, `ℤ`-periodicity, and full measure of `ℝ \ ℚ`.
- `lean/Main/GaussMeasure.lean` — Invariant Gauss probability measure `gaussMeasure`, evaluation of `gaussKuzminMeasure`, 1D Jacobian branch decomposition, `T`-invariance (`measurePreserving_gaussMap`), and `ℤ`-periodic lifting to Lebesgue measure on `ℝ`.
- `lean/Main/TransferOperator.lean` — Normalized Perron–Frobenius operator `gaussTransfer`, derivative-free Lipschitz contraction with factor `191 / 216 < 1`, and exponential `ψ`-mixing (`abs_gaussMeasure_real_inter_preimage_sub_le`).
- `lean/Main/StrongLaw.lean` — Truncated `L²` variance bound, Fatou limit, Markov + First Borel–Cantelli along `(r + 1)²`, `⌊√N⌋` monotonicity interpolation, convergence of Khinchin's infinite product, and general strictly-increasing-subsequence theorem (`ae_gaussKuzmin_and_khinchin_along_strictMono`).
- `lean/Main.lean` — Prime-index specialization `TLMC.P00000000137.main`, prime-cutoff corollary `TLMC.P00000000137.main_primes_le`, and specification theorems (`partialQuotient_spec`, `hasSum_gaussKuzminMeasure`, `khinchinConstant_spec`).
- `report.tex` / `report.pdf` — Complete mathematical exposition and formalization notes.
- `scripts/verify` — Numerical verification of the `191/216` contraction sums and prime-indexed partial quotients of `π`.
