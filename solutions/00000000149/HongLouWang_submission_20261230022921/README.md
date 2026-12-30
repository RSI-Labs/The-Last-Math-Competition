# Conjecture 00000000149 — Disproof

**Verdict:** **False (`disproved`)**

We disprove Conjecture 00000000149 (`TLMC.P00000000149.main : ¬ TLMC.P00000000149.Conjecture`).
For Lebesgue-almost every irrational `α : ℝ`, there exists a subsequence of horizons along which the
empirical orbit measures of `{fract(α p_n)}` on `[0, 1)` converge weak-* to the infinite i.i.d.
uniform Lebesgue product measure `λ^ℕ` on `[0, 1)^ℕ`. Under the shift operator `σ`, this generated
translation-invariant probability measure realizes all `m^n` cylinder blocks of length `n` on every
uniform `m`-ary partition (`m ≥ 2`) with equal measure `m^{-n}`, yielding partition entropy
`log m > 0` and infinite Kolmogorov–Sinai measure-theoretic entropy `h_{λ^ℕ}(σ) = +∞ ≠ 0`.

## Layout

- `lean/Main/Defs.lean` — Canonical Mathlib formalization of `[0, 1)`, `nthPrime`, `primeOrbitSeq`,
  `shift`, `generatedInvariantMeasures`, `FiniteMeasurablePartition`, `shannonEntropy`,
  `dynamicalJoin`, `partitionEntropy`, `measureEntropy`, and `Conjecture`.
- `lean/Main/SelbergUpper.lean` — General Selberg `Λ²` upper bound sieve (`siftedSum_le_selberg_bound`)
  on Mathlib's `BoundingSieve`.
- `lean/Main/PrimeTupleSieve.lean` — Shifted prime `m`-tuple upper bound (`card_prime_tuple_le`).
- `lean/Main/LinearCombPrimes.lean` — Uniform `o(N)` fiber bounds for prime linear combinations
  `∑_{j=0}^{L-1} k_j p_{n+j}` (both `∑ k_j ≠ 0` and `∑ k_j = 0`) and `L²(𝕋)` Weyl-sum decay.
- `lean/Main/Equidistribution.lean` — Diagonal Borel–Cantelli extraction of irrational `α`, periodic
  tent cutoffs, compact-box tightness on `[0, 1)^ℕ`, and weak-* convergence to `iidUniformProbMeasure`.
- `lean/Main/Entropy.lean` — Uniform `m`-ary partitions, `m^n` block complexity, Kolmogorov–Sinai
  entropy `measureEntropy_iidUniformMeasure_eq_top` (`= ⊤ ≠ 0`), and finite-shift invariance of
  `generatedInvariantMeasures`.
- `lean/Main.lean` — Imports all proof modules and proves `TLMC.P00000000149.main : ¬ Conjecture`.
- `report.tex` / `report.pdf` — Complete mathematical exposition and formalization documentation.
- `scripts/verify` — Optional self-contained Python 3 numerical check of `L²(𝕋)` Weyl decay, block
  counts `m^L`, and empirical entropy rates `H_L / L ≈ log m`.

## Build and Verify

### 1. Lean 4 Formal Disproof

Mathlib is prebuilt in the workspace (`do not` run `lake update`):

```bash
cd lean
lake build
```

To inspect the type and foundational axioms of the main theorem:

```bash
cd lean
printf 'module\nimport Main\n#check TLMC.P00000000149.main\n#print axioms TLMC.P00000000149.main\n' | lake env lean --stdin
```

Expected output:

```text
TLMC.P00000000149.main : ¬TLMC.P00000000149.Conjecture
'TLMC.P00000000149.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. LaTeX Report

```bash
latexmk -pdf report.tex
```

### 3. Auxiliary Numerical Verification

```bash
./scripts/verify
```
