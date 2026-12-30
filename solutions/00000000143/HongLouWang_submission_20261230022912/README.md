# Conjecture 00000000143 — Disproof

Verdict: **Disproved** (see `report.tex` / `report.pdf`).

## Main Lean Theorem

- File: `lean/Main.lean`
- Main theorem: `TLMC.P00000000143.main : ¬ TLMC.P00000000143.Conjecture143`
- Additional results in `lean/Main.lean`:
  - `TLMC.P00000000143.not_conjecture143_stepUniform`: disproof under strengthened step-wise joint uniformity on disjoint two-prime blocks `S_i = {q_{2i}, q_{2i+1}}` covering all primes.
  - `TLMC.P00000000143.not_conjecture143_pointwise`: disproof of the pointwise almost-sure equivalence variant.
  - `TLMC.P00000000143.uncoveredResidueCount_eq_prod` and `TLMC.P00000000143.tendsto_uncoveredResidueCount_atTop`: exact CRT formula `|U_n| = ∏_{i < n} (p_i - 1) → +∞`.
  - `TLMC.P00000000143.tendsto_uncoveredResidueDensity_zero`: proof that the density `|U_n| / M_n` tends to `0` on the same sample paths.
- Axioms used (`#print axioms TLMC.P00000000143.main`): `propext`, `Classical.choice`, `Quot.sound`.

## Build and Verify

Build the Lean 4 proof (Mathlib is prebuilt; do not run `lake update`):

```bash
cd lean && lake build
```

Check the main theorem and its axioms:

```bash
cd lean && printf 'import Main\n#check @TLMC.P00000000143.main\n#print axioms TLMC.P00000000143.main\n' | lake env lean --stdin
```

Run the auxiliary Python verification script:

```bash
./scripts/verify
```

Compile the LaTeX report:

```bash
latexmk -pdf report.tex
```
