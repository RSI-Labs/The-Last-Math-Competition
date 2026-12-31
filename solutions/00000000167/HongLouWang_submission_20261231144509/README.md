# Conjecture 00000000167 — Disproof

**Verdict:** Disproved (`TLMC.P00000000167.main : ¬ TLMC.P00000000167.Conjecture167`).

See `report.tex` / `report.pdf` for the complete mathematical disproof and formalization guide.

## Verify Lean 4 Proof

Mathlib is prebuilt in the local environment; do not run `lake update`.

```bash
cd lean
lake build
```

To inspect the main theorem type and foundational axioms:

```bash
cd lean
printf 'import Main\n#check TLMC.P00000000167.main\n#print axioms TLMC.P00000000167.main\n' | lake env lean --stdin
```

Expected output:

```text
TLMC.P00000000167.main : ¬TLMC.P00000000167.Conjecture167
'TLMC.P00000000167.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Compile LaTeX Report

```bash
latexmk -pdf report.tex
```

## Run Auxiliary Numerical Verification

```bash
./scripts/verify
```
