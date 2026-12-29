# Conjecture 00000000136 — Disproof

Verdict: **disproved** (first claim true, second claim false; see `report.pdf`).

The distribution of the Rademacher prime series $S = \sum_{n=0}^{\infty} \pm 1 / p_n$ is indeed
absolutely continuous with respect to Lebesgue measure with a unique everywhere continuous (even,
globally Lipschitz, everywhere strictly positive) density $f : \mathbb{R} \to (0, \infty)$,
**but** its density tails do not decay at any law-of-the-iterated-logarithm rate: instead, they
decay **triply exponentially**,
$$\lim_{|x| \to \infty} \frac{\log\log\log(1 / f(x))}{|x|} = 1.$$

## Build and Verify

1. **Machine-checked Lean 4 + Mathlib proof** (main theorem `TLMC.P00000000136.main` in `lean/Main.lean`):

   ```bash
   cd lean
   lake build
   ```

   *(If building from a fresh clone without prebuilt Mathlib artifacts, run `lake exe cache get` before `lake build`.)*

2. **Auxiliary numerical sanity-check script**:

   ```bash
   ./scripts/verify
   ```

3. **LaTeX report**:

   ```bash
   latexmk -pdf report.tex
   ```

The main theorem `TLMC.P00000000136.main`, companion positive theorems, and their standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) are documented in `report.pdf`, Section 2
("Formalization").
