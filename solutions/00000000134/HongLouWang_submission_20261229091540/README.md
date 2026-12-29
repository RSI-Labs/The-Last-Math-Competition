# Conjecture 00000000134 — Disproof

Verdict: **Disproved** (see `report.pdf` and `lean/Main.lean`).

## Overview

Conjecture `00000000134` claims that the difference of the counts of primes in the
Rayleigh-complementary Beatty pair $(\lfloor n\varphi \rfloor, \lfloor n\varphi^2 \rfloor)$ is
$\Omega_\pm(x^{1/2-\varepsilon}/\log x)$.

We disprove this conjecture unconditionally in Lean 4 (`TLMC.P00000000134.main`):
using quadratic Diophantine approximation for $\varphi$, Vaughan's identity, Stone–Weierstrass
equidistribution along the von Mangoldt function, and Mathlib's Prime Number Theorem, we prove
$$\pi_{B_\varphi}(x) \sim \frac{1}{\varphi}\frac{x}{\log x}, \qquad
  \pi_{B_{\varphi^2}}(x) \sim \frac{1}{\varphi^2}\frac{x}{\log x},$$
so $\pi_{B_\varphi}(x) - \pi_{B_{\varphi^2}}(x) \sim (\sqrt{5} - 2)\frac{x}{\log x}$ with
$\sqrt{5} - 2 > 0$. Consequently, the difference is strictly positive for all sufficiently large
$x$ and fails $\Omega_-(x^{1/2-\varepsilon}/\log x)$ (hence $\Omega_\pm$) for every $\varepsilon$.

## Build and Verify

1. **Lean 4 proof** (Mathlib is prebuilt; do not run `lake update`):

   ```bash
   cd lean && lake build
   ```

   To inspect the main theorem and its axioms (`propext`, `Classical.choice`, `Quot.sound`):

   ```bash
   cd lean && printf 'import Main\n#print axioms TLMC.P00000000134.main\n' | lake env lean --stdin
   ```

2. **LaTeX report**:

   ```bash
   latexmk -pdf report.tex
   ```

3. **Auxiliary exact-integer verification script**:

   ```bash
   ./scripts/verify
   ```
