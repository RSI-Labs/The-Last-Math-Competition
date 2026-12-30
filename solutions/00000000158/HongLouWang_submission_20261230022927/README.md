# Conjecture 00000000158 — Proof

**Verdict:** **Proved** (`TLMC.P00000000158.main`).

There exist infinitely many pairwise non-isotopic knots whose normalized Alexander polynomial
$\Delta_K(t) \in \mathbb{Z}[t]$ ($\Delta_K(0) \neq 0$, $\Delta_K(1) = 1$) has every coefficient
$c_0, c_1, \dots, c_{\deg \Delta_K}$ equal to $\pm p$ for a prime $p$. Specifically, for every
$d = m + 1 \ge 1$, the closure $K_m$ of the 3-strand braid $\sigma_1^{2d+1}\sigma_2\sigma_1^{-1}\sigma_2 \in B_3$
(the 2-bridge knot $C(2d, 3)$, starting with $5_2, 7_3, 9_3, \dots$) has Alexander polynomial
$$\Delta_{K_m}(t) = 2t^{2d} - 3t^{2d-1} + 3t^{2d-2} - \dots + 3t^2 - 3t + 2$$
of degree $2d$, whose coefficients all lie in $\{+2, +3, -3\}$.

## Structure of `submission/`

- `lean/Main/Braid.lean` — Artin braid generators and relations (`BraidEquiv`), underlying strand permutations, the single-cycle 1-component knot criterion (`IsSingleCycle`, `ClosedBraid.IsKnot`), oriented and unoriented Markov equivalence (`OrientedMarkovEquiv`, `MarkovEquiv`), preservation of the knot condition, and quotient types `OrientedKnot` and `Knot`.
- `lean/Main/FoxBurau.lean` — Artin's representation of braids as automorphisms of `FreeGroup (Fin n)`, knot group relators, Fox's free differential calculus (`foxDeriv`) and the Fox Chain Rule (`foxDeriv_comp`), the knot-group Alexander matrix (`alexanderMatrix`), the unreduced Burau representation (`burauWord`), and the identity `alexanderMatrix w = 1 - burauWord w`.
- `lean/Main/Alexander.lean` — Full invariance of the $(0,0)$-cofactor `alexMinor` under Artin braid relations, Markov I conjugation, Markov II $\pm$-stabilization, and orientation reversal; proof that `evalAtOne (alexMinor w) = 1` for every single-cycle knot braid; canonical shift normalization `normalizeLaurent`; and the knot invariants `alexanderPolynomial : Knot → Polynomial ℤ` and `orientedAlexanderPolynomial : OrientedKnot → Polynomial ℤ`.
- `lean/Main/Family.lean` — Construction of the infinite 3-strand knot family `familyKnot m`, exact computation of `alexanderPolynomial (familyKnot m)`, degree injectivity (`injective_familyKnot`), and primality of all coefficients (`familyKnot_all_coeffs_pm_prime`).
- `lean/Main.lean` — Imports all proof modules and proves `TLMC.P00000000158.main` (and `TLMC.P00000000158.main_oriented`).
- `report.tex` — Complete mathematical proof and formalization report.
- `scripts/verify` — Standalone Python verification cross-checking the Fox/Burau Alexander matrix minor of $\sigma_1^{2d+1}\sigma_2\sigma_1^{-1}\sigma_2$ against Hartley's 2-bridge formula for $K(6d+1, 3)$ across $d = 1, \dots, 25$.

## Build and Verify

Mathlib is prebuilt in `lean/.lake`; do **not** run `lake update`.

```bash
# 1. Build and check the Lean 4 proof
cd lean && lake build

# 2. Check foundational axioms of the main theorem
cd lean && lake env lean --stdin << 'EOF'
import Main
#print axioms TLMC.P00000000158.main
EOF

# 3. Compile the LaTeX report
latexmk -pdf report.tex

# 4. Run the auxiliary computational verification script
./scripts/verify
```
