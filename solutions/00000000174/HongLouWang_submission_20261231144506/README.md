# Conjecture 00000000174 — Disproof

**Verdict:** Disproved (`TLMC.P00000000174.main : ¬ TLMC.P00000000174.Conjecture`).

Conjecture 00000000174 asserts that the prime zeta value $P(3) = \sum_{p} p^{-3}$ satisfies $\mu(P(3)) \le 5/2$ and that the bound is attained by truncated Euler products with denominators $q_N = \prod_{p \le N} p^3$ and error exponent $-(2 + o(1)) \log q_N$. We prove unconditionally that no sequence of rational approximations $a_N / q_N$ ($a_N \in \mathbb{Z}$) to $P(3)$ (or to any real number $\alpha$) can have error exponent $-(2 + o(1)) \log q_N$ (nor even $-(c + o(1)) \log q_N$ for any $c > 1$). Full details are given in `report.pdf` (`report.tex`).

## Build and Verify

### 1. Lean 4 formal disproof

Mathlib (`v4.37.1`) is prebuilt in `lean/`. Do not run `lake update`.

```bash
cd lean
lake build
```

To inspect the main theorem signature and verify that it depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
cd lean
lake env lean --stdin << 'EOF'
import Main
#check TLMC.P00000000174.Conjecture
#check TLMC.P00000000174.main
#print axioms TLMC.P00000000174.main
EOF
```

### 2. Auxiliary numerical verification

```bash
./scripts/verify
```

This script computes $P(3)$ to 220 certified decimal digits via Möbius inversion $P(3) = \sum_{k \ge 1} \frac{\mu(k)}{k} \log \zeta(3k)$ (cross-checked against Apéry's series for $\zeta(3)$, a second Euler--Maclaurin cutoff, and direct prime summation), verifies all explicit inequalities formalized in `lean/Main.lean`, confirms $\gcd(A_N, q_N) = 1$ and $\frac{\log |P(3) - S_N|}{\log q_N} \to 0$ for the prime-zeta partial sums $S_N = \sum_{p \le N} p^{-3}$, and checks even the optimal grid numerators $a_N^* = \operatorname{round}(q_N P(3))$ up to $N = 100$.

### 3. LaTeX report

```bash
latexmk -pdf report.tex
```
