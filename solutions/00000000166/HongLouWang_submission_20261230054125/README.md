# Conjecture 00000000166 — Disproof

**Verdict:** Disproved (`TLMC.P00000000166.main`).

We disprove Conjecture 00000000166 via the explicit two-variable counterexample over $\mathbb{F}_7$
($p = 7$, $n = 2$, $(p - 1)n = 12$, $p^{\lceil \log 2 \rceil} = 7$ for every logarithm base $b \ge 2$):

$$f(x_1, x_2) = (x_1^7 - x_1)(1 + x_1 + x_2^2) + (x_2^7 - x_2) x_1^4 \in \mathbb{F}_7[x_1, x_2].$$

The polynomial $f$ vanishes on the entire grid $[0, 6]^2$ and has total degree $11 < 12$, yet its
annihilating ideal in the monomial basis of degrees $< 12$ contains no nonzero polynomial of total
degree $\le 7$ (the minimal nonzero degree is $8$ under the Macaulay inverse-system / apolar ideal,
and $11$ under the truncated-multiplication ideal $(\mathfrak{m}^{12} : f)$). Full details are given
in `report.tex` (`report.pdf`).

## Build and Verify

### 1. Lean 4 Formalization

```bash
cd lean
lake build
```

The main theorem is `TLMC.P00000000166.main` in `lean/Main.lean`. It uses no `sorry`, `admit`,
`native_decide`, or custom axioms (only `propext`, `Classical.choice`, and `Quot.sound`).

### 2. Independent Python Verification

```bash
./scripts/verify
```

### 3. Compile the LaTeX Report

```bash
latexmk -pdf report.tex
```
