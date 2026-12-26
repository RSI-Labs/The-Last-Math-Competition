# Conjecture 00000000066 — precise asymptotics of the L^p norm of the Dirichlet kernel

**Verdict: PROVED.** The conjecture is true.

For every `1 < p < ∞` the Dirichlet kernel `D_N(x) = Σ_{k=-N}^{N} e^{2πikx}` satisfies

    ‖D_N‖_p = c_p · N^(1-1/p) · (1 + o(1))   as N → ∞,     ‖D_N‖_p^p = ∫_0^1 |D_N(x)|^p dx,

with the explicit constant

    c_p = 2^(1-1/p) · ((2/π) ∫_0^∞ |sin t / t|^p dt)^(1/p).

For the normalization by `N`, Parseval gives `c_2 = √2` and `c_4 = (16/3)^(1/4)`.
If the power of `N` is replaced by the same power of `M = 2N+1`, divide `c_p` by
`2^(1-1/p)`.

The completely formalised proof is in `lean/`, the mathematical write-up in `report.tex`
(`report.pdf`), and `scripts/verify` is an optional numerical sanity check.

## Build and verify the Lean proof

Run each command below from the directory containing this README.

    (cd lean && lake build)

This compiles `Main.lean`, which imports every module of the proof. Mathlib is prebuilt
(`v4.37.1`, toolchain `leanprover/lean4:v4.37.1`); there is **no** need to run `lake update`.
A successful build produces no errors and no warnings other than Lake's generic hint about the
`module` option for the library.

The main theorem is `TLMC.P00000000066.main`, in `lean/TLMC/P00000000066/Asymptotics.lean`:

```lean
theorem main (p : ℝ) (hp : 1 < p) :
    Tendsto (fun N : ℕ =>
      lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure
        / (cP p * (N : ℝ) ^ (1 - 1 / p))) atTop (𝓝 1)
```

i.e. `‖D_N‖_p / (c_p N^(1-1/p)) → 1` as `N → ∞` along the naturals. The companion `main'`
states the equivalent form `‖D_N‖_p / N^(1-1/p) → c_p`.

To inspect the theorem after building, run:

    (cd lean && printf 'import Main\n#check TLMC.P00000000066.main\n' | lake env lean --stdin)

Lean reports only `propext`, `Classical.choice` and `Quot.sound` as logical dependencies
of the main theorem. The companion lemma `cP_pos` proves strict positivity for every `p > 1`.

## Optional numerical check

    ./scripts/verify          # Python 3 standard library only; exits 0 on success

No packages need to be installed. To test in isolation, run `python3 -I -S scripts/verify`.

The script computes `‖D_N‖_p` by the closed form `D_N(x) = sin((2N+1)πx)/sin(πx)`, computes
`∫_0^∞ |sin t/t|^p dt` (Simpson's rule on one period, the remaining periods summed with the Hurwitz
zeta function), verifies the closed values for `p = 2, 4`, and checks that
`‖D_N‖_p/(c_p N^(1-1/p))` is close to 1 and approaches 1 for `p ∈ {1.5, 2, 3, 4, 7.5}` and
`N ∈ {100, 200, 400, 800}`. This is only a sanity check; the proof does not depend on it.

## The report

    latexmk -pdf report.tex

`report.tex` states the conjecture, explains how the Lean statement encodes it (dictionary of the
Lean names), and gives the full mathematical argument mirroring the formal proof:
closed form of `D_N`, Jordan's inequality, the rescaled kernel, the change of variables, an integrable
majorant, dominated convergence, and the evaluation of the constant.

## Layout

    lean/Main.lean                          imports both modules
    lean/TLMC/P00000000066/Kernel.lean      definition of D_N, periodicity, closed form
    lean/TLMC/P00000000066/Asymptotics.lean the proof and the main theorem
    lean/lakefile.toml, lean-toolchain, lake-manifest.json
    report.tex / report.pdf
    scripts/verify
    README.md

## How the Lean statement encodes the conjecture

* `dirichletKernel N x := ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), Complex.exp (2 * π * Complex.I * (k:ℂ) * x)`
  — literally `D_N`, as a 1-periodic function on `ℝ` (the coordinate on `ℝ/ℤ`).
* `torusMeasure := volume.restrict (Ioc 0 1)` — Lebesgue measure on one period.
* `lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure` — Mathlib's `L^p` norm with the
  real exponent `p` coerced to `ℝ≥0∞`; `lpNorm_dirichletKernel` proves that it equals
  `(∫_0^1 ‖D_N‖^p)^(1/p)`.
* `cP p := 2^(1 - 1/p) * ((2/π) * ∫ t in Ioi 0, |Real.sinc t|^p)^(1/p)` — the constant `c_p`
  (`Real.sinc` is `sin t / t`, continuously extended by `1` at `0`).
* `main` and `main'` as above, for every real `p` with `1 < p`.
