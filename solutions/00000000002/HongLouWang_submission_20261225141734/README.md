# Conjecture 00000000002 — Beatty prime asymptotics

**Verdict: disproved.**

The conjecture says that for every irrational `α > 1` and every real `β` the number of primes in
the Beatty sequence `⌊nα + β⌋` satisfies the expected asymptotic density formula with an error
term of logarithmic size. Read precisely — `|π_B(x) − li(x)/α| ≤ C (log x)^A` eventually, for
some `A`, `C` — this is false: there is an irrational `α > 1` (with `β = 0`) for which the error
exceeds `C (log x)^A` at arbitrarily large `x`, for every `A` and `C`.

## Contents

| file | content |
|---|---|
| `report.tex`, `report.pdf` | full report: statement, formalisation, complete mathematical proof |
| `lean/` | Lean 4 + Mathlib project with the machine-checked disproof |
| `scripts/verify` | numerical sanity check of the phenomenon behind the counterexample |

## The main theorem

```
theorem TLMC.P00000000002.main : ¬ ∀ α : ℝ, 1 < α → Irrational α → ∀ β : ℝ, polylogError α β
```

where (`lean/TLMC/P00000000002/Basic.lean`, `Refutation.lean`)

```
def polylogError (α β : ℝ) : Prop :=
  ∃ (A C : ℕ) (x₀ : ℝ), ∀ x : ℝ, x₀ ≤ x → |err α β x| ≤ (C : ℝ) * (Real.log x) ^ A

noncomputable def err (α β : ℝ) (x : ℝ) : ℝ :=
  (primeCountBeatty α β ⌊x⌋₊ : ℝ) - li x / α
```

`primeCountBeatty α β N` is the number of primes `p ≤ N` that occur as a term `⌊nα + β⌋`
(`n ≥ 1`), and `li x = ∫₂ˣ dt / log t`. Two companion results are proved as well:
`TLMC.P00000000002.main_X` (main term `x / (α log x)` instead of `li x / α`) and
`TLMC.P00000000002.main_general` (for every sequence of candidate error bounds `f k` with
`f k x = o(x / log x)`, a single irrational `α > 1` whose error is not `O(f k)` for any `k`).

## Build and verify

Requirements: the Lean toolchain named in `lean/lean-toolchain` (`leanprover/lean4:v4.37.1`) is
installed (e.g. via `elan`); `latexmk` for the report; Python 3 for the numerical script (standard
library only, no third-party packages).

```bash
cd lean
lake build
```

(Mathlib is already present under `lean/.lake`; do **not** run `lake update`. If `.lake` is
missing, `lake exe cache get` downloads the prebuilt Mathlib files before `lake build`.)

The build succeeds with no errors. To check which logical foundations the main theorem uses, run
from `lean/` a file that imports `Main`:

```bash
cat > /tmp/CheckAxioms.lean <<'EOF'
import Main
#print axioms TLMC.P00000000002.main
EOF
lake env lean /tmp/CheckAxioms.lean
```

Output:

```
'TLMC.P00000000002.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and likewise for `TLMC.P00000000002.main_X` and `TLMC.P00000000002.main_general`. The sources
contain no `sorry`, `admit`, `native_decide`, and no new axioms.

The report is compiled with

```bash
latexmk -pdf report.tex
```

The numerical check (about ten seconds) is run from this directory:

```bash
./scripts/verify
```

It exits with status `0` when all its checks pass.

## Layout of the Lean project

| module | content |
|---|---|
| `TLMC/P00000000002/Basic.lean` | `BeattyMem`, `primeCountBeatty`, `piAP`, `li`, `err`; dyadic membership criterion; the `(B+1)/2` admissible residue classes; prime number theorem in arithmetic progressions (Mathlib's `Nat.isEquivalent_card_prime_modEq`) |
| `TLMC/P00000000002/Theta.lean` | the Liouville-type parameter `theta X` and its properties (irrationality, dyadic truncations, window structure) |
| `TLMC/P00000000002/LogIntegral.lean` | upper bound `li x ≤ x / log x + 4x / (log x)^2 + √x / (log 2)^2` |
| `TLMC/P00000000002/Refutation.lean` | window estimate `err ≥ (1/4) · x / (2^n log x)`, finishing estimates, `main`, `main_X`, `main_general` |

`Main.lean` imports all four modules.
