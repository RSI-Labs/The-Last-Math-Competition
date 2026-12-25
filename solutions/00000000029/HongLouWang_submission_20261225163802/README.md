# Conjecture 00000000029 — proof

**Verdict: PROVED (the conjecture is true).**

> The limit `lim_n cap(F₃ⁿ)^(1/n)` exists and is strictly smaller than `3`,
> where `cap(F₃ⁿ)` is the maximal size of a subset of `F₃ⁿ` with no three-term
> arithmetic progression.

The limit exists by Fekete's lemma (the cap-set numbers are supermultiplicative), and it is
below `3` by the Ellenberg–Gijswijt polynomial (slice rank) bound.  The formal proof shows the
explicit estimate

    lim_n cap(F₃ⁿ)^(1/n)  ≤  3^(1/15) · (49/25) · (5/3)^(2/3)  =  2.96458…  <  3.

The full mathematical argument and its encoding are in `report.pdf` (source: `report.tex`).

## The Lean theorem

`lean/TLMC/P00000000029/Main.lean`, imported by `lean/Main.lean`:

```lean
theorem TLMC.P00000000029.main :
    ∃ L : ℝ, L < 3 ∧ Tendsto (fun n : ℕ => ((cap n : ℝ)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 L)
```

with `cap n` the maximum of `A.card` over all `A : Finset (Fin n → ZMod 3)` satisfying

```lean
def IsCapSet {n : ℕ} (A : Finset (G n)) : Prop :=
  ∀ a d : G n, d ≠ 0 → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + d + d ∈ A)
```

(`G n = Fin n → ZMod 3` is `F₃ⁿ`; `a, a + d, a + 2d` with `d ≠ 0` is a three-term arithmetic
progression).  `#print axioms TLMC.P00000000029.main` reports exactly
`[propext, Classical.choice, Quot.sound]` --- the three permitted logical constants of Lean 4
with Mathlib --- and nothing else.

## Verify

Lean 4 (v4.37.1) + Mathlib; Mathlib is prebuilt in `lean/.lake` — do **not** run `lake update`.

    cd lean
    lake build            # ~25 s; (run `lake exe cache get` first only if the Mathlib build
                          #  cache is missing)

Expected tail of the output (abridged; `𝓝` is the neighbourhood filter `nhds`):

    info: Main.lean:23:0: TLMC.P00000000029.main : ∃ L < 3, Filter.Tendsto (fun n =>
         ↑(TLMC.P00000000029.cap n) ^ (↑n)⁻¹) Filter.atTop (nhds L)
    Build completed successfully.

The `info` line printed from `Main.lean:27` lists exactly the three constants above.

Auxiliary checks (independent Python computation; exits `0` iff everything passes, < 1 s):

    scripts/verify

The report:

    latexmk -pdf report.tex

## Layout

| path | content |
| --- | --- |
| `lean/Main.lean` | imports every module; prints the main theorem and the constants it depends on |
| `lean/TLMC/P00000000029/Cap.lean` | cap sets, the equivalent `x+y+z = 0` formulation, supermultiplicativity `cap (m+n) ≥ cap m * cap n`, sanity checks `cap 1 = 2`, `4 ≤ cap 2` (by `decide`) |
| `lean/TLMC/P00000000029/EG.lean` | the Ellenberg–Gijswijt bound `cap n ≤ 3 · m_⌊2n/3⌋(n)` and its exponential form `cap (15n) ≤ 3·ρⁿ`, `ρ = 7³⁰/(3¹⁰·5²⁰)` |
| `lean/TLMC/P00000000029/Main.lean` | Fekete's lemma (`Subadditive.tendsto_lim`) and the main theorem |
| `lean/lakefile.toml` | the library `Main` lists the four modules explicitly in `globs` |
| `scripts/verify`, `scripts/verify.py` | independent computational checks |
| `report.tex`, `report.pdf` | the report |

## Notes

* `lake build` prints warnings of the form *"`Mathlib` … is designed for use with the module
  system; consider adding `module` to the start of this file"*.  They are advisory (Lean's new
  module system) and do not affect the proof; there are no other warnings.
* The only numerical fact that is not proved symbolically is the integer inequality
  `7^30 < 3^24 * 5^20`; it is proved by `decide` (kernel computation) and re-checked by
  `scripts/verify`.
* The main theorem and the constants it depends on are also described in `report.pdf`, section
  "Formalization".
