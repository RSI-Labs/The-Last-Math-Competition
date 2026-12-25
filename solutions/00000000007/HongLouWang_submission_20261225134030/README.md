# Conjecture 00000000007 — proof

**Verdict: proved.** Main theorem: `TLMC.P00000000007.main`
(`lean/TLMC/P00000000007/Pumping.lean`), depending only on the axioms
`propext`, `Classical.choice`, `Quot.sound`.

## What is proved

> Let `A ⊆ ℕ` be *k*-automatic for some `k ≥ 2` (a finite automaton reading base-`k` digits
> accepts exactly the representations of the elements of `A`) and sparse
> (`#A ∩ [1, x] = O(log x)`). Then either `A` contains only finitely many primes, or there are
> `c ∈ ℚ \ {0}`, `d ∈ ℚ`, an integer `b ≥ 2` and `N` such that `c·bⁿ + d ∈ A` for **all** `n ≥ N`.

```lean
theorem main (A : Set ℕ) (hauto : ∃ k, 2 ≤ k ∧ IsAutomatic k A) (hs : Sparse A) :
    (primesIn A).Finite ∨ ∃ (c d : ℚ) (b N : ℕ), ContainsGeometricTail A c d b N
```

In fact the second alternative holds for *every infinite automatic set*: the proof never
uses the sparsity hypothesis, and the "finitely many primes" alternative is only needed when
`A` is finite.  An infinite automatic set has an accepted base-`k` word longer than the
number of states; by the pigeonhole principle it contains a loop, and pumping the loop
produces accepted words `a ++ v^m ++ c` whose values are `C·B^m + D` with `B = k^|v| ≥ 2`
and rational `C > 0`, `D`.

**On the reading of the statement.** The conjecture does not specify the domain of the
coefficients `c`, `d` of the "geometric-type sequence" `{c·bⁿ + d}`.  The Lean statement
takes `c, d ∈ ℚ` (so it also covers real coefficients: `main_real`; equivalently the terms
are `(p·bⁿ + q)/r` with integers `p ≠ 0`, `q`, `r > 0`: `main_int`).  This is the only
reading in which the statement is decidable with current mathematics.  If `c, d` were
required to be integers, the conjecture applied to the sparse 3-automatic set
`{(3ⁿ − 1)/2}` would imply that only finitely many base-3 repunits are prime — a famous open
problem — because no sequence `{c·bⁿ + d}` with integer `c, d` meets that set infinitely
often (by the *S*-unit theorem).  See `report.pdf`, Sections 2 and 3.

## Layout

```
lean/Main.lean                          root module (imports everything)
lean/TLMC/P00000000007.lean             umbrella module
lean/TLMC/P00000000007/Basic.lean       base-k digit representations, loop pumping for
                                        Mathlib's DFA, `IsAutomatic`
lean/TLMC/P00000000007/Pumping.lean     closed form of the pumped values, `main`
lean/TLMC/P00000000007/Corollaries.lean `main_real`, `main_int`
lean/TLMC/P00000000007/Examples.lean    the base-k repunits are sparse and automatic
report.tex / report.pdf                 full report
scripts/Axioms.lean                     `#print axioms` for all main theorems
scripts/pumping_check.py                computational re-enactment of the pumping argument
scripts/verify                          runs every check below; exits 0 iff all pass
```

## Build

Requirements: the Lean 4 toolchain `leanprover/lean4:v4.37.1` (via `elan`) and Mathlib
`v4.37.1` (pinned in `lean/lakefile.toml` / `lean/lake-manifest.json`).

```
cd lean
lake build
```

Mathlib is prebuilt in `lean/.lake/packages`; do not run `lake update`.  On a fresh copy
without `lean/.lake/`, fetch the prebuilt Mathlib cache first (needs network):

```
cd lean
lake exe cache get
lake build
```

## Verify

From the directory `submission/`:

```
scripts/verify
```

This runs four checks and exits with status 0 iff all of them pass:

1. no forbidden token (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `opaque`) occurs in the Lean sources;
2. `lake build` succeeds;
3. the axioms check: every main theorem depends only on
   `[propext, Classical.choice, Quot.sound]`;
4. `scripts/pumping_check.py` passes.

The individual commands are:

```
cd lean && lake build                                   # build the proof
cd lean && lake env lean ../scripts/Axioms.lean         # axioms used by the theorems
python3 scripts/pumping_check.py                        # computational checks
latexmk -pdf report.tex                                 # rebuild the report
```

Expected output of the axioms check:

```
'TLMC.P00000000007.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'TLMC.P00000000007.main_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'TLMC.P00000000007.main_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'TLMC.P00000000007.infinite_automatic_contains_geometric_tail' depends on axioms: [propext,
 Classical.choice, Quot.sound]
'TLMC.P00000000007.repunits_isAutomatic' depends on axioms: [propext, Classical.choice, Quot.sound]
'TLMC.P00000000007.repunits_sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The auxiliary script

`scripts/pumping_check.py` needs only Python 3 (standard library).  It implements finite
automata exactly as in the Lean development and, for six sparse automatic sets (powers of
two, Mersenne numbers, base-3 and decimal repunits, the base-4 words `(13)^j`, the binary
words `(10)^j` and `(10)^j 1`), checks that the automaton recognises exactly the intended
elements and that the pumped words of the proof are accepted and have the values
`C·B^m + D` of the closed form (exact rational arithmetic).  It then prints two
illustrations (not assertions) related to the integer reading: the primes among the base-3
repunits, and how rarely integer geometric sequences meet the base-3 repunits.
