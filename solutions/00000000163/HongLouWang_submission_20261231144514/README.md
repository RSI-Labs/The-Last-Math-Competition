# Conjecture 00000000163

**Conjecture:** The thickness of $K_p$ (the minimum number of planar subgraphs in a decomposition)
equals $\lceil (p+2)/6 \rceil$ for prime $p$ (an instance of Beineke's conjecture at prime order).

**Verdict:** **Proved** (`TLMC.P00000000163.main` in `lean/Main.lean`; full mathematical argument in `report.pdf`).

## Directory Structure

- `lean/` — Lean 4 (`v4.37.1`) + Mathlib formal proof:
  - `Main/Defs.lean`: Graph minors (`HasMinor`), Wagner planarity (`IsPlanar`), planar decompositions (`HasPlanarDecomposition`), and graph thickness (`thickness`).
  - `Main/MinorBound.lean`: Edge contraction, three-stage Mader edge bound ($|E(G)| \le 3|V(G)| - 6$ for $K_5$-minor-free graphs), and the lower bound $\theta(K_p) \ge \lceil (p+2)/6 \rceil$.
  - `Main/PermOrbits.lean`: Finite permutation orbit counting, cycle splitting/merging, and dart splicing.
  - `Main/DartMap.lean`: Combinatorial dart maps, Euler genus $4g = |D| + 4C - 2V - 2F \ge 0$, and genus-0 invariance under edge deletion and dual edge contraction.
  - `Main/CombPlanar.lean`: Genus-0 vertex rotation systems (`IsCombPlanar`), non-planarity of $K_5$ and $K_{3,3}$, and minor exclusion (`IsCombPlanar.isPlanar : IsCombPlanar G → IsPlanar G`).
  - `Main/FacialTriang.lean`: Facial degree-3 triangle insertion, iterated chain growth, and planarity of small ($|V| \le 4$) and windmill graphs.
  - `Main/Octahedral.lean`: 24-dart octahedral planar map, 6-chain augmented octahedral layers, closed-form zig-zag decomposition of $K_{6n+1}$ into $n+1$ planar subgraphs, and prime upper bound.
  - `Main.lean`: Equivalence with pairwise edge-disjoint planar decompositions and main theorem `TLMC.P00000000163.main`.
- `report.tex` / `report.pdf` — Self-contained mathematical exposition and formalization documentation.
- `scripts/verify` — Standalone Python 3 verification script independently auditing the explicit rotation systems, genus-0 Euler characteristic, pairwise edge-disjointness, and exact edge coverage of $K_{6n+1}$ and $K_p$ across primes $p \le 73$.

## Build and Verify

### 1. Lean 4 Formal Proof

Mathlib is prebuilt in the competition environment (do not run `lake update`). From this directory:

```bash
cd lean && lake build
```

(On a fresh external clone without prebuilt Mathlib `.olean` caches, run `cd lean && lake exe cache get && lake build`.)

To inspect the main theorem signature and verify its axiom footprint (`propext`, `Classical.choice`, `Quot.sound`):

```bash
cd lean && lake env lean --stdin << 'EOF'
import Main
#check @TLMC.P00000000163.main
#print axioms TLMC.P00000000163.main
EOF
```

### 2. LaTeX Report

```bash
latexmk -pdf report.tex
```

### 3. Auxiliary Computational Audit

```bash
./scripts/verify
```
