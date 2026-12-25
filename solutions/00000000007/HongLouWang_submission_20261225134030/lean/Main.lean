/-
Conjecture 00000000007 — sparse automatic sets and primes.

Main theorem: `TLMC.P00000000007.main` (in `TLMC/P00000000007/Pumping.lean`).

    theorem main (A : Set ℕ) (hauto : ∃ k, 2 ≤ k ∧ IsAutomatic k A) (hs : Sparse A) :
        (primesIn A).Finite ∨ ∃ (c d : ℚ) (b N : ℕ), ContainsGeometricTail A c d b N

This root file imports every module of the proof.  The logical foundation used by the
proof is checked by `scripts/Axioms.lean` (see README.md).
-/
import TLMC.P00000000007
