import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic

namespace Exponents3889
open Polynomial
abbrev R := Polynomial (ZMod 2)
noncomputable def I : Ideal R := Ideal.span {X}
def exps (J : Ideal R) : Set ℕ := {n | (X : R)^n ∈ J}
def newton (J : Ideal R) : Set ℝ :=
  convexHull ℝ ((fun n : ℕ => (n : ℝ)) '' exps J)
def proposed (J : Ideal R) : Set ℕ :=
  ((fun n : ℕ => 2*n) '' exps J) ∩ {n | (n : ℝ) ∈ newton J}

lemma succ_mem {J : Ideal R} {n : ℕ} (h : n ∈ exps J) : n+1 ∈ exps J := by
  change (X : R)^(n+1) ∈ J
  rw [pow_succ']
  exact J.mul_mem_left X h

lemma two_mem : 2 ∈ proposed I := by
  have h : 1 ∈ exps I := by
    change (X : R)^1 ∈ I
    rw [pow_one]
    exact Ideal.subset_span (Set.mem_singleton X)
  refine ⟨⟨1,h,rfl⟩, ?_⟩
  exact subset_convexHull ℝ _ ⟨2, succ_mem h, rfl⟩

theorem disproof (J : Ideal R) : exps J ≠ proposed I := by
  intro he
  have h : 2 ∈ exps J := he.symm ▸ two_mem
  have h3 : 3 ∈ proposed I := he ▸ (show 3 ∈ exps J from succ_mem h)
  obtain ⟨n, _, hn⟩ := h3.1
  change 2*n = 3 at hn
  omega
#print axioms disproof
end Exponents3889
