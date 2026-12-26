import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open Polynomial Module
namespace Graded3219
variable (K B : Type) [Field K] [CommRing B] [Algebra K B]
noncomputable def piece (n : ℕ) : Submodule K (Polynomial B) :=
  LinearMap.range ((Polynomial.monomial n : B →ₗ[B] Polynomial B).restrictScalars K)

theorem hilbert (h : finrank K B = 1) (n : ℕ) :
    finrank K (piece K B n) = 1 := by
  unfold piece
  rw [LinearMap.finrank_range_of_inj, h]
  intro a b hab
  change monomial n a = monomial n b at hab
  simpa using congrArg (fun p : Polynomial B => p.coeff n) hab
#print axioms hilbert
end Graded3219
