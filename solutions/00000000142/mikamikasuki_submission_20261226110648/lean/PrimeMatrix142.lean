import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Trace

namespace Prime142

/-- The matrix indexed by `Fin n`, with the paper's one-based convention. -/
def primeIndicator (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if Nat.Prime (i.val + j.val + 2) then 1 else 0

theorem primeIndicator_hermitian (n : ℕ) : (primeIndicator n).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [primeIndicator, Nat.add_comm]

/-- The linear operator associated to the real symmetric matrix. -/
noncomputable def primeOperator (n : ℕ) : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (primeIndicator n).toEuclideanLin

theorem symmetricPrimeOperator (n : ℕ) : (primeOperator n).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff).2 (primeIndicator_hermitian n)

noncomputable def eigenvalues (n : ℕ) : Fin n → ℝ :=
  (symmetricPrimeOperator n).eigenvalues (by simp)

end Prime142
