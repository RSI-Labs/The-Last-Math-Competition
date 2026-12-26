import PrimeMatrix142
import Mathlib.Analysis.InnerProductSpace.Trace

namespace Prime142

open scoped InnerProductSpace

/-- The squared eigenvalue sum of the symmetric prime-indicator matrix equals
the number of its prime-indexed entries. -/
theorem eigenvalue_sq_sum_eq_prime_pair_card (n : ℕ) :
    (∑ i : Fin n, eigenvalues n i ^ 2) =
      (Fintype.card {z : Fin n × Fin n // Nat.Prime (z.1.val + z.2.val + 2)} : ℝ) := by
  classical
  let T := primeOperator n
  let hT := symmetricPrimeOperator n
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  trans (T.comp T).trace ℝ (EuclideanSpace ℝ (Fin n))
  · rw [LinearMap.trace_eq_sum_inner _ (hT.eigenvectorBasis hn)]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.comp_apply, hT.apply_eigenvectorBasis hn, map_smul,
      hT.apply_eigenvectorBasis hn, inner_smul_right,inner_smul_right]
    simp [eigenvalues,pow_two]
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  rw [Fintype.card_subtype,← Finset.sum_boole, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul,
    LinearMap.comp_apply,T,primeOperator,Matrix.toEuclideanLin,Matrix.toLpLin_apply]
  rw [show (EuclideanSpace.single i (1:ℝ)).ofLp = Pi.single i 1 by rfl,Matrix.mulVec_single]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  simp [primeIndicator,Nat.add_comm j.val i.val]
end Prime142
