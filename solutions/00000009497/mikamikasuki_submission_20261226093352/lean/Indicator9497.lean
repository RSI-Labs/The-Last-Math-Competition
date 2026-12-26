import Mathlib.FieldTheory.ChevalleyWarning

namespace Warning9497

open MvPolynomial

variable {σ τ K : Type*} [Fintype τ]
  [Field K] [Fintype K] [DecidableEq K]

/-- The product indicator for the common zero set of a finite polynomial family. -/
noncomputable def indicator (f : τ → MvPolynomial σ K) : MvPolynomial σ K :=
  ∏ i : τ, (1 - f i ^ (Fintype.card K - 1))

theorem eval_indicator (f : τ → MvPolynomial σ K) (x : σ → K) :
    (indicator f).eval x = if ∀ i, (f i).eval x = 0 then 1 else 0 := by
  classical
  have hq : 0 < Fintype.card K - 1 := by
    have hcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  rw [indicator, eval_prod]
  simp only [(eval x).map_sub, (eval x).map_pow, (eval x).map_one]
  split_ifs with hz
  · apply Finset.prod_eq_one
    intro i hi
    rw [hz i, zero_pow hq.ne', sub_zero]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [FiniteField.pow_card_sub_one_eq_one ((f i).eval x) hi, sub_self]

theorem eval_indicator_ne_zero_iff (f : τ → MvPolynomial σ K) (x : σ → K) :
    (indicator f).eval x ≠ 0 ↔ ∀ i, (f i).eval x = 0 := by
  rw [eval_indicator]
  split_ifs <;> simp_all

omit [DecidableEq K] in
theorem totalDegree_indicator_le (f : τ → MvPolynomial σ K) :
    (indicator f).totalDegree ≤
      (Fintype.card K - 1) * ∑ i : τ, (f i).totalDegree := by
  classical
  calc
    (indicator f).totalDegree ≤
        ∑ i : τ, (1 - f i ^ (Fintype.card K - 1)).totalDegree := by
          simpa [indicator] using
            (totalDegree_finsetProd (Finset.univ : Finset τ)
              (fun i => 1 - f i ^ (Fintype.card K - 1)))
    _ ≤ ∑ i : τ, (Fintype.card K - 1) * (f i).totalDegree := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        (1 - f i ^ (Fintype.card K - 1)).totalDegree ≤
            max (1 : MvPolynomial σ K).totalDegree
              (f i ^ (Fintype.card K - 1)).totalDegree := totalDegree_sub _ _
        _ ≤ (f i ^ (Fintype.card K - 1)).totalDegree := by simp
        _ ≤ (Fintype.card K - 1) * (f i).totalDegree := totalDegree_pow _ _
    _ = (Fintype.card K - 1) * ∑ i : τ, (f i).totalDegree := by
      rw [Finset.mul_sum]

end Warning9497
