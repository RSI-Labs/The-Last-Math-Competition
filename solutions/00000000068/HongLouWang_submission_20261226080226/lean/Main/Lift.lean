import Mathlib

namespace TLMC.P00000000068

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {F : Type*} [CommSemiring F] {n : ℕ}

private def weight (u : Fin n →₀ ℕ) : ℕ := ∑ j, u j

/-- Homogenize into a new variable in the coefficient ring. -/
def lift (d : ℕ) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) (Polynomial F) :=
  ∑ u ∈ g.support, monomial u (Polynomial.C (g.coeff u) * Polynomial.X ^ (d - ∑ j, u j))

theorem coeff_lift (d : ℕ) (g : MvPolynomial (Fin n) F) (u : Fin n →₀ ℕ) :
    (lift d g).coeff u = Polynomial.C (g.coeff u) * Polynomial.X ^ (d - ∑ j, u j) := by
  simp only [lift, coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hu
  · rfl
  · rw [notMem_support_iff.mp hu, map_zero, zero_mul]

theorem lift_add (d : ℕ) (g h : MvPolynomial (Fin n) F) :
    lift d (g + h) = lift d g + lift d h := by
  ext1 u
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_lift, map_add, add_mul]

theorem lift_smul (d : ℕ) (c : F) (g : MvPolynomial (Fin n) F) :
    lift d (c • g) = c • lift d g := by
  ext1 u
  simp only [coeff_lift, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
    map_mul, Polynomial.smul_eq_C_mul, mul_assoc]

private def LineTop (d : ℕ) (p : MvPolynomial (Fin n) (Polynomial F))
    (q : MvPolynomial (Fin n) F) : Prop :=
  (∀ k l, d < weight k + l → (p.coeff k).coeff l = 0) ∧
  (∀ k l, weight k + l = d → (p.coeff k).coeff l = q.coeff k) ∧
  (∀ k, d < weight k → q.coeff k = 0)

private theorem weight_add (k l : Fin n →₀ ℕ) : weight (k + l) = weight k + weight l := by
  simp [weight, Finset.sum_add_distrib]

private theorem weight_single (j : Fin n) : weight (Finsupp.single j 1) = 1 := by
  simp [weight, Finsupp.single_apply]

private theorem lineTop_C (d : ℕ) (c : F) :
    LineTop (n := n) d (C (Polynomial.C c * Polynomial.X ^ d)) (C c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l h
    by_cases hk : k = 0
    · subst k
      have hl : l ≠ d := by simpa [weight] using h.ne'
      simp only [coeff_C, ite_true, Polynomial.coeff_C_mul_X_pow, ite_eq_right hl]
    · simp only [coeff_C, ite_eq_right hk, Polynomial.coeff_zero]
  · intro k l h
    by_cases hk : k = 0
    · subst k
      have hl : l = d := by simpa [weight] using h
      simp only [coeff_C, ite_true, Polynomial.coeff_C_mul_X_pow, ite_eq_left hl]
    · simp only [coeff_C, ite_eq_right hk, Polynomial.coeff_zero]
  · intro k h
    have hk : k ≠ 0 := by rintro rfl; simp [weight] at h
    simp only [coeff_C, ite_eq_right hk]

private theorem lineTop_mul (d : ℕ) {p : MvPolynomial (Fin n) (Polynomial F)}
    {q : MvPolynomial (Fin n) F} (h : LineTop d p q) (j : Fin n) (a v : F) :
    LineTop (d + 1)
      (p * (X j + C (Polynomial.C a + Polynomial.C v * Polynomial.X)))
      (q * (X j + C v)) := by
  have hw (k : Fin n →₀ ℕ) (hj : j ∈ k.support) :
      weight (k - Finsupp.single j 1) + 1 = weight k := by
    have hle : Finsupp.single j 1 ≤ k :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    simpa only [weight_add, weight_single] using
      congrArg weight (tsub_add_cancel_of_le hle)
  have hX (k : Fin n →₀ ℕ) (l : ℕ) :
      (d + 1 < weight k + l → ((p * X j).coeff k).coeff l = 0) ∧
      (weight k + l = d + 1 → ((p * X j).coeff k).coeff l = (q * X j).coeff k) := by
    rw [coeff_mul_X', coeff_mul_X']
    by_cases hj : j ∈ k.support
    · simp only [ite_eq_left hj]
      exact ⟨fun hlt ↦ h.1 _ _ (by have := hw k hj; omega),
        fun heq ↦ h.2.1 _ _ (by have := hw k hj; omega)⟩
    · simp only [ite_eq_right hj, Polynomial.coeff_zero, implies_true, and_self]
  have hC (k : Fin n →₀ ℕ) (l : ℕ) :
      (d < weight k + l → ((p * C (Polynomial.C a)).coeff k).coeff l = 0) := by
    rw [mul_comm, coeff_C_mul, Polynomial.coeff_C_mul]
    exact fun hlt ↦ by rw [h.1 _ _ hlt, mul_zero]
  have hT (k : Fin n →₀ ℕ) (l : ℕ) :
      (d + 1 < weight k + l → ((p * C (Polynomial.C v * Polynomial.X)).coeff k).coeff l = 0) ∧
      (weight k + l = d + 1 →
        ((p * C (Polynomial.C v * Polynomial.X)).coeff k).coeff l = (q * C v).coeff k) := by
    rw [mul_comm p, coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, mul_comm q, coeff_C_mul]
    cases l with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, implies_true, true_and]
      exact fun heq ↦ by rw [h.2.2 k (by omega), mul_zero]
    | succ l =>
      rw [Polynomial.coeff_X_mul]
      exact ⟨fun hlt ↦ by rw [h.1 _ _ (by omega), mul_zero],
        fun heq ↦ by rw [h.2.1 _ _ (by omega)]⟩
  simp only [LineTop, map_add, mul_add, AddMonoidAlgebra.coeff_add, add_apply]
  refine ⟨fun k l hlt ↦ ?_, fun k l heq ↦ ?_, fun k hlt ↦ ?_⟩
  · rw [(hX k l).1 hlt, hC k l (by omega), (hT k l).1 hlt, add_zero, add_zero]
  · rw [(hX k l).2 heq, hC k l (by omega), (hT k l).2 heq, zero_add]
  · rw [mul_comm q (C v), coeff_C_mul, h.2.2 k (by omega), mul_zero, add_zero, coeff_mul_X']
    split_ifs with hj
    · exact h.2.2 _ (by have := hw k hj; omega)
    · rfl

private theorem lineTop_monomial (a v : Fin n → F) (u : Fin n →₀ ℕ) (c : F) (b : ℕ) :
    LineTop (b + weight u)
      (aeval (fun j ↦ X j + C (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X))
        (monomial u (Polynomial.C c * Polynomial.X ^ b)))
      (aeval (fun j ↦ X j + C (v j)) (monomial u c)) := by
  induction u using Finsupp.induction with
  | zero =>
    rw [show weight (0 : Fin n →₀ ℕ) = 0 by simp [weight], add_zero, ← C_apply, ← C_apply,
      aeval_C, aeval_C]
    exact lineTop_C b c
  | single_add j e u _ _ ih =>
    rw [add_comm (Finsupp.single _ _)]
    clear * - ih
    induction e with
    | zero => simpa using ih
    | succ e he =>
      rw [Finsupp.single_add, ← add_assoc u, weight_add (u + _), weight_single, ← add_assoc,
        monomial_add_single (e := 1), monomial_add_single (e := 1), pow_one, pow_one,
        map_mul (aeval _), map_mul (aeval _), aeval_X, aeval_X]
      exact lineTop_mul _ he j (a j) (v j)

private theorem lineTop_sum {ι : Type*} (s : Finset ι) (d : ℕ)
    (p : ι → MvPolynomial (Fin n) (Polynomial F)) (q : ι → MvPolynomial (Fin n) F)
    (h : ∀ i ∈ s, LineTop d (p i) (q i)) :
    LineTop d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  simp only [LineTop, coeff_sum, Polynomial.finsetSum_coeff]
  exact ⟨fun k l hlt ↦ Finset.sum_eq_zero (fun i hi ↦ (h i hi).1 k l hlt),
    fun k l heq ↦ Finset.sum_congr rfl (fun i hi ↦ (h i hi).2.1 k l heq),
    fun k hlt ↦ Finset.sum_eq_zero (fun i hi ↦ (h i hi).2.2 k hlt)⟩

private theorem lineTop_lift (d : ℕ) (g : MvPolynomial (Fin n) F) (a v : Fin n → F)
    (hg : g.totalDegree ≤ d) :
    LineTop d
      (aeval (fun j ↦ X j + C (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X))
        (lift d g))
      (aeval (fun j ↦ X j + C (v j)) g) := by
  unfold lift
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum]
  apply lineTop_sum
  intro u hu
  have h : weight u ≤ d := by
    have h' := (le_totalDegree hu).trans hg
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h'
    exact h'
  have hm := lineTop_monomial a v u (g.coeff u) (d - weight u)
  rw [Nat.sub_add_cancel h] at hm
  exact hm

/-- The top coefficient after line substitution is independent of the base point. -/
theorem lift_line_top (d : ℕ) (g : MvPolynomial (Fin n) F) (a v : Fin n → F)
    (k : Fin n →₀ ℕ) (hg : g.totalDegree ≤ d) (hk : (∑ j, k j) ≤ d) :
    let p := (aeval (fun j ↦ X j + C (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X))
      (lift d g)).coeff k
    p.natDegree ≤ d - ∑ j, k j ∧
      p.coeff (d - ∑ j, k j) = (aeval (fun j ↦ X j + C (v j)) g).coeff k := by
  have h := lineTop_lift d g a v hg
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun l hl ↦ h.1 k l ?_,
    h.2.1 k _ (Nat.add_sub_of_le hk)⟩
  unfold weight
  omega

/-- If the index is too large the full univariate coefficient is zero. -/
theorem lift_line_zero (d : ℕ) (g : MvPolynomial (Fin n) F) (a v : Fin n → F)
    (k : Fin n →₀ ℕ) (hg : g.totalDegree ≤ d) (hk : d < ∑ j, k j) :
    (aeval (fun j ↦ X j + C (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X))
      (lift d g)).coeff k = 0 := by
  ext l
  exact ((lineTop_lift d g a v hg).1 k l (hk.trans_le (Nat.le_add_right _ _))).trans
    (Polynomial.coeff_zero _).symm

end

end TLMC.P00000000068
