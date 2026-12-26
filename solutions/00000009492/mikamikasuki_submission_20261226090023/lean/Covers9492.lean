import Grid9492

namespace Grid9492
open MvPolynomial
variable {σ K ι : Type*} [Fintype σ] [Field K]

/-- Turning a cover by zero loci into a polynomial preserves the degree budget. -/
theorem cover_cost (S : σ → Finset K) (u : σ → K)
    (B : ∀ P : MvPolynomial σ K, eval u P ≠ 0 →
      (∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → eval x P = 0) →
      ∑ i, ((S i).card - 1) ≤ P.totalDegree)
    (J : Finset ι) (L : ι → MvPolynomial σ K)
    (avoid : ∀ j ∈ J, eval u (L j) ≠ 0)
    (cover : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → ∃ j ∈ J, eval x (L j) = 0) :
    ∑ i, ((S i).card - 1) ≤ ∑ j ∈ J, (L j).totalDegree := by
  refine le_trans (B (∏ j ∈ J, L j) ?_ ?_) (totalDegree_finsetProd J L)
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr avoid
  · intro x hx hne
    obtain ⟨j,hj,he⟩ := cover x hx hne
    rw [map_prod]
    exact Finset.prod_eq_zero hj he


/-- A separator need only vanish on the other uncovered points. -/
theorem separator_cost (S : σ → Finset K) (u : σ → K)
    (B : ∀ P : MvPolynomial σ K, eval u P ≠ 0 →
      (∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → eval x P = 0) →
      ∑ i, ((S i).card - 1) ≤ P.totalDegree)
    (J : Finset ι) (L : ι → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (hu : eval u Q ≠ 0) (avoid : ∀ j ∈ J, eval u (L j) ≠ 0)
    (sep : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u →
      (∀ j ∈ J, eval x (L j) ≠ 0) → eval x Q = 0) :
    ∑ i, ((S i).card - 1) ≤ Q.totalDegree + ∑ j ∈ J, (L j).totalDegree := by
  refine le_trans (B (Q * ∏ j ∈ J, L j) ?_ ?_)
    ((totalDegree_mul _ _).trans (Nat.add_le_add_left (totalDegree_finsetProd J L) _))
  · rw [map_mul, map_prod]; exact mul_ne_zero hu (Finset.prod_ne_zero_iff.mpr avoid)
  · intro x hx hne
    rw [map_mul, map_prod]
    by_cases h : ∏ j ∈ J, eval x (L j) = 0
    · rw [h, mul_zero]
    · rw [sep x hx hne (Finset.prod_ne_zero_iff.mp h), zero_mul]

theorem affine_degree (a : σ → K) (b : K) :
    (C b + ∑ i, C (a i) * X i : MvPolynomial σ K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

end Grid9492
