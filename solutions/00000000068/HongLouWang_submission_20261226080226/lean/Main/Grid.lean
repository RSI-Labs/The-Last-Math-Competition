import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace TLMC.P00000000068

open MvPolynomial

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- The total weight of a grid multiindex. -/
def gridWeight (i : Fin n → ℕ) : ℕ := ∑ j, i j

/-- The grid polynomial with quotient exponents `i` and remainder exponents `β`. -/
noncomputable def gridBasis (i : Fin n → ℕ) (β : Fin n → Fin (Fintype.card F)) :
    MvPolynomial (Fin n) F :=
  (∏ j, (X j ^ Fintype.card F - X j) ^ i j) * ∏ j, X j ^ (β j : ℕ)

/-- Taylor translation by a grid point. -/
noncomputable def gridShift (v : Fin n → F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun j ↦ X j + C (v j))

private theorem gridShift_X_pow_sub_X (v : Fin n → F) (j : Fin n) :
    gridShift v (X j ^ Fintype.card F - X j) = X j ^ Fintype.card F - X j := by
  have hadd := (FiniteField.frobeniusAlgHom F (MvPolynomial (Fin n) F)).map_add
    (X j) (C (v j))
  change (X j + C (v j)) ^ Fintype.card F =
    X j ^ Fintype.card F + C (v j) ^ Fintype.card F at hadd
  rw [map_sub, map_pow]
  simp [gridShift, hadd, ← (C : F →+* MvPolynomial (Fin n) F).map_pow, FiniteField.pow_card]

omit [Fintype F] in
private theorem grid_prod_X (i : Fin n → ℕ) :
    (∏ j, X j ^ i j : MvPolynomial (Fin n) F) = monomial (Finsupp.equivFunOnFinite.symm i) 1 := by
  have hi : Finsupp.indicator Finset.univ (fun j _ ↦ i j) = Finsupp.equivFunOnFinite.symm i := by
    ext j
    simp [Finsupp.indicator_apply]
  rw [prod_X_pow, hi]

private noncomputable def gridResidual (v : Fin n → F) (i : Fin n → ℕ)
    (β : Fin n → Fin (Fintype.card F)) : MvPolynomial (Fin n) F :=
  (∏ j, (X j ^ (Fintype.card F - 1) - 1) ^ i j) * ∏ j, (X j + C (v j)) ^ (β j : ℕ)

private theorem gridShift_basis (v : Fin n → F) (i : Fin n → ℕ)
    (β : Fin n → Fin (Fintype.card F)) :
    gridShift v (gridBasis i β) =
      monomial (Finsupp.equivFunOnFinite.symm i) 1 * gridResidual v i β := by
  have hq : Fintype.card F - 1 + 1 = Fintype.card F := by
    exact Nat.sub_add_cancel Fintype.card_pos
  have hfac (j : Fin n) :
      (X j ^ Fintype.card F - X j : MvPolynomial (Fin n) F) =
        X j * (X j ^ (Fintype.card F - 1) - 1) := by
    conv_lhs => rw [← hq, pow_succ']
    rw [mul_sub, mul_one]
  simp only [gridBasis, gridResidual, map_mul, map_prod, map_pow, gridShift_X_pow_sub_X]
  conv_lhs => enter [2, 2, j]; rw [gridShift, aeval_X]
  simp_rw [hfac, mul_pow, Finset.prod_mul_distrib, grid_prod_X, mul_assoc]

private theorem gridResidual_constant (v : Fin n → F) (i : Fin n → ℕ)
    (β : Fin n → Fin (Fintype.card F)) :
    constantCoeff (gridResidual v i β) = (-1 : F) ^ gridWeight i * ∏ j, v j ^ (β j : ℕ) := by
  have hq : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  simp [gridResidual, gridWeight, map_prod, hq, ← Finset.prod_pow_eq_pow_sum]

private theorem grid_coeff_basis_self (v : Fin n → F) (i : Fin n → ℕ)
    (β : Fin n → Fin (Fintype.card F)) :
    (gridShift v (gridBasis i β)).coeff (Finsupp.equivFunOnFinite.symm i) =
      (-1 : F) ^ gridWeight i * ∏ j, v j ^ (β j : ℕ) := by
  rw [gridShift_basis, coeff_monomial_mul']
  simp [← constantCoeff_eq, gridResidual_constant]

private theorem grid_coeff_basis_of_not_le (v : Fin n → F) (i k : Fin n → ℕ)
    (β : Fin n → Fin (Fintype.card F)) (hik : ¬ i ≤ k) :
    (gridShift v (gridBasis i β)).coeff (Finsupp.equivFunOnFinite.symm k) = 0 := by
  rw [gridShift_basis, coeff_monomial_mul']
  exact ite_eq_right (show ¬ Finsupp.equivFunOnFinite.symm i ≤ Finsupp.equivFunOnFinite.symm k from hik)

private theorem grid_bounded_eval (c : (Fin n → Fin (Fintype.card F)) → F)
    (hc : ∀ v : Fin n → F, ∑ β, c β * ∏ j, v j ^ (β j : ℕ) = 0) :
    ∀ β, c β = 0 := by
  classical
  let d (β : Fin n → Fin (Fintype.card F)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j ↦ (β j : ℕ))
  have hd : Function.Injective d := by
    intro β β' h
    funext j
    exact Fin.ext (DFunLike.congr_fun h j)
  let P : MvPolynomial (Fin n) F := ∑ β, monomial (d β) (c β)
  have hP : P = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ Finset.univ)
    · intro j
      simp only [Finset.card_univ]
      have hPdeg : P ∈ restrictDegree (Fin n) F (Fintype.card F - 1) := by
        refine Submodule.sum_mem _ fun β _ ↦ (mem_restrictDegree _ _ _).mpr ?_
        intro k hk l
        have hk' : k = d β := Finset.mem_singleton.mp (support_monomial_subset hk)
        subst k
        exact Nat.le_sub_one_of_lt (β l).isLt
      have hj : P.degreeOf j ≤ Fintype.card F - 1 :=
        degreeOf_le_iff.mpr fun k hk ↦ (mem_restrictDegree _ _ _).mp hPdeg k hk j
      exact lt_of_le_of_lt hj (Nat.sub_lt Fintype.card_pos (by decide))
    · intro v _
      have he (β : Fin n → Fin (Fintype.card F)) :
          eval v (monomial (d β) (c β)) = c β * ∏ j, v j ^ (β j : ℕ) := by
        have hm : monomial (d β) (c β) = C (c β) * ∏ j, X j ^ (β j : ℕ) := by
          rw [grid_prod_X, C_mul_monomial, mul_one]
        rw [hm]
        simp [map_prod]
      simpa only [P, map_sum, he] using hc v
  intro β
  have hcβ := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff (d β)) hP
  simpa [P, coeff_sum, coeff_monomial, hd.eq_iff] using hcβ

private theorem gridWeight_le {i k : Fin n → ℕ} (hik : i ≤ k) : gridWeight i ≤ gridWeight k := by
  simp only [gridWeight]
  exact Finset.sum_le_sum fun j _ ↦ hik j

private theorem gridWeight_eq_of_le_eq {i k : Fin n → ℕ} (hik : i ≤ k)
    (hw : gridWeight i = gridWeight k) : i = k := by
  funext j
  have hle := hik j
  by_contra hne
  have hlt : i j < k j := lt_of_le_of_ne hle hne
  have hsum : gridWeight i < gridWeight k := by
    unfold gridWeight
    apply Finset.sum_lt_sum
    · intro l _
      exact hik l
    · exact ⟨j, Finset.mem_univ _, hlt⟩
  omega

/-- Vanishing of all Taylor coefficients of order below `h` on every translation
forces every coefficient in the finite grid family to vanish. -/
theorem grid_detect (h : ℕ) (s : Finset (Fin n → ℕ))
    (hs : ∀ i ∈ s, gridWeight i < h)
    (c : (Fin n → ℕ) → (Fin n → Fin (Fintype.card F)) → F)
    (hz : ∀ (v : Fin n → F) (k : Fin n → ℕ), gridWeight k < h →
      (gridShift v (∑ i ∈ s, ∑ β, C (c i β) * gridBasis i β)).coeff
        (Finsupp.equivFunOnFinite.symm k) = 0) :
    ∀ i ∈ s, ∀ β, c i β = 0 := by
  classical
  by_contra! hex
  let t := s.filter fun i ↦ ∃ β, c i β ≠ 0
  have ht : t.Nonempty := by
    obtain ⟨i, hi, β, hb⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, β, hb⟩⟩
  obtain ⟨k, hk, hmin⟩ := t.exists_min_image gridWeight ht
  obtain ⟨hks, β, hb⟩ := Finset.mem_filter.mp hk
  apply hb
  refine grid_bounded_eval (c k) ?_ β
  intro v
  have hjet := hz v k (hs k hks)
  have hC (x : F) : gridShift v (C x) = C x := by simp [gridShift]
  simp only [map_sum, map_mul, hC, coeff_sum, coeff_C_mul] at hjet
  rw [Finset.sum_eq_single_of_mem k hks] at hjet
  · simp only [grid_coeff_basis_self, mul_left_comm (c k _) ((-1 : F) ^ gridWeight k),
      ← Finset.mul_sum] at hjet
    exact (mul_eq_zero.mp hjet).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro γ _
    by_cases hc : c i γ = 0
    · exact mul_eq_zero_of_left hc _
    have hki := hmin i (Finset.mem_filter.mpr ⟨hi, γ, hc⟩)
    have hnot : ¬ i ≤ k := fun hik ↦
      hne (gridWeight_eq_of_le_eq hik (le_antisymm (gridWeight_le hik) hki))
    rw [grid_coeff_basis_of_not_le v i k γ hnot, mul_zero]

end TLMC.P00000000068
