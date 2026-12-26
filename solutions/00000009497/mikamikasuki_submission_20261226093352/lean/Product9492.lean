import Grid9492

namespace Grid9492
open MvPolynomial
variable {σ K ι : Type*} [Fintype σ] [Field K]

theorem top_product (s : Finset ι) (i : ι → σ) (b : ι → K) :
    coeff (∑ j ∈ s, Finsupp.single (i j) 1)
      (∏ j ∈ s, (X (i j) - C (b j))) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, sub_mul, coeff_sub, coeff_X_mul,
      coeff_C_mul, ih]
    let m : σ →₀ ℕ := Finsupp.single (i j) 1 + ∑ k ∈ s, Finsupp.single (i k) 1
    let P : MvPolynomial σ K := ∏ k ∈ s, (X (i k) - C (b k))
    have hm : m.degree = 1 + s.card := by simp [m, map_sum]
    have hp : P.totalDegree ≤ s.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc
        _ ≤ ∑ _k ∈ s, 1 := Finset.sum_le_sum fun _ _ => (totalDegree_sub _ _).trans (by simp)
        _ = _ := by simp
    have hz : coeff m P = 0 := by
      by_contra h
      have he := le_totalDegree (mem_support_iff.mpr h)
      rw [Finsupp.sum_fintype _ _ (by simp), ← Finsupp.degree_eq_sum, hm] at he
      omega
    rw [hz, mul_zero, sub_zero]


variable [DecidableEq K]

theorem delta_coeff (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i) :
    coeff (Finsupp.equivFunOnFinite.symm fun i => (S i).card - 1) (delta S u) = 1 := by
  classical
  let J := (Finset.univ : Finset σ).sigma (fun i => (S i).erase (u i))
  have h := top_product J (fun j => j.1) (fun j => j.2)
  dsimp [J] at h
  rw [Finset.prod_sigma, Finset.sum_sigma] at h
  convert h using 2
  · ext k
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single k]
    · simp [Finset.card_erase_of_mem, hu]
    · intro j _ hj
      simp [hj]
    · simp
  · rfl

theorem grid_bound (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i)
    (P : MvPolynomial σ K) (hp : eval u P ≠ 0)
    (hP : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → eval x P = 0) :
    ∑ i, ((S i).card - 1) ≤ P.totalDegree := by
  refine degree_bound S u hu P (delta S u) hp hP ?_ (delta_degree_le S u hu) (delta_coeff S u hu)
  intro x hx hne
  exact not_ne_iff.mp (fun h => hne ((eval_delta_ne_zero_iff_eq S u x hx).mp h))

end Grid9492
#print axioms Grid9492.grid_bound
