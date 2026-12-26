import Delta9492

namespace Grid9492
open MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K] [DecidableEq K]

theorem degree_bound (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i)
    (P D : MvPolynomial σ K) (hp : eval u P ≠ 0)
    (hP : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → eval x P = 0)
    (hD : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → eval x D = 0)
    (hd : D.totalDegree ≤ ∑ i, ((S i).card - 1))
    (hc : coeff (Finsupp.equivFunOnFinite.symm fun i => (S i).card - 1) D = 1) :
    ∑ i, ((S i).card - 1) ≤ P.totalDegree := by
  let t : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (S i).card - 1
  have ht : t.degree = ∑ i, ((S i).card - 1) := by rw [Finsupp.degree_eq_sum]; rfl
  have low (Q : MvPolynomial σ K) (hq : coeff t Q ≠ 0) : t.degree ≤ Q.totalDegree := by
    have h := le_totalDegree (mem_support_iff.mpr hq)
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    rwa [Finsupp.degree_eq_sum]
  by_contra! h
  have hz : coeff t P = 0 := by
    by_contra hn
    exact h.not_ge (ht ▸ low P hn : (∑ i, ((S i).card - 1)) ≤ P.totalDegree)
  let Q := C (eval u D) * P - C (eval u P) * D
  have hn : coeff t Q ≠ 0 := by
    change coeff t D = 1 at hc
    simp [Q, coeff_sub, coeff_C_mul, hz, hc, hp]
  have he : Q.totalDegree = t.degree := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))) (low Q hn)
    · simpa only [totalDegree_C, zero_add, ht] using h.le
    · simpa only [totalDegree_C, zero_add, ht] using hd
  have hs (i : σ) : t i < (S i).card := by
    change (S i).card - 1 < (S i).card
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨_,hu i⟩) (by decide)
  obtain ⟨x,hx,hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q t hn he S hs
  apply hne
  by_cases e : x = u
  · subst x; simp [Q, mul_comm]
  · simp [Q, hP x hx e, hD x hx e]


theorem delta_degree_le (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i) :
    (delta S u).totalDegree ≤ ∑ i, ((S i).card - 1) := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ (S i).erase (u i), 1 := by
      refine Finset.sum_le_sum fun b _ => (totalDegree_sub _ _).trans ?_
      simp
    _ = _ := by simp [Finset.card_erase_of_mem (hu i)]

end Grid9492
