import Fiber9497

namespace Warning9497
open Finset MvPolynomial
variable {σ K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem isolate (power : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card K →
    Fintype.card K ^ (k - 1) ≤ k ^ (Fintype.card K - 1))
    (T : Finset (σ → K)) (ht : T.Nonempty) :
    ∃ u ∈ T, ∃ P : MvPolynomial σ K, eval u P ≠ 0 ∧
      (∀ x ∈ T, x ≠ u → eval x P = 0) ∧
      Fintype.card K ^ P.totalDegree ≤ T.card ^ (Fintype.card K - 1) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : 1 < T.card
    · obtain ⟨i,b,hb,hu,hlt,hcard⟩ := small_fiber h
      let S := T.image (fun x => x i)
      let U := T.filter fun x => x i = b
      obtain ⟨u,hu',P,hp,hzero,hsmall⟩ := ih U
        (ssubset_iff_of_subset (filter_subset _ _ ) |>.mpr (by
          by_contra! hn
          have he : T ⊆ U := fun z hz => hn z hz
          exact hlt.not_ge (card_le_card he))) hu
      obtain ⟨hd,he⟩ := slice_spec i S b hb
      obtain ⟨hut,hub⟩ := mem_filter.mp hu'
      refine ⟨u,hut,slice i S b * P,?_,?_,?_⟩
      · rw [map_mul]
        exact mul_ne_zero ((he u (mem_image_of_mem _ hut)).mpr hub) hp
      · intro x hx hne
        rw [map_mul]
        by_cases hxb : x i = b
        · rw [hzero x (mem_filter.mpr ⟨hx,hxb⟩) hne,mul_zero]
        · exact mul_eq_zero.mpr (Or.inl (not_ne_iff.mp fun hn =>
            hxb ((he x (mem_image_of_mem _ hx)).mp hn)))
      · let q := Fintype.card K
        have hq : 1 ≤ q := Fintype.card_pos
        calc
          _ ≤ q ^ ((S.card - 1) + P.totalDegree) :=
            Nat.pow_le_pow_right hq ((totalDegree_mul _ _).trans (Nat.add_le_add_right hd _))
          _ = q ^ (S.card - 1) * q ^ P.totalDegree := pow_add _ _ _
          _ ≤ S.card ^ (q-1) * U.card ^ (q-1) :=
            Nat.mul_le_mul (power _ (card_pos.mpr ⟨b,hb⟩) (card_le_univ S)) hsmall
          _ = (S.card * U.card) ^ (q-1) := (mul_pow _ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_left hcard _
    · obtain ⟨u,hu⟩ := ht
      have hc : T.card = 1 := by have := card_pos.mpr (show T.Nonempty from ⟨u,hu⟩); omega
      refine ⟨u,hu,1,by simp,?_,by simp [hc]⟩
      intro x hx hne
      exact (h (one_lt_card.mpr ⟨x,hx,u,hu,hne⟩)).elim

end Warning9497
