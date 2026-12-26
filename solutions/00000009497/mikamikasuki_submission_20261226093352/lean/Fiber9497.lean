import Product9492

namespace Warning9497
open Finset MvPolynomial
variable {σ K : Type*} [Field K] [DecidableEq K]

omit [Field K] in
theorem small_fiber {T : Finset (σ → K)} (ht : 1 < T.card) :
    ∃ i : σ, ∃ b ∈ T.image (fun x => x i),
      let U := T.filter fun x => x i = b
      let S := T.image fun x => x i
      U.Nonempty ∧ U.card < T.card ∧ S.card * U.card ≤ T.card := by
  classical
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp ht
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let S := T.image (fun z => z i)
  let U := fun b => T.filter fun z => z i = b
  have hs : 1 < S.card := Finset.one_lt_card.mpr
    ⟨x i,mem_image_of_mem _ hx,y i,mem_image_of_mem _ hy,hi⟩
  obtain ⟨b,hb,hmin⟩ := S.exists_min_image (fun c => (U c).card)
    ⟨x i,mem_image_of_mem _ hx⟩
  have hu : (U b).Nonempty := by
    obtain ⟨z,hz,he⟩ := mem_image.mp hb
    exact ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
  have hc : S.card * (U b).card ≤ T.card := by
    calc
      _ = ∑ _c ∈ S, (U b).card := by simp
      _ ≤ ∑ c ∈ S, (U c).card := sum_le_sum hmin
      _ = T.card := by
        exact (card_eq_sum_card_fiberwise (f := fun z => z i)
          (s := T) (t := S) (fun z hz => mem_image_of_mem _ hz)).symm
  exact ⟨i,b,hb,hu,lt_of_lt_of_le (by
    simpa using Nat.mul_lt_mul_of_pos_right hs (card_pos.mpr hu)) hc,hc⟩

noncomputable def slice (i : σ) (S : Finset K) (b : K) : MvPolynomial σ K :=
  ∏ c ∈ S.erase b, (X i - C c)

theorem slice_spec (i : σ) (S : Finset K) (b : K) (hb : b ∈ S) :
    (slice i S b).totalDegree ≤ S.card - 1 ∧
    ∀ x : σ → K, x i ∈ S → (eval x (slice i S b) ≠ 0 ↔ x i = b) := by
  constructor
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _c ∈ S.erase b, 1 := sum_le_sum fun _ _ => (totalDegree_sub _ _).trans (by simp)
      _ = _ := by simp [card_erase_of_mem hb]
  · intro x hx
    simp only [slice,map_prod,eval_sub,eval_X,eval_C,prod_ne_zero_iff]
    constructor
    · intro h
      by_contra hne
      exact h _ (mem_erase.mpr ⟨hne,hx⟩) (sub_self _)
    · intro he c hc
      rw [he]
      exact sub_ne_zero.mpr (mem_erase.mp hc).1.symm

end Warning9497
