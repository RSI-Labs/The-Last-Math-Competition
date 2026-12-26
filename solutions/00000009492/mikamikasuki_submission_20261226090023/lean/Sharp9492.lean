import Product9492
import Covers9492
import Tight9492

namespace Grid9492
open MvPolynomial
variable {σ K ι : Type*} [Fintype σ] [Field K] [DecidableEq K]

theorem sharp_degree (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i) :
    (delta S u).totalDegree = ∑ i, ((S i).card - 1) := by
  apply le_antisymm (delta_degree_le S u hu)
  apply grid_bound S u hu
  · exact (eval_delta_ne_zero_iff_eq S u u hu).mpr rfl
  · intro x hx hne
    exact not_ne_iff.mp fun h => hne ((eval_delta_ne_zero_iff_eq S u x hx).mp h)

theorem sharp_cover_bound (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i)
    (J : Finset ι) (L : ι → MvPolynomial σ K)
    (avoid : ∀ j ∈ J, eval u (L j) ≠ 0)
    (cover : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u → ∃ j ∈ J, eval x (L j) = 0) :
    ∑ i, ((S i).card - 1) ≤ ∑ j ∈ J, (L j).totalDegree :=
  cover_cost S u (grid_bound S u hu) J L avoid cover

theorem affine_cover_bound (S : σ → Finset K) (u : σ → K) (hu : ∀ i, u i ∈ S i)
    (J : Finset ι) (a : ι → σ → K) (b : ι → K)
    (avoid : ∀ j ∈ J, b j + ∑ i, a j i * u i ≠ 0)
    (cover : ∀ x : σ → K, (∀ i, x i ∈ S i) → x ≠ u →
      ∃ j ∈ J, b j + ∑ i, a j i * x i = 0) :
    ∑ i, ((S i).card - 1) ≤ J.card := by
  let L : ι → MvPolynomial σ K := fun j => C (b j) + ∑ i, C (a j i) * X i
  refine le_trans (sharp_cover_bound S u hu J L ?_ ?_) ?_
  · simpa [L] using avoid
  · simpa [L] using cover
  · exact (Finset.sum_le_sum (s := J) (fun j _ => affine_degree (a j) (b j))).trans (by simp)

end Grid9492
#print axioms Grid9492.sharp_degree
#print axioms Grid9492.affine_cover_bound
#print axioms Grid9492.sharp_cover_bound
#print axioms Grid9492.card_coordIndex
#print axioms Grid9492.coordCover_iff_ne_target
#print axioms Grid9492.separator_cost
