import Support9497
import Indicator9497
import Power9497

namespace Warning9497
open Finset MvPolynomial
variable {σ τ K : Type*} [Fintype σ] [Fintype τ] [Field K] [Fintype K]
  [DecidableEq K] [DecidableEq σ]

noncomputable def solutions (f : τ → MvPolynomial σ K) : Finset (σ → K) :=
  univ.filter (fun x => ∀ j, eval x (f j) = 0)

theorem warning_second (f : τ → MvPolynomial σ K)
    (h : ∃ x : σ → K, ∀ j, eval x (f j) = 0) :
    Fintype.card K ^ (Fintype.card σ - ∑ j, (f j).totalDegree) ≤ (solutions f).card := by
  obtain ⟨x,hx⟩ := h
  refine support_bound (power_bound _) _ ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    (indicator f) ?_ _ (totalDegree_indicator_le f)
  intro y
  simp [eval_indicator_ne_zero_iff]

theorem warning_binomial (f : τ → MvPolynomial σ K)
    (h : ∃ x : σ → K, ∀ j, eval x (f j) = 0) :
    let m := Fintype.card σ - ∑ j, (f j).totalDegree
    ∑ k ∈ range (m + 1), (Fintype.card K - 1)^k * Nat.choose m k ≤ (solutions f).card := by
  dsimp only
  rw [binomial_count _ _ Fintype.card_pos]
  exact warning_second f h

end Warning9497
#print axioms Warning9497.warning_second
#print axioms Warning9497.warning_binomial
