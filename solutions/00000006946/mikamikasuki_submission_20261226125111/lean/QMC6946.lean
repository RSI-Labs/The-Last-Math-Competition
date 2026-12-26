import Star6946
import Cover6946
namespace QMC6946
open Cover6946

noncomputable def D (p : Square) := starDiscrepancy p.1.1 p.1.2

theorem disproof :
    ¬ ∃ p : Square, (∀ q : Square, coverSq p ≤ coverSq q) ∧
                     (∀ q : Square, D p ≤ D q) := by
  rintro ⟨p, hp, hd⟩
  specialize hd ⟨(3/5,3/5), by norm_num⟩
  unfold D at hd
  rw [unique_minimizer p hp] at hd
  change starDiscrepancy (1/2) (1/2) ≤ starDiscrepancy (3/5) (3/5) at hd
  linarith [starDiscrepancy_half_half_ge, starDiscrepancy_three_fifths_le]

#print axioms disproof
#print axioms Cover6946.coverSq_midpoint
#print axioms Cover6946.coverSq_lower_bound
end QMC6946
