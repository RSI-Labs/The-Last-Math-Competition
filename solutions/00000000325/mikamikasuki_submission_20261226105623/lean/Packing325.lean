import Volume325
import Upper325
import Residual325
namespace Packing325

theorem full_dimension (τ : ℝ) : packingDim (W τ) = 1 :=
  full_of_residual (residual_W τ) interval_cover boxBound_Icc

theorem disproof : ¬ ∀ τ : ℝ, 0 < τ → packingDim (W τ) = 2 / (1 + τ) := by
  intro h
  have h2 := h 2 (by norm_num)
  rw [full_dimension] at h2
  norm_num at h2

end Packing325
#print axioms Packing325.full_dimension
#print axioms Packing325.disproof
