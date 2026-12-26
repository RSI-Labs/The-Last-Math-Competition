import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Tail3657
/-- Variance scaling for the sum of two iid copies forces index two. -/
theorem forced_index (v α : ℝ) (hv : 0 < v)
    (h : ((2 : ℝ) ^ (1 / α)) ^ 2 * v = 2 * v) : α = 2 := by
  have he := mul_right_cancel₀ hv.ne' h
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at he
  have hpow : (1 / α) * (2 : ℕ) = (1:ℝ) := by
    apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 2)).injective
    simpa using he
  push_cast at hpow
  have ha : α ≠ 0 := by intro ha; simp [ha] at hpow
  field_simp at hpow
  linarith
#print axioms forced_index
end Tail3657
