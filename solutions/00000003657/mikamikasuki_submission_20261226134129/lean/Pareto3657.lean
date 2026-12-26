import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MeasureTheory Set
namespace Tail3657
noncomputable section
def density (x : ℝ) := 3 * x ^ (-4 : ℝ)

lemma moment (k : ℝ) (hk : k < 3) (c : ℝ) (hc : 0 < c) :
    (∫ x in Ioi c, x ^ k * density x) = 3 * (-c ^ (k - 3) / (k - 3)) := by
  calc
    _ = ∫ x in Ioi c, 3 * x ^ (k + (-4 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [Real.rpow_add (hc.trans hx)]
      unfold density
      ring
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc,
        show k + (-4 : ℝ) + 1 = k - 3 by ring]

theorem tail (c : ℝ) (hc : 1 ≤ c) :
    (∫ x in Ioi c, density x) = c ^ (-3 : ℝ) := by
  have h := moment 0 (by norm_num) c (by linarith)
  simp only [Real.rpow_zero, one_mul, zero_sub] at h
  rw [h]
  ring

theorem stats :
    (∫ x in Ioi (1:ℝ), density x) = 1 ∧
    (∫ x in Ioi (1:ℝ), x * density x) = 3/2 ∧
    (∫ x in Ioi (1:ℝ), x^2 * density x) = 3 := by
  have h := moment 1 (by norm_num) 1 one_pos
  have g := moment 2 (by norm_num) 1 one_pos
  simp only [Real.rpow_one] at h
  simp only [Real.rpow_two] at g
  rw [tail 1 le_rfl, h, g]
  norm_num
#print axioms stats
#print axioms tail
end
end Tail3657
