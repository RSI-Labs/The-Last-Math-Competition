import Coordinates82
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.MetricSpace.ProperSpace

open scoped UpperHalfPlane
namespace Length82

/-- The Lorentz-height sublevel set is compact in the hyperbolic metric. -/
theorem compact_low : IsCompact {w : ℍ | Z w ≤ 2} := by
  let R : ℝ := Real.arcosh 2
  have hR : 0 ≤ R := by
    dsimp [R]
    exact Real.arcosh_nonneg (by norm_num)
  have hdist (w : ℍ) : Real.cosh (dist UpperHalfPlane.I w) = Z w := by
    have h := lorentz_distance UpperHalfPlane.I w
    have hiX : X UpperHalfPlane.I = 0 := by simp [X, UpperHalfPlane.I]
    have hiY : Y UpperHalfPlane.I = 0 := by simp [Y, UpperHalfPlane.I]
    have hiZ : Z UpperHalfPlane.I = 1 := by simp [Z, UpperHalfPlane.I]
    rw [hiX, hiY, hiZ] at h
    linarith
  have hsub : {w : ℍ | Z w ≤ 2} ⊆ Metric.closedBall UpperHalfPlane.I R := by
    intro w hw
    rw [Metric.mem_closedBall]
    have hc := hdist w
    have hcosh : Real.cosh (dist UpperHalfPlane.I w) ≤ Real.cosh R := by
      rw [Real.cosh_arcosh (by norm_num : (1:ℝ) ≤ 2)]
      rw [hc]
      exact hw
    have habs := (Real.cosh_le_cosh).mp hcosh
    have hdnonneg : 0 ≤ dist UpperHalfPlane.I w := dist_nonneg
    rw [abs_of_nonneg hdnonneg, abs_of_nonneg hR] at habs
    simpa [dist_comm] using habs
  have hclosed : IsClosed {w : ℍ | Z w ≤ 2} := by
    apply isClosed_le
    · have hden : ∀ w : ℍ, 2 * w.im ≠ 0 := fun w => ne_of_gt (mul_pos (by norm_num) w.im_pos)
      unfold Z
      fun_prop (disch := aesop)
    · exact continuous_const
  exact (isCompact_closedBall UpperHalfPlane.I R).of_isClosed_subset hclosed hsub

end Length82
