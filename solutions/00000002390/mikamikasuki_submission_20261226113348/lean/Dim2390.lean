import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

open MeasureTheory
open scoped MeasureTheory ENNReal NNReal
open MeasureTheory.Measure

namespace Dim2390

abbrev Plane := Fin 2 → ℝ

theorem positive_volume_dimH (S : Set Plane) (hS : 0 < volume S) :
    dimH S = 2 := by
  have hEq : (μH[(↑(2 : ℝ≥0) : ℝ)] : Measure Plane) = volume := by
    simpa [Plane] using (hausdorffMeasure_pi_real (ι := Fin 2))
  have hμ : μH[(↑(2 : ℝ≥0) : ℝ)] S ≠ 0 := by
    rw [hEq]
    exact ne_of_gt hS
  have hlow : (2 : ℝ≥0∞) ≤ dimH S :=
    le_dimH_of_hausdorffMeasure_ne_zero hμ
  have hup : dimH S ≤ 2 := by
    calc
      dimH S ≤ dimH (Set.univ : Set Plane) := dimH_mono (Set.subset_univ S)
      _ = 2 := by
        rw [Real.dimH_univ_eq_finrank]
        simp [Plane]
  exact le_antisymm hup hlow

theorem real_image_dimH_le_one (S : Set Plane) (f : Plane → ℝ) :
    dimH (f '' S) ≤ 1 := by
  calc
    dimH (f '' S) ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
    _ = 1 := by
      rw [Real.dimH_univ_eq_finrank]
      simp

end Dim2390
