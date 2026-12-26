import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

open MeasureTheory
open scoped MeasureTheory NNReal ENNReal

namespace Fractal2390

 def strip (A : Set ℝ) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ A ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

def coordSet (A : Set ℝ) (i : Fin 2) : Set ℝ :=
  if i = 0 then A else Set.Icc (0 : ℝ) 1

theorem strip_eq_pi (A : Set ℝ) : strip A = Set.pi Set.univ (coordSet A) := by
  ext x
  simp [strip, coordSet, Set.mem_pi, Fin.forall_fin_two]

theorem strip_compact (A : Set ℝ) (hA : IsCompact A) : IsCompact (strip A) := by
  rw [strip_eq_pi]
  apply isCompact_univ_pi
  intro i
  by_cases hi : i = 0
  · simpa [coordSet, hi] using hA
  · simpa [coordSet, hi] using isCompact_Icc

theorem strip_volume_pos (A : Set ℝ) (hV : 0 < volume A) :
    0 < volume (strip A) := by
  rw [strip_eq_pi, volume_pi_pi]
  simp only [Fin.prod_univ_two]
  have hI : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp
  simpa [coordSet, hI] using hV

theorem strip_empty_interior (A : Set ℝ) (hI : interior A = ∅) :
    interior (strip A) = ∅ := by
  rw [strip_eq_pi, interior_pi_set Set.finite_univ]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h0 : x 0 ∈ interior A := by
    simpa [coordSet] using hx 0
  rw [hI] at h0
  exact h0

end Fractal2390
