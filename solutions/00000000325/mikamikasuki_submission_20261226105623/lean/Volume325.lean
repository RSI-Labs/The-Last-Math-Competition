import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace Packing325

theorem interval_cover {a b r : ℝ} (hr : 0 < r) (F : Finset ℝ)
    (h : Set.Icc a b ⊆ ⋃ x ∈ F, Set.Icc (x-r) (x+r)) :
    b-a ≤ (F.card : ℝ) * (2*r) := by
  by_cases hab : b ≤ a
  · have hba : b - a ≤ 0 := sub_nonpos.mpr hab
    have hrhs : 0 ≤ (F.card : ℝ) * (2*r) := by positivity
    linarith
  have hab : a ≤ b := le_of_not_ge hab
  have hmeasure : volume (Set.Icc a b) ≤ volume (⋃ x ∈ F, Set.Icc (x-r) (x+r)) :=
    measure_mono h
  have hcover : volume (⋃ x ∈ F, Set.Icc (x-r) (x+r)) ≤
      ∑ x ∈ F, volume (Set.Icc (x-r) (x+r)) :=
    measure_biUnion_finset_le F (fun x => Set.Icc (x-r) (x+r))
  have hsum : (∑ x ∈ F, volume (Set.Icc (x-r) (x+r))) =
      ENNReal.ofReal ((F.card : ℝ) * (2*r)) := by
    calc
      _ = ∑ x ∈ F, ENNReal.ofReal (2*r) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Real.volume_Icc]
        congr 1
        ring
      _ = ENNReal.ofReal (∑ x ∈ F, 2*r) := by
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro x hx
        positivity
      _ = ENNReal.ofReal ((F.card : ℝ) * (2*r)) := by
        congr 1
        simp [mul_comm]
  rw [Real.volume_Icc] at hmeasure
  rw [hsum] at hcover
  have hnonneg : 0 ≤ (F.card : ℝ) * (2*r) := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp (hmeasure.trans hcover)

end Packing325
