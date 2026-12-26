import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Perfect
open MeasureTheory

namespace Brown2390

/-- A compact positive-measure subset of the real line contains a compact
perfect subset of positive measure. Take the Cantor-Bendixson perfect part;
the removed countable part has Lebesgue measure zero. -/
theorem exists_compact_perfect_pos_volume {A : Set ℝ}
    (hA : IsCompact A) (hpos : 0 < volume A) :
    ∃ K : Set ℝ, IsCompact K ∧ Perfect K ∧ K ⊆ A ∧ 0 < volume K := by
  obtain ⟨V, D, hVcount, hDperfect, hdecomp⟩ :=
    exists_countable_union_perfect_of_isClosed hA.isClosed
  have hVzero : volume V = 0 := hVcount.measure_zero volume
  have hDA : D ⊆ A := by
    rw [hdecomp]
    exact Set.subset_union_right
  have hDcompact : IsCompact D := hA.of_isClosed_subset hDperfect.closed hDA
  have hmeasure : volume A ≤ volume D := by
    rw [hdecomp]
    calc
      volume (V ∪ D) ≤ volume V + volume D := measure_union_le _ _
      _ = volume D := by simp [hVzero]
  exact ⟨D, hDcompact, hDperfect, hDA, hpos.trans_le hmeasure⟩

end Brown2390
