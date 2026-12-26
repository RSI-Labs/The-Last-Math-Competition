import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

open MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace Survivor2390

abbrev C := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Rational points in the unit additive circle. -/
def ratPoint (q : ℚ) : C := (q : ℝ)

def ratPoints : Set C := Set.range ratPoint

theorem dense_ratPoints : Dense ratPoints := by
  have hπ : DenseRange (fun x : ℝ => (x : C)) :=
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))).denseRange
  have h := hπ.comp Rat.denseRange_cast (AddCircle.continuous_mk' (1 : ℝ))
  change Dense (Set.range ratPoint)
  exact h

theorem exists_dense_open_small : ∃ U : Set C, IsOpen U ∧ Dense U ∧ volume U < (1 / 4 : ℝ≥0∞) := by
  have hcount : ratPoints.Countable := Set.countable_range ratPoint
  have : NullSingletonClass (volume : Measure C) := by
    constructor
    intro x
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    norm_num
  have hnull : volume ratPoints = 0 := hcount.measure_zero volume
  obtain ⟨U, hsub, hopen, hμ⟩ :=
    Set.exists_isOpen_lt_of_lt ratPoints (1 / 4 : ℝ≥0∞) (by rw [hnull]; norm_num)
  exact ⟨U, hopen, dense_ratPoints.mono hsub, hμ⟩

/-- The two expanding circle maps. -/
def double (x : C) : C := 2 • x
def triple (x : C) : C := 3 • x

def survivor (U : Set C) : Set C := (double ⁻¹' U ∪ triple ⁻¹' U)ᶜ

theorem double_measurePreserving : MeasurePreserving double volume volume := by
  change MeasurePreserving (fun x : C => 2 • x) volume volume
  exact (AddCircle.ergodic_nsmul (T := (1 : ℝ)) (n := 2) (by norm_num)).toMeasurePreserving

theorem triple_measurePreserving : MeasurePreserving triple volume volume := by
  change MeasurePreserving (fun x : C => 3 • x) volume volume
  exact (AddCircle.ergodic_nsmul (T := (1 : ℝ)) (n := 3) (by norm_num)).toMeasurePreserving

theorem survivor_closed {U : Set C} (hU : IsOpen U) : IsClosed (survivor U) := by
  rw [survivor, compl_union]
  apply IsClosed.inter
  · exact (hU.preimage (by change Continuous (fun x : C => 2 • x); exact continuous_nsmul 2)).isClosed_compl
  · exact (hU.preimage (by change Continuous (fun x : C => 3 • x); exact continuous_nsmul 3)).isClosed_compl

theorem survivor_measure_gt_half {U : Set C} (hU : IsOpen U)
    (hμ : volume U < (1 / 4 : ℝ≥0∞)) :
    (1 / 2 : ℝ≥0∞) < volume (survivor U) := by
  have hbad_meas : MeasurableSet (double ⁻¹' U ∪ triple ⁻¹' U) :=
    (hU.preimage (by change Continuous (fun x : C => 2 • x); exact continuous_nsmul 2)).measurableSet.union
      (hU.preimage (by change Continuous (fun x : C => 3 • x); exact continuous_nsmul 3)).measurableSet
  have hpre2 : volume (double ⁻¹' U) = volume U :=
    double_measurePreserving.measure_preimage hU.measurableSet.nullMeasurableSet
  have hpre3 : volume (triple ⁻¹' U) = volume U :=
    triple_measurePreserving.measure_preimage hU.measurableSet.nullMeasurableSet
  have hbad : volume (double ⁻¹' U ∪ triple ⁻¹' U) < (1 / 2 : ℝ≥0∞) := by
    calc
      volume (double ⁻¹' U ∪ triple ⁻¹' U) ≤ volume (double ⁻¹' U) + volume (triple ⁻¹' U) :=
        measure_union_le _ _
      _ = volume U + volume U := by rw [hpre2, hpre3]
      _ < (1 / 2 : ℝ≥0∞) := by
        calc
          volume U + volume U < (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := ENNReal.add_lt_add hμ hμ
          _ = (1 / 2 : ℝ≥0∞) := by
            apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
            rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
            norm_num
  have htotal : volume (Set.univ : Set C) = 1 := by simp [AddCircle.measure_univ]
  unfold survivor
  rw [measure_compl hbad_meas (measure_ne_top _ _), htotal]
  by_contra! h
  apply (tsub_le_iff_right.mp h).not_gt
  calc
    _ < (1 / 2 : ℝ≥0∞) + 1 / 2 := ENNReal.add_lt_add_left (by finiteness) hbad
    _ = 1 := ENNReal.add_halves _
end Survivor2390
