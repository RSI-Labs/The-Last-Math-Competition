-- The periodic restriction argument is adapted from Carleson.Classical.ControlApproximationEffect
-- (fpvandoorn/carleson, see LICENSE-Carleson). The weak estimate uses only restricted type.
import TailBound
import Carleson.ToMathlib.HasType
import Carleson.Classical.Approximation

open MeasureTheory Real NNReal ENNReal

noncomputable section
namespace TLMC.P00000000060

lemma small_output {U : (ℝ → ℂ) → ℝ → ℝ≥0∞} {B : ℝ≥0}
    (hu : HasLorentzType U exponent 1 exponent ⊤ volume volume B)
    {δ ε : ℝ≥0} (hd : 0 < δ) (he : 0 < ε) {f : ℝ → ℂ}
    (hs : Function.support f ⊆ window) (hm : AEStronglyMeasurable f)
    (hf : eLpNorm f 2 ≤ ↑(2 * tolerance δ ε B : ℝ≥0)) :
    distribution (U f) δ volume ≤ ε := by
  have hp : (exponent : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr exponent_pos.ne'
  have hl : eLorentzNorm f exponent 1 volume ≤
      (exponent : ℝ≥0∞) * (↑(2 * tolerance δ ε B : ℝ≥0) * (size : ℝ≥0∞)) := by
    rw [eLorentzNorm_eq_eLorentzNorm' hp coe_ne_top hm,
      eLorentzNorm'_eq_integral_distribution_rpow, reciprocal,
      lintegral_nnreal_eq_lintegral_Ioi_ofReal
        (f := fun t ↦ distribution f t volume ^ (2 / 3 : ℝ))]
    exact mul_le_mul_right (scaled_bound hs (mul_pos zero_lt_two (tolerance_pos hd he B)) hf) _
  obtain ⟨hmU, hU⟩ := hu f (hl.trans_lt (by finiteness))
  rw [eLorentzNorm_eq_eLorentzNorm' hp coe_ne_top hmU, eLorentzNorm'_exponent_top] at hU
  exact weak_bound (B := B) hd ((le_iSup _ δ).trans
    (hU.trans (mul_le_mul_right hl _)))

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

lemma window_bound {f : ℝ → ℂ} (f_periodic : f.Periodic (2 * π))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * π)))) :
    eLpNorm (window.indicator f) 2 ≤ 2 * eLpNorm f 2 (volume.restrict (Set.Ioc 0 (2 * π))) := by
  have meas_f : AEStronglyMeasurable f := by
    rw [← zero_add (2 * π)] at hf
    exact f_periodic.aestronglyMeasurable hf.aestronglyMeasurable
  unfold window
  calc
    _ ≤ eLpNorm ((Set.Ioc (-1) (-1 + 2 * π)).indicator f) 2 volume
        + eLpNorm ((Set.Ioc (-1 + 2 * π) (-1 + 2 * π + 2 * π)).indicator f) 2 volume := by
      apply (eLpNorm_add_le (by norm_num)).trans'
      apply eLpNorm_mono (meas_f.indicator measurableSet_Ioo)
      intro x
      rw [← Set.indicator_union_add_inter, Set.Ioc_inter_Ioc, Set.Ioc_union_Ioc_eq_Ioc]
      · nth_rw 2 [Set.Ioc_eq_empty_of_le]
        · simp only [Set.indicator_empty, Pi.add_apply, add_zero]
          rw [norm_indicator_eq_indicator_norm, norm_indicator_eq_indicator_norm]
          gcongr
          intro x hx
          use hx.1
          linarith [hx.2, Real.two_le_pi]
        · apply le_max_of_le_right
          apply min_le_left
      · linarith [Real.two_pi_pos]
      · linarith [Real.two_pi_pos]
    _ = 2 * eLpNorm f 2 (volume.restrict (Set.Ioc 0 (2 * π))) := by
      rw [two_mul (eLpNorm _ _ _)]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict nullMeasurableSet_Ioc,
        eLpNorm_indicator_eq_eLpNorm_restrict nullMeasurableSet_Ioc]
      congr 1
      · nth_rw 2 [← zero_add (2 * π)]
        exact f_periodic.eLpNorm
      · nth_rw 4 [← zero_add (2 * π)]
        exact f_periodic.eLpNorm
end TLMC.P00000000060
