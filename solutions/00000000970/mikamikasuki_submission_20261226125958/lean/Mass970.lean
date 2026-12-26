import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace Mass970

theorem probability_concentrated_at_one_of_integral_sq_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => (x - 1)^2) μ)
    (hzero : ∫ x, (x - 1)^2 ∂μ = 0) : μ ({1} : Set ℝ) = 1 := by
  have hf : 0 ≤ᵐ[μ] (fun x : ℝ => (x - 1)^2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg (x - 1)
  have hzero_ae : (fun x : ℝ => (x - 1)^2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf hint).mp hzero
  have hpoint : ∀ᵐ x ∂μ, x = 1 := by
    filter_upwards [hzero_ae] with x hx
    have hx' : (x - 1)^2 = 0 := by simpa using hx
    nlinarith
  have hcompl : μ ({1}ᶜ : Set ℝ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hpoint] with x hx
    simp [hx]
  have hsingle : μ ({1} : Set ℝ) = μ Set.univ :=
    measure_of_measure_compl_eq_zero hcompl
  simpa using hsingle

end Mass970
