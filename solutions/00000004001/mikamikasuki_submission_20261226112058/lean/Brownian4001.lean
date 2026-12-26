import Mathlib.Probability.BrownianMotion.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Brown4001
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem levelTwoMoment (hB : IsBrownianReal B P)
    (S : Ω → ℝ) (hS : ∀ ω, S ω = (B 1 ω - B 0 ω)^2 / 2)
    (h4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3) :
    ∫ ω, ‖S ω‖ ^ 2 ∂P = (3:ℝ) / 4 := by
  have h : ∫ ω, B 1 ω ^ 4 ∂P = 3 := by
    rw [← h4]
    simpa [Function.comp_def] using (hB.hasLaw_eval 1).integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  calc
    _ = ∫ ω, B 1 ω ^ 4 / 4 ∂P := by
      apply integral_congr_ae
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
      change B 0 ω = 0 at hω
      rw [hS,hω,Real.norm_eq_abs,sq_abs]
      ring
    _ = _ := by rw [integral_div,h]
end Brown4001
