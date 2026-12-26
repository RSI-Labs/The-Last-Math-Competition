import Mathlib.Probability.Moments.Variance

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Variance6948

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The one-point estimator for the constant integrand `1`. -/
def onePointEstimator (X : Ω → ℝ) : Ω → ℝ := fun ω => (fun _ : ℝ => (1 : ℝ)) (X ω)

@[simp] theorem onePointEstimator_expectation (X : Ω → ℝ) :
    μ[onePointEstimator X] = 1 := by
  simp [onePointEstimator]

@[simp] theorem onePointEstimator_variance (X : Ω → ℝ) :
    ProbabilityTheory.variance (onePointEstimator X) μ = 0 := by
  rw [ProbabilityTheory.variance_eq_integral (by unfold onePointEstimator; exact aemeasurable_const)]
  simp [onePointEstimator]

end Variance6948
