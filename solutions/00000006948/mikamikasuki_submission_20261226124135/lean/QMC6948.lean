import Star6948
import Variance6948

open MeasureTheory Variance6948
open scoped ProbabilityTheory
namespace QMC6948

theorem disproof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hx : ∀ ω, X ω ∈ Set.Ico (0 : ℝ) 1) :
    (∫ ω, onePointEstimator X ω ∂μ) = 1 ∧
    ∀ ω, ProbabilityTheory.variance (onePointEstimator X) μ <
      (onePointStarDiscrepancy (X ω))^2 := by
  refine ⟨onePointEstimator_expectation μ X, fun ω => ?_⟩
  rw [onePointEstimator_variance]
  have h := onePointStarDiscrepancy_ge_half (X ω) (hx ω).1 (hx ω).2
  exact pow_pos (lt_of_lt_of_le (by norm_num) h) 2
#print axioms disproof
end QMC6948
