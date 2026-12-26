import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Prime142

theorem deterministic_no_clt {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (x : ℕ → ℝ) (Y : Ω' → ℝ) (m : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hY : HasLaw Y (gaussianReal m v) Q) :
    ¬ TendstoInDistribution (fun n (_ : Ω) => x n) atTop Y (fun _ => P) Q := by
  intro h
  have ht := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto (1 : ℝ)).norm
  change Tendsto (fun n => ‖charFun (P.map (fun _ => x n)) (1 : ℝ)‖) atTop
    (𝓝 ‖charFun (Q.map Y) (1 : ℝ)‖) at ht
  rw [hY.map_eq, charFun_gaussianReal] at ht
  have hc : Tendsto (fun n => ‖charFun (P.map (fun _ => x n)) (1 : ℝ)‖) atTop (𝓝 1) := by
    simp [Measure.map_const, charFun_dirac, Complex.norm_exp]
  have he := tendsto_nhds_unique ht hc
  rw [Complex.norm_exp,Real.exp_eq_one_iff] at he
  simp at he
  exact hv.ne' he
end Prime142
#print axioms Prime142.deterministic_no_clt
