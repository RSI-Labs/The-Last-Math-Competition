import Mathlib.Probability.CondVar
import Mathlib.Tactic.NormNum
namespace Condition6968
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section

def μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
instance : IsProbabilityMeasure μ := by
  constructor
  simp [μ, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

def X (b : Bool) : ℝ := if b then 1 else -1

lemma average (f : Bool → ℝ) : (∫ b, f b ∂μ) = (f true + f false) / 2 := by
  unfold μ
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [div_eq_mul_inv, mul_comm]

lemma centered : (∫ b, X b ∂μ) = 0 := by rw [average]; norm_num [X]

theorem disproof :
    μ[X | ⊥] = (fun _ => (0 : ℝ)) ∧
    Var[μ[X | ⊥]; μ] = 0 ∧
    Var[X; μ | ⊥] = (fun _ => (1 : ℝ)) := by
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hv : Var[X; μ] = 1 := by
    rw [variance_eq_integral hm, centered, average]
    norm_num [X]
  rw [condExp_bot, centered, condVar_bot hm, hv]
  simp [variance_eq_integral aemeasurable_const]

#print axioms disproof
end
end Condition6968
