import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
open Real MeasureTheory ProbabilityTheory Set
namespace Lil4025
noncomputable section

def window (n : ℝ) := Icc (√(2*log n)-1) (√(2*log n))

theorem window_mass (n : ℝ) (hn : 0 < n) (hl : 1 ≤ log n) :
    ENNReal.ofReal ((√(2 * π))⁻¹ / n) ≤ gaussianReal 0 1 (window n) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  let c := (√(2 * π))⁻¹ / n
  have h : (∫ _ : ℝ in window n, c) = c := by
    rw [setIntegral_const, window, Real.volume_real_Icc_of_le (by linarith)]
    simp
  rw [← show (∫ _ : ℝ in window n, c) = (√(2 * π))⁻¹ / n from h]
  apply setIntegral_mono_on (integrableOn_const (by exact measure_Icc_lt_top.ne))
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc
  intro x hx
  have hs := sq_sqrt (show 0 ≤ 2*log n by linarith)
  have ha : 1 ≤ √(2*log n) := by nlinarith [sqrt_nonneg (2*log n)]
  have h0 : 0 ≤ x := by linarith [hx.1]
  have hx2 : x^2 ≤ 2*log n := by nlinarith [hx.2]
  simp only [c, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_lhs => rw [← exp_log hn, ← exp_neg]
  apply exp_le_exp.mpr
  linarith
#print axioms window_mass
end
end Lil4025
