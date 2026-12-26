import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory
namespace Brown4001

lemma dExp (t : ℝ) : deriv (fun t : ℝ => Real.exp (t^2/2)) t =
    t * Real.exp (t^2/2) := by
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_fun_id, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
  ring

noncomputable def f0 : ℝ → ℝ := fun t => Real.exp (t^2/2)
noncomputable def f1 : ℝ → ℝ := fun t => t * Real.exp (t^2/2)
noncomputable def f2 : ℝ → ℝ := fun t => (1+t^2) * Real.exp (t^2/2)
noncomputable def f3 : ℝ → ℝ := fun t => (3*t+t^3) * Real.exp (t^2/2)
noncomputable def f4 : ℝ → ℝ := fun t => (3+6*t^2+t^4) * Real.exp (t^2/2)

lemma d1 : deriv f0 = f1 := by
  funext t
  change deriv (fun t : ℝ => Real.exp (t^2/2)) t = t * Real.exp (t^2/2)
  exact dExp t

lemma d2 : deriv f1 = f2 := by
  funext t
  change deriv (fun t : ℝ => t * Real.exp (t^2/2)) t = (1+t^2) * Real.exp (t^2/2)
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_id'', dExp t]
  ring

lemma d3 : deriv f2 = f3 := by
  funext t
  change deriv (fun t : ℝ => (1+t^2) * Real.exp (t^2/2)) t = (3*t+t^3) * Real.exp (t^2/2)
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), dExp t]
  simp [deriv_const, deriv_fun_pow, Nat.add_one_sub_one,
    pow_one, deriv_id'', mul_one]
  ring

lemma d4 : deriv f3 = f4 := by
  funext t
  change deriv (fun t : ℝ => (3*t+t^3) * Real.exp (t^2/2)) t = (3+6*t^2+t^4) * Real.exp (t^2/2)
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), dExp t]
  have hp : deriv (fun t : ℝ => 3*t+t^3) t = 3+3*t^2 := by
    change deriv ((fun u : ℝ => 3*u) + (fun u : ℝ => u^3)) t = 3+3*t^2
    rw [deriv_add (by fun_prop) (by fun_prop), deriv_const_mul_id, deriv_fun_pow (by fun_prop)]
    simp [Nat.add_one_sub_one, deriv_id'', mul_one]
  rw [hp]
  ring

theorem fourth_moment : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := ProbabilityTheory.iteratedDeriv_mgf_zero
    (X := id) (μ := gaussianReal 0 1) (by simp) 4
  have hEq : iteratedDeriv 4 (mgf id (gaussianReal 0 1)) 0 =
      ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) := by simpa using h
  rw [← hEq, ProbabilityTheory.mgf_id_gaussianReal]
  simp only [iteratedDeriv_succ]
  change deriv (deriv (deriv (deriv (fun t : ℝ => Real.exp (0*t+(1:ℝ)*t^2/2))))) 0 = 3
  have hmgf : (fun t : ℝ => Real.exp (0 * t + (1 : ℝ) * t ^ 2 / 2)) = f0 := by
    funext t
    simp [f0]
  rw [hmgf, d1, d2, d3, d4]
  norm_num [f4]

end Brown4001
