/-
The Dirichlet kernel and its closed form.

`dirichletKernel N x = ∑_{k = -N}^{N} exp (2 π i k x)` is the Dirichlet kernel of order `N`,
viewed as a 1-periodic function on `ℝ` (the coordinate on the torus `ℝ / ℤ`).
-/
import Mathlib

namespace TLMC.P00000000066

open MeasureTheory Set
open scoped Real

/-- The Dirichlet kernel of order `N`, `D_N (x) = ∑_{k=-N}^{N} exp (2π i k x)`. -/
noncomputable def dirichletKernel (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (2 * π * Complex.I * (k : ℂ) * x)

lemma dirichletKernel_zero (x : ℝ) : dirichletKernel 0 x = 1 := by
  simp [dirichletKernel]

lemma dirichletKernel_succ (N : ℕ) (x : ℝ) :
    dirichletKernel (N + 1) x = dirichletKernel N x
      + (Complex.exp (2 * π * Complex.I * (((N + 1 : ℕ) : ℤ) : ℂ) * x)
        + Complex.exp (2 * π * Complex.I * (-(((N + 1 : ℕ) : ℤ) : ℂ)) * x)) := by
  unfold dirichletKernel
  have hsucc : Order.succ ((N : ℤ)) = (N : ℤ) + 1 := rfl
  have hpred : Order.pred (-(N : ℤ)) = -(N : ℤ) - 1 := rfl
  have hs1 : -(N : ℤ) - 1 ≤ Order.succ ((N : ℤ)) := by rw [hsucc]; omega
  have hs2 : Order.pred (-(N : ℤ)) ≤ (N : ℤ) := by rw [hpred]; omega
  have h1 := Finset.insert_Icc_right_eq_Icc_succ (a := -(N : ℤ) - 1) (b := (N : ℤ)) hs1
  have h2 := Finset.insert_Icc_left_eq_Icc_pred (a := -(N : ℤ)) (b := (N : ℤ)) hs2
  rw [hsucc] at h1
  rw [hpred] at h2
  have h3 : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by omega
  have h4 : -((N : ℤ) + 1) = -(N : ℤ) - 1 := by omega
  have hm1 : ((N : ℤ) + 1) ∉ insert (-(N : ℤ) - 1) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hm2 : (-(N : ℤ) - 1) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [h3, h4, ← h1, ← h2, Finset.sum_insert hm1, Finset.sum_insert hm2]
  push_cast
  ring_nf

lemma continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  unfold dirichletKernel
  fun_prop

lemma periodic_dirichletKernel (N : ℕ) : Function.Periodic (dirichletKernel N) 1 := by
  intro x
  unfold dirichletKernel
  rw [Finset.sum_congr rfl fun k _ => ?_]
  · push_cast
    have harg : (2 * π * Complex.I * (k : ℂ) * (x + 1))
        = (2 * π * Complex.I * (k : ℂ) * x) + ((k : ℂ) * (2 * π * Complex.I)) := by ring
    rw [harg, Complex.exp_add]
    have h1 : Complex.exp ((k : ℂ) * (2 * π * Complex.I)) = 1 := by
      rw [Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [h1, mul_one]

/-- The two boundary terms of the telescoping step, in trigonometric form. -/
private lemma exp_add_exp_neg (θ : ℝ) :
    Complex.exp (((θ : ℝ) : ℂ) * Complex.I) + Complex.exp (-(((θ : ℝ) : ℂ) * Complex.I))
      = 2 * Complex.cos (θ : ℝ) := by
  rw [show (-(((θ : ℝ) : ℂ) * Complex.I)) = (-((θ : ℝ) : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Product-to-sum formula. -/
private lemma sin_mul_two_cos (θ φ : ℝ) :
    Complex.sin ((φ : ℝ)) * (2 * Complex.cos ((θ : ℝ)))
      = Complex.sin ((θ + φ : ℝ)) - Complex.sin ((θ - φ : ℝ)) := by
  have h := Complex.sin_add ((θ : ℝ) : ℂ) ((φ : ℝ) : ℂ)
  have h' := Complex.sin_sub ((θ : ℝ) : ℂ) ((φ : ℝ) : ℂ)
  rw [← Complex.ofReal_add] at h
  rw [← Complex.ofReal_sub] at h'
  rw [h, h']
  ring

/-- **Closed form of the Dirichlet kernel.** -/
theorem sin_mul_dirichletKernel (N : ℕ) (x : ℝ) :
    Complex.sin ((π * x : ℝ)) * dirichletKernel N x
      = Complex.sin ((((2 * N + 1 : ℕ) : ℝ) * π * x : ℝ)) := by
  induction N with
  | zero => simp [dirichletKernel_zero]
  | succ N ih =>
    rw [dirichletKernel_succ]
    have e1 : Complex.exp (2 * π * Complex.I * (((N + 1 : ℕ) : ℤ) : ℂ) * x)
        = Complex.exp (((2 * π * ((N + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (2 * π * Complex.I * (-(((N + 1 : ℕ) : ℤ) : ℂ)) * x)
        = Complex.exp (-(((2 * π * ((N + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      push_cast
      ring
    rw [e1, e2, exp_add_exp_neg, mul_add, sin_mul_two_cos, ih]
    have ha : (2 * π * ((N + 1 : ℕ) : ℝ) * x + π * x : ℝ)
        = ((2 * (N + 1) + 1 : ℕ) : ℝ) * π * x := by push_cast; ring
    have hb : (2 * π * ((N + 1 : ℕ) : ℝ) * x - π * x : ℝ)
        = ((2 * N + 1 : ℕ) : ℝ) * π * x := by push_cast; ring
    rw [ha, hb]
    push_cast
    ring

end TLMC.P00000000066
