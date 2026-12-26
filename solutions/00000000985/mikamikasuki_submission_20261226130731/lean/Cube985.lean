import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Cube985

noncomputable def s : ℂ := (Real.sqrt 3 : ℝ)
noncomputable def w : ℂ := ((-1 / 2 : ℝ) : ℂ) + (s / 2) * Complex.I

private theorem s_sq : s ^ 2 = 3 := by
  dsimp [s]
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem w_sq : w ^ 2 =
    ((-1 / 2 : ℝ) : ℂ) - (s / 2) * Complex.I := by
  dsimp [w]
  rw [add_sq, mul_pow, Complex.I_sq]
  field_simp
  rw [s_sq]
  norm_num
  ring

theorem one_add_w_add_w_sq : 1 + w + w ^ 2 = 0 := by
  rw [w_sq]
  dsimp [w]
  norm_num
  ring

theorem w_cube : w ^ 3 = 1 := by
  have hfactor : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    rw [show w ^ 2 + w + 1 = 1 + w + w ^ 2 by ring, one_add_w_add_w_sq]
    ring
  calc
    w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
    _ = 1 := by rw [hfactor]; ring

theorem w_conj : starRingEnd ℂ w = w ^ 2 := by
  rw [w_sq]
  simp [w, s, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_I]
  ring

theorem w_ne_one : w ≠ 1 := by
  intro h
  have hs := one_add_w_add_w_sq
  rw [h] at hs
  norm_num at hs

theorem exists_primitive_cube_root :
    ∃ z : ℂ, z ^ 3 = 1 ∧ z ≠ 1 ∧ 1 + z + z ^ 2 = 0 ∧ starRingEnd ℂ z = z ^ 2 :=
  ⟨w, w_cube, w_ne_one, one_add_w_add_w_sq, w_conj⟩

end Cube985
