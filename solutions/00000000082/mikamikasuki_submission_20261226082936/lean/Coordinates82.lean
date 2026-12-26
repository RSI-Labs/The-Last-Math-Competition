import Boost82
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.FieldSimp

open scoped UpperHalfPlane
namespace Length82
noncomputable section
def X (w : ℍ) := Real.sqrt 3 * (w.re / w.im)
def Y (w : ℍ) := Real.sqrt 3 * ((w.re^2+w.im^2-1)/(2*w.im))
def Z (w : ℍ) := (w.re^2+w.im^2+1)/(2*w.im)

theorem lorentz_distance (v w : ℍ) :
    3 * Real.cosh (dist v w) = 3 * Z v * Z w - X v * X w - Y v * Y w := by
  have hv := v.im_pos
  have hw := w.im_pos
  rw [UpperHalfPlane.cosh_dist']
  unfold X Y Z
  rw [mul_mul_mul_comm (Real.sqrt 3) _ (Real.sqrt 3),
      mul_mul_mul_comm (Real.sqrt 3) _ (Real.sqrt 3),
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  field_simp
  ring

theorem on_sheet (w : ℍ) : Sheet (X w) (Y w) (Z w) := by
  have h := lorentz_distance w w
  rw [dist_self,Real.cosh_zero] at h
  refine ⟨by linarith,?_⟩
  have hw := w.im_pos
  unfold Z
  positivity

end
end Length82
#print axioms Length82.lorentz_distance

namespace Length82
theorem sheet_surj (x y z : ℝ) (h : Sheet x y z) :
    ∃ w : ℍ, X w = x ∧ Y w = y ∧ Z w = z := by
  let r := Real.sqrt 3
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hz := h.2
  have hd : 0 < r*z-y := by
    have hs : y^2 < (r*z)^2 := by rw [mul_pow,hr2]; nlinarith [h.1]
    nlinarith [mul_pos hr hz]
  let d := r*z-y
  have hd' : 0 < d := hd
  let w : ℍ := ⟨⟨x/d,r/d⟩, div_pos hr hd'⟩
  have hw : w.re = x/d := rfl
  have hi : w.im = r/d := rfl
  have key : x^2+r^2 = d*(r*z+y) := by
    unfold d
    rw [show (r*z-y)*(r*z+y) = (r*z)^2-y^2 by ring, mul_pow, hr2]
    linarith [h.1]
  refine ⟨w,?_,?_,?_⟩
  · change r * (w.re / w.im) = x
    rw [hw,hi]; field_simp
  · change r * ((w.re^2+w.im^2-1)/(2*w.im)) = y
    rw [hw,hi]; field_simp
    unfold d at *
    linarith
  · unfold Z
    rw [hw,hi]; field_simp
    unfold d at *
    linarith
end Length82
#print axioms Length82.sheet_surj
