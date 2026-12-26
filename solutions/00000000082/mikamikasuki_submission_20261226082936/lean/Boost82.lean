import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Length82
def Sheet (x y z : ℝ) : Prop := 3*z^2 - x^2 - y^2 = 3 ∧ 0 < z

theorem boost (x y z : ℝ) (h : Sheet x y z) :
    Sheet (2*x - 3*z) y (2*z-x) := by
  obtain ⟨he,hz⟩ := h
  constructor
  · linarith
  · by_contra! hx
    nlinarith [sq_nonneg y, mul_nonneg (show 0 ≤ x-2*z by linarith) hz.le]

theorem sheet_symm {x y z : ℝ} (h : Sheet x y z) : Sheet y x z :=
  ⟨by linarith [h.1], h.2⟩

theorem sheet_neg {x y z : ℝ} (h : Sheet x y z) : Sheet (-x) y z :=
  ⟨by simpa using h.1,h.2⟩

theorem boost_inverse (x y z : ℝ) (h : Sheet x y z) :
    Sheet (2*x + 3*z) y (2*z+x) := by
  convert sheet_neg (boost (-x) y z (sheet_neg h)) using 1 <;> ring

theorem bounded_minimal_height (x y z : ℝ) (h : Sheet x y z)
    (hx : z ≤ 2*z-x) (hx' : z ≤ 2*z+x)
    (hy : z ≤ 2*z-y) (hy' : z ≤ 2*z+y) :
    z^2 ≤ 3 ∧ x^2 ≤ 3 ∧ y^2 ≤ 3 := by
  have a : x^2 ≤ z^2 := by
    nlinarith [mul_nonneg (show 0 ≤ z-x by linarith) (show 0 ≤ z+x by linarith)]
  have b : y^2 ≤ z^2 := by
    nlinarith [mul_nonneg (show 0 ≤ z-y by linarith) (show 0 ≤ z+y by linarith)]
  have c : z^2 ≤ 3 := by linarith [h.1]
  exact ⟨c,a.trans c,b.trans c⟩
end Length82
#print axioms Length82.bounded_minimal_height

namespace Length82

theorem descent {x y z : ℝ} (h : Sheet x y z) (hz : 2 ≤ z) :
    z + 1/10 ≤ x ∨ z + 1/10 ≤ -x ∨ z + 1/10 ≤ y ∨ z + 1/10 ≤ -y := by
  by_contra! hn
  obtain ⟨a,b,c,d⟩ := hn
  have hx : x^2 < (z+1/10)^2 := by nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]
  have hy : y^2 < (z+1/10)^2 := by nlinarith [mul_pos (sub_pos.mpr c) (sub_pos.mpr d)]
  nlinarith [h.1, sq_nonneg (z-2)]

/-- Any set invariant under the four integral boosts and meeting the sheet
meets its bounded portion. No discreteness assumption is needed. -/
theorem reduction (S : ℝ → ℝ → ℝ → Prop)
    (a : ∀ x y z, S x y z → S (2*x-3*z) y (2*z-x))
    (b : ∀ x y z, S x y z → S (2*x+3*z) y (2*z+x))
    (c : ∀ x y z, S x y z → S x (2*y-3*z) (2*z-y))
    (d : ∀ x y z, S x y z → S x (2*y+3*z) (2*z+y))
    (x y z : ℝ) (hs : S x y z) (h : Sheet x y z) :
    ∃ u v w, S u v w ∧ Sheet u v w ∧ w < 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (10*z)
  induction n generalizing x y z with
  | zero => have := h.2; norm_num at hn; linarith
  | succ n ih =>
    push_cast at hn
    by_cases hz : z < 2
    · exact ⟨x,y,z,hs,h,hz⟩
    rcases descent h (le_of_not_gt hz) with e|e|e|e
    · exact ih _ _ _ (a _ _ _ hs) (boost _ _ _ h) (by linarith)
    · exact ih _ _ _ (b _ _ _ hs) (boost_inverse _ _ _ h) (by linarith)
    · exact ih _ _ _ (c _ _ _ hs) (sheet_symm (boost _ _ _ (sheet_symm h))) (by linarith)
    · exact ih _ _ _ (d _ _ _ hs) (sheet_symm (boost_inverse _ _ _ (sheet_symm h))) (by linarith)
end Length82
#print axioms Length82.reduction
