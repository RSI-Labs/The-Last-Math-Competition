import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sign
noncomputable section
namespace Sign6951

/-- Centered-square variance for importance sampling the uniform mean of `(1,2)`
with proposal probabilities `q` and `1-q`. -/
def var12 (q : ℝ) : ℝ :=
  q * (1 / (2 * q) - 3 / 2) ^ 2 +
    (1 - q) * (1 / (1 - q) - 3 / 2) ^ 2

/-- The analogous centered-square variance when the target values are `(2,1)`. -/
def var21 (q : ℝ) : ℝ :=
  q * (1 / q - 3 / 2) ^ 2 +
    (1 - q) * (1 / (2 * (1 - q)) - 3 / 2) ^ 2

theorem var12_formula {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    var12 q = (3 * q - 1) ^ 2 / (4 * q * (1 - q)) := by
  rw [var12]
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqne1 : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  field_simp
  ring

theorem var21_formula {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    var21 q = (3 * q - 2) ^ 2 / (4 * q * (1 - q)) := by
  rw [var21]
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqne1 : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  field_simp
  ring

theorem var12_pos_of_ne {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (h : q ≠ 1 / 3) :
    0 < var12 q := by
  rw [var12_formula hq hq1]
  apply div_pos
  · apply sq_pos_of_ne_zero
    intro hs
    apply h
    nlinarith
  · positivity

theorem var21_pos_of_ne {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (h : q ≠ 2 / 3) :
    0 < var21 q := by
  rw [var21_formula hq hq1]
  apply div_pos
  · apply sq_pos_of_ne_zero
    intro hs
    apply h
    nlinarith
  · positivity

end Sign6951

namespace Sign6951

def optimal (v : ℝ → ℝ) (q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ ∀ r : ℝ, 0 < r → r < 1 → v q ≤ v r

theorem unbiased (a b q : ℝ) (h : 0 < q) (k : q < 1) :
    q * (a / (2*q)) + (1-q) * (b / (2*(1-q))) = (a+b)/2 := by
  have h' : 0 < 1-q := by linarith
  field_simp

theorem disproof (rule : ℝ × ℝ → ℝ) :
    ¬ (optimal var12 (rule (Real.sign 1, Real.sign 2)) ∧
       optimal var21 (rule (Real.sign 2, Real.sign 1))) := by
  rw [Real.sign_of_pos (by norm_num : (0:ℝ) < 1), Real.sign_of_pos (by norm_num : (0:ℝ) < 2)]
  rintro ⟨⟨h,k,p⟩,⟨_,_,r⟩⟩
  specialize p (1/3) (by norm_num) (by norm_num)
  specialize r (2/3) (by norm_num) (by norm_num)
  rw [show var12 (1/3) = 0 by norm_num [var12]] at p
  rw [show var21 (2/3) = 0 by norm_num [var21]] at r
  by_cases e : rule (1,1) = 1 / 3
  · exact (not_lt_of_ge r) (var21_pos_of_ne h k (by rw [e]; norm_num))
  · exact (not_lt_of_ge p) (var12_pos_of_ne h k e)
#print axioms unbiased
#print axioms disproof
end Sign6951
