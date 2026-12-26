import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped ComplexConjugate
namespace Orbit985
noncomputable section
abbrev V := ℂ × ℂ × ℂ
def inner3 (a b : V) := conj a.1*b.1 + conj a.2.1*b.2.1 + conj a.2.2*b.2.2
def row (a : Fin 3) (p : ℂ) : V :=
  if a = 0 then (0,1,-p) else if a = 1 then (-p,0,1) else (1,-p,0)

lemma unit (p : ℂ) (h : ‖p‖ = 1) : conj p * p = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma diagonal (p : ℂ) (h : ‖p‖ = 1) (a : Fin 3) :
    inner3 (row a p) (row a p) = 2 := by
  fin_cases a <;> norm_num [inner3,row,unit p h]

lemma cross (a b : Fin 3) (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : a ≠ b) : ‖inner3 (row a p) (row b q)‖ = 1 := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | norm_num [inner3,row,hp,hq]

lemma same (a : Fin 3) (p q : ℂ) (hp : ‖p‖ = 1) (hs : ‖p+q‖ = 1) :
    ‖inner3 (row a p) (row a q)‖ = 1 := by
  have he : ‖1 + conj p * q‖ = 1 := by
    rw [← unit p hp, ← mul_add, norm_mul, Complex.norm_conj, hp, hs, one_mul]
  fin_cases a <;> simpa [inner3,row,add_comm] using he

lemma triple (z : ℂ) :
    inner3 (row 0 z) (row 2 z) * inner3 (row 2 z) (row 1 z) *
      inner3 (row 1 z) (row 0 z) = -(z^3) := by
  norm_num [inner3,row, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring
end
end Orbit985

namespace Orbit985
noncomputable section
def orbit (w z : ℂ) (i : Fin 3 × Fin 3) := row i.1 (z * w ^ i.2.val)

lemma powerSum (w : ℂ) (hw : ‖w‖ = 1) (hs : 1+w+w^2=0)
    (i j : Fin 3) (h : i ≠ j) : ‖w^i.val + w^j.val‖ = 1 := by
  have a : 1+w = -(w^2) := eq_neg_of_add_eq_zero_left hs
  have b : 1+w^2 = -w := by apply eq_neg_of_add_eq_zero_left; rw [add_right_comm]; exact hs
  have c : w+w^2 = -1 := eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact hs)
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [a,b,c,hw,norm_pow,add_comm w 1,add_comm (w^2) 1,add_comm (w^2) w]

theorem angles (w z : ℂ) (hw : ‖w‖ = 1) (hs : 1+w+w^2=0) (hz : ‖z‖ = 1) :
    (∀ i, inner3 (orbit w z i) (orbit w z i) = 2) ∧
    ∀ i j, i ≠ j → ‖inner3 (orbit w z i) (orbit w z j)‖ = 1 := by
  constructor
  · intro i
    apply diagonal
    simp [norm_pow,hw,hz]
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    by_cases e : a = b
    · subst b
      have hij : i ≠ j := by intro hij; exact h (by rw [hij])
      apply same
      · simp [norm_pow,hw,hz]
      · rw [← mul_add, norm_mul,hz,one_mul]
        exact powerSum w hw hs i j hij
    · exact cross a b _ _ (by simp [norm_pow,hw,hz]) (by simp [norm_pow,hw,hz]) e
end
end Orbit985
