import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

namespace Hankel984
abbrev Seq := ℕ → ℂ
abbrev Op := Seq → Seq
noncomputable section

/-- Fourier coefficients extended by zero outside the Hardy indices. -/
def coeff (x : Seq) (j : ℤ) : ℂ := if j < 0 then 0 else x j.toNat

/-- Multiply by z^k and retain the nonnegative frequencies. -/
def T (k : ℤ) (x : Seq) (i : ℕ) := coeff x (i - k : ℤ)

/-- Multiply by z^k and take frequency -1-i in output slot i. -/
def H (k : ℤ) (x : Seq) (i : ℕ) := coeff x (-1 - (i : ℤ) - k)

def comm (k l : ℤ) : Op := fun x => H k (T l x) - T l (H k x)

lemma T_zero (x : Seq) : T 0 x = x := by
  funext i
  simp [T, coeff]

lemma first : comm (-1) 0 = 0 := by
  funext x
  simp [comm, T_zero]

def e0 : Seq := fun i => if i = 0 then 1 else 0

lemma second : comm (-2) 1 e0 0 = 1 := by
  norm_num [comm, H, T, coeff, e0]

/-- B m is the proposed size of the product symbol z^m.
Only the zero-detection property of the operator norm is needed. -/
theorem disproof (N : Op → ℝ) (B : ℤ → ℝ)
    (zero : N 0 = 0) (detect : ∀ k l, comm k l e0 0 ≠ 0 → 0 < N (comm k l)) :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k l : ℤ,
      c * B (k+l) ≤ N (comm k l) ∧ N (comm k l) ≤ C * B (k+l) := by
  rintro ⟨c,C,hc,hC,h⟩
  have pos := detect (-2) 1 (by rw [second]; exact one_ne_zero)
  have a := (h (-1) 0).1
  have b := (h (-2) 1).2
  rw [first, zero, add_zero] at a
  rw [show (-2:ℤ)+1 = -1 by decide] at b
  have hB : 0 < B (-1) := pos_of_mul_pos_right (pos.trans_le b) hC.le
  exact (mul_pos hc hB).not_ge a

#print axioms first
#print axioms second
#print axioms disproof
end
end Hankel984
