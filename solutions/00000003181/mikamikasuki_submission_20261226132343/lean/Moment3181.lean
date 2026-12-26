import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace TV3181

theorem centered {n : ℕ} (x y : Fin n → ℝ) (j : Fin n)
    (hx : ∀ i, i ≠ j → x i = 0)
    (h : ∀ k : Fin 3,
      (∑ i, (i.val : ℝ) ^ k.val * y i) =
        ∑ i, (i.val : ℝ) ^ k.val * x i) :
    (∑ i, ((i.val : ℝ) - j.val) ^ 2 * y i) = 0 := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have hpoly (f : Fin n → ℝ) :
      (∑ i, ((i.val : ℝ) - j.val) ^ 2 * f i) =
      (∑ i, (i.val : ℝ)^2 * f i) -
        2 * j.val * (∑ i, (i.val : ℝ) * f i) +
        j.val^2 * (∑ i, f i) := by
    calc
      (∑ i, ((i.val : ℝ) - j.val) ^ 2 * f i) =
          ∑ i, ((i.val : ℝ)^2 * f i - 2 * j.val * ((i.val : ℝ) * f i) +
            j.val^2 * f i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, (i.val : ℝ)^2 * f i) -
            (∑ i, 2 * j.val * ((i.val : ℝ) * f i)) +
            ∑ i, j.val^2 * f i := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i, (i.val : ℝ)^2 * f i) -
            2 * j.val * (∑ i, (i.val : ℝ) * f i) +
            j.val^2 * (∑ i, f i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hpoly y, h2, h1, h0, ← hpoly x]
  have hxsq : (∑ i, ((i.val : ℝ) - j.val) ^ 2 * x i) = 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      rw [hx i hne]
      simp
    · simp
  exact hxsq

end TV3181
