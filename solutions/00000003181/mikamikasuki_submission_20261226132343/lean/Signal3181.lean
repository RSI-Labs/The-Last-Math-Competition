import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace TV3181
open Finset

noncomputable section

def diff {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  x i.succ - x i.castSucc

theorem recover {n : ℕ} (x y : Fin (n+1) → ℝ)
    (h : y 0 = x 0) (hd : diff y = diff x) : y = x := by
  funext i
  induction i using Fin.induction with
  | zero => exact h
  | succ i hi =>
      have hdi : diff y i = diff x i := congrFun hd i
      dsimp [diff] at hdi
      rw [hi] at hdi
      linarith

def measure4 (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ × (Fin 3 → ℝ) where
  toFun x :=
    (x 0, fun k => ∑ i : Fin n, (i.val : ℝ) ^ k.val * diff x i)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext k
      change (∑ i : Fin n, (i.val : ℝ) ^ k.val * diff (x + y) i) =
        (∑ i : Fin n, (i.val : ℝ) ^ k.val * diff x i) +
        (∑ i : Fin n, (i.val : ℝ) ^ k.val * diff y i)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [diff, Pi.add_apply]
      ring
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · funext k
      change (∑ i : Fin n, (i.val : ℝ) ^ k.val * diff (a • x) i) =
        a * (∑ i : Fin n, (i.val : ℝ) ^ k.val * diff x i)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [diff, Pi.smul_apply]
      ring

end
end TV3181
