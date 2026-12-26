module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Finset

namespace TLMC.P00000000072.Spread

def sign (b : Bool) : ℤ := if b then 1 else -1

private def flip {n : ℕ} (j : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  fun k ↦ if k = j then !(y k) else y k

private lemma flip_involutive {n : ℕ} (j : Fin n) : Function.Involutive (flip j) := by
  intro y
  funext k
  by_cases h : k = j <;> simp [flip, h]

private lemma sign_ne (b : Bool) : (3 + 2 * sign b) - (3 + 2 * sign (!b)) ≠ 0 := by
  cases b <;> decide

private lemma row_flip {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    (hij : A i j ≠ 0) (y : Fin n → Bool) :
    (A.mulVec (fun a ↦ 3 + 2 * sign (y a))) i ≠
      (A.mulVec (fun a ↦ 3 + 2 * sign (flip j y a))) i := by
  intro heq
  have hsub : (A.mulVec (fun a ↦ 3 + 2 * sign (y a))) i -
      (A.mulVec (fun a ↦ 3 + 2 * sign (flip j y a))) i = 0 := sub_eq_zero.mpr heq
  simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← mul_sub_left_distrib] at hsub
  rw [sum_eq_single j] at hsub
  · exact (mul_ne_zero hij (sign_ne (y j))) (by simpa [flip] using hsub)
  · intro k _ hk
    simp [flip, hk]
  · simp

private noncomputable def indicator (x : ℤ) : ℝ := if x = 0 then 0 else 1

private lemma indicator_le_one (x : ℤ) : indicator x ≤ 1 := by
  unfold indicator
  split <;> norm_num

private lemma indicator_le_sq (x : ℤ) : indicator x ≤ ((x ^ 2 : ℤ) : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, indicator]
  · have h : 1 ≤ x ^ 2 := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have hneg' : x ≤ -1 := by omega
        nlinarith [mul_nonneg (show 0 ≤ -1 - x by omega) (show 0 ≤ -1 - x by omega)]
      · have hpos' : 1 ≤ x := by omega
        nlinarith [mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ x - 1 by omega)]
    simpa [indicator, hx] using (show (1 : ℝ) ≤ ((x ^ 2 : ℤ) : ℝ) by exact_mod_cast h)

private lemma row_mean {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0)
    (i : Fin n) : (Fintype.card (Fin n → Bool) : ℝ) ≤
      2 * ∑ y : Fin n → Bool, indicator ((A.mulVec (fun i ↦ 3 + 2 * sign (y i))) i) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
    by_contra! hrow
    exact h (Matrix.det_eq_zero_of_row_eq_zero i hrow)
  let q (y : Fin n → Bool) := indicator ((A.mulVec (fun i ↦ 3 + 2 * sign (y i))) i)
  have hineq (y : Fin n → Bool) : (1 : ℝ) ≤ q y + q (flip j y) := by
    have hne := row_flip A i j hj y
    unfold q indicator
    split <;> split <;> norm_num
    exact (hne (by simp_all)).elim
  have hsum := sum_le_sum (fun y (_ : y ∈ (univ : Finset (Fin n → Bool))) ↦ hineq y)
  have he := Equiv.sum_comp ((flip_involutive j).toPerm) q
  change (∑ y, q (flip j y)) = ∑ y, q y at he
  rw [sum_add_distrib, he, ← two_mul] at hsum
  simpa [q] using hsum

/-- At least a quarter of the shifted sign vectors have squared image norm at least `2 * K^2`. -/
lemma spread {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) (K : ℕ)
    (hn : 8 * K ^ 2 ≤ n) (hk : 0 < K) :
    (1 : ℝ) / 4 ≤ (∑ y : Fin n → Bool,
      if 2 * (K : ℤ) ^ 2 ≤ ∑ i, ((A.mulVec (fun a ↦ 3 + 2 * sign (y a))) i) ^ 2 then
        (1 : ℝ) else 0) /
      Fintype.card (Fin n → Bool) := by
  classical
  let r (i : Fin n) (y : Fin n → Bool) := (A.mulVec (fun i ↦ 3 + 2 * sign (y i))) i
  let q (y : Fin n → Bool) := ∑ i : Fin n, indicator (r i y)
  let g (y : Fin n → Bool) : ℝ := if 2 * (K : ℤ) ^ 2 ≤ ∑ i, (r i y) ^ 2 then 1 else 0
  let N : ℝ := Fintype.card (Fin n → Bool)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := Fin n → Bool)
  have hn' : (8 : ℝ) * (K : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hlo : (n : ℝ) * N ≤ 2 * ∑ y, q y := by
    have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) ↦ row_mean A h i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    rw [← mul_sum, sum_comm] at hh
    exact hh
  have hpoint (y : Fin n → Bool) : q y ≤ (n : ℝ) / 4 + n * g y := by
    unfold g
    split
    · have hh : q y ≤ n := by
        calc
          q y ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum (fun i _ ↦ indicator_le_one (r i y))
          _ = _ := by simp
      linarith
    · rename_i hy
      have hsq : q y ≤ (((∑ i, (r i y) ^ 2) : ℤ) : ℝ) := by
        push_cast
        exact sum_le_sum (fun i _ ↦ by simpa only [Int.cast_pow] using indicator_le_sq (r i y))
      have hlt : (((∑ i, (r i y) ^ 2) : ℤ) : ℝ) < 2 * (K : ℝ) ^ 2 := by
        exact_mod_cast (lt_of_not_ge hy)
      linarith
  have hhi := sum_le_sum (fun y (_ : y ∈ (univ : Finset (Fin n → Bool))) ↦ hpoint y)
  rw [sum_add_distrib, ← mul_sum] at hhi
  simp only [sum_const, card_univ, nsmul_eq_mul] at hhi
  change (∑ y, q y) ≤ N * ((n : ℝ) / 4) + n * ∑ y, g y at hhi
  change (1 : ℝ) / 4 ≤ (∑ y, g y) / N
  apply (le_div_iff₀ hN).2
  apply (le_of_mul_le_mul_left ?_ hnpos)
  nlinarith [hlo, hhi]

end TLMC.P00000000072.Spread
