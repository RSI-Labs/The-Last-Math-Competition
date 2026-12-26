import Signal3181
import Moment3181
namespace TV3181
open Finset
noncomputable section

def tv {n : ℕ} (x : Fin (n+1) → ℝ) := ∑ i, |diff x i|

theorem unique {n : ℕ} (x y : Fin (n+1) → ℝ) (j : Fin n)
    (hx : ∀ i, i ≠ j → diff x i = 0)
    (h : measure4 n y = measure4 n x) (ht : tv y ≤ tv x) : y = x := by
  have hm : ∀ k : Fin 3, (∑ i, (i.val : ℝ)^k.val * diff y i) =
      ∑ i, (i.val : ℝ)^k.val * diff x i := fun k => congrFun (congrArg Prod.snd h) k
  have hs : (∑ i, diff y i) = diff x j := by
    have a := hm 0
    simp only [Fin.val_zero,pow_zero,one_mul] at a
    exact a.trans (sum_eq_single_of_mem j (mem_univ _) fun i _ hi => hx i hi)
  have hv : tv x = |diff x j| :=
    sum_eq_single_of_mem j (mem_univ _) fun i _ hi => by rw [hx i hi,abs_zero]
  let s : ℝ := if 0 ≤ diff x j then 1 else -1
  have hb (i : Fin n) : 0 ≤ |diff y i| - s * diff y i := by
    unfold s
    split <;> linarith [le_abs_self (diff y i), neg_le_abs (diff y i)]
  have hz : (∑ i, (|diff y i| - s * diff y i)) = 0 := by
    apply le_antisymm _ (sum_nonneg fun i _ => hb i)
    rw [sum_sub_distrib, ← mul_sum, hs]
    have he : s * diff x j = |diff x j| := by
      unfold s
      split
      next ha => rw [abs_of_nonneg ha, one_mul]
      next ha => rw [abs_of_neg (lt_of_not_ge ha), neg_one_mul]
    rw [he, sub_nonpos]
    exact ht.trans_eq hv
  have ha (i : Fin n) : |diff y i| = s * diff y i :=
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).mp hz i (mem_univ _))
  have hw : (∑ i, ((i.val : ℝ)-j.val)^2 * |diff y i|) = 0 := by
    simp_rw [ha, mul_left_comm _ s]
    rw [← mul_sum, centered _ _ j hx hm, mul_zero]
  have ho (i : Fin n) (hi : i ≠ j) : diff y i = 0 := by
    have hi' : (i.val : ℝ) ≠ j.val := by exact_mod_cast (Fin.val_ne_of_ne hi)
    have hi0 := (sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (sq_nonneg ((k.val : ℝ)-j.val)) (abs_nonneg (diff y k)))).mp hw i (mem_univ _)
    exact abs_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hi')))
  apply recover x y (congrArg Prod.fst h)
  funext i
  by_cases hi : i = j
  · subst i
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hne => ho i hne)] at hs
    exact hs
  · rw [ho i hi, hx i hi]
#print axioms unique
end
end TV3181

namespace TV3181
open Filter
theorem disproof (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ 4 < c * Real.log ((n : ℝ)+1) ∧
    ∃ A : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ × (Fin 3 → ℝ),
      ∀ x y (j : Fin n), (∀ i, i ≠ j → diff x i = 0) →
        A y = A x → tv y ≤ tv x → y = x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (Real.exp (4/c)))
  have h1 := (le_max_left _ _).trans_lt hn
  have h2 := (le_max_right _ _).trans_lt hn
  have hp : 0 < (n : ℝ) := (Real.exp_pos _).trans h2
  refine ⟨n, by exact_mod_cast h1.le, by exact_mod_cast hp, ?_, measure4 n, fun x y j => unique x y j⟩
  rw [mul_comm, ← div_lt_iff₀ hc, ← Real.exp_lt_exp, Real.exp_log (by positivity : 0 < (n:ℝ)+1)]
  linarith
#print axioms disproof
end TV3181
