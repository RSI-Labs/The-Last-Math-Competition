import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Brown4001

def proposed (d n : ℕ) := n.factorial * Nat.choose (d+n-1) n

theorem proposed_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < proposed d n :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))

theorem step {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (n+1) * proposed d n ≤ proposed d (n+1) := by
  unfold proposed
  rw [Nat.factorial_succ,← mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show d+(n+1)-1 = d+n-1+1 by omega,Nat.choose_succ_succ]
  omega

theorem increasing {d : ℕ} (hd : 0 < d) : Monotone (proposed d) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (step hd n)

theorem no_recurrence {d : ℕ} (hd : 0 < d) (c : ℕ → ℂ) (hc : c 0 ≠ 0)
    (D N : ℕ) : ¬ ∀ n ≥ N, (∑ i ∈ Finset.range (D+1), c i * (proposed d (n-i) : ℂ)) = 0 := by
  intro h
  let S := Finset.range (D+1) \ {0}
  let B : ℝ := ∑ i ∈ S, ‖c i‖
  have hpos := norm_pos_iff.mpr hc
  obtain ⟨k,hk⟩ := exists_nat_gt (B / ‖c 0‖)
  let n := N+k
  have hbig : B < ‖c 0‖ * ((n : ℝ)+1) := by
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by dsimp [n]; omega)
    exact (div_lt_iff₀' hpos).mp (by linarith)
  have eq := h (n+1) (by dsimp [n]; omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos D) : 0 ∈ Finset.range (D+1)),
    Nat.sub_zero] at eq
  have hupper : ‖c 0‖ * (proposed d (n+1) : ℝ) ≤ B * (proposed d n : ℝ) := by
    rw [← Complex.norm_natCast,← Complex.norm_mul,eq_neg_of_add_eq_zero_left eq,norm_neg]
    unfold B S
    rw [Finset.sdiff_singleton_eq_erase,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [Complex.norm_mul,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hi0 := (Finset.mem_erase.mp hi).1
    exact_mod_cast increasing hd (show n+1-i ≤ n by omega)
  have hs : ((n : ℝ)+1) * (proposed d n : ℝ) ≤ (proposed d (n+1) : ℝ) := by
    exact_mod_cast step hd n
  have ht := mul_lt_mul_of_pos_right hbig (show 0 < (proposed d n : ℝ) by exact_mod_cast proposed_pos hd n)
  rw [mul_assoc] at ht
  exact ht.not_ge ((mul_le_mul_of_nonneg_left hs hpos.le).trans hupper)
end Brown4001
