import Mathlib

namespace TLMC.P00000000133

open Real
open scoped goldenRatio

private lemma trail_mono {a b : ℕ} (h : a ≤ b) : |ψ| ^ b ≤ |ψ| ^ a :=
  pow_le_pow_of_le_one (abs_nonneg _)
    (by rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]) h

private lemma trail_pow (i : ℕ) : |ψ| ^ (i+1) + |ψ| ^ (i+2) = |ψ| ^ i := by
  rw [pow_succ, pow_add _ _ 2, ← mul_add, abs_of_neg goldenConj_neg, neg_sq, goldenConj_sq,
    neg_add_cancel_left, mul_one]

lemma trail_pair (n : ℕ) :
    (0 :: n.zeckendorf.reverse).Pairwise (fun a b ↦ a + 2 ≤ b) := by
  let : Trans (fun a b : ℕ ↦ b + 2 ≤ a) (fun a b : ℕ ↦ b + 2 ≤ a)
      (fun a b : ℕ ↦ b + 2 ≤ a) := ⟨by intros; omega⟩
  simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
    ((List.pairwise_reverse (R := fun a b : ℕ ↦ a + 2 ≤ b)).mpr
      (List.isChain_iff_pairwise.mp (Nat.isZeckendorfRep_zeckendorf n)))

private lemma trail_sum (l : List ℕ) (i : ℕ)
    (hl : (i :: l).Pairwise (fun a b ↦ a + 2 ≤ b)) :
    |(l.map (fun j ↦ ψ ^ j)).sum| ≤ |ψ| ^ (i + 1) := by
  induction l generalizing i with
  | nil => simp only [List.map_nil, List.sum_nil, abs_zero]; positivity
  | cons j l ih =>
    have hij := (List.pairwise_cons.mp hl).1 j List.mem_cons_self
    calc
      _ ≤ |ψ ^ j| + |(l.map (fun b ↦ ψ ^ b)).sum| := abs_add_le _ _
      _ ≤ |ψ| ^ (i + 2) + |ψ| ^ (i + 3) := add_le_add
        (by rw [abs_pow]; exact trail_mono hij)
        ((ih j hl.tail).trans (trail_mono (by omega)))
      _ = _ := trail_pow (i + 1)

private lemma trail_identity (l : List ℕ) :
    ((l.map (fun j ↦ Nat.fib (j+1))).sum : ℝ) - φ * (l.map Nat.fib).sum =
      (l.map (fun j ↦ ψ ^ j)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, add_sub_add_comm, ih,
      fib_succ_sub_goldenRatio_mul_fib]

/-- Strong approximation to an integer by `φ n` forces low Zeckendorf digits to vanish. -/
theorem trailing (k n : ℕ) (h : ∃ a : ℤ, |φ * n - a| < 1 / φ ^ (k+4)) :
    ∀ i ∈ n.zeckendorf, k+2 ≤ i := by
  obtain ⟨a, ha⟩ := h
  rw [one_div, ← inv_pow, inv_goldenRatio, ← abs_of_neg goldenConj_neg] at ha
  let m := (n.zeckendorf.reverse.map (fun j ↦ Nat.fib (j+1))).sum
  have hm : (m : ℝ) - φ * n = (n.zeckendorf.reverse.map (fun j ↦ ψ ^ j)).sum := by
    simpa only [m, List.map_reverse, List.sum_reverse, Nat.sum_zeckendorf_fib] using
      trail_identity n.zeckendorf.reverse
  have hp := trail_pair n
  have hma : |(m : ℝ) - a| < 1 := calc
    _ = |((m : ℝ) - φ * n) + (φ * n - a)| := by rw [sub_add_sub_cancel]
    _ ≤ |(m : ℝ) - φ * n| + |φ * n - a| := abs_add_le _ _
    _ < |ψ| ^ 1 + |ψ| ^ 2 := add_lt_add_of_le_of_lt
      (by rw [hm]; exact trail_sum _ 0 hp) (ha.trans_le (trail_mono (by omega)))
    _ = 1 := (trail_pow 0).trans (pow_zero _)
  have hma' : (m : ℤ) - a = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hma)
  have he : |(n.zeckendorf.reverse.map (fun j ↦ ψ ^ j)).sum| < |ψ| ^ (k + 4) := by
    rw [← hm, abs_sub_comm]
    simpa only [← sub_eq_zero.mp hma', Int.cast_natCast] using ha
  intro i hi
  replace hi := List.mem_reverse.mpr hi
  generalize n.zeckendorf.reverse = s at hp he hi
  cases s with
  | nil => simp at hi
  | cons j l =>
    have hj : j ≤ i := by
      rcases List.mem_cons.mp hi with rfl | hil
      · exact le_rfl
      · exact le_trans (Nat.le_add_right _ 2) ((List.pairwise_cons.mp hp.tail).1 i hil)
    by_contra! hi'
    have ht := trail_sum l j hp.tail
    apply he.not_ge
    calc
      _ ≤ |ψ| ^ (j + 2) := trail_mono (by omega)
      _ ≤ |ψ ^ j| - |(l.map (fun b ↦ ψ ^ b)).sum| := by
        rw [abs_pow]
        linarith [trail_pow j]
      _ ≤ _ := abs_sub_abs_le_abs_add _ _

end TLMC.P00000000133
