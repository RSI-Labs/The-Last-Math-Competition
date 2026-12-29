import Mathlib

namespace TLMC.P00000000133

open Finset Real
open scoped goldenRatio

private theorem digit_le_top {n i : ℕ} (hi : i ∈ n.zeckendorf) : i ≤ n.greatestFib :=
  Nat.le_greatestFib.mpr <| calc
    Nat.fib i ≤ (n.zeckendorf.map Nat.fib).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
    _ = n := Nat.sum_zeckendorf_fib n

private theorem top_mem {n : ℕ} (hn : 0 < n) : n.greatestFib ∈ n.zeckendorf := by
  rw [Nat.zeckendorf_of_pos hn]
  exact List.mem_cons_self

private theorem digits_base (s : Finset ℕ) (l : ℕ) (r : ℝ) (hr : 1 < r)
    (hs : ∀ n ∈ s, 0 < n → False) :
    ∑ n ∈ s, (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ l := by
  have sub : s ⊆ {0} := fun n hn ↦ mem_singleton.mpr (Nat.eq_zero_of_not_pos (hs n hn))
  calc
    _ ≤ ∑ n ∈ ({0} : Finset ℕ), (r ^ 2 - r) ^ n.zeckendorf.length :=
      sum_le_sum_of_subset_of_nonneg sub fun n _ _ ↦ pow_nonneg (by nlinarith) _
    _ ≤ r ^ l := by simpa using (one_le_pow₀ hr.le : 1 ≤ r ^ l)

private theorem digits_aux (s : Finset ℕ) (k l : ℕ) (r : ℝ) (hr : 1 < r)
    (hs : ∀ n ∈ s, ∀ i ∈ n.zeckendorf, k + 2 ≤ i ∧ i < k + l + 1) :
    ∑ n ∈ s, (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ l := by
  induction l using Nat.twoStepInduction generalizing s with
  | zero | one =>
    exact digits_base s _ r hr fun n hn hpos ↦ by have := hs n hn _ (top_mem hpos); omega
  | more l ih₀ ih₁ =>
    let t := k + l + 2
    let a := s.filter (fun n ↦ n.greatestFib = t)
    let b := s.filter (fun n ↦ ¬n.greatestFib = t)
    let dropTop := fun n : ℕ ↦ n - t.fib
    have hinj : Set.InjOn dropTop ↑a := by
      intro n hn m hm
      exact (tsub_left_inj (Nat.le_greatestFib.mp (mem_filter.mp hn).2.ge)
        (Nat.le_greatestFib.mp (mem_filter.mp hm).2.ge)).mp
    have hdrop (n : ℕ) (hn : n ∈ a) : n.zeckendorf = t :: (dropTop n).zeckendorf ∧
        (dropTop n).greatestFib ≤ k + l := by
      have ht := (mem_filter.mp hn).2
      have hn' := Nat.greatestFib_pos.mp (show 0 < n.greatestFib by omega)
      exact ⟨by rw [Nat.zeckendorf_of_pos hn', ht], by
        simpa [ht, t, dropTop] using Nat.greatestFib_sub_fib_greatestFib_le_greatestFib hn'.ne'⟩
    have ha := ih₀ (a.image dropTop) (by
      intro m hm i hi
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have hin : i ∈ n.zeckendorf := (hdrop n hn).1.symm ▸ List.mem_cons_of_mem _ hi
      exact ⟨(hs n (mem_filter.mp hn).1 i hin).1,
        Nat.lt_succ_of_le ((digit_le_top hi).trans (hdrop n hn).2)⟩)
    have hb := ih₁ b (by
      intro n hn i hi
      obtain ⟨hn, hne⟩ := mem_filter.mp hn
      have hg := digit_le_top hi
      have hlow := (hs n hn i hi).1
      have hhigh := (hs n hn _ (top_mem (show 0 < n from
        Nat.greatestFib_pos.mp (by omega)))).2
      exact ⟨hlow, by omega⟩)
    have heq : ∑ n ∈ a, (r ^ 2 - r) ^ n.zeckendorf.length =
        (r ^ 2 - r) * ∑ m ∈ a.image dropTop, (r ^ 2 - r) ^ m.zeckendorf.length := by
      rw [sum_image hinj, mul_sum]
      exact sum_congr rfl fun n hn ↦ by rw [(hdrop n hn).1, List.length_cons, pow_succ']
    rw [← sum_filter_add_sum_filter_not s (fun n ↦ n.greatestFib = t), heq]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (by nlinarith : 0 ≤ r ^ 2 - r)) hb).trans_eq
      (by ring)

/-- Weighted counting bound for Zeckendorf representations supported on `l` indices. -/
theorem digits (s : Finset ℕ) (k l : ℕ) (r : ℝ) (hr : 1 < r)
    (hs : ∀ n ∈ s, ∀ i ∈ n.zeckendorf, k + 2 ≤ i ∧ i < k + l + 2) :
    ∑ n ∈ s, (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ (l + 1) :=
  digits_aux s k (l + 1) r hr hs

/-- The size of an integer limits the indices in its Zeckendorf expansion. -/
theorem digit_lt (n m : ℕ) (h : (n : ℝ) ≤ φ ^ m) : ∀ i ∈ n.zeckendorf, i < m + 4 := by
  have hφ : φ ^ m ≤ (Nat.fib (m + 2) : ℝ) := by
    rw [← fib_succ_sub_goldenConj_mul_fib, Nat.fib_add_two, Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right neg_one_lt_goldenConj.le
      (Nat.cast_nonneg (α := ℝ) (Nat.fib m))]
  have hn : n ≤ Nat.fib (m + 2) := by exact_mod_cast h.trans hφ
  have htop : n.greatestFib < m + 4 := Nat.greatestFib_lt.mpr <|
    hn.trans_lt ((Nat.fib_lt_fib (by omega : 2 ≤ m + 2)).mpr (by omega))
  exact fun _ hi ↦ (digit_le_top hi).trans_lt htop

end TLMC.P00000000133
