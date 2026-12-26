import Mathlib

namespace TLMC.P00000000076

open Finset ArithmeticFunction

/-- Discrete partial summation, keeping the last boundary term separate. -/
private theorem decreasing_weight (N : ℕ) (a : ℕ → ℂ) (B : ℝ)
    (ha : ∀ x ≤ N, ‖∑ n ∈ Icc 1 x, a n‖ ≤ B)
    (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) :
    ‖∑ n ∈ Icc 1 N, w n • a n‖ ≤ w 0 * B :=
  let A (x : ℕ) := ∑ n ∈ Icc 1 x, a n
  let S (x : ℕ) := ∑ n ∈ Icc 1 x, w n • a n
  let R (x : ℕ) := S x - w x • A x
  have step (x : ℕ) : R (x + 1) = R x + (w x - w (x + 1)) • A x := by
    simp only [R, S, A, sum_Icc_succ_top (Nat.succ_pos x), smul_add, sub_smul]
    abel
  have bound : ∀ x ≤ N, ‖R x‖ ≤ (w 0 - w x) * B := by
    intro x
    induction x with
    | zero => simp [R, S, A]
    | succ x ih =>
      intro hx
      have hx' := (Nat.le_succ x).trans hx
      have hd := sub_nonneg.mpr (hw (Nat.le_succ x))
      calc
        ‖R (x + 1)‖ = ‖R x + (w x - w (x + 1)) • A x‖ := congrArg norm (step x)
        _ ≤ ‖R x‖ + ‖(w x - w (x + 1)) • A x‖ := norm_add_le _ _
        _ = ‖R x‖ + (w x - w (x + 1)) * ‖A x‖ := by rw [norm_smul_of_nonneg hd]
        _ ≤ (w 0 - w x) * B + (w x - w (x + 1)) * B :=
          add_le_add (ih hx') (mul_le_mul_of_nonneg_left (ha x hx') hd)
        _ = (w 0 - w (x + 1)) * B := by ring
  calc
    ‖S N‖ ≤ ‖R N‖ + ‖w N • A N‖ := norm_le_norm_sub_add _ _
    _ = ‖R N‖ + w N * ‖A N‖ := by rw [norm_smul_of_nonneg (hw0 N)]
    _ ≤ (w 0 - w N) * B + w N * B :=
      add_le_add (bound N le_rfl) (mul_le_mul_of_nonneg_left (ha N le_rfl) (hw0 N))
    _ = w 0 * B := by ring

/-- Chebyshev's estimate for the total weight of proper prime powers. -/
private theorem nonprime_weight (T X : ℕ) (ht : 2 ≤ T) (hx : X ≤ T ^ 1000) :
    (∑ n ∈ Icc 1 X with ¬Nat.Prime n, vonMangoldt n) ≤ 2000 * (T : ℝ) ^ 982 := by
  by_cases h : X = 0
  · simp [h]
  have ht1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr (le_trans (by decide) ht)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr h)
  have hxT : (X : ℝ) ≤ (T : ℝ) ^ 1000 := by exact_mod_cast hx
  have hs : Real.sqrt X ≤ (T : ℝ) ^ 500 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact hxT⟩
  have hl : Real.log X ≤ 1000 * (T : ℝ) := calc
    Real.log X ≤ Real.log ((T : ℝ) ^ 1000) := Real.log_le_log (by positivity) hxT
    _ = 1000 * Real.log T := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ 1000 * (T : ℝ) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by norm_num)
  have hi : Ioc 0 X = Icc 1 X := by
    ext n
    simp only [mem_Ioc, mem_Icc, Nat.succ_le_iff]
  calc
    _ = Chebyshev.psi X - Chebyshev.theta X := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hi]
    _ ≤ 2 * Real.sqrt X * Real.log X := Chebyshev.psi_sub_theta_le hx1
    _ ≤ 2 * (T : ℝ) ^ 500 * (1000 * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hl (Real.log_nonneg hx1)
        (by positivity)
    _ = 2000 * (T : ℝ) ^ 501 := by ring
    _ ≤ 2000 * (T : ℝ) ^ 982 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by decide)) (by norm_num)

/-- Remove the proper prime powers, then remove the logarithm by partial summation. -/
theorem unweight (T N : ℕ) (ht : 2 ≤ T) (hn : N ≤ T ^ 1000) (z : ℂ) (hz : ‖z‖ = 1)
    (hv : ∀ X : ℕ, X ≤ N →
      ‖∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℂ) * z ^ n‖ ≤
        20000 * (T : ℝ) ^ 982) :
    ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, z ^ p‖ ≤ 100000 * (T : ℝ) ^ 982 :=
  let f (n : ℕ) := (vonMangoldt n : ℂ) * z ^ n
  let a (n : ℕ) := if Nat.Prime n then f n else 0
  let w (n : ℕ) := (Real.log (max 2 (n : ℝ)))⁻¹
  have hp (n : ℕ) : 1 < max 2 (n : ℝ) := one_lt_two.trans_le (le_max_left _ _)
  have hw : Antitone w := fun i j hij ↦ inv_anti₀ (Real.log_pos (hp i))
    (Real.log_le_log (zero_lt_one.trans (hp i)) (max_le_max_left _ (Nat.cast_le.mpr hij)))
  have hw0 (n : ℕ) : 0 ≤ w n := inv_nonneg.mpr (Real.log_nonneg (hp n).le)
  have htwo : w 0 ≤ 2 := by
    simp only [w, Nat.cast_zero, max_eq_left (show (0 : ℝ) ≤ 2 by norm_num)]
    exact (inv_le_comm₀ (Real.log_pos one_lt_two) zero_lt_two).mpr
      (by linarith [Real.log_two_gt_d9])
  have ha (X : ℕ) (hx : X ≤ N) : ‖∑ n ∈ Icc 1 X, a n‖ ≤ 22000 * (T : ℝ) ^ 982 := by
    let s := (Icc 1 X).filter fun n ↦ ¬Nat.Prime n
    have herr : ‖∑ n ∈ s, f n‖ ≤ 2000 * (T : ℝ) ^ 982 := calc
      _ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
      _ = ∑ n ∈ s, vonMangoldt n := sum_congr rfl fun n _ ↦ by
        simp [f, norm_pow, hz, Real.norm_of_nonneg vonMangoldt_nonneg]
      _ ≤ _ := nonprime_weight T X ht (hx.trans hn)
    have heq : (∑ n ∈ Icc 1 X, a n) = (∑ n ∈ Icc 1 X, f n) - ∑ n ∈ s, f n := by
      simpa only [sum_filter, a, s] using
        eq_sub_of_add_eq (sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime f)
    calc
      _ = ‖(∑ n ∈ Icc 1 X, f n) - ∑ n ∈ s, f n‖ := congrArg norm heq
      _ ≤ ‖∑ n ∈ Icc 1 X, f n‖ + ‖∑ n ∈ s, f n‖ := norm_sub_le _ _
      _ ≤ 20000 * (T : ℝ) ^ 982 + 2000 * (T : ℝ) ^ 982 := add_le_add (hv X hx) herr
      _ = _ := by ring
  have hc (n : ℕ) : w n • a n = if Nat.Prime n then z ^ n else 0 := by
    by_cases h : Nat.Prime n
    · have h2 : 2 ≤ (n : ℝ) := by exact_mod_cast h.two_le
      simp only [a, h, ite_true, f, w, max_eq_right h2, vonMangoldt_apply_prime h,
        ← Complex.real_smul]
      exact inv_smul_smul₀ (Real.log_pos (one_lt_two.trans_le h2)).ne' _
    · simp [a, h]
  calc
    _ = ‖∑ n ∈ Icc 1 N, w n • a n‖ := by simp only [hc, sum_filter]
    _ ≤ w 0 * (22000 * (T : ℝ) ^ 982) := decreasing_weight N a _ ha w hw hw0
    _ ≤ 2 * (22000 * (T : ℝ) ^ 982) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ ≤ 100000 * (T : ℝ) ^ 982 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end TLMC.P00000000076
