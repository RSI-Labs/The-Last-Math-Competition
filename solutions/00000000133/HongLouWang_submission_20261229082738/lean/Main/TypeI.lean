import Mathlib

namespace TLMC.P00000000133

open Finset

/-- Summation by parts for a nonnegative increasing weight and bounded partial sums. -/
private theorem weightedRange (f : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) (B W : ℝ)
    (hf : Monotone f) (hf₀ : 0 ≤ f 0) (hfW : f (N - 1) ≤ W)
    (hg : ∀ n, ‖∑ i ∈ range n, g i‖ ≤ B) :
    ‖∑ i ∈ range N, f i • g i‖ ≤ 2 * W * B := by
  rw [sum_range_by_parts]
  have hB := (norm_nonneg _).trans (hg 0)
  have hs (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : ‖c • ∑ i ∈ range n, g i‖ ≤ c * B :=
    calc
      _ = c * ‖∑ i ∈ range n, g i‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg n) hc
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ f (N - 1) * B + ∑ i ∈ range (N - 1), (f (i + 1) - f i) * B :=
      add_le_add (hs _ (hf₀.trans (hf (Nat.zero_le _))) N)
        (norm_sum_le_of_le _ fun i _ ↦ hs _ (sub_nonneg.mpr (hf (Nat.le_succ i))) (i + 1))
    _ = (f (N - 1) + (f (N - 1) - f 0)) * B := by rw [← sum_mul, sum_range_sub, add_mul]
    _ ≤ 2 * W * B := mul_le_mul_of_nonneg_right (by linarith) hB

/-- Shift the geometric sums to start at one, then apply the weighted estimate. -/
private theorem weightedIcc (w : ℕ → ℝ) (N m : ℕ) (z : ℂ) (B W : ℝ)
    (hw : Monotone fun i ↦ w (1 + i)) (hw₁ : 0 ≤ w 1) (hwW : w (1 + (N - 1)) ≤ W)
    (hz : ‖z‖ = 1) (hg : ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (m * i)‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, (w n : ℂ) * z ^ (m * n)‖ ≤ 2 * W * B := by
  rw [← Ico_succ_right_eq_Icc, Nat.succ_eq_succ, sum_Ico_eq_sum_range, Nat.succ_sub_one]
  have hshift (n : ℕ) : ‖∑ i ∈ range n, z ^ (m * (1 + i))‖ ≤ B := by
    simpa only [mul_add, pow_add, ← mul_sum, norm_mul, norm_pow, hz, one_pow, one_mul] using hg n
  simpa only [Complex.real_smul] using weightedRange _ _ N B W hw hw₁ hwW hshift

private theorem typeIWeighted (T : ℕ) (hT : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d * i)‖ ≤ 8 * (T : ℝ) * d)
    (a : ℕ → ℂ) (ha : ∀ m ∈ Icc 1 (T ^ 88), ‖a m‖ ≤ (T : ℝ) ^ 2)
    (w : ℕ → ℝ) (hw : Monotone fun i ↦ w (1 + i)) (hw₁ : 0 ≤ w 1)
    (hwT : w (T ^ 200) ≤ T) :
    ‖∑ m ∈ Icc 1 (T ^ 88), ∑ n ∈ Icc 1 (T ^ 200 / m),
      a m * (w n : ℂ) * z ^ (m * n)‖ ≤ (T : ℝ) ^ 195 := by
  have h₁ : 1 ≤ T := le_trans (by decide : 1 ≤ 1000) hT
  have hwM (m : ℕ) : w (1 + (T ^ 200 / m - 1)) ≤ T := by
    have H := Nat.div_le_self (T ^ 200) m
    have hpow : 1 ≤ T ^ 200 := Nat.one_le_pow _ _ h₁
    have htop : 1 + (T ^ 200 - 1) = T ^ 200 := by omega
    exact (hw (Nat.sub_le_sub_right H 1)).trans ((congrArg w htop).trans_le hwT)
  have hinner (m : ℕ) (hm : m ∈ Icc 1 (T ^ 88)) :
      ‖∑ n ∈ Icc 1 (T ^ 200 / m), a m * (w n : ℂ) * z ^ (m * n)‖ ≤
        (T : ℝ) ^ 2 * (2 * T * (8 * T * (T : ℝ) ^ 88)) := by
    have hb := weightedIcc w _ m z _ T hw hw₁ (hwM m) hz (hg m (mem_Icc.mp hm).1)
    have hm' : (m : ℝ) ≤ (T : ℝ) ^ 88 := by exact_mod_cast (mem_Icc.mp hm).2
    simp only [mul_assoc (a m), ← mul_sum, norm_mul]
    exact mul_le_mul (ha m hm) (hb.trans (by gcongr)) (norm_nonneg _) (sq_nonneg _)
  refine (norm_sum_le_of_le _ hinner).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
  have h₁₆ : (16 : ℝ) ≤ T := by exact_mod_cast (show 16 ≤ T by omega)
  calc
    _ = 16 * (T : ℝ) ^ 180 := by ring
    _ ≤ (T : ℝ) * (T : ℝ) ^ 180 := mul_le_mul_of_nonneg_right h₁₆ (by positivity)
    _ = (T : ℝ) ^ 181 := by ring
    _ ≤ (T : ℝ) ^ 195 := pow_le_pow_right₀ (by exact_mod_cast h₁) (by decide)

/-- Type I estimate with a logarithmic weight on the inner variable. -/
theorem typeI (T : ℕ) (hT : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d * i)‖ ≤ 8 * (T : ℝ) * d)
    (hl : Real.log ((T : ℝ) ^ 200) ≤ T) (a : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 (T ^ 88), ‖a m‖ ≤ (T : ℝ) ^ 2) :
    ‖∑ m ∈ Icc 1 (T ^ 88), ∑ n ∈ Icc 1 (T ^ 200 / m),
      a m * (Real.log n : ℂ) * z ^ (m * n)‖ ≤ (T : ℝ) ^ 195 := by
  refine typeIWeighted T hT z hz hg a ha (fun n ↦ Real.log n) ?_
    (Real.log_natCast_nonneg 1) (by simpa only [Nat.cast_pow] using hl)
  exact fun _ _ hij ↦ Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_left hij 1))

/-- Type I estimate without a logarithmic weight. -/
theorem typeI' (T : ℕ) (hT : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d * i)‖ ≤ 8 * (T : ℝ) * d)
    (a : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 (T ^ 88), ‖a m‖ ≤ (T : ℝ) ^ 2) :
    ‖∑ m ∈ Icc 1 (T ^ 88), ∑ n ∈ Icc 1 (T ^ 200 / m),
      a m * z ^ (m * n)‖ ≤ (T : ℝ) ^ 195 := by
  have h₁ : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  simpa only [Complex.ofReal_one, mul_one] using
    typeIWeighted T hT z hz hg a ha (fun _ ↦ 1) monotone_const zero_le_one h₁

end TLMC.P00000000133
