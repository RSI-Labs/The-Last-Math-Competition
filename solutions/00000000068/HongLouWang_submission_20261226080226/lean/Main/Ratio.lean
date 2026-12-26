import Mathlib
import Main.Count

namespace TLMC.P00000000068

open Filter Topology

/-- For a positive integer slope, a binomial coefficient of fixed order, scaled by
that power of the input, tends to the slope to that power divided by the factorial. -/
private theorem tendsto_normalized_choose (a b k : ℕ) (ha : 0 < a) :
    Tendsto (fun s : ℕ ↦ ((a * s + b).choose k : ℝ) / (s : ℝ) ^ k)
      atTop (𝓝 ((a : ℝ) ^ k / (k.factorial : ℝ))) := by
  have hinv : Tendsto (fun s : ℕ ↦ (s : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hfactor (i : ℕ) : Tendsto (fun s : ℕ ↦ (a : ℝ) + ((b : ℝ) - i) / (s : ℝ))
      atTop (𝓝 (a : ℝ)) := by
    simpa only [← div_eq_mul_inv, mul_zero, add_zero] using
      ((hinv.const_mul ((b : ℝ) - i)).const_add (a : ℝ))
  have hprod := tendsto_finsetProd (Finset.range k) (fun i _ ↦ hfactor i)
  have hscaled : Tendsto (fun s : ℕ ↦
      (∏ i ∈ Finset.range k, ((a : ℝ) + ((b : ℝ) - i) / (s : ℝ))) / (k.factorial : ℝ))
      atTop (𝓝 ((a : ℝ) ^ k / (k.factorial : ℝ))) := by
    simpa only [Finset.prod_const, Finset.card_range] using hprod.div_const (k.factorial : ℝ)
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 k)] with s hs
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hsb := Nat.le_mul_of_pos_left s ha
  calc
    (∏ i ∈ Finset.range k, ((a : ℝ) + ((b : ℝ) - i) / (s : ℝ))) / (k.factorial : ℝ) =
        (∏ i ∈ Finset.range k, ((a * s + b - i : ℕ) : ℝ) / (s : ℝ)) / (k.factorial : ℝ) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.cast_sub (show i ≤ a * s + b by omega), Nat.cast_add, Nat.cast_mul,
        show (a : ℝ) * s + b - i = (a : ℝ) * s + (b - i) by ring,
        add_div, mul_div_cancel_right₀ _ hs0]
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-- The family of binomial coefficient inequalities implies the sharp lower bound. -/
theorem ratio_lower (n q c : ℕ)
    (h : ∀ s : ℕ, 0 < s →
      2 * q ^ (n + 1) * (s + n).choose (n + 1) ≤ c * (2 * s + 2 * n).choose (n + 1)) :
    (q : ℝ) ^ (n + 1) / 2 ^ n ≤ c := by
  have hl := (tendsto_normalized_choose 1 n (n + 1) (by decide)).const_mul (2 * (q : ℝ) ^ (n + 1))
  simp only [Nat.cast_one, one_mul, one_pow] at hl
  have hr := (tendsto_normalized_choose 2 (2 * n) (n + 1) (by decide)).const_mul (c : ℝ)
  simp only [Nat.cast_ofNat] at hr
  have hlim := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with s hs
    have hreal : (2 : ℝ) * (q : ℝ) ^ (n + 1) * ((s + n).choose (n + 1) : ℝ) ≤
        (c : ℝ) * ((2 * s + 2 * n).choose (n + 1) : ℝ) := by
      exact_mod_cast h s (Nat.succ_le_iff.mp hs)
    simpa only [Pi.le_def, ← mul_div_assoc] using
      div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ (s : ℝ) ^ (n + 1)))
  rw [← mul_div_assoc, ← mul_div_assoc] at hlim
  have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hnum := (div_le_div_iff_of_pos_right hfac).1 hlim
  rw [mul_one, pow_succ' (2 : ℝ) n] at hnum
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).2
  rw [show (c : ℝ) * (2 * 2 ^ n) = 2 * ((c : ℝ) * 2 ^ n) by ring] at hnum
  exact le_of_mul_le_mul_left hnum (by norm_num)

end TLMC.P00000000068
