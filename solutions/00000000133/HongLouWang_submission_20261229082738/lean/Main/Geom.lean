import Mathlib

namespace TLMC.P00000000133

open Finset Real
open scoped goldenRatio

noncomputable def wave (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

private theorem geom_bound (z : ℂ) (A : ℝ) (hz : ‖z‖ = 1) (ha : 0 ≤ A)
    (hl : 1 ≤ A * ‖z - 1‖) (n : ℕ) : ‖∑ i ∈ range n, z ^ i‖ ≤ 2 * A := by
  calc
    _ ≤ ‖∑ i ∈ range n, z ^ i‖ * (A * ‖z - 1‖) := le_mul_of_one_le_right (norm_nonneg _) hl
    _ = ‖(∑ i ∈ range n, z ^ i) * (z - 1)‖ * A := by rw [norm_mul, mul_comm A, mul_assoc]
    _ = ‖z ^ n - 1‖ * A := by rw [geom_sum_mul]
    _ ≤ (‖z ^ n‖ + ‖(1 : ℂ)‖) * A := mul_le_mul_of_nonneg_right (norm_sub_le _ _) ha
    _ = 2 * A := by simp [norm_pow, hz, one_add_one_eq_two]

private theorem golden_norm (n : ℕ) (hn : 0 < n) (a : ℤ) : 1 ≤ |φ * n - a| * |ψ * n - a| := by
  have h : (φ * n - a) * (ψ * n - a) = ↑(a ^ 2 - a * (n : ℤ) - (n : ℤ) ^ 2) := by
    push_cast
    linear_combination (n : ℝ) ^ 2 * goldenRatio_mul_goldenConj -
      (a : ℝ) * n * goldenRatio_add_goldenConj
  have hne := mul_ne_zero (sub_ne_zero.mpr ((goldenRatio_irrational.mul_natCast hn.ne').ne_int a))
    (sub_ne_zero.mpr ((goldenConj_irrational.mul_natCast hn.ne').ne_int a))
  rw [h, Ne, Int.cast_eq_zero] at hne
  rw [← abs_mul, h]
  exact_mod_cast Int.one_le_abs hne

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

theorem wave_nat (x : ℝ) (n : ℕ) : wave (x * n) = wave x ^ n := by
  simp only [wave, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simpa only [wave, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * π * x)

private theorem wave_shift (x : ℝ) (a : ℤ) : wave x = wave (x - a) := by
  have ha : wave a = 1 := by
    rw [wave, Complex.ofReal_intCast, show 2 * (π : ℂ) * a * Complex.I =
      a * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  simpa only [sub_add_cancel, ha, mul_one] using wave_add (x - a) a

private theorem wave_round (x : ℝ) : 4 * |x - round x| ≤ ‖wave x - 1‖ := by
  let t := x - round x
  have harg : |π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le
  have hs := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at hs
  rw [wave_shift x (round x), show wave t = Complex.exp (Complex.I * ↑(2 * π * t)) by
    simp only [wave, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm Complex.I],
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * t / 2 = π * t by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 4 * |t| ≤ 2 * |sin (π * t)|
  linarith

theorem wave_dist (x : ℝ) : ∃ a : ℤ, 4 * |x - a| ≤ ‖wave x - 1‖ := ⟨round x, wave_round x⟩

theorem wave_lower (n : ℕ) (hn : 0 < n) : 1 ≤ (n : ℝ) * ‖wave (φ*n) - 1‖ := by
  let a := round (φ * n)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : |φ * n - a| ≤ 1 / 2 := abs_sub_round _
  have hb : |ψ * n - a| ≤ 4 * (n : ℝ) := by
    have hl := mul_le_mul_of_nonneg_right neg_one_lt_goldenConj.le (Nat.cast_nonneg (α := ℝ) n)
    have hu := mul_le_mul_of_nonneg_right goldenRatio_lt_two.le (Nat.cast_nonneg (α := ℝ) n)
    have hm := mul_le_mul_of_nonneg_right (goldenConj_neg.trans goldenRatio_pos).le
      (Nat.cast_nonneg (α := ℝ) n)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
  calc
    1 ≤ _ := golden_norm n hn a
    _ ≤ |φ * n - a| * (4 * (n : ℝ)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = n * (4 * |φ * n - a|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (wave_round _) (Nat.cast_nonneg _)

theorem wave_geom (T h : ℕ) (hh : 0 < h) (ht : h ≤ T) :
    ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, wave (φ*h) ^ (d*i)‖ ≤ 8 * (T : ℝ) * d := by
  intro d hd n
  simp only [pow_mul, ← wave_nat (φ * h) d, mul_assoc, ← Nat.cast_mul]
  refine (geom_bound _ _ (wave_norm _) (Nat.cast_nonneg _)
    (wave_lower _ (Nat.mul_pos hh hd)) n).trans ?_
  gcongr
  norm_num

end TLMC.P00000000133
