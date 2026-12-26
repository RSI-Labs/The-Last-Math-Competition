module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000053

open Filter Real

private theorem small_log (D b c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, D + b * log x < c * x :=
  have h : Tendsto (fun x : ℝ ↦ (D + b * log x) / x) atTop (nhds 0) := by
    simpa only [id_eq, add_div, mul_div_assoc, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := D)).div_atTop (tendsto_id (α := ℝ) (x := atTop))).add
        (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul b)
  ((h.eventually_lt_const hc).and (eventually_gt_atTop 0)).mono fun _ hx ↦
    (div_lt_iff₀ hx.2).mp hx.1

private theorem large_power : ∀ n : ℕ, 10 ≤ n → 64 * n + 8 ≤ 2 ^ n :=
  Nat.le_induction (motive := fun n _ ↦ 64 * n + 8 ≤ 2 ^ n) (by decide)
    fun n hn ih ↦ calc
      64 * (n + 1) + 8 ≤ 2 ^ n * 2 := by omega
      _ = 2 ^ (n + 1) := (pow_succ 2 n).symm

private def threshold (n : ℕ) : ℕ := 4096 * 2 ^ n * n ^ 2

private theorem threshold_tendsto : Tendsto threshold atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n ↦ (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4096 * 2 ^ n))) tendsto_id

-- Compare the upper endpoint for k with the lower endpoint for R k, on the log scale.
private theorem log_gap (b D : ℝ) (hb : b < 3) :
    ∀ᶠ n : ℕ in atTop,
      D + b * log (threshold (n + 1)) < 3 * (n : ℝ) * log 2 - log 2 :=
  have h := small_log (D + b * log 4096 + 4 * log 2) (2 * b) ((3 - b) * log 2)
    (mul_pos (sub_pos.mpr hb) (log_pos (by norm_num)))
  have h' := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually h
  h'.mono fun n hn ↦
    have e : log (threshold (n + 1)) = log 4096 + ((n : ℝ) + 1) * log 2 +
        2 * log ((n : ℝ) + 1) := by
      simp only [threshold, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have h₁ : D + b * log 4096 + 4 * log 2 + 2 * b * log ((n : ℝ) + 1) <
        (3 - b) * log 2 * ((n : ℝ) + 1) := by
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using hn
    by linarith only [h₁, congrArg (b * ·) e]

private theorem lower_log (R : ℕ → ℕ)
    (hl : ∀ n q : ℕ, 1 ≤ n → q = 2 ^ n → 64 * n + 8 ≤ q →
      ∀ k, 4096 * q * n ^ 2 ≤ k → q ^ 3 ≤ 2 * R k)
    (a D : ℝ) (ha : a < 3) :
    ∀ᶠ k : ℕ in atTop, 0 < (R k : ℝ) ∧ D + a * log k < log (R k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (log_gap (max a 0) D (max_lt ha (by norm_num)))
  filter_upwards [eventually_ge_atTop (threshold (max N 10)), eventually_ge_atTop 1] with k hk hk1
  obtain ⟨n, hn, hn₁, hn₂⟩ := threshold_tendsto.exists_le_lt_succ hk
  have hn10 := (le_max_right N 10).trans hn
  have hR := hl n (2 ^ n) (by omega) rfl (large_power n hn10) k hn₁
  have hr : 0 < (R k : ℝ) := Nat.cast_pos.mpr (by
    have hp : 0 < (2 ^ n : ℕ) ^ 3 := by positivity
    omega)
  have hlR := log_le_log (by positivity) (show ((2 : ℝ) ^ n) ^ 3 ≤ 2 * R k by exact_mod_cast hR)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  refine ⟨hr, ?_⟩
  calc
    D + a * log k ≤ D + max a 0 * log k :=
      add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left a 0) (log_nonneg hk')) D
    _ ≤ D + max a 0 * log (threshold (n + 1)) := add_le_add_right
      (mul_le_mul_of_nonneg_left (log_le_log (by linarith) (Nat.cast_le.mpr hn₂.le))
        (le_max_right a 0)) D
    _ < 3 * (n : ℝ) * log 2 - log 2 := hN n ((le_max_left N 10).trans hn)
    _ ≤ log (R k) := by
      rw [log_mul (by norm_num) hr.ne', log_pow, log_pow, Nat.cast_ofNat] at hlR
      linarith only [hlR]

theorem growth (R : ℕ → ℕ) (hu : ∀ k, 1 ≤ k → R k ≤ k ^ 3)
    (hl : ∀ n q : ℕ, 1 ≤ n → q = 2 ^ n → 64 * n + 8 ≤ q →
      ∀ k, 4096 * q * n ^ 2 ≤ k → q ^ 3 ≤ 2 * R k) :
    Tendsto (fun k : ℕ ↦ Real.log (R k) / Real.log k) atTop (nhds 3) ∧
      (∀ a C : ℝ, a < 3 → ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ a < R k) := by
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    filter_upwards [lower_log R hl a 0 ha, eventually_gt_atTop 1] with k h hk
    exact (lt_div_iff₀ (log_pos (by exact_mod_cast hk : 1 < (k : ℝ)))).mpr
      (by simpa only [zero_add] using h.2)
  · intro a ha
    filter_upwards [lower_log R hl 0 0 (by norm_num), eventually_gt_atTop 1] with k h hk
    have hk' : 0 < log k := log_pos (by exact_mod_cast hk)
    have hi : (R k : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hu k hk.le
    have hj := log_le_log h.1 hi
    rw [log_pow, Nat.cast_ofNat] at hj
    exact lt_of_le_of_lt ((div_le_iff₀ hk').mpr hj) ha
  · intro a C ha
    filter_upwards [lower_log R hl a (log (max C 1)) ha, eventually_gt_atTop 0] with k h hk
    have hp := rpow_pos_of_pos (Nat.cast_pos.mpr hk : 0 < (k : ℝ)) a
    have hc : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 1) hp.le) ?_
    rw [← log_lt_log_iff (mul_pos hc hp) h.1, log_mul hc.ne' hp.ne',
      log_rpow (Nat.cast_pos.mpr hk)]
    exact h.2

end TLMC.P00000000053
