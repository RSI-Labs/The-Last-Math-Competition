import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Sparse1207

theorem nat_log_bound_real (n : ℕ) (hn : 2 ≤ n) :
    ((4 * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (8 / Real.log 2) * Real.log n := by
  let k := Nat.log 2 n
  have hn0 : n ≠ 0 := by omega
  have hkpos : 0 < k := Nat.log_pos (by decide : 1 < 2) hn
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  have hrealpow : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hrealpow
    rw [Real.log_pow] at h
    simpa [k, mul_comm] using h
  have hratio : (k : ℝ) ≤ Real.log n / Real.log 2 :=
    (le_div_iff₀ hlog2pos).2 (by simpa [mul_comm] using hlog)
  have hsmall : 4 * (k + 1) ≤ 8 * k := by omega
  calc
    ((4 * (Nat.log 2 n + 1) : ℕ) : ℝ) = (4 * (k + 1) : ℝ) := by simp [k]
    _ ≤ 8 * (k : ℝ) := by exact_mod_cast hsmall
    _ ≤ 8 * (Real.log n / Real.log 2) := by
      exact mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ = (8 / Real.log 2) * Real.log n := by ring

end Sparse1207
