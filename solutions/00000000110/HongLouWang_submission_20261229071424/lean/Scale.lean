module

public import Density

public section

namespace TLMC.P00000000110

open Real

theorem scale (h N : ℕ) (hh : 2 ≤ h) (hn : 2 ^ h ≤ N) :
    ∃ k : ℕ, 0 < k ∧ (2 ^ k) ^ h ≤ N ∧
      (N : ℝ) ^ (1 / (h : ℝ)) ≤ 2 * ((2 : ℝ) ^ k) := by
  let k : ℕ := Nat.log (2 ^ h) N
  have hh0 : h ≠ 0 := by omega
  have hbase : 1 < (2 : ℕ) ^ h := Nat.one_lt_pow hh0 Nat.one_lt_two
  refine ⟨k, Nat.log_pos hbase hn, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_log_le_self (2 ^ h) (by omega)
  · have hub : N ≤ (2 ^ h) ^ (k + 1) := (Nat.lt_pow_succ_log_self hbase N).le
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_succ'] at hub
    calc
      (N : ℝ) ^ (1 / (h : ℝ)) ≤ ((2 * (2 : ℝ) ^ k) ^ h) ^ (1 / (h : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hub) (by positivity)
      _ = 2 * (2 : ℝ) ^ k := by
        rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hh0]

end TLMC.P00000000110
