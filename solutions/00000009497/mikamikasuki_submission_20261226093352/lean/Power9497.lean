import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace Warning9497

theorem power_bound (q k : ℕ) (hk : 1 ≤ k) (hle : k ≤ q) :
    q ^ (k - 1) ≤ k ^ (q - 1) := by
  by_cases hk1 : k = 1
  · subst k
    simp
  by_cases hqk : q = k
  · subst q
    rfl
  have hklt : 1 < k := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨by omega, hk1⟩
  have hkq : k < q := lt_of_le_of_ne hle (Ne.symm hqk)
  have hsec : Real.log (q : ℝ) / ((q : ℝ) - 1) <
      Real.log (k : ℝ) / ((k : ℝ) - 1) := by
    have h := strictConcaveOn_log_Ioi.secant_strict_mono
      (a := (1 : ℝ)) (x := (k : ℝ)) (y := (q : ℝ))
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
      (by change (0 : ℝ) < (k : ℝ); exact_mod_cast Nat.zero_lt_of_lt hklt)
      (by change (0 : ℝ) < (q : ℝ); exact_mod_cast Nat.zero_lt_of_lt (lt_trans hklt hkq))
      (by exact_mod_cast (by omega : k ≠ 1))
      (by exact_mod_cast (by omega : q ≠ 1))
      (by exact_mod_cast hkq)
    simpa using h
  have hmul : Real.log (q : ℝ) * ((k : ℝ) - 1) <
      Real.log (k : ℝ) * ((q : ℝ) - 1) := by
    have hqcast : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_trans hklt hkq)
    have hkcast : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hklt
    have hqden : 0 < (q : ℝ) - 1 := by linarith
    have hkden : 0 < (k : ℝ) - 1 := by linarith
    exact (div_lt_div_iff₀ hqden hkden).mp hsec
  have hlogs : Real.log ((q : ℝ) ^ (k - 1)) ≤
      Real.log ((k : ℝ) ^ (q - 1)) := by
    rw [Real.log_pow, Real.log_pow]
    have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    have hqcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      simp
    rw [hkcast, hqcast]
    exact (show
      ((k : ℝ) - 1) * Real.log (q : ℝ) <
        ((q : ℝ) - 1) * Real.log (k : ℝ) from by
      calc
      ((k : ℝ) - 1) * Real.log (q : ℝ) = Real.log (q : ℝ) * ((k : ℝ) - 1) := by ring
      _ < Real.log (k : ℝ) * ((q : ℝ) - 1) := hmul
      _ = ((q : ℝ) - 1) * Real.log (k : ℝ) := by ring).le
  have hreal : (q : ℝ) ^ (k - 1) ≤ (k : ℝ) ^ (q - 1) :=
    (Real.log_le_log_iff (pow_pos (by exact_mod_cast Nat.zero_lt_of_lt (lt_trans hklt hkq)) _)
      (pow_pos (by exact_mod_cast Nat.zero_lt_of_lt hklt) _)).mp hlogs
  exact_mod_cast hreal

end Warning9497
