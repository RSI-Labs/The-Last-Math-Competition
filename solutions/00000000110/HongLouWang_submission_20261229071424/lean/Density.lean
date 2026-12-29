module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace TLMC.P00000000110

open Filter Real

theorem density (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (4 : ℝ) * N ≤ (↑(Nat.primeCounting N) : ℝ) * (N : ℝ) ^ ε := by
  filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop he).bound (show 0 < log 2 / 4 by positivity))] with N hN hlog
  have hlogN : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpow : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg (le_of_lt hlogN), Real.norm_of_nonneg hpow] at hlog
  have hkey : 4 * log (N : ℝ) ≤ log 2 * (N : ℝ) ^ ε := by
    nlinarith [hlog]
  have hpi := Chebyshev.pi_ge_of_four_le hN
  have hpi' := mul_le_mul_of_nonneg_right hpi hpow
  apply le_trans ?_ hpi'
  calc
    4 * (N : ℝ) = (4 * (N : ℝ) * log (N : ℝ)) / log (N : ℝ) := by
      field_simp
    _ ≤ ((N : ℝ) * log 2 * (N : ℝ) ^ ε) / log (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlogN.le
      nlinarith [mul_le_mul_of_nonneg_left hkey (show 0 ≤ (N : ℝ) by positivity)]
    _ = ((N : ℝ) * log 2 / log (N : ℝ)) * (N : ℝ) ^ ε := by ring

end TLMC.P00000000110
