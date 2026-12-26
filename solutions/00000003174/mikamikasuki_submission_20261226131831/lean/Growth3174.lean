import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Filter Asymptotics

namespace Recovery3174

theorem growth (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * Real.log ((n : ℝ) ^ 2) < n := by
  let ε : ℝ := 1 / (4 * (|C| + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hevent : ∀ᶠ x : ℝ in atTop, |Real.log x| ≤ ε * |x| := by
    simpa [Real.norm_eq_abs] using Real.isLittleO_log_id_atTop.bound hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 hevent
  obtain ⟨n, hn⟩ := exists_nat_gt (max M (N : ℝ))
  have hnM : M ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_of_lt hn)
  have hnN : (N : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) (le_of_lt hn)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ max M (N : ℝ)) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hnNat : 0 < n := by exact_mod_cast hnpos
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnNat.ne')
  have hlog := hM (n : ℝ) hnM
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogbound : Real.log (n : ℝ) ≤ ε * (n : ℝ) := by
    have := hlog
    rw [abs_of_nonneg hlogn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))] at this
    exact this
  have hcoef : 2 * |C| * ε < 1 := by
    calc
      2 * |C| * ε = (2 * |C|) / (4 * (|C| + 1)) := by
        simp [ε, div_eq_mul_inv, mul_assoc]
      _ < 1 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
  have hC : C ≤ |C| := le_abs_self C
  have hscaled : 2 * |C| * Real.log (n : ℝ) ≤ 2 * |C| * (ε * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogbound (by positivity)
  refine ⟨n, ?_, ?_⟩
  · exact_mod_cast hnN
  · rw [Real.log_pow]
    calc
      C * (2 * Real.log (n : ℝ)) ≤ |C| * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = 2 * |C| * Real.log (n : ℝ) := by ring
      _ ≤ 2 * |C| * (ε * (n : ℝ)) := hscaled
      _ < (n : ℝ) := by nlinarith [hcoef, hnpos]

end Recovery3174
