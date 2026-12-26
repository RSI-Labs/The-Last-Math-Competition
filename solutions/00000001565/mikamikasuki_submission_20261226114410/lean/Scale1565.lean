import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open Filter Topology

namespace Scale1565

theorem tendsto_sqrt_log_div_atTop :
    Tendsto (fun d : ℕ => Real.sqrt (Real.log (d : ℝ)) / (d : ℝ)) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun d => Real.sqrt (Real.log (d : ℝ)) / (d : ℝ)
  let g : ℕ → ℝ := fun d => 1 / Real.sqrt (d : ℝ)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnonneg : ∀ᶠ d : ℕ in atTop, 0 ≤ f d := by
    filter_upwards [] with d
    dsimp [f]
    exact div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hle : ∀ᶠ d : ℕ in atTop, f d ≤ g d := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hx : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) := Real.log_le_self (Nat.cast_nonneg d)
    have hsqrt : Real.sqrt (Real.log (d : ℝ)) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hlog_le
    have hdiv : Real.sqrt (Real.log (d : ℝ)) / (d : ℝ) ≤ Real.sqrt (d : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right hsqrt hx.le
    simpa [f, g, Real.sqrt_div_self'] using hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Filter.Eventually.of_forall fun d => by
      have : 0 ≤ f d := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      simpa using this)
    hle

end Scale1565
