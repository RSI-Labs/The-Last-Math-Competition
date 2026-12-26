import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Lil4025

noncomputable section

/-- The normalization appearing in the signature LIL. -/
def lilRatio (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  |X t| / Real.sqrt (t * Real.log (Real.log t))

private theorem pow100_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ => (100 : ℝ) ^ n) Filter.atTop Filter.atTop := by
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ (100 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have hone : (1 : ℝ) ≤ (100 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        calc
          ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
          _ ≤ (100 : ℝ) ^ n + 1 := by linarith
          _ ≤ (100 : ℝ) ^ n * 100 := by nlinarith
          _ = (100 : ℝ) ^ (n + 1) := by rw [pow_succ]
  exact Filter.tendsto_atTop_mono hpow tendsto_natCast_atTop_atTop

private theorem lil_denominator_pos {t : ℝ} (ht : 100 ≤ t) :
    0 < Real.sqrt (t * Real.log (Real.log t)) := by
  have htpos : 0 < t := by linarith
  have hexp : Real.exp 1 < t := by
    exact lt_of_lt_of_le Real.exp_one_lt_three (by linarith)
  have hlog : 1 < Real.log t := (Real.lt_log_iff_exp_lt htpos).2 hexp
  have hloglog : 0 < Real.log (Real.log t) := Real.log_pos hlog
  exact Real.sqrt_pos.2 (mul_pos htpos hloglog)

/-- A finite real limsup below `4/5`, together with the explicit eventual
upper-boundedness needed by Mathlib's real-valued limsup theorem, gives the
same envelope along the exponentially spaced integer times. -/
theorem limsup_sampled_envelope (X : ℝ → ℝ)
    (hlim : Filter.limsup (lilRatio X) Filter.atTop = Real.sqrt (1 / 2 : ℝ))
    (hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (lilRatio X)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      |X ((100 : ℝ) ^ n)| ≤ (4 / 5 : ℝ) *
        Real.sqrt ((100 : ℝ) ^ n * Real.log (Real.log ((100 : ℝ) ^ n))) := by
  have hconstant : Real.sqrt (1 / 2 : ℝ) < (4 / 5 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlim_lt : Filter.limsup (lilRatio X) Filter.atTop < (4 / 5 : ℝ) := by
    rw [hlim]
    exact hconstant
  have heventually : ∀ᶠ t : ℝ in Filter.atTop, lilRatio X t < (4 / 5 : ℝ) :=
    Filter.eventually_lt_of_limsup_lt hlim_lt hbounded
  have hthreshold : ∃ T : ℝ, ∀ t, T ≤ t → lilRatio X t < (4 / 5 : ℝ) := by
    simpa only [Filter.eventually_atTop] using heventually
  obtain ⟨T, hT⟩ := hthreshold
  have htimes_T : ∀ᶠ n : ℕ in Filter.atTop, T ≤ (100 : ℝ) ^ n :=
    pow100_tendsto_atTop.eventually_ge_atTop T
  have htimes_100 : ∀ᶠ n : ℕ in Filter.atTop, 100 ≤ (100 : ℝ) ^ n :=
    pow100_tendsto_atTop.eventually_ge_atTop 100
  filter_upwards [htimes_T, htimes_100] with n hnT hn100
  have hratio := hT ((100 : ℝ) ^ n) hnT
  have hden := lil_denominator_pos hn100
  have hmul : |X ((100 : ℝ) ^ n)| < (4 / 5 : ℝ) *
      Real.sqrt ((100 : ℝ) ^ n * Real.log (Real.log ((100 : ℝ) ^ n))) :=
    (div_lt_iff₀ hden).mp (by simpa [lilRatio] using hratio)
  exact hmul.le

#print axioms limsup_sampled_envelope

end
end Lil4025
