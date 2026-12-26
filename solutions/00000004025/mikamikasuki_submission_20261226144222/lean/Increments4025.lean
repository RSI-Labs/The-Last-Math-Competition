import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Lil4025
noncomputable section

def brownianTime (n : ℕ) : ℝ≥0 := (100 : ℝ≥0) ^ n

def brownianGap (n : ℕ) : ℝ≥0 :=
  nndist (brownianTime n.succ : ℝ) (brownianTime n : ℝ)

def standardizedIncrement {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (B (brownianTime n.succ) ω - B (brownianTime n) ω) /
    Real.sqrt (brownianGap n : ℝ)

private theorem brownianTime_mono : Monotone brownianTime := by
  intro m n hmn
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 100) hmn

private theorem brownianTime_lt_succ (n : ℕ) : brownianTime n < brownianTime n.succ := by
  change (100 : ℝ≥0) ^ n < brownianTime n.succ
  rw [brownianTime, pow_succ]
  have hp : 0 < (100 : ℝ≥0) ^ n := pow_pos (by norm_num) _
  nlinarith

private theorem brownianGap_pos (n : ℕ) : 0 < brownianGap n := by
  apply pos_iff_ne_zero.mpr
  intro hz
  change nndist (brownianTime n.succ : ℝ) (brownianTime n : ℝ) = 0 at hz
  exact (brownianTime_lt_succ n).ne (nndist_eq_zero.mp (by simpa [nndist_comm] using hz))

theorem brownianGap_eq_time_difference (n : ℕ) :
    (brownianGap n : ℝ) = (brownianTime n.succ : ℝ) - brownianTime n := by
  rw [brownianGap, Real.nndist_eq, Real.nnabs_of_nonneg]
  · exact Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast brownianTime_mono (Nat.le_succ n)))
  · exact sub_nonneg.mpr (by exact_mod_cast brownianTime_mono (Nat.le_succ n))

theorem standardizedIncrement_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (n : ℕ) :
    HasLaw (standardizedIncrement B n) (gaussianReal 0 1) P := by
  have hinc : HasLaw (fun ω => B (brownianTime n.succ) ω - B (brownianTime n) ω)
      (gaussianReal 0 (brownianGap n)) P := by
    change HasLaw (B (brownianTime n.succ) - B (brownianTime n))
      (gaussianReal 0 (brownianGap n)) P
    simpa [brownianGap] using hB.hasLaw_sub (brownianTime n.succ) (brownianTime n)
  convert! gaussianReal_div_const hinc (Real.sqrt (brownianGap n : ℝ))
  · simp
  · apply NNReal.coe_injective
    simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_mk]
    rw [Real.sq_sqrt (NNReal.coe_nonneg _)]
    exact (div_self (by exact_mod_cast (brownianGap_pos n).ne')).symm

theorem standardizedIncrements_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) :
    iIndepFun (standardizedIncrement B) P := by
  have hinc := hB.hasIndepIncrements.nat brownianTime_mono
  exact hinc.comp (fun n x => x / Real.sqrt (brownianGap n : ℝ)) (by fun_prop)

end
end Lil4025
