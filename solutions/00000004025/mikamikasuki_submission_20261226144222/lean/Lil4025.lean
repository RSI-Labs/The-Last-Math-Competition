import Limsup4025
import Increments4025
import BC4025
import Obstruction4025

open MeasureTheory ProbabilityTheory Filter Real PowerSeries
open scoped NNReal ENNReal
namespace Lil4025
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma infinitely_many {Z : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (Z n))
    (hi : iIndepFun Z P) (hz : ∀ n, HasLaw (Z n) (gaussianReal 0 1) P) :
    P (limsup (hits Z) atTop) = 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hit_lower hz)
  let c : ℝ≥0 := ⟨(√(2*π))⁻¹, by positivity⟩
  have hc : c ≠ 0 := by
    apply ne_of_gt
    change (0:ℝ) < (√(2*π))⁻¹
    positivity
  apply LIL4025.measure_limsup_eq_one_of_eventually_harmonic_lower_bound
    _ (measurable_hits hm) (independent_hits hm hi) c hc N
  intro n hn
  apply le_trans _ (hN n hn)
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change ((c * ((n + 1 : ℝ≥0)⁻¹) : ℝ≥0) : ℝ) ≤ _
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast, div_eq_mul_inv]
  exact le_rfl

def HasProposedLimit (X : ℝ → ℝ) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop (lilRatio X) ∧
  limsup (lilRatio X) atTop = √(1/2 : ℝ)

theorem counterexample (B : ℝ≥0 → Ω → ℝ) (hb : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t))
    (N : PowerSeries ℝ → ℝ)
    (hN : ∀ x, |coeff 1 (logSignature x)| ≤ N (logSignature x)) :
    ¬ ∀ᵐ ω ∂P, HasProposedLimit (fun t => N (logSignature (B t.toNNReal ω))) := by
  have hmz : ∀ n, Measurable (standardizedIncrement B n) := by
    intro n
    unfold standardizedIncrement
    fun_prop
  have hh := infinitely_many hmz (standardizedIncrements_independent B hb)
    (standardizedIncrement_hasLaw B hb)
  have he (n : ℕ) (ω : Ω) : standardizedIncrement B n ω =
      (B (brownianTime (n+1)) ω - B (brownianTime n) ω) / scale n := by
    unfold standardizedIncrement scale
    rw [brownianGap_eq_time_difference]
    simp [brownianTime,time]
  intro h
  apply obstruction (fun n => B (brownianTime n)) _ he hh N hN
  filter_upwards [h] with ω hw
  have hu := limsup_sampled_envelope _ hw.2 hw.1
  filter_upwards [hu] with n hn
  have ht : ((100:ℝ)^n).toNNReal = brownianTime n := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 100^n)]
    simp [brownianTime]
  simp only [ht] at hn
  exact (le_abs_self _).trans hn

#print axioms counterexample

theorem euclidean_counterexample (B : ℝ≥0 → Ω → ℝ) (hb : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (m : ℕ) :
    ¬ ∀ᵐ ω ∂P, HasProposedLimit
      (fun t => euclidean m (logSignature (B t.toNNReal ω))) :=
  counterexample B hb.toIsPreBrownianReal hm (euclidean m)
    (fun _ => euclidean_dominates _ _)
#print axioms euclidean_counterexample
end Lil4025
