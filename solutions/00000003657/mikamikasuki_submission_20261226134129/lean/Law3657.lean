import Pareto3657
import Mathlib.Probability.CentralLimitTheorem

open MeasureTheory Set ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace Tail3657
noncomputable section

def μ : Measure ℝ :=
  (volume.restrict (Ioi (1 : ℝ))).withDensity (fun x => ENNReal.ofReal (density x))

lemma measurable_density : Measurable density := by
  fun_prop [density]

lemma density_nonneg {x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) : 0 ≤ density x := by
  unfold density
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  positivity

lemma integral_transfer (g : ℝ → ℝ) :
    (∫ x, g x ∂μ) = ∫ x in Ioi (1 : ℝ), density x * g x := by
  rw [μ, integral_withDensity_eq_integral_toReal_smul
    (measurable_density.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  change (∫ x in Ioi (1 : ℝ),
    (ENNReal.ofReal (density x)).toReal • g x) = _
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  simp [ENNReal.toReal_ofReal (density_nonneg hx), smul_eq_mul]

instance isProbabilityMeasure_μ : IsProbabilityMeasure μ := by
  apply isProbabilityMeasure_iff_real.mpr
  calc
    μ.real univ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by simpa using (integral_const (μ := μ) (c := (1 : ℝ))).symm
    _ = 1 := by rw [integral_transfer]; simpa using stats.1

theorem integral_id : (∫ x, x ∂μ) = 3 / 2 := by
  rw [integral_transfer]
  calc
    (∫ x in Ioi (1 : ℝ), density x * x) =
        ∫ x in Ioi (1 : ℝ), x * density x := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          ring
    _ = 3 / 2 := stats.2.1

theorem integral_sq : (∫ x, x ^ 2 ∂μ) = 3 := by
  rw [integral_transfer]
  calc
    (∫ x in Ioi (1 : ℝ), density x * x ^ 2) =
        ∫ x in Ioi (1 : ℝ), x ^ 2 * density x := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          ring
    _ = 3 := stats.2.2

theorem real_tail (c : ℝ) (hc : 1 ≤ c) : μ.real (Ioi c) = c ^ (-3 : ℝ) := by
  have hsubset : Ioi c ⊆ Ioi (1 : ℝ) := fun x hx => lt_of_le_of_lt hc hx
  calc
    μ.real (Ioi c) = ∫ x in Ioi c, (1 : ℝ) ∂μ := by
      symm
      rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in Ioi c, density x ∂volume := by
      rw [μ, setIntegral_withDensity_eq_setIntegral_toReal_smul
        (μ := volume.restrict (Ioi (1 : ℝ)))
        (f := fun x => ENNReal.ofReal (density x))
        (hf := measurable_density.ennreal_ofReal)
        (hf_top := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (g := fun _ => (1 : ℝ)) measurableSet_Ioi]
      change (∫ x, (ENNReal.ofReal (density x)).toReal • (1 : ℝ)
          ∂(volume.restrict (Ioi (1 : ℝ))).restrict (Ioi c)) = _
      rw [Measure.restrict_restrict_of_subset hsubset]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx1 : x ∈ Ioi (1 : ℝ) := hsubset hx
      simp [ENNReal.toReal_ofReal (density_nonneg hx1), smul_eq_mul]
    _ = c ^ (-3 : ℝ) := Tail3657.tail c hc

theorem memLp_id : MemLp (fun x : ℝ => x) 2 μ := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
  by_contra hnot
  have hzero : (∫ x, x ^ 2 ∂μ) = 0 := integral_undef hnot
  rw [integral_sq] at hzero
  norm_num at hzero

theorem variance_id : ProbabilityTheory.variance (fun x : ℝ => x) μ = 3 / 4 := by
  rw [ProbabilityTheory.variance_eq_sub memLp_id]
  change (∫ x, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 = 3 / 4
  rw [integral_sq, integral_id]
  norm_num

end
end Tail3657
