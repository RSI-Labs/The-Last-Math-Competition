import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal ProbabilityTheory

namespace Tail3657
noncomputable section

theorem exists_iid_with_gaussian_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hMem : MemLp (fun x : ℝ => x) 2 ν)
    (hVar : Var[(fun x : ℝ => x); ν] ≠ 0) :
    ∃ Ω : Type, ∃ mΩ : MeasurableSpace Ω, ∃ P : Measure Ω,
    ∃ X : ℕ → Ω → ℝ,
      (∀ i, HasLaw (X i) ν P) ∧
      iIndepFun X P ∧
      ∃ hP : IsProbabilityMeasure P,
        letI : IsProbabilityMeasure P := hP
        Var[X 0; P] ≠ 0 ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => (√n)⁻¹ *
            (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))
          atTop id (fun _ => P) (gaussianReal 0 (Var[X 0; P]).toNNReal) := by
  obtain ⟨Ω, mΩ, P, X, hmeas, hlaw, hindep, hP⟩ := exists_iid ℕ ν
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := by
    intro i
    exact (hlaw i).identDistrib (hlaw 0)
  have hid : HasLaw (fun x : ℝ => x) ν ν := HasLaw.id
  have hident_id : IdentDistrib (X 0) (fun x : ℝ => x) P ν := (hlaw 0).identDistrib hid
  have hvarEq : Var[X 0; P] = Var[(fun x : ℝ => x); ν] := hident_id.variance_eq
  refine ⟨Ω, mΩ, P, X, hlaw, hindep, hP, ?_⟩
  constructor
  · rw [hvarEq]
    exact hVar
  · exact tendstoInDistribution_inv_sqrt_mul_sum_sub
      (HasLaw.id (μ := gaussianReal 0 (Var[X 0; P]).toNNReal))
      (hident_id.memLp_iff.mpr hMem) hindep hident

end
end Tail3657
