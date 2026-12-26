import Limit3657
import Law3657
import Index3657
open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal ProbabilityTheory

namespace Tail3657
noncomputable section

abbrev G := gaussianReal 0 (3/4 : ℝ).toNNReal

theorem gaussian_index (α b : ℝ)
    (h : G ∗ G = (G.map (((2:ℝ) ^ (1/α)) * ·)).map (· + b)) : α = 2 := by
  unfold G at h
  rw [gaussianReal_conv_gaussianReal, gaussianReal_map_const_mul, gaussianReal_map_add_const] at h
  have e := congrArg (fun ν : Measure ℝ => Var[(fun x : ℝ => x); ν]) h
  simp only [variance_fun_id_gaussianReal, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mk, Real.coe_toNNReal _ (by norm_num : (0:ℝ) ≤ 3/4)] at e
  apply forced_index (3/4) α (by norm_num)
  rw [← e]
  ring

theorem counterexample :
    (∀ c : ℝ, 1 ≤ c → μ.real (Set.Ioi c) = c ^ (-3 : ℝ)) ∧
    (∀ α b : ℝ, G ∗ G = (G.map (((2:ℝ) ^ (1/α)) * ·)).map (· + b) → α ≠ 3) ∧
    ∃ Ω : Type, ∃ mΩ : MeasurableSpace Ω, ∃ P : Measure Ω,
    ∃ X : ℕ → Ω → ℝ,
      (∀ i, HasLaw (X i) μ P) ∧
      iIndepFun X P ∧
      ∃ hP : IsProbabilityMeasure P,
        letI : IsProbabilityMeasure P := hP
        Var[X 0; P] = 3/4 ∧
        TendstoInDistribution
          (fun (n : ℕ) ω => (√n)⁻¹ *
            (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))
          atTop id (fun _ => P) G := by
  refine ⟨real_tail, fun α b h => ?_, ?_⟩
  · have := gaussian_index α b h
    linarith
  obtain ⟨Ω, mΩ, P, X, hl, hi, hp, _, ht⟩ :=
    exists_iid_with_gaussian_limit μ memLp_id (by rw [variance_id]; norm_num)
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hp
  have hid : HasLaw (fun x : ℝ => x) μ μ := HasLaw.id
  have hv := ((hl 0).identDistrib hid).variance_eq.trans variance_id
  rw [hv] at ht
  exact ⟨Ω, mΩ, P, X, hl, hi, hp, hv, ht⟩

#print axioms counterexample
end
end Tail3657
