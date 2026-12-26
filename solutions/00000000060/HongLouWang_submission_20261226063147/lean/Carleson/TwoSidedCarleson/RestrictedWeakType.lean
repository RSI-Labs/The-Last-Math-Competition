-- Adapted for TLMC 60 from fpvandoorn/carleson (see LICENSE-Carleson).
module

public import Carleson.ToMathlib.MeasureTheory.Function.LocallyIntegrable
public import Carleson.ToMathlib.LorentzType
public import Carleson.TwoSidedCarleson.MainTheorem

/-! This file contains a reformulation of Theorem 10.0.1.
It is not officially part of the blueprint. -/

@[expose] public section


open MeasureTheory Set Bornology Function ENNReal Metric
open scoped NNReal

noncomputable section

variable {X : Type*} {a : ℕ} [MetricSpace X] [d : DoublingMeasure X (defaultA a : ℕ)]
variable {τ C r R : ℝ} {q q' : ℝ≥0}
variable {F G : Set X}
variable {K : X → X → ℂ} {x x' : X} [IsTwoSidedKernel a K]
variable [CompatibleFunctions ℝ X (defaultA a)] [IsCancellative X (defaultτ a)]

/-! ## Reformulations of Theorem 10.0.1 -/

/- Theorem 10.0.1, reformulation -/
theorem two_sided_metric_carleson_hasRestrictedWeakType [Countable (Θ X)] (ha : 4 ≤ a) (hq : q ∈ Ioc 1 2)
  (hqq' : q.HolderConjugate q')
  (hT : ∀ r > 0, HasBoundedStrongType (czOperator K r) 2 2 volume volume (C_Ts a)) :
      HasRestrictedWeakType (carlesonOperator K) q q' volume volume (C10_0_1 a q) := by
  unfold HasRestrictedWeakType
  intro F G hF F_finite hG G_finite
  have aesm_T : AEStronglyMeasurable (carlesonOperator K (F.indicator fun _ ↦ 1)) := by
    rename_i m kernel cf cancel count
    have : IsOneSidedKernel a K := by infer_instance
    set kpd : KernelProofData a K := KernelProofData.mk d ha cf this
    apply (carlesonOperator_measurable _).aestronglyMeasurable
    apply (locallyIntegrable_const _).indicator hF
  refine ⟨aesm_T, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm aesm_T.restrict, mul_assoc, mul_comm (volume _ ^ _), ← mul_assoc]
  simp_rw [eNorm_eq_self]
  simp only [toReal_inv, coe_toReal]
  apply two_sided_metric_carleson ha hq hqq' hF hG hT
  · exact (measurable_indicator_const_iff 1).mpr hF
  · intro x
    unfold indicator
    split_ifs <;> simp


theorem two_sided_metric_carleson_hasLorentzType [Countable (Θ X)] (ha : 4 ≤ a)
  (hq : q ∈ Ioo 1 2)
  (hT : ∀ r > 0, HasBoundedStrongType (czOperator K r) 2 2 volume volume (C_Ts a)) :
    HasLorentzType (carlesonOperator K) q 1 q ⊤ volume volume (4 * (C10_0_1 a q) / q) := by
  have hqq' := NNReal.HolderConjugate.conjExponent hq.1
  rename_i m kernel cf cancel count
  have : IsOneSidedKernel a K := by infer_instance
  set kpd : KernelProofData a K := KernelProofData.mk d ha cf this
  apply (two_sided_metric_carleson_hasRestrictedWeakType ha (mem_Ioc_of_Ioo hq) hqq' hT).hasLorentzType
    (by simpa) (by simp) (by simp) (C10_0_1_pos hq.1)
  · intro f hf
    apply (carlesonOperator_measurable _).aestronglyMeasurable
    apply (hf.memLp _).locallyIntegrable <;> simp [hq.1.le]
  · intro f g hf hg
    filter_upwards with x
    apply carlesonOperator_add_le_add_carlesonOperator
    · apply (hf.memLp _).locallyIntegrable <;> simp [hq.1.le]
    · apply (hg.memLp _).locallyIntegrable <;> simp [hq.1.le]
  · intro a f
    filter_upwards with x
    rw [carlesonOperator_const_smul']
    exact le_of_eq rfl
  · intro f fs hf h_meas h_norm_monotone h_lim G
    have hf : LocallyIntegrable f volume := by
      apply (hf.memLp _).locallyIntegrable <;> simp [hq.1.le]
    have bound {n : ℕ} : ∀ᵐ (a : X), ‖fs n a‖ ≤ ‖f a‖ := by
      filter_upwards with x using (h_norm_monotone x).ge_of_tendsto (h_lim x).norm _
    have meas_fs (n : ℕ) : Measurable (carlesonOperator K (fs n)) :=
      carlesonOperator_measurable (hf.mono (h_meas n) bound)
    calc _
      _ ≤ eLpNorm (fun x ↦ Filter.liminf (fun n ↦ carlesonOperator K (fs n) x) Filter.atTop) 1 (volume.restrict G) := by
        apply eLpNorm_mono_eNorm (by fun_prop)
        intro x
        apply carlesonOperator_le_liminf_carlesonOperator_of_tendsto (norm ∘ f)
          (Filter.Eventually.of_forall h_meas) _ hf.norm (Filter.Eventually.of_forall h_lim)
        filter_upwards; simpa
      _ ≤ Filter.liminf (fun n ↦ eLpNorm (carlesonOperator K (fs n)) 1 (volume.restrict G)) Filter.atTop := by
        rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
        simp_rw [fun n ↦ eLpNorm_one_eq_lintegral_eNorm (μ := volume.restrict G)
            (meas_fs n).aestronglyMeasurable.restrict,
          eNorm_eq_self]
        exact lintegral_liminf_le meas_fs
    exact Filter.liminf_le_limsup
  · simp
  · intro f g hfg
    filter_upwards with x
    rw [carlesonOperator_congr_ae hfg]

end
