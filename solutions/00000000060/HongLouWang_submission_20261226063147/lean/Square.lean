-- Adapted from Carleson.Classical.ControlApproximationEffect and Carleson.Classical.CarlesonHunt
-- (fpvandoorn/carleson, see LICENSE-Carleson), specialized to the square-integrable case.
import Carleson.ToMathlib.Data.NNReal
import LocalWeak
import Carleson.Classical.CarlesonHuntBasic
import Carleson.Classical.ControlApproximationEffectBasic
import Carleson.TwoSidedCarleson.RestrictedWeakType

noncomputable section

namespace TLMC.P00000000060
open Real NNReal ComplexConjugate MeasureTheory Filter Topology

section Maximal
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

local notation "T" => carlesonOperatorReal K
local notation "S_" => partialFourierSum

@[irreducible] def B : ℝ≥0 := 4 * C10_0_1 4 exponent / exponent

lemma real_weak : HasLorentzType (carlesonOperator K) exponent 1 exponent ⊤ volume volume B := by
  have : Countable (Θ ℝ) := instCountableInt
  unfold B
  rw [ENNReal.coe_div exponent_pos.ne', ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact two_sided_metric_carleson_hasLorentzType (a := 4) (by norm_num)
    exponent_range Hilbert_strong_2_2

lemma distribution_carlesonOperatorReal_le {δ ε : ℝ≥0} (δpos : 0 < δ) (εpos : 0 < ε)
    {g : ℝ → ℂ} (g_periodic : g.Periodic (2 * π))
    (hg : eLpNorm g 2 (volume.restrict (Set.Ioc 0 (2 * π))) ≤ tolerance δ ε B) :
    distribution (T g) δ (volume.restrict (Set.Ioc 0 (2 * π))) ≤ ε := by
  have hf : MemLp g 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hg.trans_lt (by simp))
  have hm : AEStronglyMeasurable g :=
    g_periodic.aestronglyMeasurable (t := 0) (by simp [hf.aestronglyMeasurable])
  calc
    _ ≤ distribution (carlesonOperator K (window.indicator g)) δ
        (volume.restrict (Set.Ioc 0 (2 * π))) := by
      apply distribution_mono_left
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx
      rw [eNorm_eq_self, eNorm_eq_self,
        carlesonOperatorReal_eq_of_restrict_interval (Set.Ioc_subset_Icc_self hx), zero_sub]
      exact carlesonOperatorReal_le_carlesonOperator _ _
    _ ≤ distribution (carlesonOperator K (window.indicator g)) δ volume :=
      Measure.restrict_le_self _
    _ ≤ ε := by
      apply small_output real_weak δpos εpos (Set.support_indicator_subset ..)
        (hm.indicator measurableSet_Ioo)
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      exact (window_bound g_periodic hf).trans (mul_le_mul_right hg _)

/-- The constant used in `C_control_approximation_effect`. -/
def C_control_approximation_effect (δ ε p : ℝ≥0) : ℝ≥0 :=
  min (2 * (↑δ / 2) * ((2 * Real.toNNReal π) ^ (1 - p.toReal⁻¹))⁻¹)
    (tolerance (2 * π * (↑δ / 2) / 2).toNNReal (ε / 2) B)

lemma C_control_approximation_effect_pos {δ ε p : ℝ≥0} (δpos : 0 < δ) (εpos : 0 < ε) :
    0 < C_control_approximation_effect δ ε p :=
  lt_min (by positivity)
    (tolerance_pos (by positivity) (by positivity) B)

lemma C_control_approximation_effect_property {δ ε p : ℝ≥0} (hp : 1 ≤ p) :
    C_control_approximation_effect δ ε p * (2 * ENNReal.ofReal π) ^ (1 - p.toReal⁻¹) ≤ 2 * (↑δ / 2) := by
  calc _
    _ ≤ 2 * (↑δ / 2) * ((2 * Real.toNNReal π) ^ (1 - p.toReal⁻¹))⁻¹ * (2 * ENNReal.ofReal π) ^ (1 - p.toReal⁻¹) := by
      gcongr
      norm_cast
      exact min_le_left _ _
    _ = 2 * (↑δ / 2) := by
      rw [ENNReal.coe_inv (by simp [Real.pi_pos]), ENNReal.coe_rpow_of_nonneg _
        (by simp only [sub_nonneg]; exact inv_le_one_of_one_le₀ hp),
        ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.ofNNReal_toNNReal,
        ENNReal.inv_mul_cancel_right (by positivity) (ENNReal.rpow_ne_top' (by positivity)
        (ENNReal.mul_ne_top (by simp) (by simp)))]

lemma C_control_approximation_effect_le {δ ε p : ℝ≥0} :
  ENNReal.ofNNReal (C_control_approximation_effect δ ε p) ≤
    (tolerance (2 * π * (↑δ / 2) / 2).toNNReal (ε / 2) B) := by
  simp only [ENNReal.coe_le_coe]
  exact min_le_right _ _

/- This is Lemma 11.6.4 (partial Fourier sums of small) in the blueprint.-/
lemma control_approximation_effect {δ ε : ℝ≥0} (δpos : 0 < δ)
  {g : ℝ → ℂ} (g_measurable : AEStronglyMeasurable g)
  (g_periodic : g.Periodic (2 * π))
  {p : ℝ≥0} (hp : p ∈ Set.Ioc 1 2) (hp2 : p = 2) (εpos : 0 < ε)
  (g_bound : eLpNorm g p (volume.restrict (Set.Ioc 0 (2 * π))) ≤ C_control_approximation_effect δ ε p) :
    distribution (fun x ↦ ⨆ N, ‖S_ N g x‖ₑ) δ (volume.restrict (Set.Ioc 0 (2 * π))) ≤ ε := by
  calc _
    _ ≤ distribution (operatorBound g) δ (volume.restrict (Set.Ioc 0 (2 * π))) := by
      apply distribution_mono_left
      rw [ae_restrict_iff' (measurableSet_Ioc)]
      filter_upwards with x hx
      simp only [eNorm_eq_self, iSup_le_iff]
      intro N
      apply partialFourierSum_bound g_periodic _ (Set.Ioc_subset_Icc_self hx)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le, IntegrableOn]
      exact (memLp_iff_eLpNorm_of_isFiniteMeasure.2 (g_bound.trans_lt (by simp))).integrable
        (by simp [hp.1.le])
    _ = distribution (operatorBound g) (δ / 2 + δ / 2) (volume.restrict (Set.Ioc 0 (2 * π))) := by
      congr
      simp
    _ ≤ distribution (fun x ↦ (T g x + T (conj ∘ g) x) / ENNReal.ofReal (2 * π)) (δ / 2) (volume.restrict (Set.Ioc 0 (2 * π)))
          + distribution (fun x ↦ eLpNorm g 1 (volume.restrict (Set.Ioc 0 (2 * π))) / 2) (δ / 2) (volume.restrict (Set.Ioc 0 (2 * π))) := by
      apply distribution_add_le
    _ ≤ ε + 0 := by
      gcongr
      · rw [← distribution_mul (by left; exact ENNReal.ofReal_ne_top) (by left; simp [Real.pi_pos])]
        calc _
          _ ≤ distribution (T g) (ENNReal.ofReal (2 * π) * (↑δ / 2) / 2) (volume.restrict (Set.Ioc 0 (2 * π)))
                + distribution (T (conj ∘ g)) (ENNReal.ofReal (2 * π) * (↑δ / 2) / 2) (volume.restrict (Set.Ioc 0 (2 * π))) := by
            apply distribution_add_le.trans'
            gcongr
            · simp
            rw [← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]
          _ ≤ ENNReal.ofNNReal (ε / 2) + ENNReal.ofNNReal  (ε / 2) := by
            have : ENNReal.ofReal (2 * π) * (↑δ / 2) / 2 = ENNReal.ofReal ((2 * π) * (↑δ / 2) / 2) := by
              rw [ENNReal.ofReal_div_of_pos (by simp), ENNReal.ofReal_mul (by simp),
                ENNReal.ofReal_mul Real.two_pi_pos.le, ENNReal.ofReal_mul (by simp),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by simp),
                ENNReal.ofReal_ofNat]
              simp
            rw [this]
            gcongr
            · apply distribution_carlesonOperatorReal_le (by positivity) (by positivity) g_periodic
              simpa only [hp2, ENNReal.coe_ofNat] using g_bound.trans C_control_approximation_effect_le
            · have conj_g_periodic : (conj ∘ g).Periodic (2 * π) := by
                intro x
                simp only [Function.comp_apply]
                congr 1
                apply g_periodic
              have conj_g_measurable : AEStronglyMeasurable (conj ∘ g) := by fun_prop
              have conj_g_bound : eLpNorm (conj ∘ g) p (volume.restrict (Set.Ioc 0 (2 * π)))
                  ≤ C_control_approximation_effect δ ε p := by
                convert g_bound using 1
                apply eLpNorm_congr_norm_ae conj_g_measurable.restrict g_measurable.restrict
                simp
              apply distribution_carlesonOperatorReal_le (by positivity) (by positivity) conj_g_periodic
              simpa only [hp2, ENNReal.coe_ofNat] using conj_g_bound.trans C_control_approximation_effect_le
          _ = ε := by simp
      · rw [← distribution_mul (by simp) (by simp)]
        simp only [nonpos_iff_eq_zero]
        rw [Function.const_def, distribution_const, Set.indicator_of_notMem]
        simp only [eNorm_eq_self, Set.mem_Iio, not_lt]
        have hp' : (1 : ENNReal) ≤ p := by simp [hp.1.le]
        apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' g_measurable.restrict).trans
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]
        simp only [sub_zero, Nat.ofNat_nonneg, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat,
          ENNReal.toReal_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, ENNReal.coe_toReal,
          one_div]
        apply (C_control_approximation_effect_property hp.1.le).trans'
        gcongr
    _ = ε := by simp

end Maximal

local notation "S_" => partialFourierSum
open ENNReal

section Real

section TwoPiPos

local instance : Fact (0 < 2 * π) where
  out := two_pi_pos

/- Theorem 1.1 (Classical Carleson) -/
theorem exceptional_set_carleson {f : ℝ → ℂ} (periodic_f : f.Periodic (2 * π))
  (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * π))))
  {δ ε : NNReal} (δpos : 0 < δ) (εpos : 0 < ε) :
    ∃ N₀, distribution (fun x ↦ ⨆ N > N₀, ‖f x - S_ N f x‖ₑ) δ (volume.restrict (Set.Ioc 0 (2 * π))) ≤ ε := by
  let p : ℝ≥0 := 2
  have hp : p ∈ Set.Ioc 1 2 := by norm_num [p, Set.mem_Ioc]
  have hf : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * π))) := by simpa [p] using hf
  have meas_f : AEStronglyMeasurable f :=
    periodic_f.aestronglyMeasurable (t := 0) (by simp [hf.aestronglyMeasurable])
  have one_lt_p : (1 : ENNReal) < p := by simp [hp.1]
  have δ2pos : 0 < δ / 2 := by positivity
  have δ4pos : 0 < δ / 4 := by positivity
  have ε2pos : 0 < ε / 2 := by positivity
  have ε4pos : 0 < ε / 4 := by positivity
  /- Approximate f by a smooth f₀. -/
  obtain ⟨f₀, contDiff_f₀, periodic_f₀, hf₀⟩ :=
    close_smooth_approx_periodic_Lp one_lt_p.le (by simp) hf
      (lt_min (C_distribution_le_of_eLpNorm_le_pos (p := p) δ4pos ε2pos)
        (C_control_approximation_effect_pos (p := p) δ2pos ε2pos))
  obtain ⟨N₀, hN₀⟩ := fourierConv_ofTwiceDifferentiable periodic_f₀
    ((contDiff_infty.mp (contDiff_f₀)) 2) δ4pos
  /- This is a classical "epsilon third" argument. -/
  use N₀
  have : ∀ᶠx in (ae (volume.restrict (Set.Ioc 0 (2 * π)))), ⨆ N > N₀, ‖f x - S_ N f x‖ₑ
      ≤ ‖f x - f₀ x‖ₑ + (⨆ N > N₀, ‖f₀ x - S_ N f₀ x‖ₑ) + ⨆ N, ‖S_ N (f₀ - f) x‖ₑ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    apply iSup_le
    intro N
    apply iSup_le
    intro hN
    calc ‖f x - S_ N f x‖ₑ
      _ = ‖(f x - f₀ x) + (f₀ x - S_ N f₀ x) + (S_ N f₀ x - S_ N f x)‖ₑ := by ring_nf
      _ ≤ ‖(f x - f₀ x) + (f₀ x - S_ N f₀ x)‖ₑ + ‖S_ N f₀ x - S_ N f x‖ₑ := eNorm_add_le ..
      _ ≤ ‖f x - f₀ x‖ₑ + ‖f₀ x - S_ N f₀ x‖ₑ + ‖S_ N f₀ x - S_ N f x‖ₑ :=
        add_le_add_left (eNorm_add_le ..) _
      _ ≤ ‖f x - f₀ x‖ₑ + (⨆ N > N₀, ‖f₀ x - S_ N f₀ x‖ₑ) + ⨆ N, ‖S_ N (f₀ - f) x‖ₑ := by
        gcongr
        · exact le_iSup₂_of_le N hN (le_of_eq rfl)
        · apply le_iSup_of_le N
          rw [partialFourierSum_sub (contDiff_f₀.continuous.intervalIntegrable _ _)]
          · rfl
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
          apply hf.integrable (by simp)
  calc _
    _ ≤ distribution
        (fun x ↦ ‖f x - f₀ x‖ₑ + (⨆ N > N₀, ‖f₀ x - S_ N f₀ x‖ₑ) + ⨆ N, ‖S_ N (f₀ - f) x‖ₑ)
        ((δ / 4) + (δ / 4) + (δ / 2)) (volume.restrict (Set.Ioc 0 (2 * π))) := by
      apply distribution_mono
      · filter_upwards [this] with x hx
        simp [hx]
      · norm_cast
        ring_nf
        rfl
    _ ≤ distribution (fun x ↦ ‖f x - f₀ x‖ₑ) (δ / 4) (volume.restrict (Set.Ioc 0 (2 * π)))
        + distribution (fun x ↦ ⨆ N > N₀, ‖f₀ x - S_ N f₀ x‖ₑ) (δ / 4) (volume.restrict (Set.Ioc 0 (2 * π)))
        + distribution (fun x ↦ ⨆ N, ‖S_ N (f₀ - f) x‖ₑ) (δ / 2) (volume.restrict (Set.Ioc 0 (2 * π))) := by
      apply distribution_add_le.trans
      gcongr
      exact distribution_add_le (f := fun x ↦ ‖f x - f₀ x‖ₑ)
    _ ≤ ε / 2 + 0 + ε / 2 := by
      gcongr
      · norm_cast
        apply distribution_le_of_eLpNorm_le (p := p) (by positivity) (by positivity [hp.1])
        rw [eLpNorm_eNorm (fun x ↦ f x - f₀ x)
          (meas_f.sub contDiff_f₀.continuous.aestronglyMeasurable).restrict]
        apply hf₀.trans
        simp
      · simp only [gt_iff_lt, nonpos_iff_eq_zero]
        rw [distribution_eq_zero_iff]
        apply essSup_le_of_ae_le _
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with x hx
        simp only [eNorm_eq_self, iSup_le_iff]
        intro N hN
        rw [eNorm_eq_nnNorm, ← nnNorm_norm]
        norm_cast
        calc _
          _ ≤ ‖((δ / 4) : ℝ)‖₊ := by
            apply nnnorm_le_nnnorm (by simp)
            exact hN₀ N hN x (Set.Ioc_subset_Icc_self hx)
          _ = δ / 4 := by simp
      · norm_cast
        apply control_approximation_effect (ε := ε / 2) δ2pos
          (contDiff_f₀.continuous.aestronglyMeasurable.sub meas_f) (periodic_f₀.sub periodic_f) hp rfl ε2pos
        rw [eLpNorm_sub_comm]
        apply hf₀.trans
        simp
    _ = ε := by simp

end TwoPiPos

end Real

section AddCircle

section TwoPiPos

local instance : Fact (0 < 2 * π) where
  out := two_pi_pos

theorem carleson_hunt_two_pi {f : AddCircle (2 * π) → ℂ}  (hf : MemLp f 2) :
    ∀ᵐ x, Tendsto (partialFourierSum' · f x) atTop (𝓝 (f x)) := by
  wlog meas_f : Measurable f generalizing f
  · rcases hf.aestronglyMeasurable with ⟨g, meas_g, hfg⟩
    have hg : MemLp g 2 volume := by
      rwa [memLp_congr_ae hfg.symm]
    have := this hg meas_g.measurable
    filter_upwards [hfg, this]
    intro x hx
    rw [hx]
    intro h
    convert h using 2 with N
    unfold partialFourierSum'
    congr with n x
    congr 2
    have hfg' : f =ᶠ[ae AddCircle.haarAddCircle] g := by
      convert hfg using 1
      exact (Measure.ae_ennreal_smul_measure_eq (ofReal_ne_zero_iff.mpr two_pi_pos)
        AddCircle.haarAddCircle).symm
    rw [AddCircle.fourierCoeff_congr_ae hfg']
  set g := fun (x : ℝ) ↦ f x
  have periodic_g : g.Periodic (2 * π) := by
    unfold g
    intro x
    simp
  have hg : MemLp g 2 (volume.restrict (Set.Ioc 0 (2 * π))) := by
    unfold g
    nth_rw 2 [← zero_add (2 * π)]
    exact hf.comp_measurePreserving (AddCircle.measurePreserving_mk _ _)
  apply ae_tendsto_zero_of_distribution_le
  intro δ δpos ε εpos
  rcases exceptional_set_carleson periodic_g hg δpos εpos with ⟨N₀, hN₀⟩
  use N₀
  apply hN₀.trans'
  unfold distribution
  rw [Measure.restrict_apply' measurableSet_Ioc,
    ← AddCircle.volume_preimage_equivIoc (by exact (measurableSet_superlevelSet (by fun_prop)))]
  apply measure_mono
  intro x
  simp only [gt_iff_lt, eNorm_eq_self, Set.mem_ofPred_eq]
  intro hx
  simp only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq]
  convert hx using 5 with N hN
  unfold g
  simp only [AddCircle.coe_equivIoc]
  rw [← partialFourierSum'_eq_partialFourierSum_apply N _]
  · simp only [AddCircle.coe_equivIoc]
  · nth_rw 1 [← zero_add (2 * π)]
    apply Subtype.mem

/-- Circle convergence with unnormalized volume in the hypothesis. -/
theorem carleson_hunt' {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
  (hf : MemLp f 2) :
    ∀ᵐ x, Tendsto (partialFourierSum' · f x) atTop (𝓝 (f x)) := by
  set g := fun (x : AddCircle (2 * π)) ↦
    f (AddCircle.equivAddCircle (2 * π) T two_pi_pos.ne' hT.out.ne' x)
  have hg : MemLp g 2 := by
    unfold g
    rw [← memLp_haarAddCircle_iff] at *
    apply hf.comp_measurePreserving AddCircle.measurePreserving_equivAddCircle
  have h := carleson_hunt_two_pi hg
  rw [AddCircle.volume_eq_smul_haarAddCircle] at *
  rw [Measure.ae_ennreal_smul_measure_eq (ofReal_ne_zero_iff.mpr two_pi_pos)] at h
  apply Measure.ae_smul_measure
  convert AddCircle.measurePreserving_equivAddCircle.quasiMeasurePreserving.ae h using 4 with x N
  · exact partialFourierSum'_comp_equivAddCircle.symm
  · unfold g
    congr
    exact (AddEquiv.symm_apply_eq
      (AddCircle.equivAddCircle (2 * π) T (two_pi_pos.ne') (hT.out.ne'))).mp rfl

end TwoPiPos

theorem square_carleson {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    ∀ᵐ x, Tendsto (partialFourierSum' · f x) atTop (𝓝 (f x)) :=
  carleson_hunt' hf.of_haarAddCircle

end AddCircle
end TLMC.P00000000060
