import Mathlib

/-!
# Fourier Inversion for Probability Measures on `ℝ`

We prove that any probability measure `μ` on `ℝ` whose characteristic function `charFun μ` is
Lebesgue integrable is absolutely continuous with respect to Lebesgue measure `volume`, with a
unique everywhere continuous nonnegative probability density function given by
`invFourierDensity μ x = (2 * π)⁻¹ * Re (∫ t, exp (-i t x) * charFun μ t)`.
-/

noncomputable section

open Filter MeasureTheory Real Complex
open scoped Topology FourierTransform ENNReal

namespace TLMC.P00000000136

/-- A measure `μ` on `ℝ` has everywhere continuous Lebesgue density `f : ℝ → ℝ` if `f` is
continuous everywhere, nonnegative everywhere, and `μ = volume.withDensity (ENNReal.ofReal ∘ f)`. -/
def HasContinuousDensity (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, 0 ≤ f x) ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (f x))

lemma HasContinuousDensity.continuous {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) : Continuous f := hf.1

lemma HasContinuousDensity.nonneg {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) (x : ℝ) : 0 ≤ f x := hf.2.1 x

lemma HasContinuousDensity.map_eq {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := hf.2.2

lemma HasContinuousDensity.absolutelyContinuous {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) : μ ≪ volume := by
  rw [hf.map_eq]
  exact withDensity_absolutelyContinuous volume _

/-- Two everywhere continuous densities of the same measure on `ℝ` are identically equal
everywhere (not merely almost everywhere). -/
lemma HasContinuousDensity.unique {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) (hg : HasContinuousDensity μ g) : f = g := by
  have heq : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
      volume.withDensity (fun x => ENNReal.ofReal (g x)) :=
    hf.map_eq.symm.trans hg.map_eq
  have hae_enn : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume] (fun x => ENNReal.ofReal (g x)) :=
    (withDensity_eq_iff_of_sigmaFinite
      hf.continuous.measurable.ennreal_ofReal.aemeasurable
      hg.continuous.measurable.ennreal_ofReal.aemeasurable).1 heq
  have hae : f =ᵐ[volume] g := by
    filter_upwards [hae_enn] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hf.nonneg x) (hg.nonneg x)).1 hx
  exact (hf.continuous.ae_eq_iff_eq volume hg.continuous).1 hae

/-- If `μ` is a finite measure with continuous density `f`, then `f` is Lebesgue integrable and
`∫ x, f x = μ.real Set.univ`. -/
lemma HasContinuousDensity.integrable [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) : Integrable f volume := by
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂volume < ⊤ := by
    have huniv : μ Set.univ = ∫⁻ x, ENNReal.ofReal (f x) ∂volume := by
      rw [hf.map_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← huniv]
    exact measure_lt_top μ Set.univ
  refine ⟨hf.continuous.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf.nonneg)]
  exact hlt

lemma HasContinuousDensity.integral_eq_one [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) : ∫ x, f x = 1 := by
  have hint := hf.integrable
  have hof : ENNReal.ofReal (∫ x, f x) = ∫⁻ x, ENNReal.ofReal (f x) :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf.nonneg)
  have huniv : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    calc
      ∫⁻ x, ENNReal.ofReal (f x) = volume.withDensity (fun x => ENNReal.ofReal (f x)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = μ Set.univ := by rw [← hf.map_eq]
      _ = 1 := measure_univ
  have hnn : 0 ≤ ∫ x, f x := integral_nonneg hf.nonneg
  rw [← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).1 (hof.trans huniv)

lemma HasContinuousDensity.integral_real {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasContinuousDensity μ f) (g : ℝ → ℝ) :
    ∫ x, g x ∂μ = ∫ x, f x * g x := by
  rw [hf.map_eq, integral_withDensity_eq_integral_toReal_smul
    hf.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul]

/-- The complex inverse Fourier integral `(2π)⁻¹ ∫ e^{-i t x} charFun μ t dt`. -/
noncomputable def invFourierComplex (μ : Measure ℝ) (x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cexp (-(t * x : ℝ) * I) * charFun μ t

/-- The real inverse Fourier density `(2π)⁻¹ Re (∫ e^{-i t x} charFun μ t dt)`. -/
noncomputable def invFourierDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (invFourierComplex μ x).re

/-- Continuity of `charFun μ` for any finite measure `μ` on `ℝ`. -/
lemma continuous_charFun_real (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (charFun μ) := by
  have hrew : charFun μ = fun t : ℝ => ∫ x : ℝ, cexp (((t * x : ℝ) : ℂ) * I) ∂μ := by
    ext t
    rw [charFun_apply_real]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    push_cast
    ring
  rw [hrew]
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro t
    exact (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const).cexp).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun x => ?_
    simp only [Complex.norm_exp_ofReal_mul_I, le_rfl]
  · refine Eventually.of_forall fun x => ?_
    exact ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
      continuous_const).cexp

/-- Relation between `invFourierComplex μ` and Mathlib's Fourier transform `𝓕 (charFun μ)`. -/
lemma invFourierComplex_eq_fourier (μ : Measure ℝ) (x : ℝ) :
    invFourierComplex μ x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 (charFun μ) (x / (2 * Real.pi)) := by
  rw [invFourierComplex, fourier_real_eq_integral_exp_smul]
  refine congrArg (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : -2 * Real.pi * t * (x / (2 * Real.pi)) = -(t * x) := by
    field_simp [hpi]
  rw [h1, Complex.ofReal_neg]

lemma fourier_charFun_eq_invFourierComplex (μ : Measure ℝ) (w : ℝ) :
    𝓕 (charFun μ) w = ((2 * Real.pi : ℝ) : ℂ) * invFourierComplex μ (2 * Real.pi * w) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi
  rw [invFourierComplex_eq_fourier, mul_div_cancel_left₀ w hpi, ← mul_assoc,
    mul_inv_cancel₀ hpiC, one_mul]

lemma continuous_invFourierComplex {μ : Measure ℝ} (hφ : Integrable (charFun μ) volume) :
    Continuous (invFourierComplex μ) := by
  rw [funext (invFourierComplex_eq_fourier μ)]
  exact continuous_const.mul ((VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hφ).comp (continuous_id.div_const _))

lemma continuous_invFourierDensity {μ : Measure ℝ} (hφ : Integrable (charFun μ) volume) :
    Continuous (invFourierDensity μ) :=
  Complex.continuous_re.comp (continuous_invFourierComplex hφ)

lemma abs_invFourierDensity_le {μ : Measure ℝ} (x : ℝ) :
    |invFourierDensity μ x| ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ := by
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    |invFourierDensity μ x| ≤ ‖invFourierComplex μ x‖ := Complex.abs_re_le_norm _
    _ = (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, cexp (-(t * x : ℝ) * I) * charFun μ t‖ := by
        rw [invFourierComplex, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖cexp (-(t * x : ℝ) * I) * charFun μ t‖ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ = (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        have : (-(t * x : ℝ) : ℂ) * I = ((-(t * x) : ℝ) : ℂ) * I := by push_cast; rfl
        rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Gaussian-smoothed inverse Fourier integral identity:
for `b > 0`, `(2π)⁻¹ ∫ e^{-i t x - b t^2} charFun μ t dt` equals the real positive Gaussian
convolution `∫ y, (2 * √(π * b))⁻¹ * exp (-(y - x)^2 / (4 * b)) ∂μ`. -/
private lemma gaussian_smoothed_invFourier {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, cexp (-(t * x : ℝ) * I) * cexp (-(b : ℂ) * (t : ℂ) ^ 2) * charFun μ t) =
      ((∫ y : ℝ, (2 * √(Real.pi * b))⁻¹ * Real.exp (-(y - x) ^ 2 / (4 * b)) ∂μ : ℝ) : ℂ) := by
  -- Express `charFun μ t` as `∫ y, cexp (t * y * I) ∂μ` and apply Fubini on `volume.prod μ`
  let F : ℝ × ℝ → ℂ := fun p =>
    cexp (I * ((p.2 - x : ℝ) : ℂ) * (p.1 : ℂ)) * cexp (-(b : ℂ) * (p.1 : ℂ) ^ 2)
  have hF_norm : ∀ p : ℝ × ℝ, ‖F p‖ = Real.exp (-b * p.1 ^ 2) := by
    intro p
    dsimp [F]
    have h1 : I * ((p.2 - x : ℝ) : ℂ) * (p.1 : ℂ) = (((p.2 - x) * p.1 : ℝ) : ℂ) * I := by
      push_cast; ring
    have h2 : -(b : ℂ) * (p.1 : ℂ) ^ 2 = ((-b * p.1 ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, h2, Complex.norm_exp_ofReal]
  have hF_int : Integrable F (volume.prod μ) := by
    have hmeas : AEStronglyMeasurable F (volume.prod μ) :=
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    rw [← integrable_norm_iff hmeas]
    simp_rw [hF_norm]
    have hg : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb
    simpa [mul_one] using hg.mul_prod (g := fun _ : ℝ => (1 : ℝ)) (integrable_const 1)
  have hlhs :
      (∫ t : ℝ, cexp (-(t * x : ℝ) * I) * cexp (-(b : ℂ) * (t : ℂ) ^ 2) * charFun μ t) =
      ∫ t : ℝ, ∫ y : ℝ, F (t, y) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [F]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [hlhs, integral_integral_swap hF_int]
  -- Evaluate the inner Gaussian Fourier integral via `fourierIntegral_gaussian`
  have hre : 0 < (b : ℂ).re := by simpa using hb
  have hinner : ∀ y : ℝ,
      ∫ t : ℝ, F (t, y) =
        ((√(Real.pi / b) * Real.exp (-(y - x) ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    intro y
    dsimp [F]
    rw [fourierIntegral_gaussian hre ((y - x : ℝ) : ℂ)]
    have hpb_nonneg : 0 ≤ Real.pi / b := by positivity
    have h1 : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((√(Real.pi / b) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ← Complex.ofReal_div, Complex.ofReal_cpow hpb_nonneg]
      push_cast
      rfl
    have h2 : cexp (-((y - x : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ))) =
        ((Real.exp (-(y - x) ^ 2 / (4 * b)) : ℝ) : ℂ) := by
      have harg : -((y - x : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ)) =
          ((-(y - x) ^ 2 / (4 * b) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, Complex.ofReal_exp]
    rw [h1, h2, ← Complex.ofReal_mul]
  simp_rw [hinner]
  have hofReal_int :
      (∫ y : ℝ, ((√(Real.pi / b) * Real.exp (-(y - x) ^ 2 / (4 * b)) : ℝ) : ℂ) ∂μ) =
      ((∫ y : ℝ, √(Real.pi / b) * Real.exp (-(y - x) ^ 2 / (4 * b)) ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal_int, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoef : (2 * Real.pi)⁻¹ * √(Real.pi / b) = (2 * √(Real.pi * b))⁻¹ := by
    rw [Real.sqrt_div hpi.le, Real.sqrt_mul hpi.le]
    have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have h1 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have h2 : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    field_simp [hpi.ne', h1, h2]
    linarith [hsq]
  rw [← mul_assoc, hcoef]

/-- Pointwise convergence of the Gaussian-smoothed density to `invFourierComplex μ x` as `b → 0⁺`. -/
private lemma tendsto_gaussian_smoothed_invFourier {μ : Measure ℝ}
    (hφ : Integrable (charFun μ) volume) (x : ℝ) :
    Tendsto (fun k : ℕ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (-(t * x : ℝ) * I) *
          cexp (-((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t)
      atTop (𝓝 (invFourierComplex μ x)) := by
  rw [invFourierComplex]
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence (fun t => ‖charFun μ t‖) ?_ hφ.norm ?_ ?_
  · intro k
    refine ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul hφ.1
  · intro k
    refine Eventually.of_forall fun t => ?_
    have hk : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    have h1 : (-(t * x : ℝ) : ℂ) * I = ((-(t * x) : ℝ) : ℂ) * I := by push_cast; rfl
    have h2 : -((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 2 =
        ((-(((k : ℝ) + 1)⁻¹ * t ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, h2,
      Complex.norm_exp_ofReal]
    calc
      Real.exp (-(((k : ℝ) + 1)⁻¹ * t ^ 2)) * ‖charFun μ t‖
        ≤ 1 * ‖charFun μ t‖ := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
      _ = ‖charFun μ t‖ := one_mul _
  · refine Eventually.of_forall fun t => ?_
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp : Tendsto (fun k : ℕ =>
        cexp (-((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 2)) atTop (𝓝 1) := by
      have h0 : (1 : ℂ) = cexp (-(0 : ℂ) * (t : ℂ) ^ 2) := by simp
      rw [h0]
      exact ((Complex.continuous_ofReal.tendsto 0).comp hinv).neg.mul_const _ |>.cexp
    simpa using (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds

/-- For a probability measure `μ` with integrable characteristic function, `invFourierComplex μ x`
is real and nonnegative everywhere, and `invFourierDensity μ` is Lebesgue integrable with
`∫⁻ x, ofReal (invFourierDensity μ x) ≤ 1`. -/
private lemma invFourierDensity_real_nonneg_and_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hφ : Integrable (charFun μ) volume) :
    (∀ x, ((invFourierDensity μ x : ℝ) : ℂ) = invFourierComplex μ x) ∧
    (∀ x, 0 ≤ invFourierDensity μ x) ∧
    Integrable (invFourierDensity μ) volume := by
  let g : ℕ → ℝ → ℝ := fun k x =>
    ∫ y : ℝ, (2 * √(Real.pi * ((k : ℝ) + 1)⁻¹))⁻¹ *
      Real.exp (-(y - x) ^ 2 / (4 * ((k : ℝ) + 1)⁻¹)) ∂μ
  have hg_nonneg : ∀ k x, 0 ≤ g k x := by
    intro k x
    refine integral_nonneg fun y => by positivity
  have hg_tendsto_C : ∀ x, Tendsto (fun k : ℕ => ((g k x : ℝ) : ℂ)) atTop
      (𝓝 (invFourierComplex μ x)) := by
    intro x
    refine (tendsto_gaussian_smoothed_invFourier hφ x).congr fun k => ?_
    exact gaussian_smoothed_invFourier (by positivity : 0 < ((k : ℝ) + 1)⁻¹) x
  have hg_tendsto : ∀ x, Tendsto (fun k : ℕ => g k x) atTop (𝓝 (invFourierDensity μ x)) :=
    fun x => (Complex.continuous_re.tendsto _).comp (hg_tendsto_C x)
  have hreal : ∀ x, ((invFourierDensity μ x : ℝ) : ℂ) = invFourierComplex μ x := by
    intro x
    exact tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp (hg_tendsto x))
      (hg_tendsto_C x)
  have hnonneg : ∀ x, 0 ≤ invFourierDensity μ x :=
    fun x => ge_of_tendsto' (hg_tendsto x) (fun k => hg_nonneg k x)
  -- Each `g k` has Lebesgue lintegral equal to `1` by Tonelli/Fubini
  have hg_lintegral : ∀ k : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (g k x) ∂volume = 1 := by
    intro k
    set b : ℝ := ((k : ℝ) + 1)⁻¹
    have hb : 0 < b := by positivity
    let K : ℝ → ℝ → ℝ := fun x y =>
      (2 * √(Real.pi * b))⁻¹ * Real.exp (-(y - x) ^ 2 / (4 * b))
    have hK_nonneg : ∀ x y, 0 ≤ K x y := fun x y => by dsimp [K]; positivity
    have hK_cont : Continuous (Function.uncurry K) := by
      have : Function.uncurry K = fun p : ℝ × ℝ =>
          (2 * √(Real.pi * b))⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / (4 * b)) := rfl
      rw [this]
      fun_prop
    have hgk_eq : ∀ x, ENNReal.ofReal (g k x) = ∫⁻ y : ℝ, ENNReal.ofReal (K x y) ∂μ := by
      intro x
      have hintK : Integrable (K x) μ := by
        refine (integrable_const ((2 * √(Real.pi * b))⁻¹)).mono'
          (Continuous.aestronglyMeasurable (by dsimp [K]; fun_prop))
          (Eventually.of_forall fun y => ?_)
        dsimp [K]
        rw [abs_of_nonneg (by positivity)]
        calc
          (2 * √(Real.pi * b))⁻¹ * Real.exp (-(y - x) ^ 2 / (4 * b))
            ≤ (2 * √(Real.pi * b))⁻¹ * 1 := by
              gcongr
              exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.2 (sq_nonneg _)) (by positivity))
          _ = (2 * √(Real.pi * b))⁻¹ := mul_one _
      exact ofReal_integral_eq_lintegral_ofReal hintK (Eventually.of_forall (hK_nonneg x))
    simp_rw [hgk_eq]
    rw [lintegral_lintegral_swap hK_cont.measurable.ennreal_ofReal.aemeasurable]
    have hinner : ∀ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (K x y) ∂volume = 1 := by
      intro y
      have hint_x : Integrable (fun x : ℝ => K x y) volume := by
        have hrew : (fun x : ℝ => K x y) =
            fun x : ℝ => (2 * √(Real.pi * b))⁻¹ * Real.exp (-(4 * b)⁻¹ * (x - y) ^ 2) := by
          ext x; dsimp [K]; congr 2; ring
        rw [hrew]
        exact ((integrable_exp_neg_mul_sq (by positivity : 0 < (4 * b)⁻¹)).comp_sub_right y).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Eventually.of_forall fun x => hK_nonneg x y)]
      have hint_val : ∫ x : ℝ, K x y = 1 := by
        have hrew : (fun x : ℝ => K x y) =
            fun x : ℝ => (2 * √(Real.pi * b))⁻¹ * Real.exp (-(4 * b)⁻¹ * (x - y) ^ 2) := by
          ext x; dsimp [K]; congr 2; ring
        rw [hrew, integral_const_mul, integral_sub_right_eq_self
          (fun u : ℝ => Real.exp (-(4 * b)⁻¹ * u ^ 2)) y, integral_gaussian ((4 * b)⁻¹)]
        have hdiv : Real.pi / (4 * b)⁻¹ = 4 * (Real.pi * b) := by
          field_simp [hb.ne']
        rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hne : 2 * √(Real.pi * b) ≠ 0 := by
          have : 0 < Real.pi * b := mul_pos Real.pi_pos hb
          positivity
        exact inv_mul_cancel₀ hne
      rw [hint_val, ENNReal.ofReal_one]
    simp [hinner]
  -- Fatou's lemma gives `∫⁻ x, ofReal (invFourierDensity μ x) ≤ 1 < ⊤`
  have hg_meas : ∀ k, Measurable (fun x => ENNReal.ofReal (g k x)) := by
    intro k
    have hcont : Continuous (g k) := by
      set b : ℝ := ((k : ℝ) + 1)⁻¹
      have hb : 0 < b := by positivity
      refine continuous_of_dominated (bound := fun _ => (2 * √(Real.pi * b))⁻¹) ?_ ?_
        (integrable_const _) ?_
      · intro x
        exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      · intro x
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (2 * √(Real.pi * b))⁻¹ * Real.exp (-(y - x) ^ 2 / (4 * b))
            ≤ (2 * √(Real.pi * b))⁻¹ * 1 := by
              gcongr
              exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.2 (sq_nonneg _)) (by positivity))
          _ = (2 * √(Real.pi * b))⁻¹ := mul_one _
      · refine Eventually.of_forall fun y => ?_
        fun_prop
    exact hcont.measurable.ennreal_ofReal
  have hliminf_eq : ∀ x,
      ENNReal.ofReal (invFourierDensity μ x) =
        liminf (fun k : ℕ => ENNReal.ofReal (g k x)) atTop := by
    intro x
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hg_tendsto x)).liminf_eq.symm
  have hfatou : ∫⁻ x : ℝ, ENNReal.ofReal (invFourierDensity μ x) ∂volume ≤ 1 := by
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (invFourierDensity μ x) ∂volume
        = ∫⁻ x : ℝ, liminf (fun k : ℕ => ENNReal.ofReal (g k x)) atTop ∂volume := by
            simp_rw [← hliminf_eq]
      _ ≤ liminf (fun k : ℕ => ∫⁻ x : ℝ, ENNReal.ofReal (g k x) ∂volume) atTop :=
            lintegral_liminf_le hg_meas
      _ = 1 := by
            simp_rw [hg_lintegral]
            exact tendsto_const_nhds.liminf_eq
  have hint : Integrable (invFourierDensity μ) volume := by
    refine ⟨(continuous_invFourierDensity hφ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnonneg)]
    exact lt_of_le_of_lt hfatou ENNReal.one_lt_top
  exact ⟨hreal, hnonneg, hint⟩

/-- **Fourier Inversion Theorem for Probability Measures on `ℝ`**:
If `μ` is a probability measure on `ℝ` with `Integrable (charFun μ) volume`, then `μ` has
everywhere continuous density `invFourierDensity μ` with respect to Lebesgue measure. -/
theorem hasContinuousDensity_of_integrable_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hφ : Integrable (charFun μ) volume) :
    HasContinuousDensity μ (invFourierDensity μ) := by
  obtain ⟨hreal, hnonneg, hint⟩ := invFourierDensity_real_nonneg_and_integrable hφ
  have hcont : Continuous (invFourierDensity μ) := continuous_invFourierDensity hφ
  refine ⟨hcont, hnonneg, ?_⟩
  let ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (invFourierDensity μ x))
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnonneg)).1 hint.2
  -- Show `Integrable (𝓕 (charFun μ))` from `Integrable (invFourierDensity μ)`
  have hint_complex : Integrable (invFourierComplex μ) volume := by
    have : invFourierComplex μ = fun x => Complex.ofRealCLM (invFourierDensity μ x) :=
      funext fun x => (hreal x).symm
    rw [this]
    exact Complex.ofRealCLM.integrable_comp hint
  -- Apply `Measure.ext_of_charFun` after showing `charFun μ = charFun ν`
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hint_fourier : Integrable (𝓕 (charFun μ)) volume := by
    rw [funext (fourier_charFun_eq_invFourierComplex μ)]
    exact (hint_complex.comp_mul_left' hpi_ne).const_mul _
  have hinv := (continuous_charFun_real μ).fourierInv_fourier_eq hφ hint_fourier
  have hval := congr_fun hinv t
  -- Rewrite `𝓕⁻ (𝓕 (charFun μ)) t` as `charFun ν t`
  rw [← hval, fourierInv_eq']
  simp_rw [fourier_charFun_eq_invFourierComplex μ, RCLike.inner_apply, conj_trivial]
  -- Change variables `x = 2 * π * v` via `Measure.integral_comp_mul_left`
  have hchg := Measure.integral_comp_mul_left
    (fun x : ℝ => cexp (((t * x : ℝ) : ℂ) * I) * invFourierComplex μ x) (a := 2 * Real.pi)
  rw [abs_of_pos (inv_pos.2 hpi_pos), Complex.real_smul, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 hpi_ne)] at hchg
  have hlhs_eq :
      (∫ v : ℝ, cexp (((2 * Real.pi * (t * v) : ℝ) : ℂ) * I) •
        (((2 * Real.pi : ℝ) : ℂ) * invFourierComplex μ (2 * Real.pi * v))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∫ v : ℝ, cexp (((t * (2 * Real.pi * v) : ℝ) : ℂ) * I) *
          invFourierComplex μ (2 * Real.pi * v) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul]
    have hexp_arg : 2 * Real.pi * (t * v) = t * (2 * Real.pi * v) := by ring
    rw [hexp_arg]
    ring
  rw [hlhs_eq, hchg]
  -- Now relate `charFun ν t` to `∫ x, cexp (t * x * I) * invFourierComplex μ x`
  change _ = charFun ν t
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    hcont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnonneg x), Complex.real_smul, hreal x]
  have : (t : ℂ) * (x : ℂ) * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, mul_comm]

end TLMC.P00000000136
