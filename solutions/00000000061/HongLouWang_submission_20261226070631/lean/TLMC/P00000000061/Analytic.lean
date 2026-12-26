module

public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

namespace TLMC.P00000000061

open MeasureTheory Set AddCircle

/-- The torus `𝕋 = ℝ/ℤ`. -/
abbrev Torus := AddCircle (1 : ℝ)

/-- The index set `{0} ∪ ±P`. -/
def PrimeSpectrum : Set ℤ := {0} ∪ {l | ∃ p, Nat.Prime p ∧ (l = p ∨ l = -p)}

/-- The exponential `e^{2πi j x}` restricted to `E`, as an element of `L²(E)`. -/
noncomputable def expLp (E : Set Torus) (j : ℤ) : Lp ℂ 2 (AddCircle.haarAddCircle.restrict E) :=
  (MeasureTheory.MemLp.of_bound (AddCircle.fourier j).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ le_of_eq (by simp [AddCircle.fourier_apply, Circle.norm_coe]))).toLp
      (fun x ↦ AddCircle.fourier j x)

lemma coeFn_expLp (E : Set Torus) (j : ℤ) :
    (expLp E j : Torus → ℂ) =ᵐ[AddCircle.haarAddCircle.restrict E] (fun x ↦ AddCircle.fourier j x) := by
  unfold expLp
  exact MeasureTheory.MemLp.coeFn_toLp _

/-- Indicator of `E` as a function on the torus. -/
noncomputable def ind (E : Set Torus) : Torus → ℂ := fun x ↦ E.indicator (fun _ ↦ (1 : ℂ)) x

/-- Fourier coefficients of the indicator of `E`: `A E k = ∫_E e^{-2πi k x} dx`. -/
noncomputable def A (E : Set Torus) (k : ℤ) : ℂ := AddCircle.fourierCoeff (ind E) k

lemma A_eq_integral (E : Set Torus) (hE : MeasurableSet E) (k : ℤ) :
    A E k = ∫ x in E, AddCircle.fourier (-k) x ∂AddCircle.haarAddCircle := by
  have h1 : A E k = ∫ x : Torus, AddCircle.fourier (-k) x • ind E x ∂AddCircle.haarAddCircle := rfl
  have hind : ∫ x : Torus, E.indicator (fun x ↦ AddCircle.fourier (-k) x • (1 : ℂ)) x
        ∂AddCircle.haarAddCircle
      = ∫ x in E, AddCircle.fourier (-k) x • (1 : ℂ) ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_indicator hE
  rw [h1]
  have h2 : (fun x ↦ AddCircle.fourier (-k) x • ind E x)
      = E.indicator (fun x ↦ AddCircle.fourier (-k) x • (1 : ℂ)) := by
    funext x
    unfold ind
    by_cases h : x ∈ E <;> simp [h]
  rw [integral_congr_ae (ae_of_all _ (congrFun h2)), hind]
  simp

lemma inner_expLp (E : Set Torus) (hE : MeasurableSet E) (i j : ℤ) :
    inner ℂ (expLp E i) (expLp E j) = A E (i - j) := by
  rw [MeasureTheory.L2.inner_def, A_eq_integral E hE]
  have h : (fun x ↦ inner ℂ (expLp E i x) (expLp E j x))
      =ᵐ[AddCircle.haarAddCircle.restrict E] fun x ↦ AddCircle.fourier (j - i) x := by
    filter_upwards [coeFn_expLp E i, coeFn_expLp E j] with x hi hj
    rw [hi, hj, RCLike.inner_apply', ← AddCircle.fourier_neg, ← AddCircle.fourier_add,
      show j - i = -i + j by ring]
  rw [integral_congr_ae h, show j - i = -(i - j) by ring]

lemma A_zero (E : Set Torus) (hE : MeasurableSet E) : A E 0 = AddCircle.haarAddCircle.real E := by
  rw [A_eq_integral E hE]
  simp [MeasureTheory.measureReal_def]

lemma norm_expLp_sq (E : Set Torus) (hE : MeasurableSet E) (j : ℤ) :
    ‖expLp E j‖ ^ 2 = AddCircle.haarAddCircle.real E := by
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (expLp E j)
  rw [inner_expLp E hE, sub_self, A_zero E hE] at h1
  exact h1.symm

/-- A family `v : ι → H` is a *complete orthogonal system* (an orthogonal basis) of a complex
Hilbert space `H`: every `v i` is nonzero, distinct members are orthogonal, and only `0` is
orthogonal to all of them. -/
structure IsOrthoBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    (v : ι → H) : Prop where
  nonzero : ∀ i, v i ≠ 0
  ortho : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0
  complete : ∀ x : H, (∀ i, inner ℂ x (v i) = 0) → x = 0

lemma parseval (E : Set Torus) (hE : MeasurableSet E)
    (hb : IsOrthoBasis (fun l : PrimeSpectrum => expLp E l.val)) :
    0 < AddCircle.haarAddCircle.real E ∧ ∀ n : ℤ,
      ∑' l : PrimeSpectrum, ‖A E (l.val - n)‖ ^ 2 = (AddCircle.haarAddCircle.real E) ^ 2 := by
  classical
  have hpos : 0 < AddCircle.haarAddCircle.real E := by
    have h := hb.nonzero ⟨0, by simp [PrimeSpectrum]⟩
    have h2 : ‖expLp E (⟨0, by simp [PrimeSpectrum]⟩ : PrimeSpectrum).val‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr h)
    rw [norm_expLp_sq E hE] at h2
    exact lt_of_le_of_ne MeasureTheory.measureReal_nonneg h2.symm
  refine ⟨hpos, fun n => ?_⟩
  set r := AddCircle.haarAddCircle.real E with hr
  set c := Real.sqrt r with hc
  have hc2 : c ^ 2 = r := Real.sq_sqrt (le_of_lt hpos)
  have hcpos : 0 < c := Real.sqrt_pos.2 hpos
  set u : PrimeSpectrum → Lp ℂ 2 (AddCircle.haarAddCircle.restrict E) :=
    fun l => ((c⁻¹ : ℝ) : ℂ) • expLp E l.val with hu
  have hnorme : ∀ l : PrimeSpectrum, ‖expLp E l.val‖ = c := by
    intro l
    refine (Real.sqrt_eq_iff_mul_self_eq hpos.le (norm_nonneg _)).mpr ?_ |>.symm
    rw [← pow_two]
    exact (norm_expLp_sq E hE _).symm
  have hu_orth : Orthonormal ℂ u := by
    refine ⟨fun l => ?_, fun i j hij => ?_⟩
    · rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcpos), hnorme,
        inv_mul_cancel₀ hcpos.ne']
    · show inner ℂ (((c⁻¹ : ℝ) : ℂ) • expLp E i.val) (((c⁻¹ : ℝ) : ℂ) • expLp E j.val) = 0
      rw [inner_smul_left, Complex.conj_ofReal, inner_smul_right, hb.ortho i j hij, mul_zero,
        mul_zero]
  have hb' : (Submodule.span ℂ (Set.range u))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x hx
    rw [Submodule.mem_orthogonal] at hx
    apply hb.complete x
    intro l
    have h1 := hx (u l) (Submodule.subset_span ⟨l, rfl⟩)
    rw [hu, inner_smul_left, Complex.conj_ofReal, mul_eq_zero] at h1
    rcases h1 with h | h
    · norm_cast at h
      exact (inv_ne_zero hcpos.ne' h).elim
    · rw [← inner_conj_symm, h]
      simp
  have hcoe := HilbertBasis.coe_mkOfOrthogonalEqBot hu_orth hb'
  have hterm : ∀ l : PrimeSpectrum,
      ‖inner ℂ (u l) (expLp E n)‖ ^ 2 = (c⁻¹ : ℝ) ^ 2 * ‖A E (l.val - n)‖ ^ 2 := by
    intro l
    rw [hu, inner_smul_left, Complex.conj_ofReal, inner_expLp E hE, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcpos), ← mul_pow]
  have hpS := HilbertBasis.hasSum_norm_inner_sq
    (HilbertBasis.mkOfOrthogonalEqBot hu_orth hb') (expLp E n)
  rw [hcoe] at hpS
  simp_rw [hterm] at hpS
  have hS := hpS.summable
  have hfS : Summable (fun l : PrimeSpectrum => ‖A E (l.val - n)‖ ^ 2) := by
    have h3 := hS.mul_left (c ^ 2)
    convert h3 using 1
    funext l
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcpos.ne', one_pow, one_mul]
  have hp := hpS.tsum_eq
  rw [norm_expLp_sq E hE] at hp
  have hmul : ∑' l : PrimeSpectrum, (c⁻¹ : ℝ) ^ 2 * ‖A E (l.val - n)‖ ^ 2
      = (c⁻¹ : ℝ) ^ 2 * ∑' l : PrimeSpectrum, ‖A E (l.val - n)‖ ^ 2 :=
    Summable.tsum_mul_left _ hfS
  rw [hmul] at hp
  have hinv : (c⁻¹ : ℝ) ^ 2 = r⁻¹ := by rw [inv_pow, ← hc2]
  rw [hinv] at hp
  have key := congrArg (fun t : ℝ => r * t) hp
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at key
  rw [← hr] at key
  rw [pow_two r]
  exact key

lemma hasSum_sq_A (E : Set Torus) (hE : MeasurableSet E) :
    HasSum (fun k : ℤ => ‖A E k‖ ^ 2) (AddCircle.haarAddCircle.real E) := by
  have hcoe := indicatorConstLp_coeFn (μ := AddCircle.haarAddCircle) (p := 2) (s := E) (c := (1 : ℂ))
    (hs := hE) (hμs := MeasureTheory.measure_ne_top _ _)
  set f : Lp ℂ 2 AddCircle.haarAddCircle :=
    indicatorConstLp 2 hE (MeasureTheory.measure_ne_top _ _) (1 : ℂ) with hf
  have h1 : AddCircle.fourierCoeff (f : Torus → ℂ) = A E := by
    funext i
    unfold A
    rw [AddCircle.fourierCoeff_congr_ae hcoe]
    rfl
  have h2 : ∫ t, ‖(f : Torus → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle
      = AddCircle.haarAddCircle.real E := by
    rw [integral_congr_ae (hcoe.mono (fun x hx => by rw [hx]))]
    have hi : ∀ a : Torus, ‖E.indicator (fun _ ↦ (1 : ℂ)) a‖ ^ 2
        = E.indicator (fun _ ↦ (1 : ℝ)) a := by
      intro a
      by_cases h : a ∈ E <;> simp [h]
    have hind : ∫ a : Torus, E.indicator (fun _ ↦ (1 : ℝ)) a ∂AddCircle.haarAddCircle
        = ∫ a in E, (1 : ℝ) ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_indicator hE
    rw [integral_congr_ae (ae_of_all _ hi), hind, setIntegral_const]
    simp
  have hp := AddCircle.hasSum_sq_fourierCoeff f
  rw [h2] at hp
  simp_rw [h1] at hp
  exact hp

end TLMC.P00000000061
