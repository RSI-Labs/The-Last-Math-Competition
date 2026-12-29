import Main.ContinuedFraction
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace TLMC.P00000000137

open MeasureTheory Measure Filter Set
open scoped ENNReal Topology

/-- The Gauss–Kuzmin probability mass function on positive integers `k ≥ 1`:
`P(k) = log₂(1 + 1 / (k(k + 2)))`. -/
noncomputable def gaussKuzminMeasure (k : ℕ) : ℝ :=
  Real.logb 2 (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)))

/-- Real density of the invariant Gauss probability measure on `(0, 1)`. -/
noncomputable def gaussDensityReal (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) 1 then 1 / (Real.log 2 * (1 + x)) else 0

/-- `ℝ≥0∞`-valued density of the Gauss measure on `ℝ`. -/
noncomputable def gaussDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussDensityReal x)

/-- The invariant Gauss probability measure `dμ_G(x) = dx / ((log 2)(1 + x))` on `(0, 1)`. -/
noncomputable def gaussMeasure : Measure ℝ :=
  MeasureTheory.volume.withDensity gaussDensity

/-- Inverse branch `ψ_k(y) = 1 / (k + y)` of the Gauss map on `(0, 1)`. -/
noncomputable def gaussInvBranch (k : ℕ) (y : ℝ) : ℝ :=
  1 / ((k : ℝ) + y)

/-- Normalized Perron–Frobenius branch weight `w_n(y) = (1 + y) / ((n + 1 + y)(n + 2 + y))`
(where `k = n + 1 ≥ 1`). -/
noncomputable def gaussWeight (n : ℕ) (y : ℝ) : ℝ :=
  (1 + y) / (((n : ℝ) + 1 + y) * ((n : ℝ) + 2 + y))

lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

lemma measurable_gaussDensityReal : Measurable gaussDensityReal := by
  unfold gaussDensityReal
  exact Measurable.ite measurableSet_Ioo
    (measurable_const.div (measurable_const.mul (measurable_const.add measurable_id)))
    measurable_const

@[fun_prop]
lemma measurable_gaussDensity : Measurable gaussDensity :=
  ENNReal.measurable_ofReal.comp measurable_gaussDensityReal

lemma gaussMeasure_compl_Ioo : gaussMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [gaussMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  refine (lintegral_eq_zero_iff measurable_gaussDensity).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
  simp [gaussDensity, gaussDensityReal, show x ∉ Set.Ioo (0 : ℝ) 1 from hx]

lemma gaussMeasure_countable_zero {s : Set ℝ} (hs : s.Countable) : gaussMeasure s = 0 := by
  rw [gaussMeasure, withDensity_apply _ hs.measurableSet]
  have hv : MeasureTheory.volume s = 0 := hs.measure_zero MeasureTheory.volume
  simp [Measure.restrict_eq_zero.mpr hv]

lemma lintegral_gaussDensity_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ x in Set.Ioo a b, gaussDensity x ∂MeasureTheory.volume =
      ENNReal.ofReal ((Real.log (1 + b) - Real.log (1 + a)) / Real.log 2) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo ha hb
  have hcongr : ∫⁻ x in Set.Ioo a b, gaussDensity x ∂MeasureTheory.volume =
      ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) ∂MeasureTheory.volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo ?_
    intro x hx
    simp [gaussDensity, gaussDensityReal, hsub hx]
  rw [hcongr]
  let f : ℝ → ℝ := fun x => 1 / (Real.log 2 * (1 + x))
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_
    intro x hx
    have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    exact mul_ne_zero hlog2 h1x
  have hf_int_Icc : IntegrableOn f (Set.Icc a b) MeasureTheory.volume :=
    hf_cont.integrableOn_Icc
  have hf_int : IntegrableOn f (Set.Ioo a b) MeasureTheory.volume :=
    hf_int_Icc.mono_set Set.Ioo_subset_Icc_self
  have hf_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hlog2 : 0 ≤ Real.log 2 := log_two_pos.le
    have h1x : 0 ≤ 1 + x := by linarith [hx.1]
    exact div_nonneg zero_le_one (mul_nonneg hlog2 h1x)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun x => Real.log (1 + x) / Real.log 2
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x) / Real.log 2)
        ((1 / (1 + x)) / Real.log 2) x := by
      simpa using (((hasDerivAt_id x).const_add 1).log h1x.ne').div_const (Real.log 2)
    have hfeq : (1 / (1 + x)) / Real.log 2 = f x := by
      dsimp [f]
      field_simp [log_two_pos.ne', h1x.ne']
    rwa [hfeq] at hd
  have hint : IntervalIntegrable f MeasureTheory.volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

lemma gaussMeasure_Ioo_zero_one : gaussMeasure (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [gaussMeasure, withDensity_apply _ measurableSet_Ioo,
    lintegral_gaussDensity_Ioo le_rfl zero_le_one le_rfl]
  have h : (Real.log (1 + 1) - Real.log (1 + 0)) / Real.log 2 = 1 := by
    norm_num [div_self log_two_pos.ne']
  rw [h, ENNReal.ofReal_one]

instance : IsProbabilityMeasure gaussMeasure := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set ℝ) = Set.Ioo (0 : ℝ) 1 ∪ (Set.Ioo (0 : ℝ) 1)ᶜ :=
    (Set.union_compl_self _).symm
  rw [huniv, measure_union disjoint_compl_right measurableSet_Ioo.compl,
    gaussMeasure_Ioo_zero_one, gaussMeasure_compl_Ioo, add_zero]

lemma gaussKuzminMeasure_eq_div_log_two {k : ℕ} :
    gaussKuzminMeasure k = Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 := by
  rw [gaussKuzminMeasure, Real.logb]

lemma gaussKuzminMeasure_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussKuzminMeasure k := by
  rw [gaussKuzminMeasure_eq_div_log_two]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have harg : 1 < 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by
    have : 0 < 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
    linarith
  exact div_pos (Real.log_pos harg) log_two_pos

lemma gaussKuzminMeasure_nonneg (k : ℕ) : 0 ≤ gaussKuzminMeasure k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [gaussKuzminMeasure, Real.logb]
  · exact (gaussKuzminMeasure_pos (Nat.pos_of_ne_zero hk)).le

lemma gaussKuzminMeasure_le {k : ℕ} (hk : 1 ≤ k) :
    gaussKuzminMeasure k ≤ 1 / (Real.log 2 * ((k : ℝ) * ((k : ℝ) + 2))) := by
  rw [gaussKuzminMeasure_eq_div_log_two]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpos : 0 < 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
  have hlog : Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) ≤
      1 / ((k : ℝ) * ((k : ℝ) + 2)) := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  calc
    Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2
      ≤ (1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog log_two_pos.le
    _ = 1 / (Real.log 2 * ((k : ℝ) * ((k : ℝ) + 2))) := by
        field_simp [log_two_pos.ne']

lemma gaussKuzminMeasure_ge {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) ≤ gaussKuzminMeasure k := by
  rw [gaussKuzminMeasure_eq_div_log_two]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have harg_eq : 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) =
      ((k : ℝ) + 1) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2)) := by
    field_simp
    ring
  have hrec_pos : 0 < ((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 := by positivity
  have hlog_rec := Real.log_le_sub_one_of_pos hrec_pos
  have hlog_ge : 1 / ((k : ℝ) + 1) ^ 2 ≤
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
    have hinv : ((k : ℝ) + 1) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2)) =
        (((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2)⁻¹ := (inv_div _ _).symm
    rw [harg_eq, hinv, Real.log_inv]
    have hdiff : 1 - ((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 =
        1 / ((k : ℝ) + 1) ^ 2 := by
      field_simp
      ring
    linarith
  have hlog_pos : 0 ≤ Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) :=
    le_trans (by positivity) hlog_ge
  have hdiv_log2 : Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) ≤
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    nlinarith [log_two_le_one]
  have hdenom : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
  have hfrac : 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hdenom
  exact le_trans hfrac (le_trans hlog_ge hdiv_log2)

lemma gaussMeasure_gaussBranch {k : ℕ} (hk : 1 ≤ k) :
    gaussMeasure (gaussBranch k) = ENNReal.ofReal (gaussKuzminMeasure k) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hab : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos (by linarith)
  have hb : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hk_pos]; linarith
  rw [gaussMeasure, gaussBranch, withDensity_apply _ measurableSet_Ioo,
    lintegral_gaussDensity_Ioo (by positivity) hab hb, gaussKuzminMeasure_eq_div_log_two]
  congr 2
  have h1 : 0 < 1 + 1 / (k : ℝ) := by positivity
  have h2 : 0 < 1 + 1 / ((k : ℝ) + 1) := by positivity
  rw [← Real.log_div h1.ne' h2.ne']
  congr 1
  field_simp
  ring

lemma gaussMeasure_real_gaussBranch {k : ℕ} (hk : 1 ≤ k) :
    gaussMeasure.real (gaussBranch k) = gaussKuzminMeasure k := by
  rw [Measure.real, gaussMeasure_gaussBranch hk,
    ENNReal.toReal_ofReal (gaussKuzminMeasure_nonneg k)]

lemma gaussInvBranch_image_Ioo {k : ℕ} (hk : 1 ≤ k) :
    gaussInvBranch k '' Set.Ioo (0 : ℝ) 1 = gaussBranch k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  ext x
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    have hky : (0 : ℝ) < (k : ℝ) + y := by linarith
    refine ⟨?_, ?_⟩
    · exact one_div_lt_one_div_of_lt hky (by linarith)
    · exact one_div_lt_one_div_of_lt hk_pos (by linarith)
  · rintro ⟨hx1, hx2⟩
    have hx_pos : 0 < x := lt_trans (by positivity) hx1
    refine ⟨x⁻¹ - (k : ℝ), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hk_pos] at hx2
      have : (k : ℝ) < x⁻¹ := by
        rw [lt_inv_comm₀ hk_pos hx_pos, inv_eq_one_div, lt_div_iff₀ hk_pos]
        linarith
      linarith
    · have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hk1_pos] at hx1
      have : x⁻¹ < (k : ℝ) + 1 := by
        rw [inv_lt_comm₀ hx_pos hk1_pos, inv_eq_one_div, div_lt_iff₀ hk1_pos]
        linarith
      linarith
    · simp only [gaussInvBranch]
      field_simp [hx_pos.ne']
      ring

lemma gaussMap_gaussInvBranch {k : ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    gaussMap (gaussInvBranch k y) = y := by
  have hky : (0 : ℝ) < (k : ℝ) + y := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hy.1]
  unfold gaussMap gaussInvBranch
  have hinv : (1 / ((k : ℝ) + y))⁻¹ = y + (k : ℝ) := by
    rw [one_div, inv_inv, add_comm]
  rw [hinv, Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩

/-- Master 1D Jacobian branch formula on `J_{n+1}` with respect to `gaussMeasure`. -/
lemma setLIntegral_gaussBranch_eq (n : ℕ) (v : ℝ → ℝ≥0∞) :
    ∫⁻ x in gaussBranch (n + 1), v x ∂gaussMeasure =
      ∫⁻ y, ENNReal.ofReal (gaussWeight n y) * v (gaussInvBranch (n + 1) y) ∂gaussMeasure := by
  have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hfin : ∀ (s : Set ℝ), ∀ᵐ x ∂MeasureTheory.volume.restrict s, gaussDensity x < ∞ :=
    fun _ => Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  nth_rw 1 [gaussMeasure]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    MeasureTheory.volume measurable_gaussDensity v (measurableSet_gaussBranch (n + 1)) (hfin _)]
  simp only [Pi.mul_apply]
  rw [← gaussInvBranch_image_Ioo hn1]
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (gaussInvBranch (n + 1))
        (-(1 / (((n + 1 : ℕ) : ℝ) + y) ^ 2)) (Set.Ioo (0 : ℝ) 1) y := by
    intro y hy
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + y := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [hy.1]
    have hd := (hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id y).const_add ((n + 1 : ℕ) : ℝ)) hpos.ne'
    have hdeq : ((0 : ℝ) * (((n + 1 : ℕ) : ℝ) + y) - 1 * 1) / (((n + 1 : ℕ) : ℝ) + y) ^ 2 =
        -(1 / (((n + 1 : ℕ) : ℝ) + y) ^ 2) := by ring
    exact (hdeq ▸ hd).hasDerivWithinAt
  have hanti : AntitoneOn (gaussInvBranch (n + 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro y1 hy1 y2 hy2 hle
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + y1 := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [hy1.1]
    exact one_div_le_one_div_of_le hpos1 (by linarith)
  rw [lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioo hderiv hanti]
  have hrhs_restrict :
      ∫⁻ y, ENNReal.ofReal (gaussWeight n y) * v (gaussInvBranch (n + 1) y) ∂gaussMeasure =
      ∫⁻ y in Set.Ioo (0 : ℝ) 1,
        gaussDensity y * (ENNReal.ofReal (gaussWeight n y) * v (gaussInvBranch (n + 1) y))
        ∂MeasureTheory.volume := by
    have hcompl : ∫⁻ y in (Set.Ioo (0 : ℝ) 1)ᶜ,
        ENNReal.ofReal (gaussWeight n y) * v (gaussInvBranch (n + 1) y) ∂gaussMeasure = 0 := by
      rw [Measure.restrict_eq_zero.mpr gaussMeasure_compl_Ioo, lintegral_zero_measure]
    rw [← setLIntegral_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) 1),
      lintegral_union measurableSet_Ioo.compl disjoint_compl_right, hcompl, add_zero]
    rw [gaussMeasure, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
      MeasureTheory.volume measurable_gaussDensity _ measurableSet_Ioo (hfin _)]
    rfl
  rw [hrhs_restrict]
  refine setLIntegral_congr_fun measurableSet_Ioo ?_
  intro y hy
  have himg : gaussInvBranch (n + 1) y ∈ Set.Ioo (0 : ℝ) 1 := by
    apply gaussBranch_subset_Ioo hn1
    rw [← gaussInvBranch_image_Ioo hn1]
    exact ⟨y, hy, rfl⟩
  simp only [neg_neg, ← mul_assoc]
  congr 1
  simp only [gaussDensity, gaussDensityReal, hy, himg, ↓reduceIte]
  unfold gaussWeight gaussInvBranch
  have hy0 : 0 < y := hy.1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hy_pos : 0 < 1 + y := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 + y := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 + y := by linarith
  have hnn1 : 0 ≤ 1 / (((n + 1 : ℕ) : ℝ) + y) ^ 2 := by positivity
  have hnn2 : 0 ≤ 1 / (Real.log 2 * (1 + y)) := by
    have : 0 ≤ Real.log 2 := log_two_pos.le
    positivity
  rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2]
  congr 1
  push_cast
  field_simp [log_two_pos.ne', hy_pos.ne', hn_pos.ne', hn2_pos.ne']
  ring

lemma gaussMeasure_iUnion_gaussBranch_compl :
    gaussMeasure (⋃ n : ℕ, gaussBranch (n + 1))ᶜ = 0 := by
  have hsub : (⋃ n : ℕ, gaussBranch (n + 1))ᶜ ⊆
      (Set.Ioo (0 : ℝ) 1)ᶜ ∪ Set.range (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    intro x hx
    by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
    · right
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
      have hx_pos : 0 < x := hx01.1
      have hinv1 : 1 < x⁻¹ := one_lt_inv₀ hx_pos |>.mpr hx01.2
      let k : ℕ := ⌊x⁻¹⌋₊
      have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hinv1.le)
      obtain ⟨n, hk_eq⟩ := Nat.exists_eq_add_of_le' hk1
      have hle : ((n + 1 : ℕ) : ℝ) ≤ x⁻¹ := by
        rw [← hk_eq]; exact Nat.floor_le (by positivity)
      have hlt : x⁻¹ < ((n + 1 : ℕ) : ℝ) + 1 := by
        rw [← hk_eq]; exact Nat.lt_floor_add_one x⁻¹
      rcases eq_or_lt_of_le hle with heq | hstrict
      · refine ⟨n, ?_⟩
        dsimp
        have : x = (((n + 1 : ℕ) : ℝ))⁻¹ := by
          rw [heq, inv_inv]
        rw [this, one_div]
        push_cast
        ring_nf
      · exfalso
        apply hx n
        refine ⟨?_, ?_⟩
        · have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hn2]
          have := mul_lt_mul_of_pos_right hlt hx_pos
          rw [inv_mul_cancel₀ hx_pos.ne'] at this
          linarith
        · have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [lt_div_iff₀ hn1]
          have := mul_lt_mul_of_pos_right hstrict hx_pos
          rw [inv_mul_cancel₀ hx_pos.ne'] at this
          linarith
    · exact Or.inl hx01
  refine measure_mono_null hsub ?_
  refine measure_union_null gaussMeasure_compl_Ioo ?_
  exact gaussMeasure_countable_zero (Set.countable_range _)

/-- Master decomposition of any `gaussMeasure` Lebesgue integral across all branches `J_{n+1}`. -/
lemma lintegral_gaussMeasure_eq_tsum (v : ℝ → ℝ≥0∞) :
    ∫⁻ x, v x ∂gaussMeasure =
      ∑' n : ℕ, ∫⁻ y, ENNReal.ofReal (gaussWeight n y) * v (gaussInvBranch (n + 1) y)
        ∂gaussMeasure := by
  let U := ⋃ n : ℕ, gaussBranch (n + 1)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion (fun n => measurableSet_gaussBranch (n + 1))
  have hcompl : ∫⁻ x in Uᶜ, v x ∂gaussMeasure = 0 := by
    rw [Measure.restrict_eq_zero.mpr gaussMeasure_iUnion_gaussBranch_compl, lintegral_zero_measure]
  rw [← setLIntegral_univ, ← Set.union_compl_self U,
    lintegral_union hU_meas.compl disjoint_compl_right, hcompl, add_zero,
    lintegral_iUnion (fun n => measurableSet_gaussBranch (n + 1)) pairwiseDisjoint_gaussBranch]
  congr 1
  ext n
  exact setLIntegral_gaussBranch_eq n v

lemma gaussWeight_eq_sub (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    gaussWeight n y =
      ((n : ℝ) + 1) / ((n : ℝ) + 2 + y) - (n : ℝ) / ((n : ℝ) + 1 + y) := by
  unfold gaussWeight
  have h1 : (0 : ℝ) < (n : ℝ) + 1 + y := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 + y := by positivity
  field_simp [h1.ne', h2.ne']
  ring

lemma gaussWeight_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gaussWeight n y := by
  unfold gaussWeight
  positivity

lemma hasSum_gaussWeight {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun n : ℕ => gaussWeight n y) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => gaussWeight_nonneg n hy)]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, gaussWeight n y =
      (N : ℝ) / ((N : ℝ) + 1 + y) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, gaussWeight_eq_sub N hy]
      push_cast
      ring
  simp_rw [hsum]
  have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (1 + (1 + y) / (N : ℝ))) atTop (𝓝 ((1 : ℝ) / (1 + 0))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by norm_num)
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
  rw [h1] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < (N : ℝ) + 1 + y := by positivity
  field_simp [hN_pos.ne', hden.ne']
  ring

lemma tsum_ofReal_gaussWeight {y : ℝ} (hy : 0 ≤ y) :
    ∑' n : ℕ, ENNReal.ofReal (gaussWeight n y) = 1 := by
  have hs : Summable (fun n : ℕ => gaussWeight n y) := (hasSum_gaussWeight hy).summable
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => gaussWeight_nonneg n hy) hs,
    (hasSum_gaussWeight hy).tsum_eq, ENNReal.ofReal_one]

/-- The Gauss map preserves the Gauss probability measure `gaussMeasure`. -/
theorem measurePreserving_gaussMap :
    MeasurePreserving gaussMap gaussMeasure gaussMeasure := by
  refine ⟨measurable_gaussMap, ?_⟩
  ext E hE
  rw [Measure.map_apply measurable_gaussMap hE]
  let v : ℝ → ℝ≥0∞ := fun x => (E.indicator (1 : ℝ → ℝ≥0∞)) (gaussMap x)
  have h1 : gaussMeasure (gaussMap ⁻¹' E) = ∫⁻ x, v x ∂gaussMeasure := by
    rw [← lintegral_indicator_one (measurable_gaussMap hE)]
    rfl
  rw [h1, lintegral_gaussMeasure_eq_tsum v]
  have hae_Ioo : ∀ᵐ y ∂gaussMeasure, y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    exact gaussMeasure_compl_Ioo
  have hterm : ∀ n : ℕ,
      ∫⁻ y, ENNReal.ofReal (gaussWeight n y) * v (gaussInvBranch (n + 1) y)
        ∂gaussMeasure =
      ∫⁻ y, ENNReal.ofReal (gaussWeight n y) * E.indicator 1 y ∂gaussMeasure := by
    intro n
    refine lintegral_congr_ae ?_
    filter_upwards [hae_Ioo] with y hy
    dsimp [v]
    rw [gaussMap_gaussInvBranch hy]
  simp_rw [hterm]
  have hmeas_term : ∀ n : ℕ,
      AEMeasurable (fun y => ENNReal.ofReal (gaussWeight n y) * E.indicator 1 y) gaussMeasure := by
    intro n
    refine ((ENNReal.measurable_ofReal.comp ?_).mul (measurable_const.indicator hE)).aemeasurable
    unfold gaussWeight
    exact (measurable_const.add measurable_id).div
      (((measurable_const.add measurable_id)).mul (measurable_const.add measurable_id))
  rw [← lintegral_tsum hmeas_term]
  have hrhs : gaussMeasure E = ∫⁻ y, E.indicator 1 y ∂gaussMeasure :=
    (lintegral_indicator_one hE).symm
  rw [hrhs]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_Ioo] with y hy
  simp_rw [ENNReal.tsum_mul_right, tsum_ofReal_gaussWeight hy.1.le, one_mul]

lemma measurePreserving_gaussMap_iterate (m : ℕ) :
    MeasurePreserving (gaussMap^[m]) gaussMeasure gaussMeasure :=
  measurePreserving_gaussMap.iterate m

lemma ae_gaussMeasure_irrational_mem_Ioo :
    ∀ᵐ x ∂gaussMeasure, Irrational x ∧ x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂gaussMeasure, Irrational x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [hsub]
    exact gaussMeasure_countable_zero (Set.countable_range _)
  have h2 : ∀ᵐ x ∂gaussMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    exact gaussMeasure_compl_Ioo
  filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩

/-- Any `ℤ`-periodic property holding `gaussMeasure`-almost everywhere holds
Lebesgue-almost everywhere on all of `ℝ`. -/
theorem ae_volume_of_ae_gaussMeasure_periodic {P : ℝ → Prop}
    (hper : ∀ (x : ℝ) (z : ℤ), P (x + (z : ℝ)) ↔ P x)
    (hae : ∀ᵐ x ∂gaussMeasure, P x) :
    ∀ᵐ α : ℝ ∂MeasureTheory.volume, P α := by
  rw [ae_iff] at hae ⊢
  set N : Set ℝ := {x : ℝ | ¬ P x}
  let M : Set ℝ := toMeasurable gaussMeasure N
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable gaussMeasure N
  have hNM : N ⊆ M := subset_toMeasurable gaussMeasure N
  have hM_zero : gaussMeasure M = 0 := by rw [measure_toMeasurable]; exact hae
  let M₀ : Set ℝ := M ∩ Set.Ioo (0 : ℝ) 1
  have hM₀_meas : MeasurableSet M₀ := hM_meas.inter measurableSet_Ioo
  have hM₀_gauss : gaussMeasure M₀ = 0 :=
    measure_mono_null Set.inter_subset_left hM_zero
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.log 2))
  have hc_ne : c ≠ 0 := by
    have : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos log_two_pos)
    exact (ENNReal.ofReal_pos.mpr this).ne'
  have hc_le : c * MeasureTheory.volume M₀ ≤ gaussMeasure M₀ := by
    rw [gaussMeasure, withDensity_apply _ hM₀_meas, ← setLIntegral_const]
    refine setLIntegral_mono' hM₀_meas ?_
    intro x ⟨_, hx01⟩
    simp only [c, gaussDensity, gaussDensityReal, hx01, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog2 : 0 < Real.log 2 := log_two_pos
    have h1x : 0 < 1 + x := by linarith [hx01.1]
    refine one_div_le_one_div_of_le (mul_pos hlog2 h1x) ?_
    nlinarith [hx01.2]
  rw [hM₀_gauss, nonpos_iff_eq_zero, mul_eq_zero] at hc_le
  have hvol_M₀ : MeasureTheory.volume M₀ = 0 := hc_le.resolve_left hc_ne
  have hvol_N_Ioo : MeasureTheory.volume (N ∩ Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (Set.inter_subset_inter_left _ hNM) hvol_M₀
  have hvol_N_Ico : MeasureTheory.volume (N ∩ Set.Ico (0 : ℝ) 1) = 0 := by
    have hsub : N ∩ Set.Ico (0 : ℝ) 1 ⊆ (N ∩ Set.Ioo (0 : ℝ) 1) ∪ ({0} : Set ℝ) := by
      intro x ⟨hxN, hx0, hx1⟩
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · exact Or.inr rfl
      · exact Or.inl ⟨hxN, hpos, hx1⟩
    refine measure_mono_null hsub (measure_union_null hvol_N_Ioo ?_)
    simp
  have hcover : N ⊆ ⋃ z : ℤ, (fun α : ℝ => α + ((-z : ℤ) : ℝ)) ⁻¹' (N ∩ Set.Ico (0 : ℝ) 1) := by
    intro α hα
    rw [Set.mem_iUnion]
    refine ⟨⌊α⌋, ?_⟩
    have hfr_eq : α + ((-⌊α⌋ : ℤ) : ℝ) = Int.fract α := by
      simp [Int.fract, sub_eq_add_neg]
    simp only [Set.mem_preimage, hfr_eq]
    refine ⟨?_, Int.fract_nonneg α, Int.fract_lt_one α⟩
    intro hPfr
    apply hα
    have := (hper α (-⌊α⌋)).mp (by rwa [hfr_eq])
    exact this
  refine measure_mono_null hcover (measure_iUnion_null ?_)
  intro z
  rw [measure_preimage_add_right]
  exact hvol_N_Ico

end TLMC.P00000000137
