import Carleson.ToMathlib.Distribution
import Carleson.ToMathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set ENNReal NNReal Real

noncomputable section
namespace TLMC.P00000000060

def window := Ioo (-1 : ℝ) (2 * π + 1)

def size : ℝ≥0 := (volume window).toNNReal ^ (2 / 3 : ℝ) + 3

lemma size_pos : 0 < size := by unfold size; positivity

lemma decay {f : ℝ → ℂ} {a : ℝ≥0} (ha : 0 < a) (hf : eLpNorm f 2 ≤ a)
    {t : ℝ} (ht : 0 < t) :
    distribution f (ENNReal.ofReal (a * t)) volume ^ (2 / 3 : ℝ) ≤ ENNReal.ofReal (t ^ (-4 / 3 : ℝ)) := by
  have h : ENNReal.ofReal (a * t) ≠ 0 := (ofReal_pos.mpr (mul_pos ha ht)).ne'
  calc
    _ ≤ ((ENNReal.ofReal (a * t))⁻¹ ^ (2 : ℝ) * (a : ℝ≥0∞) ^ (2 : ℝ)) ^ (2 / 3 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply (distribution_le_mul_pow_eLpNorm_enorm (p := 2) (by simp) (by simp) h
        (by simp)).trans
      rw [toReal_ofNat]
      gcongr
    _ = ENNReal.ofReal (t ^ (-4 / 3 : ℝ)) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_mul (show 0 ≤ (a : ℝ) from a.2),
        ofReal_coe_nnreal, ENNReal.mul_inv (by simp) (by simp), mul_comm _ ((ENNReal.ofReal t)⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one, ← ENNReal.rpow_mul,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, ofReal_rpow_of_pos ht]
      norm_num

lemma tail_integral : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-4 / 3 : ℝ))) = 3 := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-4 / 3 : ℝ)) (by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_Ioi_rpow_of_lt (by norm_num)
    (by norm_num), Real.one_rpow]
  · norm_num
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using
      Real.rpow_nonneg (show 0 ≤ t from le_trans zero_le_one ht.le) _

lemma scaled_bound {f : ℝ → ℂ} (hs : Function.support f ⊆ window) {a : ℝ≥0}
    (ha : 0 < a) (hf : eLpNorm f 2 ≤ a) :
    (∫⁻ t in Ioi (0 : ℝ), distribution f (ENNReal.ofReal t) volume ^ (2 / 3 : ℝ)) ≤ a * size := by
  rw [← lintegral_scale_constant_halfspace' (a := (a : ℝ)) ha, abs_of_pos (by exact ha),
    ofReal_coe_nnreal, ← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  apply mul_le_mul_right
  unfold size
  rw [ENNReal.coe_add, ENNReal.coe_ofNat, ENNReal.coe_rpow_of_nonneg _ (by norm_num),
    ENNReal.coe_toNNReal (show volume window ≠ ⊤ from measure_Ioo_lt_top.ne)]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, volume window ^ (2 / 3 : ℝ) := by
        apply lintegral_mono
        intro t
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        apply measure_mono
        intro x hx
        apply hs
        change ENNReal.ofReal (a * t) < ‖f x‖ₑ at hx
        exact fun he ↦ by simp [he] at hx
      _ = _ := by simp [Real.volume_Ioc]
  · rw [← tail_integral]
    exact setLIntegral_mono' measurableSet_Ioi (fun t ht ↦ decay ha hf (lt_trans zero_lt_one ht))

def exponent : ℝ≥0 := 3 / 2

lemma exponent_range : exponent ∈ Ioo (1 : ℝ≥0) 2 := by
  unfold exponent
  norm_num [Set.mem_Ioo, ← NNReal.coe_lt_coe]

lemma exponent_pos : 0 < exponent := zero_lt_one.trans exponent_range.1

lemma reciprocal : (exponent : ℝ≥0∞).toReal⁻¹ = (2 / 3 : ℝ) := by
  simp [exponent]

/-- A small enough normalized input for a weak bound with constant `B`. -/
def tolerance (δ ε B : ℝ≥0) := δ * ε ^ (2 / 3 : ℝ) / (1 + B * (exponent * (2 * size)))

lemma tolerance_pos {δ ε : ℝ≥0} (hd : 0 < δ) (he : 0 < ε) (B : ℝ≥0) :
    0 < tolerance δ ε B := by
  unfold tolerance
  exact div_pos (mul_pos hd (NNReal.rpow_pos he)) (by positivity)

lemma weak_bound {δ ε B : ℝ≥0} (hd : 0 < δ) {u : ℝ → ℝ≥0∞}
    (h : (δ : ℝ≥0∞) * distribution u δ volume ^ (exponent : ℝ≥0∞).toReal⁻¹ ≤
      B * ((exponent : ℝ≥0∞) * (↑(2 * tolerance δ ε B : ℝ≥0) * (size : ℝ≥0∞)))) :
    distribution u δ volume ≤ ε := by
  rw [reciprocal] at h
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 / 3 by norm_num)).mp
  apply (ENNReal.mul_le_mul_iff_right (by positivity : (δ : ℝ≥0∞) ≠ 0) (by simp)).mp
  apply h.trans
  rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  norm_cast
  calc
    _ = B * (exponent * (2 * size)) * tolerance δ ε B := by ring
    _ ≤ (1 + B * (exponent * (2 * size))) * tolerance δ ε B := by gcongr; simp
    _ = _ := by rw [tolerance, mul_div_cancel₀ _ (by positivity)]

end TLMC.P00000000060
