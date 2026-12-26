import Window4025
import Growth4025
import Endpoint4025
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.HasLaw
open Real MeasureTheory ProbabilityTheory Set Filter
namespace Lil4025
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
def hits (Z : ℕ → Ω → ℝ) (n : ℕ) := Z n ⁻¹' window n
lemma measurable_hits {Z : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (Z i)) (n : ℕ) :
    MeasurableSet (hits Z n) := (hm n) measurableSet_Icc

lemma independent_hits {Z : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) : iIndepSet (hits Z) P := by
  apply (iIndepSet_iff_meas_biInter (measurable_hits hm)).2
  intro S
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) S
    (sets := fun i => window i) (fun _ _ => measurableSet_Icc)

lemma hit_lower {Z : ℕ → Ω → ℝ} (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((√(2 * π))⁻¹ / (n+1:ℝ)) ≤ P (hits Z n) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with n hn hn0
  have hpos : (0:ℝ) < n := by exact_mod_cast hn0
  have he : P (hits Z n) = gaussianReal 0 1 (window n) :=
    (hz n).measure_eq (p := fun x => x ∈ window n) measurableSet_Icc
  rw [he]
  exact le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
    hpos (by linarith))) (window_mass n hpos hn)

theorem no_envelope (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (hz : ∀ n ω, Z n ω = (X (n+1) ω - X n ω) / scale n)
    (hh : P (limsup (hits Z) atTop) = 1) :
    ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| ≤ (4/5:ℝ) * radius n := by
  intro he
  have hzero : P (limsup (hits Z) atTop) = 0 := by
    apply measure_mono_null _ (ae_iff.mp he)
    intro ω hw hbound
    apply Endpoint4025.no_frequently_large_endpoint_jump (fun n => X n ω) radius hbound
      (Eventually.of_forall fun n => sqrt_nonneg _) growth
    apply ((mem_limsup_iff_frequently_mem.mp hw).and_eventually jump).mono
    rintro n ⟨hn,hj⟩
    have hb : √(2*log n) - 1 ≤ Z n ω := hn.1
    rw [hz] at hb
    rw [mul_comm] at hj
    exact lt_of_lt_of_le (hj.trans_le ((le_div_iff₀ (scale_pos n)).mp hb)) (le_abs_self _)
  exact one_ne_zero (hh.symm.trans hzero)
#print axioms no_envelope
end
end Lil4025
