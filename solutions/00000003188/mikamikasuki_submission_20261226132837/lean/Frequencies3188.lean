import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

namespace Prony3188
open Real Complex
noncomputable section

def node (f : ℝ) : ℂ := Complex.exp (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)

theorem node_injective_on_unit (f g : ℝ) (hf : 0 ≤ f) (hf1 : f < 1)
    (hg : 0 ≤ g) (hg1 : g < 1) (h : node f = node g) : f = g := by
  have he := (Complex.exp_eq_exp_iff_exists_int).mp h
  rcases he with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero] at him
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfg : f - g = (k : ℝ) := by
    have him' : 2 * Real.pi * f = 2 * Real.pi * g + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using him
    nlinarith [him', hpi]
  rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
  · have hk' : k ≤ -1 := by omega
    have hkreal : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
    have : f - g ≤ -1 := by rw [hfg]; exact hkreal
    nlinarith
  · have hkreal : (k : ℝ) = 0 := by exact_mod_cast hkzero
    linarith [hfg, hkreal]
  · have hk' : 1 ≤ k := by omega
    have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
    have : 1 ≤ f - g := by rw [hfg]; exact hkreal
    nlinarith

theorem arbitrarily_small_separation (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1/4 ∧ t < ε ∧ node t ≠ node 0 := by
  let t := min (ε / 2) (1 / 8)
  have htpos : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htquarter : t < 1/4 := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨t, htpos, htquarter, htε, ?_⟩
  intro heq
  have ht1 : t < 1 := by linarith
  have heq' := node_injective_on_unit t 0 (le_of_lt htpos) ht1 (by norm_num) (by norm_num) heq
  linarith

end
end Prony3188
