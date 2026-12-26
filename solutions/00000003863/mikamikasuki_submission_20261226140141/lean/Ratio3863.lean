import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic

namespace Selberg3863

open Complex

noncomputable def ratio (g : ℂ) : ℂ :=
  Gamma (3 + 2 * g) / (2 * (1 + 2 * g) * Gamma (2 + g))

theorem ratio_eq_gamma_ratio (g : ℂ) (h₁ : 1 + g ≠ 0) (h₂ : 1 + 2 * g ≠ 0) :
    ratio g = Gamma (1 + 2 * g) / Gamma (1 + g) := by
  have hA : 2 + 2 * g ≠ 0 := by
    intro hz
    have hmul : (2 : ℂ) * (1 + g) = 0 := by
      calc
        (2 : ℂ) * (1 + g) = 2 + 2 * g := by ring
        _ = 0 := hz
    rcases mul_eq_zero.mp hmul with htwo | hg
    · norm_num at htwo
    · exact h₁ hg
  rw [ratio]
  have hrecA : Gamma (3 + 2 * g) = (2 + 2 * g) * Gamma (2 + 2 * g) := by
    convert Gamma_add_one (2 + 2 * g) hA using 1 <;> ring
  have hrecB : Gamma (2 + 2 * g) = (1 + 2 * g) * Gamma (1 + 2 * g) := by
    convert Gamma_add_one (1 + 2 * g) h₂ using 1 <;> ring
  have hrecC : Gamma (2 + g) = (1 + g) * Gamma (1 + g) := by
    convert Gamma_add_one (1 + g) h₁ using 1 <;> ring
  rw [hrecA, hrecB, hrecC]
  by_cases hG : Gamma (1 + g) ≠ 0
  · field_simp [h₁, h₂, hG]
  · have hz : Gamma (1 + g) = 0 := by simpa [Ne] using hG
    rcases (Gamma_eq_zero_iff (1 + g)).mp hz with ⟨m, hm⟩
    have hmpos : 0 < m := by
      by_contra hn
      have : m = 0 := by omega
      subst m
      simp at hm
      exact h₁ hm
    have hg : g = -(m : ℂ) - 1 := by linear_combination hm
    have hGnum : Gamma (1 + 2 * g) = 0 := by
      apply (Gamma_eq_zero_iff (1 + 2 * g)).2
      refine ⟨2 * m + 1, ?_⟩
      rw [hg]
      push_cast
      ring
    simp [hGnum, hz]

theorem ratio_neg_one : ratio (-1) = (-1 / 2 : ℂ) := by
  rw [ratio]
  norm_num [Complex.Gamma_one]

theorem differentiableAt_ratio_neg_one : DifferentiableAt ℂ ratio (-1) := by
  have hnum : DifferentiableAt ℂ (fun g : ℂ => Gamma (3 + 2 * g)) (-1) := by
    have hΓ : DifferentiableAt ℂ Gamma (3 + 2 * (-1)) := by
      convert differentiableAt_Gamma_one using 1 <;> norm_num
    exact hΓ.comp (-1) (by fun_prop)
  have hdenΓ : DifferentiableAt ℂ (fun g : ℂ => Gamma (2 + g)) (-1) := by
    have hΓ : DifferentiableAt ℂ Gamma (2 + (-1)) := by
      convert differentiableAt_Gamma_one using 1 <;> norm_num
    exact hΓ.comp (-1) (by fun_prop)
  have hden : DifferentiableAt ℂ (fun g : ℂ => 2 * (1 + 2 * g) * Gamma (2 + g)) (-1) := by
    fun_prop
  have hden0 : 2 * (1 + 2 * (-1)) * Gamma (2 + (-1)) ≠ 0 := by
    norm_num [Complex.Gamma_one]
  rw [show ratio = fun g : ℂ =>
      Gamma (3 + 2 * g) / (2 * (1 + 2 * g) * Gamma (2 + g)) by rfl]
  exact hnum.div hden hden0

end Selberg3863
#print axioms Selberg3863.ratio_eq_gamma_ratio
#print axioms Selberg3863.ratio_neg_one
#print axioms Selberg3863.differentiableAt_ratio_neg_one
