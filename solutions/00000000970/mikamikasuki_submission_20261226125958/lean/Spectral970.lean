import Word970
import Mass970
import Mathlib.Tactic.Ring

open MeasureTheory Word970
namespace Spectral970
noncomputable section
open scoped Classical ENNReal

/-- The trace of a group element is its coefficient at the identity. -/
def traceElt (g : FreeGroup Unit) : ℝ := if g = 1 then 1 else 0

def HasMoments (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ ∧
    (∫ x : ℝ, x^k ∂μ) = traceElt (evalWord ^ k)

lemma witness : HasMoments (Measure.dirac 1) := by
  intro k
  simp [traceElt, evalWord_eq_one, integrable_dirac]

lemma mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : HasMoments μ) :
    μ ({1} : Set ℝ) = 1 := by
  obtain ⟨h1,m1⟩ := h 1
  obtain ⟨h2,m2⟩ := h 2
  simp only [evalWord_eq_one, one_pow, traceElt, if_true, pow_one] at h1 m1 m2
  have he : (fun x : ℝ => (x-1)^2) = fun x => (x^2 - 2*x) + 1 := by
    funext x
    ring
  have ht := h1.const_mul 2
  apply Mass970.probability_concentrated_at_one_of_integral_sq_zero
  · rw [he]
    exact (h2.sub ht).add (integrable_const _)
  · change (∫ x, (fun y : ℝ => (y-1)^2) x ∂μ) = 0
    rw [he, integral_add (show Integrable (fun x : ℝ => x^2 - 2*x) μ from h2.sub ht) (integrable_const (1:ℝ)), integral_sub h2 ht,
      integral_const_mul, m1, m2]
    norm_num

theorem disproof : word.length = 2 ∧ starWord word = word ∧
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasMoments μ ∧
      (1/2 : ℝ≥0∞) < μ ({1} : Set ℝ) := by
  refine ⟨word_length, word_selfAdjoint, Measure.dirac 1, inferInstance, witness, ?_⟩
  rw [mass _ witness]
  norm_num

#print axioms disproof
#print axioms mass
end
end Spectral970
