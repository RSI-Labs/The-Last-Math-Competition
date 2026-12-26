import Events4025
import Signature4025
open MeasureTheory ProbabilityTheory Filter Real PowerSeries
namespace Lil4025
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem obstruction (X Z : ℕ → Ω → ℝ)
    (hz : ∀ n ω, Z n ω = (X (n+1) ω - X n ω) / scale n)
    (hh : P (limsup (hits Z) atTop) = 1)
    (N : PowerSeries ℝ → ℝ)
    (hN : ∀ x, |coeff 1 (logSignature x)| ≤ N (logSignature x)) :
    ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, N (logSignature (X n ω)) ≤ (4/5:ℝ) * radius n := by
  intro h
  apply no_envelope X Z hz hh
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  exact (norm_lower N hN _).trans hn

noncomputable def euclidean (m : ℕ) (s : PowerSeries ℝ) :=
  √(∑ i ∈ Finset.range (m+1), (coeff (i+1) s)^2)

lemma euclidean_dominates (m : ℕ) (s : PowerSeries ℝ) :
    |coeff 1 s| ≤ euclidean m s := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun i => (coeff (i+1) s)^2)
    (fun i _ => sq_nonneg _) (show 0 ∈ Finset.range (m+1) by simp)
#print axioms obstruction
#print axioms euclidean_dominates
end Lil4025
