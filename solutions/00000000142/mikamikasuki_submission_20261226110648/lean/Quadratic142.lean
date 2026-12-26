import Prime142
import Trace142
import PrimePairs142
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace Prime142

theorem quadratic_escape : ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < quadratic n := by
  apply prime_escape
  intro p hp hp7
  unfold quadratic
  rw [eigenvalue_sq_sum_eq_prime_pair_card]
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  exact_mod_cast many_prime_sums p hp hp7

theorem no_quadratic_gaussian {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : Ω' → ℝ) (m : ℝ) (v : ℝ≥0) (hY : HasLaw Y (gaussianReal m v) Q) :
    ¬ TendstoInDistribution (fun n (_ : Ω) => quadratic n) atTop Y (fun _ => P) Q :=
  escape_no_gaussian P Q quadratic quadratic_escape Y m v hY
end Prime142
#print axioms Prime142.no_quadratic_gaussian
