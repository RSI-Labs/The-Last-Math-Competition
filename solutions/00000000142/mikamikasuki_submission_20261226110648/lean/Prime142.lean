import Escape142
import PrimeMatrix142
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace Prime142

noncomputable def statistic (f : ℕ → ℝ → ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n * ((∑ i : Fin n, f n (eigenvalues n i)) - b n)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]

theorem no_spectral_clt (f : ℕ → ℝ → ℝ) (a b : ℕ → ℝ)
    (Y : Ω' → ℝ) (m : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hY : HasLaw Y (gaussianReal m v) Q) :
    ¬ TendstoInDistribution (fun n (_ : Ω) => statistic f a b n) atTop Y (fun _ => P) Q :=
  deterministic_no_clt P Q _ Y m v hv hY

noncomputable def quadratic (n : ℕ) : ℝ :=
  (∑ i : Fin n, (eigenvalues n i)^2) - n
end Prime142
#print axioms Prime142.no_spectral_clt
