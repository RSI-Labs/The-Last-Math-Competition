import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Complex.Basic

namespace Brown4001

/-- Above the degrees of both polynomials, the finite coefficient convolution
of `Q` with a power series solving `Q * f = P` vanishes. -/
theorem coeff_convolution_zero {Q P : Polynomial ℂ} {f : PowerSeries ℂ}
    (h : (Q : PowerSeries ℂ) * f = (P : PowerSeries ℂ))
    (n : ℕ) (hnP : P.natDegree < n) (hnQ : Q.natDegree ≤ n) :
    ∑ i ∈ Finset.range (Q.natDegree + 1),
      Q.coeff i * PowerSeries.coeff (n - i) f = 0 := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul] at hc
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (Q : PowerSeries ℂ) * PowerSeries.coeff j f) n] at hc
  simp only [Polynomial.coeff_coe] at hc
  have hfull :
      (∑ i ∈ Finset.range (n + 1),
        Q.coeff i * PowerSeries.coeff (n - i) f) = 0 := by
    simpa [Polynomial.coeff_eq_zero_of_natDegree_lt hnP] using hc
  have hsum :
      (∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i * PowerSeries.coeff (n - i) f) =
      (∑ i ∈ Finset.range (n + 1),
        Q.coeff i * PowerSeries.coeff (n - i) f) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnQ))
    intro i hi hnot
    have hdeg : Q.natDegree < i := by
      simp only [Finset.mem_range] at hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp
  rw [hsum, hfull]

end Brown4001
