import Growth4001
import Series4001
namespace Brown4001

def IsRationalOGF (a : ℕ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧
    (Q : PowerSeries ℂ) * PowerSeries.mk a = (P : PowerSeries ℂ)

theorem incompatible {d : ℕ} (hd : 0 < d) (a : ℕ → ℂ) :
    ¬ ((∀ n, a n = proposed d n) ∧ IsRationalOGF a) := by
  rintro ⟨ha,P,Q,hQ,h⟩
  apply no_recurrence hd Q.coeff hQ Q.natDegree (P.natDegree + Q.natDegree + 1)
  intro n hn
  simpa only [PowerSeries.coeff_mk, ha] using
    coeff_convolution_zero h n (by omega) (by omega)

#print axioms incompatible
end Brown4001
