import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring

namespace TLMC101

/-- A period h forces any interval of length h to meet the support
if the sequence has a one at a. -/
theorem nextOne (x : ℤ → Bool) (a h : ℤ) (hp : 0 < h)
    (per : ∀ i, x (i+h) = x i) (ha : x a = true) (i : ℤ) :
    ∃ j, i < j ∧ j ≤ i+h ∧ x j = true := by
  have rep : ∀ k : ℤ, x (a + k*h) = true := by
    intro k
    have hper : Function.Periodic x h := per
    simpa [zsmul_eq_mul, ha] using hper.zsmul k a
  let k := (i-a) / h
  have lo : 0 ≤ (i-a) % h := Int.emod_nonneg _ hp.ne'
  have hi := Int.emod_lt_of_pos (i-a) hp
  have eq : (i-a) % h + k*h = i-a := by
    rw [mul_comm k h]
    exact Int.emod_add_mul_ediv (i-a) h
  refine ⟨a+(k+1)*h, ?_, ?_, rep _⟩ <;> rw [add_mul, one_mul] <;> omega

end TLMC101
#print axioms TLMC101.nextOne
