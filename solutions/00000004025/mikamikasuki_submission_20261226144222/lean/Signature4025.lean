import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
open PowerSeries
namespace Lil4025
noncomputable section

/-- Scalar Stratonovich signature for displacement x. -/
def signature (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => x ^ n / (n.factorial : ℝ)

/-- In degree n the formal logarithm of a series with constant term 1
only needs powers 1 through n of its augmentation part. -/
def logSignature (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range n,
    (-1 : ℝ)^j / (j+1:ℝ) * coeff n ((signature x - 1)^(j+1))

lemma level_one (x : ℝ) : coeff 1 (logSignature x) = x := by
  simp [logSignature, signature, PowerSeries.coeff_mk]

theorem norm_lower (N : PowerSeries ℝ → ℝ)
    (hN : ∀ x, |coeff 1 (logSignature x)| ≤ N (logSignature x)) (x : ℝ) :
    |x| ≤ N (logSignature x) := by simpa only [level_one] using hN x

#print axioms level_one
end
end Lil4025
