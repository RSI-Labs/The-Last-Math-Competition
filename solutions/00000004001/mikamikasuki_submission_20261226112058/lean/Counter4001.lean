import Moment4001
import Signature4001
import Brownian4001
import Growth4001
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace Brown4001
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

noncomputable def samples (X : ℝ≥0 → ℝ) (ts : List ℝ≥0) :=
  X 0 :: (ts.map X ++ [X 1])

theorem lastSample (a b : ℝ) (xs : List ℝ) :
    pathEndpoints (a :: (xs ++ [b])) = (a,b) := by
  induction xs generalizing a with
  | nil => simp [pathEndpoints]
  | cons x xs ih =>
    simp only [List.cons_append, pathEndpoints, ih]

noncomputable def geometricTwo (X : ℝ≥0 → ℝ) :=
  limUnder atTop (fun n : ℕ =>
    (polygonSignature (pathIncrements (samples X
      ((List.range n).map (fun i => ((i+1 : ℕ) : ℝ≥0) / (n+1)))))).2)

theorem geometricTwo_eq (X : ℝ≥0 → ℝ) :
    geometricTwo X = (X 1 - X 0)^2 / 2 := by
  unfold geometricTwo
  apply Tendsto.limUnder_eq
  apply polygonal_level_two_tendsto
  intro n
  rw [pathIncrements_sum]
  simp only [samples, lastSample]

theorem wrongValue (hB : IsBrownianReal B P) :
    (∫ ω, ‖geometricTwo (fun t => B t ω)‖ ^ 2 ∂P) ≠ (proposed 1 2 : ℝ) := by
  rw [levelTwoMoment hB _ (fun ω => geometricTwo_eq (fun t => B t ω)) fourth_moment]
  norm_num [proposed, Nat.factorial, Nat.choose]
#print axioms wrongValue
end Brown4001
