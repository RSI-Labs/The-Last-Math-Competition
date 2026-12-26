import Medial685
import Mathlib.Tactic.FinCases

namespace Medial685

/-- The parity of the three endpoint bits, XOR the sign of the coordinate
permutation `(edge, normal, third)`. -/
def bitParity (p : Vertex) : Bool := p 0 ^^ p 1 ^^ p 2

def permutationParity (f : Flag) : Bool :=
  (decide (f.edge.val > f.normal.val)) ^^
  (decide (f.edge.val > (third f.edge f.normal).val)) ^^
  (decide (f.normal.val > (third f.edge f.normal).val))

def overUnder (f : Flag) : Bool := bitParity f.point ^^ permutationParity f

theorem overUnder_flip (f : Flag) : overUnder (flip f) = !overUnder f := by
  cases f with
  | mk point edge normal ne =>
    fin_cases edge <;> fin_cases normal <;> simp_all [overUnder, bitParity,
      permutationParity, flip, third]

theorem overUnder_switchFace (f : Flag) : overUnder (switchFace f) = !overUnder f := by
  cases f with
  | mk point edge normal ne =>
    fin_cases edge <;> fin_cases normal <;> simp_all [overUnder, bitParity,
      permutationParity, switchFace, third] <;> exact ne rfl

theorem overUnder_switchEdge (f : Flag) : overUnder (switchEdge f) = !overUnder f := by
  cases f with
  | mk point edge normal ne =>
    fin_cases edge <;> fin_cases normal <;> simp_all [overUnder, bitParity,
      permutationParity, switchEdge, third] <;> exact ne rfl

theorem overUnder_opposite (f : Flag) :
    overUnder (switchFace (flip f)) = overUnder f := by
  rw [overUnder_switchFace, overUnder_flip]
  simp

end Medial685
