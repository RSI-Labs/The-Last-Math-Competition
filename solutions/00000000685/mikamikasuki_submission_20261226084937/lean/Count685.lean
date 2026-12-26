import Components685
import Degrees685
import Alternation685
import Mathlib.SetTheory.Cardinal.Finite

namespace Medial685

def strandSetoid : Setoid Flag where
  r := Same
  iseqv := ⟨fun f => .refl f, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩

/-- A boundary torus is indexed by a whole unoriented strand component. -/
abbrev Component := Quotient strandSetoid

def componentLabels : Component ≃ Label where
  toFun := Quotient.lift label (fun _ _ h => invariant h)
  invFun l := Quotient.mk strandSetoid (rep l)
  left_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro f
    exact Quotient.sound (Relation.EqvGen.symm _ _ (canonical f))
  right_inv := label_rep

theorem four_components : Nat.card Component = 4 := by
  rw [Nat.card_congr componentLabels, Nat.card_eq_fintype_card]
  decide

theorem counterexample685 :
    (∀ f, overUnder (opposite f) = overUnder f ∧
      overUnder (switchEdge f) = !overUnder f) ∧
    Nat.card Component ≠ cubeHighDegree.card ∧
    Nat.card Component ≠ octaHighDegree.card := by
  refine ⟨fun f => ⟨overUnder_opposite f, overUnder_switchEdge f⟩, ?_⟩
  rw [four_components, cube_high_degree_card, octa_high_degree_card]
  decide

end Medial685
#print axioms Medial685.counterexample685
