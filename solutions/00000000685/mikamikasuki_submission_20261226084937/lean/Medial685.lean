import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Medial685
abbrev Vertex := Fin 3 → Bool
abbrev Face := Fin 3 × Bool

/-- A flag of the cube records an endpoint, the direction of the edge,
and the coordinate normal to the incident face. -/
structure Flag where
  point : Vertex
  edge : Fin 3
  normal : Fin 3
  ne : edge ≠ normal

def flip (f : Flag) : Flag :=
  { f with point := Function.update f.point f.edge (!f.point f.edge) }

def third (i j : Fin 3) : Fin 3 := ⟨(3-i.val-j.val)%3,by omega⟩

theorem third_ne : ∀ i j : Fin 3, i ≠ j → third i j ≠ i ∧ third i j ≠ j := by decide

def switchEdge (f : Flag) : Flag :=
  { f with edge := third f.edge f.normal, ne := (third_ne _ _ f.ne).2 }

def switchFace (f : Flag) : Flag :=
  { f with normal := third f.edge f.normal, ne := Ne.symm (third_ne _ _ f.ne).1 }

theorem opposite_comm (f : Flag) : flip (switchFace f) = switchFace (flip f) := rfl

theorem distinct_counts : Fintype.card Vertex = 8 ∧ Fintype.card Face = 6 := by
  unfold Vertex Face; decide
end Medial685
