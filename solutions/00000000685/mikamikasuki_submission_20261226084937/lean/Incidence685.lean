import Degrees685
import Sphere685
import Mathlib.Tactic.FinCases

namespace Medial685

/-- Cube edge adjacency witnessed by a flag and its edge flip. -/
def cubeFlagStep (u v : Vertex) : Prop :=
  ∃ f : Flag, f.point = u ∧ (flip f).point = v

/-- Octahedron adjacency witnessed by changing the incident face normal of a
flag; the signed endpoint of each face is read from the flag's point. -/
def flagFace (f : Flag) : Face := (f.normal, f.point f.normal)

def octaFlagStep (u v : Face) : Prop :=
  ∃ f : Flag, flagFace f = u ∧ flagFace (switchFace f) = v

instance : DecidableRel cubeFlagStep := by
  intro u v
  unfold cubeFlagStep
  exact Fintype.decidableExistsFintype

instance : DecidableRel octaFlagStep := by
  intro u v
  unfold octaFlagStep
  exact Fintype.decidableExistsFintype

theorem cube_adjacency_iff_flag_step (u v : Vertex) :
    cubeAdjacent u v ↔ cubeFlagStep u v := by
  fin_cases u <;> fin_cases v <;> decide

theorem octa_adjacency_iff_flag_step (u v : Face) :
    octaAdjacent u v ↔ octaFlagStep u v := by
  fin_cases u <;> fin_cases v <;> decide

end Medial685
