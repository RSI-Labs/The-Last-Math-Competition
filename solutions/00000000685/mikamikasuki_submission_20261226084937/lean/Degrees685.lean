import Medial685
import Mathlib.Data.Fintype.Card

namespace Medial685

/-- Cube adjacency: exactly one Boolean coordinate differs, equivalently one
coordinate flip. -/
def cubeAdjacent (u v : Vertex) : Prop :=
  (Finset.univ.filter (fun i : Fin 3 => u i != v i)).card = 1

instance : DecidableRel cubeAdjacent := by
  intro u v
  unfold cubeAdjacent
  infer_instance

/-- Octahedron adjacency: signed coordinate vertices are adjacent when their
coordinate normals are different. -/
def octaAdjacent (u v : Face) : Prop := u.1 ≠ v.1

instance : DecidableRel octaAdjacent := by
  intro u v
  unfold octaAdjacent
  infer_instance

def cubeNeighbors (u : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun v => cubeAdjacent u v)

def octaNeighbors (u : Face) : Finset Face :=
  Finset.univ.filter (fun v => octaAdjacent u v)

def cubeHighDegree : Finset Vertex :=
  Finset.univ.filter (fun u => 3 ≤ (cubeNeighbors u).card)

def octaHighDegree : Finset Face :=
  Finset.univ.filter (fun u => 3 ≤ (octaNeighbors u).card)

theorem cube_high_degree_card : cubeHighDegree.card = 8 := by
  decide

theorem octa_high_degree_card : octaHighDegree.card = 6 := by
  decide

end Medial685
