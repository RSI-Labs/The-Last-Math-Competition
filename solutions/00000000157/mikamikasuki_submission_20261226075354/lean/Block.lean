import Mathlib.Data.Fin.Basic

namespace TLMC157

abbrev Vertex := Fin 12

/-- The six edges in the top triangle and alternating attachments. -/
def topEdges : List (Vertex × Vertex) :=
  [(0, 1), (1, 2), (2, 0), (0, 3), (1, 5), (2, 7)]

/-- The six edges in the bottom triangle and alternating attachments. -/
def bottomEdges : List (Vertex × Vertex) :=
  [(9, 10), (10, 11), (11, 9), (9, 4), (10, 6), (11, 8)]

def middleEdges : List (Vertex × Vertex) :=
  [(3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 3)]

def edges : List (Vertex × Vertex) := topEdges ++ middleEdges ++ bottomEdges

def adjacent (a b : Vertex) : Prop := (a, b) ∈ edges ∨ (b, a) ∈ edges

instance : DecidableRel adjacent := by
  intro a b
  unfold adjacent
  infer_instance

def degree (v : Vertex) : ℕ :=
  (edges.filter fun e => e.1 = v ∨ e.2 = v).length

/-- Facial walks are oriented so that every edge occurs once in each direction. -/
def faces : List (List Vertex) :=
  [ [0, 2, 1], [9, 10, 11],
    [0, 1, 5, 4, 3], [1, 2, 7, 6, 5], [2, 0, 3, 8, 7],
    [9, 4, 5, 6, 10], [10, 6, 7, 8, 11], [11, 8, 3, 4, 9] ]

def cyclicEdges (xs : List Vertex) : List (Vertex × Vertex) :=
  xs.zip (xs.drop 1 ++ [xs.headD 0])

def orientedFaceEdges : List (Vertex × Vertex) := faces.flatMap cyclicEdges

theorem degree_three : ∀ v : Vertex, degree v = 3 := by decide

theorem every_face_length_three_or_five :
    ∀ f ∈ faces, f.length = 3 ∨ f.length = 5 := by decide

theorem oriented_edge_coverage :
    ∀ a b : Vertex,
      orientedFaceEdges.count (a, b) = if adjacent a b then 1 else 0 := by decide

end TLMC157
