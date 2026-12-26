import Disproof685

namespace Medial685

/-- A spherical link diagram without any choice of checkerboard colour.
Each flag is a half-edge. The two adjacent half-edges at a crossing
are unordered, and the opposite one is the strand continuation. -/
structure Diagram (F : Type) where
  arc : F → F
  adjacent : F → F → Prop
  straight : F → F
  over : F → Bool

variable {F : Type} [Fintype F]

def medial (a b c : F → F) (o : F → Bool) : Diagram F :=
  ⟨b, fun x y => a x = y ∨ c x = y, fun x => c (a x), o⟩

/-- Duality exchanges endpoint and face changes, preserving the edge
change and the given alternating crossing assignment. -/
theorem dual_medial (m : CubicQuadrangulation F) :
    medial m.c m.b m.a m.over = medial m.a m.b m.c m.over := by
  have h : (fun x y => m.c x = y ∨ m.a x = y) =
      (fun x y => m.a x = y ∨ m.c x = y) := by
    funext x y; exact propext or_comm
  unfold medial
  rw [h, funext m.commute]

/-- No invariant of the alternating diagram, even an arbitrary function
with no assumed properties, recovers the high-degree count for both
checkerboard graphs. Vertices of the primal and dual have 6 and 8 flags. -/
theorem no_diagram_formula (count : Diagram Flag → ℕ) :
    ¬ ∀ m : CubicQuadrangulation Flag,
      count (medial m.a m.b m.c m.over) = Fintype.card Flag / 6 ∧
      count (medial m.c m.b m.a m.over) = Fintype.card Flag / 8 := by
  intro h
  obtain ⟨hp,hd⟩ := h cube
  rw [dual_medial] at hd
  have e := hp.symm.trans hd
  rw [flag_count] at e
  contradiction

theorem cusp_obstruction (count : Diagram Flag → ℕ) :
    count (medial flip switchEdge switchFace overUnder) ≠ cubeHighDegree.card ∨
    count (medial switchFace switchEdge flip overUnder) ≠ octaHighDegree.card := by
  have h : medial switchFace switchEdge flip overUnder =
      medial flip switchEdge switchFace overUnder := dual_medial cube
  rw [h, cube_high_degree_card, octa_high_degree_card]
  omega

end Medial685
#print axioms Medial685.no_diagram_formula
#print axioms Medial685.cusp_obstruction
