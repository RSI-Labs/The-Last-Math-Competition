import Count685
import Regular685
import Incidence685

namespace Medial685

/-- The conjecture restricted to cubic spherical maps with quadrangular faces.
The three flag changes switch endpoint, edge and face respectively. -/
structure CubicQuadrangulation (F : Type) [Fintype F] where
  a : F → F
  b : F → F
  c : F → F
  inv : ∀ x, a (a x) = x ∧ b (b x) = x ∧ c (c x) = x
  commute : ∀ x, a (c x) = c (a x)
  edges : ∀ x, [x, a x, c x, c (a x)].Nodup
  vertices : ∀ x, let y := c (b x); let z := c (b y)
                  [x, b x, y, b y, z, b z].Nodup ∧ c (b z) = x
  faces : ∀ x, let y := a (b x); let z := a (b y); let w := a (b z)
               [x, b x, y, b y, z, b z, w, b w].Nodup ∧ a (b w) = x
  transitive : ∀ x y, Relation.EqvGen
    (fun u v => (b u = v ∨ c (a u) = v) ∨ a u = v) x y
  euler : Fintype.card F / 6 + Fintype.card F / 8 = Fintype.card F / 4 + 2
  over : F → Bool
  alternating : ∀ x, over (a x) = !over x ∧ over (b x) = !over x ∧ over (c x) = !over x

def cube : CubicQuadrangulation Flag where
  a := flip
  b := switchEdge
  c := switchFace
  inv x := ⟨flip_involutive x, switchEdge_involutive x, switchFace_involutive x⟩
  commute := opposite_comm
  edges x := (orbitSizes x).2.1
  vertices x := ⟨(orbitSizes x).1, (orbitSizes x).2.2.2.1⟩
  faces x := ⟨(orbitSizes x).2.2.1, (orbitSizes x).2.2.2.2⟩
  transitive := connected
  euler := spherical_euler
  over := overUnder
  alternating x := ⟨overUnder_flip x, overUnder_switchEdge x, overUnder_switchFace x⟩

/-- Peripheral tori indexed by unoriented strands of the medial diagram. -/
def peripheralSetoid {F : Type} [Fintype F] (m : CubicQuadrangulation F) : Setoid F where
  r := Relation.EqvGen (fun x y => m.b x = y ∨ m.c (m.a x) = y)
  iseqv := ⟨fun x => .refl x, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩

/-- Each vertex is trivalent and accounts for six flags. -/
theorem disproof685 : ¬ ∀ (F : Type) [Fintype F] (m : CubicQuadrangulation F),
    Nat.card (Quotient (peripheralSetoid m)) = Fintype.card F / 6 := by
  intro h
  have e : Nat.card Component = Fintype.card Flag / 6 := h Flag cube
  rw [four_components, flag_count] at e
  contradiction

end Medial685
#print axioms Medial685.disproof685
#print axioms Medial685.cube_adjacency_iff_flag_step
#print axioms Medial685.octa_adjacency_iff_flag_step
