import Duality685

namespace Medial685

/-- A rotation system for the oriented projection, with the over-strand marked.
The rotation cycles are crossings and the arc transpositions are edges. -/
structure RotationDiagram (F : Type) where
  arc : F → F
  rotate : F → F
  over : F → Bool

/-- The flag sign fixes an orientation of the barycentric triangles.
Reversing the order of their endpoint and face vertices reverses that sign. -/
def orientedMedial {F : Type} (a b c : F → F) (sign over : F → Bool) :
    RotationDiagram F :=
  ⟨b, fun x => if sign x then a x else c x, over⟩

def primal := orientedMedial flip switchEdge switchFace overUnder overUnder

def dual := orientedMedial switchFace switchEdge flip (fun f => !overUnder f) overUnder

theorem same_rotation : dual = primal := by
  have h : (fun f => if (!overUnder f) = true then switchFace f else flip f) =
      (fun f => if overUnder f = true then flip f else switchFace f) := by
    funext f
    cases overUnder f <;> rfl
  unfold dual primal orientedMedial
  rw [h]

theorem rotation_square (f : Flag) : primal.rotate (primal.rotate f) = opposite f := by
  simp only [primal, orientedMedial]
  cases h : overUnder f <;>
    simp [overUnder_flip, overUnder_switchFace, h, opposite_comm, opposite]

theorem rotation_four (f : Flag) :
    primal.rotate (primal.rotate (primal.rotate (primal.rotate f))) = f := by
  rw [rotation_square, rotation_square, opposite_involutive]

theorem rotation_over (f : Flag) : primal.over (primal.rotate f) = !primal.over f := by
  simp only [primal, orientedMedial]
  split <;> simp [overUnder_flip, overUnder_switchFace]

theorem rotation_connected (f g : Flag) :
    Relation.EqvGen (fun x y => primal.arc x = y ∨ primal.rotate x = y) f g := by
  have h := connected f g
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
  | rel x y h =>
    have r (z : Flag) : Relation.EqvGen
        (fun p q => primal.arc p = q ∨ primal.rotate p = q) z (primal.rotate z) :=
      .rel _ _ (Or.inr rfl)
    rcases h with (h|h)|h
    · exact .rel _ _ (Or.inl h)
    · rw [← h, ← rotation_square]
      exact .trans _ _ _ (r _) (r _)
    · rw [← h]
      cases hx : overUnder x
      · exact .symm _ _ (by
          have e : primal.rotate (flip x) = x := by
            simp [primal, orientedMedial, overUnder_flip, hx, flip_involutive]
          exact .rel _ _ (Or.inr e))
      · have e : primal.rotate x = flip x := by simp [primal, orientedMedial, hx]
        exact .rel _ _ (Or.inr e)

/-- The same oriented sphere diagram is fed to any link realization,
including realizations followed by a partial geometric invariant. -/
theorem rotation_obstruction {L : Type*} (realize : RotationDiagram Flag → L)
    (cusps : L → ℕ) :
    ¬ (cusps (realize primal) = cubeHighDegree.card ∧
       cusps (realize dual) = octaHighDegree.card) := by
  rw [same_rotation, cube_high_degree_card, octa_high_degree_card]
  omega

end Medial685
#print axioms Medial685.rotation_obstruction
#print axioms Medial685.rotation_connected
