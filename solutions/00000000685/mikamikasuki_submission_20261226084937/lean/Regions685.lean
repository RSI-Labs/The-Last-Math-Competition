import Rotation685

namespace Medial685

def nextFace (x : Flag) := primal.rotate (primal.arc x)

theorem face_cycles (f : Flag) :
    let g := nextFace f
    let h := nextFace g
    let k := nextFace h
    overUnder g = overUnder f ∧
    (if overUnder f then [f,g,h].Nodup ∧ k = f
     else [f,g,h,k].Nodup ∧ nextFace k = f) := by
  have check : ∀ v : Vertex, ∀ i j : Fin 3, ∀ e : i ≠ j,
    let x : Flag := ⟨v,i,j,e⟩
    let g := nextFace x
    let h := nextFace g
    let k := nextFace h
    overUnder g = overUnder x ∧
    (if overUnder x then [x,g,h].Nodup ∧ k = x
     else [x,g,h,k].Nodup ∧ nextFace k = x) := by decide
  exact check f.point f.edge f.normal f.ne

def overSet := Finset.univ.filter (fun f : Flag => overUnder f = true)
def underSet := Finset.univ.filter (fun f : Flag => overUnder f = false)

theorem region_counts : overSet.card = 24 ∧ underSet.card = 24 := by
  have h : overSet.card = underSet.card := by
    apply Finset.card_bij' (fun x _ => flip x) (fun x _ => flip x)
    · intro x hx
      simp [underSet, overUnder_flip, (Finset.mem_filter.mp hx).2]
    · intro x hx
      simp [overSet, overUnder_flip, (Finset.mem_filter.mp hx).2]
    · exact fun x _ => flip_involutive x
    · exact fun x _ => flip_involutive x
  have t : overSet.card + underSet.card = 48 := by
    have e : underSet = Finset.univ.filter (fun f : Flag => ¬overUnder f = true) := by
      ext; simp [underSet]
    rw [e, overSet, Finset.card_filter_add_card_filter_not, Finset.card_univ, flag_count]
  omega

theorem medial_euler :
    Fintype.card Flag / 4 + (overSet.card / 3 + underSet.card / 4) =
    Fintype.card Flag / 2 + 2 := by
  rw [region_counts.1, region_counts.2, flag_count]

end Medial685
#print axioms Medial685.face_cycles
#print axioms Medial685.medial_euler
