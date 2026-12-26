import Components685

namespace Medial685

def vertexOrbit (f : Flag) : List Flag :=
  let g := switchFace (switchEdge f)
  let h := switchFace (switchEdge g)
  [f, switchEdge f, g, switchEdge g, h, switchEdge h]

def edgeOrbit (f : Flag) : List Flag :=
  [f, flip f, switchFace f, opposite f]

def faceOrbit (f : Flag) : List Flag :=
  let g := flip (switchEdge f)
  let h := flip (switchEdge g)
  let k := flip (switchEdge h)
  [f, switchEdge f, g, switchEdge g, h, switchEdge h, k, switchEdge k]

theorem orbitSizes (f : Flag) :
    (vertexOrbit f).Nodup ∧ (edgeOrbit f).Nodup ∧ (faceOrbit f).Nodup ∧
    switchFace (switchEdge (switchFace (switchEdge (switchFace (switchEdge f))))) = f ∧
    flip (switchEdge (flip (switchEdge (flip (switchEdge (flip (switchEdge f))))))) = f := by
  have h : ∀ v : Vertex, ∀ i j : Fin 3, ∀ e : i ≠ j, let x : Flag := ⟨v,i,j,e⟩
    (vertexOrbit x).Nodup ∧ (edgeOrbit x).Nodup ∧ (faceOrbit x).Nodup ∧
    switchFace (switchEdge (switchFace (switchEdge (switchFace (switchEdge x))))) = x ∧
    flip (switchEdge (flip (switchEdge (flip (switchEdge (flip (switchEdge x))))))) = x := by decide
  exact h f.point f.edge f.normal f.ne

def flagEquiv : Flag ≃ Vertex × {p : Fin 3 × Fin 3 // p.1 ≠ p.2} where
  toFun f := (f.point, ⟨(f.edge,f.normal),f.ne⟩)
  invFun p := ⟨p.1,p.2.val.1,p.2.val.2,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Flag := Fintype.ofEquiv _ flagEquiv.symm

theorem flag_count : Fintype.card Flag = 48 := by
  rw [Fintype.card_congr flagEquiv, Fintype.card_prod, distinct_counts.1]
  decide

theorem spherical_euler :
    Fintype.card Flag / 6 + Fintype.card Flag / 8 = Fintype.card Flag / 4 + 2 := by
  rw [flag_count]

def Move (f g : Flag) := Adj f g ∨ flip f = g
abbrev Reach := Relation.EqvGen Move

theorem reachRep (f : Flag) : Reach f (rep (label f)) := by
  have h := canonical f
  generalize rep (label f) = g at *
  induction h with
  | rel a b e => exact .rel a b (Or.inl e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

theorem connected (f g : Flag) : Reach f g := by
  have x : ∀ l : Label, label (flip (rep l)) = (!l.1,l.2) := by decide
  have y : ∀ l : Label, label (flip (switchEdge (rep l))) = (l.1,!l.2) := by decide
  have root (l : Label) : Reach (rep l) (rep (false,false)) := by
    have a (k : Label) : Reach (rep k) (rep (!k.1,k.2)) := by
      rw [← x k]
      exact .trans _ _ _ (.rel _ _ (Or.inr rfl)) (reachRep _)
    have b (k : Label) : Reach (rep k) (rep (k.1,!k.2)) := by
      rw [← y k]
      exact .trans _ (switchEdge (rep k)) _ (.rel _ _ (Or.inl (Or.inl rfl)))
        (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (reachRep _))
    rcases l with ⟨_|_,_|_⟩
    · exact .refl _
    · exact b (false,true)
    · exact a (true,false)
    · exact .trans _ _ _ (a (true,true)) (b (false,true))
  have r (u : Flag) : Reach u (rep (false,false)) :=
    .trans _ _ _ (reachRep u) (root _)
  exact .trans _ _ _ (r f) (.symm _ _ (r g))

end Medial685
