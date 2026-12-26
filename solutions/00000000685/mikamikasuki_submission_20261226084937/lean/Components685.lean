import Medial685
import Mathlib.Logic.Relation

namespace Medial685

abbrev Label := Bool × Bool

def opposite (f : Flag) := switchFace (flip f)
def step (f : Flag) := switchEdge (opposite f)

def bit (f : Flag) (i : Fin 3) : Bool := xor (f.point i) (decide (i = f.normal))
def label (f : Flag) : Label := (xor (bit f 0) (bit f 1), xor (bit f 0) (bit f 2))

def rep (l : Label) : Flag := ⟨(fun i => if i = 0 then true else if i = 1 then l.1 else l.2),1,0,by decide⟩

theorem label_rep : ∀ l, label (rep l) = l := by decide

theorem label_arc (f : Flag) : label (switchEdge f) = label f := rfl

theorem label_opp (f : Flag) : label (opposite f) = label f := by
  have h : ∀ v : Vertex, ∀ i j : Fin 3, ∀ e : i ≠ j,
      label (opposite ⟨v,i,j,e⟩) = label ⟨v,i,j,e⟩ := by decide
  exact h f.point f.edge f.normal f.ne

def Adj (f g : Flag) : Prop := switchEdge f = g ∨ opposite f = g
abbrev Same := Relation.EqvGen Adj

theorem invariant {f g : Flag} (h : Same f g) : label f = label g := by
  induction h with
  | rel a b h =>
    rcases h with rfl|rfl
    · exact (label_arc a).symm
    · exact (label_opp a).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij


instance : DecidableEq Flag := by
  intro f g
  exact decidable_of_iff (f.point = g.point ∧ f.edge = g.edge ∧ f.normal = g.normal)
    (by cases f; cases g; simp)

def walk (f : Flag) : ℕ → List Flag
  | 0 => []
  | n+1 => f :: switchEdge f :: walk (step f) n

theorem walk_same (f : Flag) (n : ℕ) : ∀ g ∈ walk f n, Same f g := by
  induction n generalizing f with
  | zero => simp [walk]
  | succ n ih =>
    intro g hg
    simp only [walk,List.mem_cons] at hg
    rcases hg with rfl|rfl|hg
    · exact .refl _
    · exact .rel _ _ (Or.inl rfl)
    · have hs : Same f (step f) :=
        .trans _ (opposite f) _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl))
      exact .trans _ _ _ hs (ih _ _ hg)

theorem canonical (f : Flag) : Same f (rep (label f)) := by
  have h : ∀ v : Vertex, ∀ i j : Fin 3, ∀ e : i ≠ j,
      rep (label ⟨v,i,j,e⟩) ∈ walk ⟨v,i,j,e⟩ 6 := by decide
  exact walk_same _ 6 _ (h f.point f.edge f.normal f.ne)

theorem component_iff (f g : Flag) : Same f g ↔ label f = label g := by
  refine ⟨invariant,fun e => ?_⟩
  have h := canonical f
  rw [e] at h
  exact .trans _ _ _ h (.symm _ _ (canonical g))

end Medial685
#print axioms Medial685.component_iff
