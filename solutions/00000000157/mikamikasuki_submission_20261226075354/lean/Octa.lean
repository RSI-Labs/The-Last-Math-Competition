import Bands
import Lean.Elab.Tactic.Omega

namespace Rings157.Octa

abbrev V := Fin 6

def link (a b : V) : Prop :=
  a.val < 3 ∧ 3 ≤ b.val ∧ (b.val-3 = a.val ∨ b.val-3 = (a.val+2)%3)

def edge (a b : V) : Prop :=
  (a ≠ b ∧ a.val/3 = b.val/3) ∨ link a b ∨ link b a

instance : DecidableRel edge := by
  intro a b
  unfold edge link
  infer_instance

def faces : List (List V) :=
  [[0,2,1],[3,4,5],[0,1,3],[1,2,4],[2,0,5],
   [3,1,4],[4,2,5],[5,0,3]]

def darts := faces.flatMap (fun f => f.zip (f.drop 1 ++ [f.headD 0]))

theorem coverage : ∀ a b : V,
    darts.count (a,b) = if edge a b then 1 else 0 := by decide

theorem attachment : ∀ i j : Fin 3,
    edge ⟨i.val,by omega⟩ ⟨j.val+3,by omega⟩ ↔
    across ⟨i.val+9,by omega⟩ ⟨j.val,by omega⟩ := by decide

theorem triangular : ∀ f ∈ faces, f.length = 3 := by decide

end Rings157.Octa
#print axioms Rings157.Octa.coverage
