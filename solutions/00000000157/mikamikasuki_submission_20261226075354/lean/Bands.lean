import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace Rings157
abbrev Site (k : ℕ) := Fin k × Fin 12

/-- Edges from the bottom ring of one block to the top of the next. -/
def across (u v : Fin 12) : Prop :=
  9 ≤ u.val ∧ v.val < 3 ∧ (v.val = u.val - 9 ∨ v.val = (u.val - 9 + 2) % 3)

instance (u v : Fin 12) : Decidable (across u v) := by unfold across; infer_instance

def outSet (u : Fin 12) := Finset.univ.filter (across u)
def inSet (v : Fin 12) := Finset.univ.filter (fun u => across u v)

theorem cross_counts (u : Fin 12) :
    (outSet u).card = (if 9 ≤ u.val then 2 else 0) ∧
    (inSet u).card = (if u.val < 3 then 2 else 0) := by
  fin_cases u <;> decide

def row {k : ℕ} (i : Fin k) (F : Finset (Fin 12)) : Finset (Site k) :=
  F.image (fun j => (i,j))

theorem row_card {k : ℕ} (i : Fin k) (F : Finset (Fin 12)) :
    (row i F).card = F.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact congrArg Prod.snd h

@[simp] theorem row_mem {k : ℕ} (i : Fin k) (F : Finset (Fin 12)) (v : Site k) :
    v ∈ row i F ↔ v.1 = i ∧ v.2 ∈ F := by
  rcases v with ⟨j,u⟩
  simp [row, eq_comm, and_comm]

def extra {k : ℕ} (i : Fin k) (u : Fin 12) : Finset (Site k) :=
  if hi : i.val+1 < k ∧ 9 ≤ u.val then row ⟨i.val+1,hi.1⟩ (outSet u)
  else if hj : 0 < i.val ∧ u.val < 3 then
    row ⟨i.val-1,by omega⟩ (inSet u)
  else ∅

theorem extra_card {k : ℕ} (i : Fin k) (u : Fin 12) :
    (extra i u).card = 0 ∨ (extra i u).card = 2 := by
  unfold extra
  split
  · rename_i h
    right
    rw [row_card, (cross_counts u).1, if_pos h.2]
  · split
    · rename_i h
      right
      rw [row_card, (cross_counts u).2, if_pos h.2]
    · simp

theorem separate {k : ℕ} (i : Fin k) (u : Fin 12) (F : Finset (Fin 12)) :
    Disjoint (row i F) (extra i u) := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  have eq := (row_mem i F v).mp hv |>.1
  unfold extra at he
  split at he
  · rw [row_mem] at he
    have e := congrArg Fin.val (eq.symm.trans he.1)
    simp at e
  · split at he
    · rw [row_mem] at he
      have e := congrArg Fin.val (eq.symm.trans he.1)
      dsimp at e
      omega
    · simp at he

theorem all_counts {k : ℕ} (i : Fin k) (u : Fin 12)
    (F : Finset (Fin 12)) (hF : F.card = 3) :
    (row i F ∪ extra i u).card = 3 ∨ (row i F ∪ extra i u).card = 5 := by
  rw [Finset.card_union_of_disjoint (separate i u F), row_card, hF]
  rcases extra_card i u with h | h <;> simp [h]

theorem site_order (k : ℕ) : Fintype.card (Site k) = 12*k := by
  simp [Site, Nat.mul_comm]

end Rings157
#print axioms Rings157.all_counts
