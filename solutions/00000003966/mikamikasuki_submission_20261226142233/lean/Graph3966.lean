import Book3966
import Planar3966

namespace Graph3966
open Planar3966
variable {V : Type} {n : ℕ}

/-- Pages are read only on edges in increasing spine order. -/
def Layout (G : SimpleGraph V) (order : Fin n ≃ V) {k : ℕ}
    (page : Fin n → Fin n → Fin k) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    G.Adj (order a) (order c) → G.Adj (order b) (order d) →
    page a c ≠ page b d

def Fits (G : SimpleGraph V) (n k : ℕ) :=
  ∃ order : Fin n ≃ V, ∃ page : Fin n → Fin n → Fin k, Layout G order page

def ThreePages (G : SimpleGraph V) (n : ℕ) := Fits G n 3 ∧ ¬ Fits G n 2

theorem complete_three : ThreePages K5 5 := by
  constructor
  · refine ⟨Equiv.refl _, fun i j => if h : i < j then Book3966.page3 ⟨(i,j),h⟩ else 0, ?_⟩
    intro a b c d hab hbc hcd _ _
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    simp only [dif_pos hac, dif_pos hbd]
    exact Book3966.k5_has_three_page_embedding ⟨(a,c),hac⟩ ⟨(b,d),hbd⟩
      (Or.inl ⟨hab,hbc,hcd⟩)
  · rintro ⟨o,p,h⟩
    apply Book3966.no_two_page_embedding
    refine ⟨fun e => p e.val.1 e.val.2, ?_⟩
    have adj {i j : Fin 5} (hij : i < j) : K5.Adj (o i) (o j) :=
      o.injective.ne hij.ne
    intro e f he
    rcases he with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact h _ _ _ _ a b c (adj e.property) (adj f.property)
    · exact (h _ _ _ _ a b c (adj f.property) (adj e.property)).symm

def LeastOrder (G : SimpleGraph V) [Fintype V] : Prop :=
  ¬ IsPlanar G ∧ ThreePages G (Fintype.card V) ∧
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), ¬ IsPlanar H →
    ThreePages H (Fintype.card W) → Fintype.card V ≤ Fintype.card W

theorem minimum : LeastOrder K5 := by
  refine ⟨K5_not_planar, by simpa using complete_three, ?_⟩
  intro W _ H hn _
  unfold IsPlanar at hn
  by_cases h : ContainsSubdivision K5 H
  · exact Fintype.card_le_of_injective h.some.branch h.some.branch_injective
  · have hh : ContainsSubdivision K33 H := Classical.byContradiction fun he => hn ⟨h,he⟩
    exact le_trans (by simp : Fintype.card (Fin 5) ≤ Fintype.card (Bool × Fin 3))
      (Fintype.card_le_of_injective hh.some.branch hh.some.branch_injective)

#print axioms minimum
theorem counterexample : ¬ LeastOrder K33 := by
  intro h
  have bad := h.2.2 (Fin 5) K5 K5_not_planar (by simpa using complete_three)
  simp at bad

#print axioms counterexample
end Graph3966
