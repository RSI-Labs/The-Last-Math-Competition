import Mathlib.GroupTheory.Perm.Cycle.Basic

open Equiv
namespace Rings157
variable {α : Type*} [DecidableEq α]
def orbitTriple (f : Perm α) (x : α) : Finset α := insert x (insert (f x) {f (f x)})

theorem orbitTriple_card (f : Perm α) (x : α)
    (h₁ : f x ≠ x) (h₂ : f (f x) ≠ x) : (orbitTriple f x).card = 3 := by
  have h₃ : f (f x) ≠ f x := by
    intro h
    exact h₁ (f.injective h)
  rw [orbitTriple, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [Ne.symm h₃]
  · simp [Ne.symm h₁, Ne.symm h₂]

lemma triple_cycle (f : Perm α) (x z : α) (h : z ∈ orbitTriple f x) :
    f.SameCycle x z := by
  simp only [orbitTriple, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp [Perm.sameCycle_apply_right, Perm.SameCycle.refl]

theorem single_link [Fintype α] (f : Perm α) (small : Fintype.card α ≤ 5)
    (one : ∀ x, f x ≠ x) (two : ∀ x, f (f x) ≠ x) (x y : α) :
    f.SameCycle x y := by
  by_cases h : Disjoint (orbitTriple f x) (orbitTriple f y)
  · have hu := Finset.card_le_univ (orbitTriple f x ∪ orbitTriple f y)
    rw [Finset.card_union_of_disjoint h, orbitTriple_card f x (one x) (two x),
      orbitTriple_card f y (one y) (two y)] at hu
    omega
  · obtain ⟨z, hx, hy⟩ := Finset.not_disjoint_iff.mp h
    exact (triple_cycle f x z hx).trans (triple_cycle f y z hy).symm

end Rings157
#print axioms Rings157.single_link
