import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic

namespace FiniteForbiddenSubshifts

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- The cylinder in which the finite pattern `p` occurs at translate `n`. -/
def occurrenceCylinder (F : Finset ℤ) (p : ℤ → α) (n : ℤ) : Set (ℤ → α) :=
  {x | ∀ i ∈ F, x (i + n) = p i}

theorem isOpen_coordinateCylinder (i n : ℤ) (a : α) :
    IsOpen {x : ℤ → α | x (i + n) = a} := by
  change IsOpen ((fun x : ℤ → α => x (i + n)) ⁻¹' ({a} : Set α))
  exact (continuous_apply (i + n)).isOpen_preimage _ (isOpen_discrete _)

theorem isOpen_occurrenceCylinder (F : Finset ℤ) (p : ℤ → α) (n : ℤ) :
    IsOpen (occurrenceCylinder F p n) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp [occurrenceCylinder]
  | @insert i F hi ih =>
      have hdecomp : occurrenceCylinder (insert i F) p n =
          {x : ℤ → α | x (i + n) = p i} ∩ occurrenceCylinder F p n := by
        ext x
        simp [occurrenceCylinder]
      rw [hdecomp]
      exact (isOpen_coordinateCylinder i n (p i)).inter ih

end FiniteForbiddenSubshifts
