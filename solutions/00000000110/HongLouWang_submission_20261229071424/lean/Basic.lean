module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Card

public section

namespace TLMC.P00000000110

/-- Uniqueness of unordered sums, with repetitions allowed. -/
@[expose] def IsBh (h : ℕ) (A : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = h → t.card = h →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

end TLMC.P00000000110
