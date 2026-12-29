module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace TLMC.P00000000102

/-- Small nonnegative differences between prime positions in two windows. -/
def Mark (a b h t x : ℕ) : Prop :=
  x ≤ t ∧ ∃ y ≤ h, Nat.Prime (a + y) ∧ Nat.Prime (b + (y + x)) ∧ y + x ≤ h

end TLMC.P00000000102
