module

public import Base
public import Blocks
public import SieveEuler
public import Sieve
public import Logic

@[expose] public section

open Finset Filter
namespace TLMC.P00000000102

private theorem bridge (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, Bound (2 ^ (m ^ 4)) (m ^ 4) m k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sieve k 4 (by decide))
  filter_upwards [eventually_ge_atTop N] with m hm s hs hi
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.zero_le _)
  rw [mul_pow, mul_pow, ← pow_mul]
  exact hN (m^4) (hm.trans (Nat.le_self_pow (by decide) m)) s hs hi

/-- The set of codes of true sentences in the natural numbers with addition and primality
is not computable. -/
theorem main : ¬ ComputablePred Theory :=
  reduction (code_of_bound bridge)

end TLMC.P00000000102
