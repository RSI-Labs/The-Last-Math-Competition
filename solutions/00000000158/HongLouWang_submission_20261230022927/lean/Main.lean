import Main.Braid
import Main.FoxBurau
import Main.Alexander
import Main.Family

namespace TLMC.P00000000158

/-- Conjecture 00000000158 (PROVED):
There are infinitely many knots whose Alexander polynomial has all coefficients equal to `±`primes
(for example, `Δ(t) = 2t² - 3t + 2` satisfies `Δ(1) = 1`, realized at `m = 0` by `familyKnot 0`,
the three-twist knot `5₂`; see `alexanderPolynomial_familyKnot_zero` and
`alexanderPolynomial_eval_one`). -/
theorem main :
    { K : Knot |
      ∀ k ≤ (alexanderPolynomial K).natDegree,
        ∃ p : ℕ, Nat.Prime p ∧
          ((alexanderPolynomial K).coeff k = (p : ℤ) ∨
           (alexanderPolynomial K).coeff k = -(p : ℤ)) }.Infinite :=
  Set.infinite_of_injective_forall_mem injective_familyKnot familyKnot_all_coeffs_pm_prime

/-- Oriented variant: there are also infinitely many oriented knots whose Alexander polynomial has
all coefficients equal to `±`primes, realizing infinitely many distinct Alexander polynomials. -/
theorem main_oriented :
    { K : OrientedKnot |
      ∀ k ≤ (orientedAlexanderPolynomial K).natDegree,
        ∃ p : ℕ, Nat.Prime p ∧
          ((orientedAlexanderPolynomial K).coeff k = (p : ℤ) ∨
           (orientedAlexanderPolynomial K).coeff k = -(p : ℤ)) }.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := familyOrientedKnot) ?_ ?_
  · intro m₁ m₂ h
    exact injective_familyKnot (congrArg OrientedKnot.toKnot h)
  · intro m
    have h : (familyOrientedKnot m).toKnot = familyKnot m := rfl
    simpa [← alexanderPolynomial_toKnot, h] using familyKnot_all_coeffs_pm_prime m

end TLMC.P00000000158
