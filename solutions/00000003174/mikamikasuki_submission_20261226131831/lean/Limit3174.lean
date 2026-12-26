import Growth3174
import Recovery3174

namespace Recovery3174
theorem disproof (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n+1 ∧ ∀ m : ℕ, ∀ A : Mat n →ₗ[ℝ] (Fin m → ℝ),
      Recovers A → C * Real.log (((n+1 : ℕ) : ℝ)^2) < m := by
  obtain ⟨k,hk,hg⟩ := growth C (N+1)
  cases k with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, ?_⟩
    intro m A hA
    have hm := lower A hA
    exact lt_of_lt_of_le hg (by exact_mod_cast (show n+1 ≤ m by omega))
#print axioms disproof
end Recovery3174
