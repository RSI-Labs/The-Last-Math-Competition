import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
namespace Prime81

theorem gap (d m : ℕ) : ∃ x : ℕ, m ≤ x ∧ d ≤ x ∧ 2 ≤ x ∧
    ∀ p : ℕ, p.Prime → x < p → p ≤ x+d → False := by
  let r := d + m + 2
  have hr := Nat.self_le_factorial r
  refine ⟨r.factorial + 1, by omega, by omega, by omega, ?_⟩
  intro p hp h₁ h₂
  let j := p - r.factorial
  have hj : 2 ≤ j := by omega
  have he : p = r.factorial + j := by omega
  have hd : j ∣ p := by
    rw [he]
    exact Nat.dvd_add (Nat.dvd_factorial (by omega) (by omega)) (dvd_refl _)
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
end Prime81
