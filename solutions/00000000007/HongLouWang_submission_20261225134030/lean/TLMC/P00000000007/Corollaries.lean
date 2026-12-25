/-
Reformulations of the main theorem, matching the different ways in which the (unspecified)
coefficients of the "geometric-type sequence" `{c · b^n + d}` may be read.
-/
import TLMC.P00000000007.Pumping

namespace TLMC.P00000000007

section Corollaries

variable (A : Set ℕ)

/-- Restatement of `main` with **real** coefficients: the sequence is `n ↦ c * b ^ n + d`
with `c, d ∈ ℝ`, `c ≠ 0`, an integer `b ≥ 2`, and every term with index `n ≥ N` lies in `A`. -/
theorem main_real (hauto : ∃ k, 2 ≤ k ∧ IsAutomatic k A) (hs : Sparse A) :
    (primesIn A).Finite ∨ ∃ (c d : ℝ) (b N : ℕ), 2 ≤ b ∧ c ≠ 0 ∧
      ∀ n, N ≤ n → ∃ a ∈ A, (a : ℝ) = c * (b : ℝ) ^ n + d := by
  rcases main A hauto hs with h | ⟨c, d, b, N, hb, hc, htail⟩
  · exact Or.inl h
  · refine Or.inr ⟨(c : ℝ), (d : ℝ), b, N, hb, ?_, fun n hn => ?_⟩
    · exact_mod_cast hc
    · obtain ⟨a, ha, hval⟩ := htail n hn
      exact ⟨a, ha, by exact_mod_cast hval⟩

/-- Restatement of `main` with an integer numerator/denominator triple: there are integers
`p ≠ 0`, `q` and a positive integer `r` such that the numbers `(p * b ^ n + q) / r` with
`n ≥ N` are natural numbers belonging to `A`. -/
theorem main_int (hauto : ∃ k, 2 ≤ k ∧ IsAutomatic k A) (hs : Sparse A) :
    (primesIn A).Finite ∨ ∃ (p q : ℤ) (r b N : ℕ), 0 < r ∧ 2 ≤ b ∧ p ≠ 0 ∧
      ∀ n, N ≤ n → ∃ a ∈ A, (r : ℤ) * a = p * b ^ n + q := by
  rcases main A hauto hs with h | ⟨c, d, b, N, hb, hc, htail⟩
  · exact Or.inl h
  · obtain ⟨p, r, hr, hpc⟩ : ∃ (p : ℤ) (r : ℕ), 0 < r ∧ c = p / (r : ℤ) :=
      ⟨(c.num : ℤ), c.den, c.pos, by push_cast; exact (Rat.num_div_den c).symm⟩
    obtain ⟨q, r', hr', hqd⟩ : ∃ (q : ℤ) (r' : ℕ), 0 < r' ∧ d = q / (r' : ℤ) :=
      ⟨(d.num : ℤ), d.den, d.pos, by push_cast; exact (Rat.num_div_den d).symm⟩
    have hp : p ≠ 0 := by
      intro h0
      apply hc
      rw [hpc, h0]
      simp
    refine Or.inr ⟨p * (r' : ℤ), q * (r : ℤ), r * r', b, N, Nat.mul_pos hr hr', hb,
      by positivity, fun n hn => ?_⟩
    obtain ⟨a, ha, hval⟩ := htail n hn
    refine ⟨a, ha, ?_⟩
    have key : ((((r * r' : ℕ) : ℤ) * (a : ℤ) : ℚ)) =
        ((p * (r' : ℤ) * (b : ℤ) ^ n + q * (r : ℤ) : ℚ)) := by
      push_cast
      rw [hpc, hqd] at hval
      rw [hval]
      field_simp
      norm_cast
      ring
    exact_mod_cast key

end Corollaries

end TLMC.P00000000007
