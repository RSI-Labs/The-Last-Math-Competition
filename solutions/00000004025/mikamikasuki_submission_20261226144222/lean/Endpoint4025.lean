import Mathlib.Tactic

namespace Endpoint4025

/-- An eventually subcritical envelope and a radius that grows by a factor
of at least ten cannot coexist with frequently super-radius adjacent jumps. -/
theorem no_frequently_large_endpoint_jump
    (X r : ℕ → ℝ)
    (hX : ∀ᶠ n in Filter.atTop, |X n| ≤ (4 / 5 : ℝ) * r n)
    (hr_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ r n)
    (hr_growth : ∀ᶠ n in Filter.atTop, r n ≤ r (n + 1) / 10)
    : ¬ ∃ᶠ n in Filter.atTop, r (n + 1) < |X (n + 1) - X n| := by
  have hXnext : ∀ᶠ n in Filter.atTop, |X (n + 1)| ≤ (4 / 5 : ℝ) * r (n + 1) := by
    have hX' : ∃ N : ℕ, ∀ n, N ≤ n → |X n| ≤ (4 / 5 : ℝ) * r n :=
      by simpa only [Filter.eventually_atTop] using hX
    rcases hX' with ⟨N, hN⟩
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn
    exact hN (n + 1) (by omega)
  have hRnext : ∀ᶠ n in Filter.atTop, 0 ≤ r (n + 1) := by
    have hR' : ∃ N : ℕ, ∀ n, N ≤ n → 0 ≤ r n :=
      by simpa only [Filter.eventually_atTop] using hr_nonneg
    rcases hR' with ⟨N, hN⟩
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn
    exact hN (n + 1) (by omega)
  have hbound : ∀ᶠ n in Filter.atTop, |X (n + 1) - X n| ≤ (22 / 25 : ℝ) * r (n + 1) := by
    filter_upwards [hX, hXnext, hr_nonneg, hRnext, hr_growth] with n hn hn₁ hr hr₁ hg
    have htriangle : |X (n + 1) - X n| ≤ |X (n + 1)| + |X n| := by
      simpa using (_root_.abs_sub_le (X (n + 1)) (0 : ℝ) (X n))
    nlinarith [abs_nonneg (X n), abs_nonneg (X (n + 1))]
  have hbound' : ∀ᶠ n in Filter.atTop, |X (n + 1) - X n| ≤ r (n + 1) := by
    filter_upwards [hbound, hRnext] with n h hR
    nlinarith
  intro hfreq
  have hcontra := (hfreq.and_eventually hbound').exists
  rcases hcontra with ⟨n, hlarge, hle⟩
  exact (not_lt_of_ge hle) hlarge

end Endpoint4025
