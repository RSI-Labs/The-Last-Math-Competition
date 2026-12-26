import Mathlib.Analysis.SpecificLimits.Basic
open Filter Topology

namespace Tail1565

theorem exists_tail_lt (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, N ≤ n ∧ (N : ℝ) * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ n < ε := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hnum_nonneg : 0 ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnum_lt : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.sub_lt hN (by decide : 0 < 1))
  let r : ℝ := ((N - 1 : ℕ) : ℝ) / (N : ℝ)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hnum_nonneg hNreal.le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one hNreal]
    exact hnum_lt
  have ht : Tendsto (fun n : ℕ => (N : ℝ) * r ^ n) atTop (𝓝 0) := by
    simpa [mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (N : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, (N : ℝ) * r ^ n < ε :=
    ht.eventually (Iio_mem_nhds hε)
  have hlarge : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop N
  obtain ⟨n, hnlarge, hsmall⟩ := (hlarge.and hev).exists
  exact ⟨n, hnlarge, by simpa [r] using hsmall⟩

end Tail1565
