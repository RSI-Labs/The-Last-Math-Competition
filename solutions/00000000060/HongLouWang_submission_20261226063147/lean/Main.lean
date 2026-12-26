import Prime
import Square

open Filter MeasureTheory Topology

namespace TLMC.P00000000060

/-- Almost-everywhere convergence with prime frequencies in increasing order. -/
theorem main :
    ∀ c : ℕ → ℂ, Summable (fun n ↦ ‖c n‖ ^ 2) → ∀ᵐ (x : ℝ), ∃ z : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        c n * Complex.exp (2 * Real.pi * Complex.I * (Nat.nth Nat.Prime n : ℂ) * x))
        atTop (𝓝 z) :=
  of_carleson fun f hf ↦ by
    simpa only [partialFourierSum', FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Int.ofNat_eq_natCast] using square_carleson hf

end TLMC.P00000000060

#print axioms TLMC.P00000000060.main
