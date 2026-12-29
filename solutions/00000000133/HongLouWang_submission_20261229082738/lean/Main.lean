import Main.Convolution
import Main.Digits
import Main.Divisor
import Main.Geom
import Main.Kernel
import Main.Minor
import Main.Obstruction
import Main.Primes
import Main.Samples
import Main.Scale
import Main.Trailing
import Main.TypeI
import Main.TypeII
import Main.Vaughan

open Filter Finset ProbabilityTheory Asymptotics
open scoped Topology

namespace TLMC.P00000000133

/-- Zero-based indexing of the primes. -/
noncomputable def p (n : ℕ) := Nat.nth Nat.Prime n

noncomputable def terms (n : ℕ) : ℝ := (p n).zeckendorf.length
noncomputable def logP (n : ℕ) : ℝ := Real.log (p n)

/-- No real number is a pointwise limit, even if one allows zero. -/
theorem no_limit (c : ℝ) : ¬ Tendsto (fun n ↦ terms n / logP n) atTop (𝓝 c) := by
  intro h
  refine obstruction c (fun ε hε ↦ ?_) samples
  filter_upwards [Nat.tendsto_primeCounting'.eventually (Metric.tendsto_nhds.mp h ε hε)]
    with n hn hp
  change dist (terms (Nat.count Nat.Prime n) / logP (Nat.count Nat.Prime n)) c < ε at hn
  simpa only [terms, logP, p, Nat.nth_count hp, Real.dist_eq] using hn

/-- The pointwise part fails without any hypothesis on the fluctuations. -/
theorem not_asymptotic (c : ℝ) : ¬ (terms ~[atTop] (fun n ↦ c * logP n)) := by
  intro h
  apply no_limit c
  have hlog (n : ℕ) : logP n ≠ 0 :=
    (Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime n).one_lt)).ne'
  have he := h.div (show logP ~[atTop] logP from IsEquivalent.refl)
  apply he.symm.tendsto_nhds
  simp [Pi.div_def, hlog]

/-- Empirical Gaussian fluctuations for a prime sampled uniformly among the first N. -/
def PrimeCLT (c : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ x : ℝ,
    Tendsto (fun N : ℕ ↦
      (((range N).filter fun n ↦ (terms n - c * logP n) / (σ * Real.sqrt (logP n)) ≤ x).card : ℝ)
        / N) atTop (𝓝 (cdf (gaussianReal 0 1) x))

/-- Negation of the proposed joint law. -/
theorem main : ¬ ∃ c : ℝ, (terms ~[atTop] (fun n ↦ c * logP n)) ∧ PrimeCLT c :=
  fun ⟨c,h,_⟩ ↦ not_asymptotic c h

end TLMC.P00000000133
