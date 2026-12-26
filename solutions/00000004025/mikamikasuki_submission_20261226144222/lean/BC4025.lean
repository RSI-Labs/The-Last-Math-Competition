import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.PSeries

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace LIL4025

/-- The harmonic lower bound `c/(n+1)` as a nonnegative real. -/
noncomputable def harmonicBound (c : NNReal) (n : ℕ) : NNReal :=
  c * ((n + 1 : NNReal)⁻¹)

private theorem not_summable_harmonicBound (c : NNReal) (hc : c ≠ 0) :
    ¬ Summable (harmonicBound c) := by
  intro h
  have hbase : Summable (fun n : ℕ => ((n + 1 : NNReal)⁻¹)) := by
    exact (summable_mul_left_iff (L := SummationFilter.unconditional ℕ) hc).1 h
  have hshift : Summable (fun n : ℕ => ((n : NNReal)⁻¹)) := by
    apply (NNReal.summable_nat_add_iff (f := fun n : ℕ => ((n : NNReal)⁻¹)) 1).1
    simpa [Nat.cast_add, Nat.cast_one] using hbase
  have hp : Summable (fun n : ℕ => ((n : NNReal) ^ (1 : ℝ))⁻¹) := by
    simpa using hshift
  have hlt : (1 : ℝ) < 1 := (NNReal.summable_rpow_inv (p := (1 : ℝ))).mp hp
  norm_num at hlt

private theorem harmonicBound_tsum_eq_top (c : NNReal) (hc : c ≠ 0) :
    (∑' n : ℕ, (harmonicBound c n : ENNReal)) = ∞ := by
  rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  intro h
  exact not_summable_harmonicBound c hc (NNReal.summable_coe.mp h)

/-- Independent events whose probabilities dominate `c/(n+1)` for some `c>0`
occur infinitely often almost surely. -/
theorem measure_limsup_eq_one_of_harmonic_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : ℕ → Set Ω) (hsm : ∀ n, MeasurableSet (s n))
    (hindep : iIndepSet s μ) (c : NNReal) (hc : c ≠ 0)
    (hprob : ∀ n, (harmonicBound c n : ENNReal) ≤ μ (s n)) :
    μ (limsup s atTop) = 1 := by
  have hsum : (∑' n : ℕ, μ (s n)) = ∞ := by
    apply top_unique
    calc
      ∞ = ∑' n : ℕ, (harmonicBound c n : ENNReal) :=
        (harmonicBound_tsum_eq_top c hc).symm
      _ ≤ ∑' n : ℕ, μ (s n) := ENNReal.tsum_le_tsum hprob
  exact ProbabilityTheory.measure_limsup_eq_one hsm hindep hsum

/-- Eventual version, useful when Gaussian tail estimates hold beyond a cutoff. -/
theorem measure_limsup_eq_one_of_eventually_harmonic_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : ℕ → Set Ω) (hsm : ∀ n, MeasurableSet (s n))
    (hindep : iIndepSet s μ) (c : NNReal) (hc : c ≠ 0)
    (N : ℕ) (hprob : ∀ n, N ≤ n → (harmonicBound c n : ENNReal) ≤ μ (s n)) :
    μ (limsup s atTop) = 1 := by
  let s' : ℕ → Set Ω := fun n => s (n + N)
  have hg : Function.Injective (fun n : ℕ => n + N) :=
    fun _ _ h => Nat.add_right_cancel h
  have hindep' : iIndepSet s' μ := by
    change iIndepSet (s ∘ fun n : ℕ => n + N) μ
    exact iIndepSet.precomp (g := fun n : ℕ => n + N) hg hindep
  let c' : NNReal := c / (N + 1 : NNReal)
  have hc' : c' ≠ 0 := div_ne_zero hc (by positivity)
  have hprob' : ∀ n, (harmonicBound c' n : ENNReal) ≤ μ (s' n) := by
    intro n
    have hdenNat : n + N + 1 ≤ (N + 1) * (n + 1) := by
      nlinarith [Nat.zero_le (n * N)]
    have hden : ((n + N + 1 : ℕ) : NNReal) ≤ ((N + 1 : ℕ) : NNReal) * (n + 1 : NNReal) := by
      exact_mod_cast hdenNat
    have hrecip0 :
        (((N + 1 : ℕ) : NNReal) * (n + 1 : NNReal))⁻¹ ≤
          ((n + N + 1 : ℕ) : NNReal)⁻¹ :=
      by simpa [one_div] using one_div_le_one_div_of_le (by positivity) hden
    have hrecip :
        (((N + 1 : ℕ) : NNReal) * (n + 1 : NNReal))⁻¹ ≤
          ((n : NNReal) + (N : NNReal) + 1)⁻¹ := by
      simpa [Nat.cast_add, Nat.cast_one] using hrecip0
    have hNN : harmonicBound c' n ≤ harmonicBound c (n + N) := by
      dsimp [harmonicBound, c']
      rw [show ((n + N : ℕ) : NNReal) + 1 = ((n + N + 1 : ℕ) : NNReal) by norm_cast]
      calc
        c / (N + 1 : NNReal) * (n + 1 : NNReal)⁻¹ =
            c * (((N + 1 : ℕ) : NNReal) * (n + 1 : NNReal))⁻¹ := by
              field_simp; push_cast; ring
        _ ≤ c * ((n : NNReal) + (N : NNReal) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hrecip (by positivity)
        _ = c * ((n + N + 1 : ℕ) : NNReal)⁻¹ := by simp [Nat.cast_add, Nat.cast_one]
    have hN : N ≤ n + N := Nat.le_add_left N n
    exact le_trans (ENNReal.coe_le_coe.mpr hNN) (hprob (n + N) hN)
  have hlimsup : μ (limsup s' atTop) = 1 :=
    measure_limsup_eq_one_of_harmonic_lower_bound s' (fun n => hsm (n + N))
      hindep' c' hc' hprob'
  simpa [s', Filter.limsup_nat_add] using hlimsup

end LIL4025
