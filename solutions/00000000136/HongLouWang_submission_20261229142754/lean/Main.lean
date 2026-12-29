import Main.PrimeBounds
import Main.FourierDensity
import Main.RademacherSeries
import Main.TailAsymptotics

/-!
# Conjecture 00000000136 — Disproof (First Claim True, Second Claim False)

**Original Conjecture (`problem/ORIGINAL.md`)**:
* Definition: The Rademacher prime series denotes the random-sign series `Σ ± 1 / p_n`.
* Conjecture: Its distribution is absolutely continuous with an everywhere continuous density;
  the tails of the density decay at a law-of-the-iterated-logarithm rate.

**Resolution (`disproved`)**:
1. **First half (TRUE)**: Every realization `(Ω, μ, ε, S)` of the Rademacher prime series
   `S = ∑_{n=0}^∞ ε_n / p_n` (almost-sure limit of partial sums `∑_{n < N} ε_n / p_n` with i.i.d.
   Rademacher signs `ℙ(ε_n = ±1) = 1/2`) has the same distribution `rademacherPrimeLaw`, which is
   absolutely continuous with respect to Lebesgue measure with a unique everywhere continuous,
   even, everywhere strictly positive probability density `rademacherPrimeDensity : ℝ → ℝ`
   (`rademacherPrimeSeries_first_claim_true`).
2. **Second half (FALSE)**: Because `∑_{p ≤ λ} 1 / p = log (log λ) + O(1)` (Mertens' theorem),
   the cumulant generating function satisfies `log 𝔼[exp(λ S)] ~ λ log (log λ)`, and the density
   tails decay **triply exponentially**:
   `lim_{|x| → ∞} log (log (log (1 / f(x)))) / |x| = 1`
   (`rademacherPrimeSeries_true_tail_rate`).
   Consequently, `f(x)` decays strictly faster than every algebraic / iterated-logarithmic
   LIL-scale rate, every exponential / Gaussian / stretched-exponential LIL-modulated rate, and
   every double-exponential (inverse-iterated-logarithm) rate (`TLMC.P00000000136.main`).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace TLMC.P00000000136

/-- Comprehensive formalization of *"the tails of the density `f` decay at a
law-of-the-iterated-logarithm rate"*. Because our main theorem refutes `Conjecture`
(`TLMC.P00000000136.main : ¬ Conjecture`), `HasLILRateTailDecay` sits in negative position and is
defined generously as the disjunction of all three standard mathematical interpretations of an
LIL-type tail decay law (with no artificial sign restrictions on the real exponents):

1. **Direct algebraic / polylogarithmic / iterated-logarithmic scale decay**:
   `f(x) asymp |x|^{-α} (log |x|)^{-γ} (log log |x|)^{-β}` for `|x| ≥ X₀ > e`;
2. **Exponential / Gaussian / stretched-exponential LIL-modulated decay** (including Khintchine
   LIL Gaussian scales `exp(-c x^2 / log log |x|)` and `exp(-c x^2 log log |x|)`):
   `-log f(x) asymp |x|^p (log |x|)^r (log log |x|)^q` for `|x| ≥ X₀ > e`;
3. **Inverse-iterated-logarithm (double-exponential) decay**:
   `log log (1 / f(x)) asymp |x|`, i.e., `exp(-exp(c₂ |x|)) ≤ f(x) ≤ exp(-exp(c₁ |x|))` for
   `|x| ≥ X₀ > e`. -/
def HasLILRateTailDecay (f : ℝ → ℝ) : Prop :=
  (∃ (α β γ c₁ c₂ X₀ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ Real.exp 1 < X₀ ∧
    ∀ x : ℝ, X₀ ≤ |x| →
      c₁ * |x| ^ (-α) * (Real.log |x|) ^ (-γ) * (Real.log (Real.log |x|)) ^ (-β) ≤ f x ∧
      f x ≤ c₂ * |x| ^ (-α) * (Real.log |x|) ^ (-γ) * (Real.log (Real.log |x|)) ^ (-β)) ∨
  (∃ (p q r c₁ c₂ X₀ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ Real.exp 1 < X₀ ∧
    ∀ x : ℝ, X₀ ≤ |x| →
      Real.exp (-c₂ * |x| ^ p * (Real.log |x|) ^ r * (Real.log (Real.log |x|)) ^ q) ≤ f x ∧
      f x ≤ Real.exp (-c₁ * |x| ^ p * (Real.log |x|) ^ r * (Real.log (Real.log |x|)) ^ q)) ∨
  (∃ (c₁ c₂ X₀ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ Real.exp 1 < X₀ ∧
    ∀ x : ℝ, X₀ ≤ |x| →
      Real.exp (-Real.exp (c₂ * |x|)) ≤ f x ∧
      f x ≤ Real.exp (-Real.exp (c₁ * |x|)))

/-- Formal statement of **Conjecture 00000000136**:
For every realization `(Ω, μ, ε, S)` of the Rademacher prime series `Σ ± 1 / p_n`, its
distribution `μ.map S` is absolutely continuous with respect to Lebesgue measure with an
everywhere continuous density `f : ℝ → ℝ` (`HasContinuousDensity (μ.map S) f`), and the tails of
`f` decay at a law-of-the-iterated-logarithm rate (`HasLILRateTailDecay f`). -/
def Conjecture : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ε : ℕ → Ω → ℝ) (S : Ω → ℝ),
    IsRademacherPrimeSeries μ ε S →
      ∃ f : ℝ → ℝ, HasContinuousDensity (μ.map S) f ∧ HasLILRateTailDecay f

/-! ## Positive Companion Theorems (Non-Vacuity, Continuous Density, True Tail Rate) -/

/-- **Non-vacuity**: There exists a probability space `(Ω, μ)`, an i.i.d. Rademacher sequence `ε`,
and a random variable `S` realizing the Rademacher prime series `Σ ± 1 / p_n`. -/
theorem rademacherPrimeSeries_nonempty :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ε : ℕ → Ω → ℝ) (S : Ω → ℝ),
      IsRademacherPrimeSeries μ ε S :=
  exists_rademacherPrimeSeries

/-- **First Half of Conjecture 00000000136 (TRUE)**:
Every realization `(Ω, μ, ε, S)` of the Rademacher prime series has an absolutely continuous
distribution `μ.map S ≪ volume` with an everywhere continuous, everywhere strictly positive, even
probability density `f : ℝ → ℝ`. -/
theorem rademacherPrimeSeries_first_claim_true
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {S : Ω → ℝ}
    (hS : IsRademacherPrimeSeries μ ε S) :
    μ.map S ≪ volume ∧
      ∃ f : ℝ → ℝ, HasContinuousDensity (μ.map S) f ∧
        (∀ x : ℝ, 0 < f x) ∧ (∀ x : ℝ, f (-x) = f x) :=
  ⟨hS.hasContinuousDensity.absolutelyContinuous,
    rademacherPrimeDensity, hS.hasContinuousDensity,
    rademacherPrimeDensity_pos, rademacherPrimeDensity_even⟩

/-- **True Tail Decay Rate of the Rademacher Prime Series Density (Triple-Exponential)**:
For every realization `(Ω, μ, ε, S)` of the Rademacher prime series and every everywhere
continuous density `f : ℝ → ℝ` of `μ.map S`,
`lim_{|x| → ∞} log (log (log (1 / f(x)))) / |x| = 1`. -/
theorem rademacherPrimeSeries_true_tail_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {S : Ω → ℝ}
    (hS : IsRademacherPrimeSeries μ ε S) {f : ℝ → ℝ}
    (hf : HasContinuousDensity (μ.map S) f) :
    Tendsto
      (fun x : ℝ => Real.log (Real.log (Real.log (1 / f x))) / |x|)
      (Filter.cocompact ℝ) (𝓝 1) := by
  have hfeq : f = rademacherPrimeDensity := hf.unique hS.hasContinuousDensity
  rw [hfeq]
  exact rademacherPrimeDensity_tripleExponentialTail

/-! ## Disproof of `HasLILRateTailDecay` and `Conjecture` -/

/-- Every branch of `HasLILRateTailDecay f` implies a double-exponential lower bound
`exp (-exp (C * x)) ≤ f x` along `x = exp (exp A)` for sufficiently large `A ≥ 1`. -/
private lemma exists_double_exp_lower_of_hasLILRateTailDecay {f : ℝ → ℝ}
    (hLIL : HasLILRateTailDecay f) :
    ∃ (C A₀ : ℝ), 0 < C ∧ 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      Real.exp (-Real.exp (C * Real.exp (Real.exp A))) ≤ f (Real.exp (Real.exp A)) := by
  rcases hLIL with
    ⟨α, β, γ, c₁, c₂, X₀, hc₁, _, hX₀, h1⟩ |
    ⟨p, q, r, c₁, c₂, X₀, hc₁, hc₁₂, hX₀, h2⟩ |
    ⟨c₁, c₂, X₀, hc₁, hc₁₂, hX₀, h3⟩
  · -- Branch 1: `c₁ * |x| ^ (-α) * (log |x|) ^ (-γ) * (log (log |x|)) ^ (-β) ≤ f x`
    set M : ℝ := |α| + |β| + |γ| + |Real.log c₁| + 1
    have hM_pos : 1 ≤ M := by
      dsimp [M]
      linarith [abs_nonneg α, abs_nonneg β, abs_nonneg γ, abs_nonneg (Real.log c₁)]
    set A₀ : ℝ := max 1 (max (Real.log (Real.log X₀) + 1) (2 * M))
    refine ⟨1, A₀, zero_lt_one, le_max_left _ _, fun A hA => ?_⟩
    have hA1 : 1 ≤ A := le_trans (le_max_left _ _) hA
    have hA_X₀ : Real.log (Real.log X₀) + 1 ≤ A :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) hA
    have hA_2M : 2 * M ≤ A :=
      le_trans ((le_max_right _ _).trans (le_max_right _ _)) hA
    set x : ℝ := Real.exp (Real.exp A)
    have hx_pos : 0 < x := Real.exp_pos _
    have habs_x : |x| = x := abs_of_pos hx_pos
    have hx_ge_X₀ : X₀ ≤ |x| := by
      rw [habs_x]
      have hX₀_pos : 0 < X₀ := lt_trans (Real.exp_pos 1) hX₀
      have hlogX₀_pos : 0 < Real.log X₀ :=
        lt_trans (by rw [Real.log_exp]; exact zero_lt_one) (Real.log_lt_log (Real.exp_pos 1) hX₀)
      have h1' : Real.log X₀ ≤ Real.exp A := by
        calc
          Real.log X₀ = Real.exp (Real.log (Real.log X₀)) := (Real.exp_log hlogX₀_pos).symm
          _ ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
      calc
        X₀ = Real.exp (Real.log X₀) := (Real.exp_log hX₀_pos).symm
        _ ≤ Real.exp (Real.exp A) := Real.exp_le_exp.2 h1'
    have hlo := (h1 x hx_ge_X₀).1
    rw [habs_x] at hlo
    have hlogx : Real.log x = Real.exp A := Real.log_exp _
    rw [hlogx, Real.log_exp] at hlo
    -- Lower-bound each factor using `x ≥ 1`, `exp A ≥ 1`, `A ≥ 1`, and `A ≤ exp A ≤ x`
    have hexpA_ge1 : 1 ≤ Real.exp A := Real.one_le_exp (by linarith)
    have hx_ge1 : 1 ≤ x := Real.one_le_exp (by positivity)
    have hA_le_expA : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have hexpA_le_x : Real.exp A ≤ x := by linarith [Real.add_one_le_exp (Real.exp A)]
    have hfac1 : x ^ (-|α|) ≤ x ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (neg_le_neg (le_abs_self α))
    have hfac2 : x ^ (-|γ|) ≤ (Real.exp A) ^ (-γ) := by
      have hstep : (Real.exp A) ^ (-|γ|) ≤ (Real.exp A) ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le hexpA_ge1 (neg_le_neg (le_abs_self γ))
      have hbase : x ^ (-|γ|) ≤ (Real.exp A) ^ (-|γ|) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (Real.exp_pos A).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos A) _)
          (Real.rpow_le_rpow (by positivity) hexpA_le_x (abs_nonneg γ))
      exact hbase.trans hstep
    have hfac3 : x ^ (-|β|) ≤ A ^ (-β) := by
      have hstep : A ^ (-|β|) ≤ A ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le hA1 (neg_le_neg (le_abs_self β))
      have hbase : x ^ (-|β|) ≤ A ^ (-|β|) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) (hA_le_expA.trans hexpA_le_x) (abs_nonneg β))
      exact hbase.trans hstep
    have hprod_ge : c₁ * x ^ (-(|α| + |γ| + |β|)) ≤ f x := by
      have hmul :
          c₁ * x ^ (-|α|) * x ^ (-|γ|) * x ^ (-|β|) ≤
          c₁ * x ^ (-α) * (Real.exp A) ^ (-γ) * A ^ (-β) := by
        have h12 : c₁ * x ^ (-|α|) ≤ c₁ * x ^ (-α) :=
          mul_le_mul_of_nonneg_left hfac1 hc₁.le
        have h123 : c₁ * x ^ (-|α|) * x ^ (-|γ|) ≤ c₁ * x ^ (-α) * (Real.exp A) ^ (-γ) :=
          mul_le_mul h12 hfac2 (Real.rpow_nonneg hx_pos.le _)
            (mul_nonneg hc₁.le (Real.rpow_nonneg hx_pos.le _))
        exact mul_le_mul h123 hfac3 (Real.rpow_nonneg hx_pos.le _)
          (mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hx_pos.le _))
            (Real.rpow_nonneg (Real.exp_pos A).le _))
      have hrpow_sum :
          c₁ * x ^ (-|α|) * x ^ (-|γ|) * x ^ (-|β|) =
          c₁ * x ^ (-(|α| + |γ| + |β|)) := by
        rw [mul_assoc c₁, mul_assoc c₁, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 2; ring
      rw [← hrpow_sum]
      exact hmul.trans hlo
    -- Show `exp (-exp (1 * x)) ≤ c₁ * x ^ (-(|α| + |γ| + |β|))`
    have hlhs_eq :
        c₁ * x ^ (-(|α| + |γ| + |β|)) =
          Real.exp (Real.log c₁ - (|α| + |γ| + |β|) * Real.exp A) := by
      rw [Real.rpow_def_of_pos hx_pos, hlogx, ← Real.exp_log hc₁, ← Real.exp_add,
        Real.log_exp]
      congr 1; ring
    rw [hlhs_eq] at hprod_ge
    refine le_trans (Real.exp_le_exp.2 ?_) hprod_ge
    rw [one_mul]
    -- Need `-exp x ≤ log c₁ - (|α| + |γ| + |β|) * exp A`, i.e. `... ≤ exp x`
    have hlin : (|α| + |γ| + |β|) * Real.exp A - Real.log c₁ ≤ M * Real.exp A := by
      have hlogc : -Real.log c₁ ≤ |Real.log c₁| * Real.exp A := by
        calc
          -Real.log c₁ ≤ |Real.log c₁| * 1 := by rw [mul_one]; exact neg_le_abs _
          _ ≤ |Real.log c₁| * Real.exp A :=
            mul_le_mul_of_nonneg_left hexpA_ge1 (abs_nonneg _)
      dsimp [M]
      nlinarith [Real.exp_pos A]
    have hM_le_x : M * Real.exp A ≤ Real.exp x := by
      have hquad := Real.quadratic_le_exp_of_nonneg (Real.exp_nonneg A)
      have h2M_expA : 2 * M ≤ Real.exp A := hA_2M.trans hA_le_expA
      have h1 : M * Real.exp A ≤ x := by
        dsimp [x]
        nlinarith [Real.exp_pos A]
      exact h1.trans (by linarith [Real.add_one_le_exp x])
    linarith
  · -- Branch 2: `exp (-c₂ * |x| ^ p * (log |x|) ^ r * (log (log |x|)) ^ q) ≤ f x`
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    set M : ℝ := |p| + |q| + |r| + 1
    have hM_pos : 1 ≤ M := by
      dsimp [M]; linarith [abs_nonneg p, abs_nonneg q, abs_nonneg r]
    set K : ℝ := max c₂ 1
    have hK_ge1 : 1 ≤ K := le_max_right _ _
    set A₀ : ℝ := max 1 (max (Real.log (Real.log X₀) + 1) (2 * (M + Real.log K + 1)))
    refine ⟨1, A₀, zero_lt_one, le_max_left _ _, fun A hA => ?_⟩
    have hA1 : 1 ≤ A := le_trans (le_max_left _ _) hA
    have hA_X₀ : Real.log (Real.log X₀) + 1 ≤ A :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) hA
    have hA_big : 2 * (M + Real.log K + 1) ≤ A :=
      le_trans ((le_max_right _ _).trans (le_max_right _ _)) hA
    set x : ℝ := Real.exp (Real.exp A)
    have hx_pos : 0 < x := Real.exp_pos _
    have habs_x : |x| = x := abs_of_pos hx_pos
    have hx_ge_X₀ : X₀ ≤ |x| := by
      rw [habs_x]
      have hX₀_pos : 0 < X₀ := lt_trans (Real.exp_pos 1) hX₀
      have hlogX₀_pos : 0 < Real.log X₀ :=
        lt_trans (by rw [Real.log_exp]; exact zero_lt_one) (Real.log_lt_log (Real.exp_pos 1) hX₀)
      have h1' : Real.log X₀ ≤ Real.exp A := by
        calc
          Real.log X₀ = Real.exp (Real.log (Real.log X₀)) := (Real.exp_log hlogX₀_pos).symm
          _ ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
      calc
        X₀ = Real.exp (Real.log X₀) := (Real.exp_log hX₀_pos).symm
        _ ≤ Real.exp (Real.exp A) := Real.exp_le_exp.2 h1'
    have hlo := (h2 x hx_ge_X₀).1
    rw [habs_x] at hlo
    have hlogx : Real.log x = Real.exp A := Real.log_exp _
    rw [hlogx, Real.log_exp] at hlo
    have hexpA_ge1 : 1 ≤ Real.exp A := Real.one_le_exp (by linarith)
    have hx_ge1 : 1 ≤ x := Real.one_le_exp (by positivity)
    have hA_le_expA : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have hexpA_le_x : Real.exp A ≤ x := by linarith [Real.add_one_le_exp (Real.exp A)]
    have hfp : x ^ p ≤ x ^ |p| := Real.rpow_le_rpow_of_exponent_le hx_ge1 (le_abs_self p)
    have hfr : (Real.exp A) ^ r ≤ x ^ |r| :=
      (Real.rpow_le_rpow_of_exponent_le hexpA_ge1 (le_abs_self r)).trans
        (Real.rpow_le_rpow (by positivity) hexpA_le_x (abs_nonneg r))
    have hfq : A ^ q ≤ x ^ |q| :=
      (Real.rpow_le_rpow_of_exponent_le hA1 (le_abs_self q)).trans
        (Real.rpow_le_rpow (by linarith) (hA_le_expA.trans hexpA_le_x) (abs_nonneg q))
    have hterm_le :
        c₂ * x ^ p * (Real.exp A) ^ r * A ^ q ≤ K * x ^ M := by
      have hc2K : c₂ ≤ K := le_max_left _ _
      have h12 : c₂ * x ^ p ≤ K * x ^ |p| :=
        mul_le_mul hc2K hfp (Real.rpow_nonneg hx_pos.le _) (by linarith)
      have h123 : c₂ * x ^ p * (Real.exp A) ^ r ≤ K * x ^ |p| * x ^ |r| :=
        mul_le_mul h12 hfr (Real.rpow_nonneg (Real.exp_pos A).le _)
          (mul_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _))
      have h1234 : c₂ * x ^ p * (Real.exp A) ^ r * A ^ q ≤ K * x ^ |p| * x ^ |r| * x ^ |q| :=
        mul_le_mul h123 hfq (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _))
            (Real.rpow_nonneg hx_pos.le _))
      have hsum_exp : K * x ^ |p| * x ^ |r| * x ^ |q| = K * x ^ (|p| + |r| + |q|) := by
        rw [mul_assoc K, mul_assoc K, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      have hle_M : x ^ (|p| + |r| + |q|) ≤ x ^ M :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by dsimp [M]; linarith)
      exact h1234.trans (hsum_exp.le.trans (mul_le_mul_of_nonneg_left hle_M (by linarith)))
    have hKxM_le_expx : K * x ^ M ≤ Real.exp x := by
      have hKxM_eq : K * x ^ M = Real.exp (Real.log K + M * Real.exp A) := by
        rw [Real.rpow_def_of_pos hx_pos, hlogx, ← Real.exp_log (lt_of_lt_of_le zero_lt_one hK_ge1),
          ← Real.exp_add, Real.log_exp, mul_comm (Real.exp A) M]
      rw [hKxM_eq, Real.exp_le_exp]
      have hquad := Real.quadratic_le_exp_of_nonneg (Real.exp_nonneg A)
      have hbig_expA : 2 * (M + Real.log K + 1) ≤ Real.exp A := hA_big.trans hA_le_expA
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge1
      dsimp [x]
      nlinarith [Real.exp_pos A]
    refine le_trans (Real.exp_le_exp.2 ?_) hlo
    rw [one_mul]
    have : -c₂ * x ^ p * (Real.exp A) ^ r * A ^ q =
        -(c₂ * x ^ p * (Real.exp A) ^ r * A ^ q) := by ring
    rw [this]
    linarith
  · -- Branch 3: `exp (-exp (c₂ * |x|)) ≤ f x`
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    set A₀ : ℝ := max 1 (Real.log (Real.log X₀) + 1)
    refine ⟨c₂, A₀, hc₂_pos, le_max_left _ _, fun A hA => ?_⟩
    have hA_X₀ : Real.log (Real.log X₀) + 1 ≤ A := le_trans (le_max_right _ _) hA
    set x : ℝ := Real.exp (Real.exp A)
    have hx_ge_X₀ : X₀ ≤ |x| := by
      rw [abs_of_pos (Real.exp_pos _)]
      have hX₀_pos : 0 < X₀ := lt_trans (Real.exp_pos 1) hX₀
      have hlogX₀_pos : 0 < Real.log X₀ :=
        lt_trans (by rw [Real.log_exp]; exact zero_lt_one) (Real.log_lt_log (Real.exp_pos 1) hX₀)
      have h1' : Real.log X₀ ≤ Real.exp A := by
        calc
          Real.log X₀ = Real.exp (Real.log (Real.log X₀)) := (Real.exp_log hlogX₀_pos).symm
          _ ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
      calc
        X₀ = Real.exp (Real.log X₀) := (Real.exp_log hX₀_pos).symm
        _ ≤ Real.exp (Real.exp A) := Real.exp_le_exp.2 h1'
    have hlo := (h3 x hx_ge_X₀).1
    rwa [abs_of_pos (Real.exp_pos _)] at hlo

/-- The canonical density `rademacherPrimeDensity` does **not** satisfy `HasLILRateTailDecay`. -/
theorem not_hasLILRateTailDecay_rademacherPrimeDensity :
    ¬ HasLILRateTailDecay rademacherPrimeDensity := by
  intro hLIL
  obtain ⟨C, A₀, hC_pos, hA₀1, hlo⟩ :=
    exists_double_exp_lower_of_hasLILRateTailDecay hLIL
  obtain ⟨X_up, _, hup⟩ :=
    rademacherPrimeDensity_upper_bound (ε := (1 / 2 : ℝ)) (by norm_num)
  -- Pick `A ≥ A₀` large enough that `x := exp (exp A) ≥ max (|X_up| + 1) (8 * C + 8)`
  set target : ℝ := max (|X_up| + 1) (8 * C + 8)
  have htarget_pos : 0 < target := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set A : ℝ := max A₀ (Real.log (Real.log (target + 1) + 1) + 1)
  have hAA₀ : A₀ ≤ A := le_max_left _ _
  set x : ℝ := Real.exp (Real.exp A)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_ge_target : target ≤ x := by
    have hA_log : Real.log (Real.log (target + 1) + 1) + 1 ≤ A := le_max_right _ _
    have hpos1 : 0 < Real.log (target + 1) + 1 := by
      have : 0 ≤ Real.log (target + 1) := Real.log_nonneg (by linarith)
      linarith
    have hexp1 : Real.log (target + 1) ≤ Real.exp A := by
      calc
        Real.log (target + 1) ≤ Real.log (target + 1) + 1 := by linarith
        _ = Real.exp (Real.log (Real.log (target + 1) + 1)) := (Real.exp_log hpos1).symm
        _ ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
    calc
      target ≤ target + 1 := by linarith
      _ = Real.exp (Real.log (target + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.exp A) := Real.exp_le_exp.2 hexp1
  have hx_ge_Xup : X_up ≤ |x| := by
    rw [abs_of_pos hx_pos]
    have : |X_up| + 1 ≤ x := (le_max_left _ _).trans hx_ge_target
    linarith [le_abs_self X_up]
  have hx_ge_8C : 8 * C + 8 ≤ x := (le_max_right _ _).trans hx_ge_target
  -- Combine lower bound from `hLIL` and upper bound from `rademacherPrimeDensity_upper_bound`
  have hfx_lo : Real.exp (-Real.exp (C * x)) ≤ rademacherPrimeDensity x := hlo A hAA₀
  have hfx_up :
      rademacherPrimeDensity x ≤ Real.exp (-Real.exp (Real.exp ((1 / 2 : ℝ) * x))) := by
    have hthis := hup x hx_ge_Xup
    have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rwa [abs_of_pos hx_pos, hhalf] at hthis
  have hexp_le : Real.exp (Real.exp ((1 / 2 : ℝ) * x)) ≤ Real.exp (C * x) := by
    have := Real.exp_le_exp.1 (hfx_lo.trans hfx_up)
    linarith
  have hlin_ge : Real.exp ((1 / 2 : ℝ) * x) ≤ C * x := Real.exp_le_exp.1 hexp_le
  -- Contradiction with `1 + (1/2)x + ((1/2)x)^2 / 2 ≤ exp ((1/2)x)` for `x ≥ 8 * C + 8`
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * x)
  nlinarith

/-- Stronger existential disproof: **no** realization `(Ω, μ, ε, S)` of the Rademacher prime
series admits an everywhere continuous density whose tails decay at an LIL rate. -/
theorem no_rademacherPrimeSeries_hasLILRateTailDecay :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ε : ℕ → Ω → ℝ) (S : Ω → ℝ),
        IsRademacherPrimeSeries μ ε S ∧
          ∃ f : ℝ → ℝ, HasContinuousDensity (μ.map S) f ∧ HasLILRateTailDecay f := by
  rintro ⟨Ω, mΩ, μ, ε, S, hS, f, hf, hLIL⟩
  let _ : MeasurableSpace Ω := mΩ
  have hfeq : f = rademacherPrimeDensity := hf.unique hS.hasContinuousDensity
  rw [hfeq] at hLIL
  exact not_hasLILRateTailDecay_rademacherPrimeDensity hLIL

/-- **Main Theorem (`TLMC.P00000000136.main`) — Disproof of Conjecture 00000000136**:
Conjecture 00000000136 is **false**: although the distribution of the Rademacher prime series
`Σ ± 1 / p_n` is indeed absolutely continuous with a unique everywhere continuous (even, strictly
positive) density `f`, its density tails decay triply exponentially
(`lim_{|x| → ∞} log (log (log (1 / f(x)))) / |x| = 1`) rather than at any
law-of-the-iterated-logarithm rate. -/
theorem main : ¬ Conjecture := by
  intro hConj
  obtain ⟨f, hf, hLIL⟩ :=
    hConj (ℕ → Bool) rademacherMeasure coinSign
      (subseriesSum coinSign (fun _ => True)) isRademacherPrimeSeries_canonical
  have hfeq : f = rademacherPrimeDensity :=
    hf.unique isRademacherPrimeSeries_canonical.hasContinuousDensity
  rw [hfeq] at hLIL
  exact not_hasLILRateTailDecay_rademacherPrimeDensity hLIL

end TLMC.P00000000136
