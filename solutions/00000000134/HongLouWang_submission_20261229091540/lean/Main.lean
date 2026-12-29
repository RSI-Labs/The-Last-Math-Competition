import Main.Diophantine
import Main.Vaughan
import Main.BeattyPrimes

noncomputable section

open Filter Real
open scoped goldenRatio

namespace TLMC.P00000000134

/-!
# Conjecture 00000000134 — Disproof

Conjecture 00000000134 asserts that the difference of the counts of primes in the
Rayleigh-complementary Beatty pair `(⌊nφ⌋, ⌊nφ²⌋)` is `Ω±(x^{1/2 - ε} / log x)`.

We disprove this conjecture by establishing the exact asymptotic density of primes in both
complementary Beatty sequences (`Main.BeattyPrimes`):
* `π_{B_φ}(x) ~ φ⁻¹ * x / log x`,
* `π_{B_{φ²}}(x) ~ (φ²)⁻¹ * x / log x`,
so their difference satisfies
`π_{B_φ}(x) - π_{B_{φ²}}(x) ~ (φ⁻¹ - (φ²)⁻¹) * x / log x = (√5 - 2) * x / log x`.

Since `√5 - 2 > 0`, the difference is strictly positive for all sufficiently large `x`,
so it never changes sign for large `x` and cannot satisfy `Ω₋(x^{1/2 - ε} / log x)`
(nor `Ω±(x^{1/2 - ε} / log x)`) for any `ε ∈ ℝ`.
-/

/-- Hardy–Littlewood oscillation relation `f(x) = Ω₊(g(x))` as `x → ∞`:
there exists `c > 0` such that `f(x) ≥ c * g(x)` for arbitrarily large `x`. -/
def IsOmegaPlus (f g : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in atTop, c * g x ≤ f x

/-- Hardy–Littlewood oscillation relation `f(x) = Ω₋(g(x))` as `x → ∞`:
there exists `c > 0` such that `f(x) ≤ -c * g(x)` for arbitrarily large `x`. -/
def IsOmegaMinus (f g : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in atTop, f x ≤ -c * g x

/-- Hardy–Littlewood two-sided oscillation relation `f(x) = Ω±(g(x))` as `x → ∞`:
both `f(x) = Ω₊(g(x))` and `f(x) = Ω₋(g(x))` hold. -/
def IsOmegaPlusMinus (f g : ℝ → ℝ) : Prop :=
  IsOmegaPlus f g ∧ IsOmegaMinus f g

/-- For every `ε : ℝ`, `beattyPrimeDiff` fails `Ω₋(x^{1/2 - ε} / log x)` because
`beattyPrimeDiff x > 0` for all sufficiently large `x`. -/
theorem not_isOmegaMinus_beattyPrimeDiff (ε : ℝ) :
    ¬ IsOmegaMinus beattyPrimeDiff (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2 - ε) / Real.log x) := by
  rintro ⟨c, hc, hfreq⟩
  have hev : ∀ᶠ x : ℝ in atTop, 1 < x ∧ 0 < beattyPrimeDiff x :=
    (eventually_gt_atTop (1 : ℝ)).and eventually_beattyPrimeDiff_pos
  obtain ⟨x, hle, hx1, hpos⟩ := (hfreq.and_eventually hev).exists
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hrpow : 0 < x ^ ((1 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hx0 _
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hg_pos : 0 < x ^ ((1 : ℝ) / 2 - ε) / Real.log x := div_pos hrpow hlog
  have hneg : -c * (x ^ ((1 : ℝ) / 2 - ε) / Real.log x) < 0 := by
    nlinarith
  linarith

/-- For every `ε : ℝ`, `beattyPrimeDiff` fails `Ω±(x^{1/2 - ε} / log x)`. -/
theorem not_isOmegaPlusMinus_beattyPrimeDiff (ε : ℝ) :
    ¬ IsOmegaPlusMinus beattyPrimeDiff (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2 - ε) / Real.log x) :=
  fun h ↦ not_isOmegaMinus_beattyPrimeDiff ε h.2

/-- Symmetrically, reversing the order of subtraction fails `Ω₊(x^{1/2 - ε} / log x)`
(and hence `Ω±`) for every `ε : ℝ`. -/
theorem not_isOmegaPlusMinus_neg_beattyPrimeDiff (ε : ℝ) :
    ¬ IsOmegaPlusMinus (fun x : ℝ ↦ -beattyPrimeDiff x)
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2 - ε) / Real.log x) := by
  rintro ⟨⟨c, hc, hfreq⟩, _⟩
  apply not_isOmegaMinus_beattyPrimeDiff ε
  refine ⟨c, hc, hfreq.mono fun x hx ↦ ?_⟩
  linarith

/-- **Disproof of Conjecture 00000000134**:
The difference of the counts of primes `≤ x` in the Rayleigh-complementary Beatty pair
`(⌊nφ⌋, ⌊nφ²⌋)` is *not* `Ω±(x^{1/2 - ε} / log x)`. -/
theorem main :
    ¬ (∀ ε : ℝ, 0 < ε →
        IsOmegaPlusMinus
          (fun x : ℝ ↦
            (Set.ncard {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime ∧
              ∃ n : ℕ, 1 ≤ n ∧ (p : ℤ) = ⌊(n : ℝ) * Real.goldenRatio⌋} : ℝ) -
            (Set.ncard {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime ∧
              ∃ n : ℕ, 1 ≤ n ∧ (p : ℤ) = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋} : ℝ))
          (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2 - ε) / Real.log x)) := by
  intro h
  exact not_isOmegaPlusMinus_beattyPrimeDiff (1 / 4) (h (1 / 4) (by norm_num))

end TLMC.P00000000134
