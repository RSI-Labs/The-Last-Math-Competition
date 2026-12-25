/-
Conjecture 00000000002 — Beatty prime asymptotics.

A bound for the offset logarithmic integral, obtained from the fundamental theorem of calculus
applied to `t ↦ t / log t`:

`li x ≤ x / log x + 4 x / (log x)^2 + √x / (log 2)^2`   for `x ≥ 4`.
-/
import TLMC.P00000000002.Basic

namespace TLMC.P00000000002

open scoped Classical
open Filter Topology Finset MeasureTheory

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 : Real.log ((1 / 2 : ℝ) : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; simp
  norm_num at h
  rw [h2] at h
  have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

lemma log_ne_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : Real.log t ≠ 0 := by
  have h : (0 : ℝ) < Real.log t := Real.log_pos (lt_of_lt_of_le (show (1 : ℝ) < 2 by norm_num) ht)
  exact ne_of_gt h

lemma ne_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : t ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) ht)

/-- `t ↦ t / log t` has derivative `1 / log t - 1 / (log t)^2` away from `0` and `1`. -/
lemma hasDerivAt_div_log (t : ℝ) (ht0 : t ≠ 0) (ht1 : Real.log t ≠ 0) :
    HasDerivAt (fun u => u / Real.log u) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
  have h := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) ht1
  convert h using 1
  · rfl
  · simp only [id_eq]
    field_simp

/-- Continuity of `1 / log` on `[a, b] ⊆ [2, ∞)`. -/
lemma continuousOn_one_div_log (a b : ℝ) (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Icc a b) :=
  continuousOn_const.div
    (Real.continuousOn_log.mono (fun t (ht : t ∈ Set.Icc a b) => ne_zero_of_two_le (le_trans ha ht.1)))
    (fun t (ht : t ∈ Set.Icc a b) => log_ne_zero_of_two_le (le_trans ha ht.1))

/-- Continuity of `1 / (log)^2` on `[a, b] ⊆ [2, ∞)`. -/
lemma continuousOn_one_div_log_sq (a b : ℝ) (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (Set.Icc a b) :=
  continuousOn_const.div
    ((Real.continuousOn_log.mono
      (fun t (ht : t ∈ Set.Icc a b) => ne_zero_of_two_le (le_trans ha ht.1))).pow 2)
    (fun t (ht : t ∈ Set.Icc a b) => pow_ne_zero 2 (log_ne_zero_of_two_le (le_trans ha ht.1)))

/-- Integration by parts for the logarithmic integral. -/
lemma li_eq (x : ℝ) (hx : 2 ≤ x) :
    li x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Icc (2 : ℝ) x) :=
    continuousOn_one_div_log 2 x le_rfl
  have hcont2 : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (Set.Icc (2 : ℝ) x) :=
    continuousOn_one_div_log_sq 2 x le_rfl
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact hcont1
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact hcont2
  have hcontf : ContinuousOn (fun t : ℝ => 1 / Real.log t - 1 / (Real.log t) ^ 2)
      (Set.uIcc (2 : ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    exact hcont1.sub hcont2
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => t / Real.log t) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact hasDerivAt_div_log t (ne_zero_of_two_le ht.1) (log_ne_zero_of_two_le ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (2 : ℝ)) (b := x)
    (f := fun t => t / Real.log t) (f' := fun t => 1 / Real.log t - 1 / (Real.log t) ^ 2)
    hderiv (hcontf.intervalIntegrable)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  unfold li
  linarith

/-- **Bound for the logarithmic integral.**  For `x ≥ 4`,
`li x ≤ x / log x + 4 x / (log x)^2 + √x / (log 2)^2`. -/
lemma li_le (x : ℝ) (hx : 4 ≤ x) :
    li x ≤ x / Real.log x + 4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hsx : (2 : ℝ) ≤ √x := by
    have h1 := Real.sq_sqrt hx0
    have h2 := Real.sqrt_nonneg x
    nlinarith
  have hsx0 : (0 : ℝ) < √x := by linarith
  have hsxle : √x ≤ x := by
    have h1 := Real.sq_sqrt hx0
    nlinarith
  have h2x : (2 : ℝ) ≤ x := by linarith
  have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_one_div_log_sq a b ha
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  -- split at √x
  have hsplit : (∫ t in (2 : ℝ)..√x, (1 / (Real.log t) ^ 2 : ℝ)) +
      ∫ t in √x..x, (1 / (Real.log t) ^ 2 : ℝ) = ∫ t in (2 : ℝ)..x, (1 / (Real.log t) ^ 2 : ℝ) :=
    intervalIntegral.integral_add_adjacent_intervals (hint 2 √x le_rfl hsx) (hint √x x hsx hsxle)
  -- first piece
  have hb1 : (∫ t in (2 : ℝ)..√x, (1 / (Real.log t) ^ 2 : ℝ)) ≤ √x / Real.log 2 ^ 2 := by
    calc (∫ t in (2 : ℝ)..√x, (1 / (Real.log t) ^ 2 : ℝ))
        ≤ ∫ t in (2 : ℝ)..√x, (1 / Real.log 2 ^ 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on hsx (hint 2 √x le_rfl hsx)
            (continuousOn_const.intervalIntegrable) ?_
          intro t ht
          refine one_div_le_one_div_of_le (sq_pos_of_pos hlog2) ?_
          exact pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) ht.1) 2
      _ = (√x - 2) / Real.log 2 ^ 2 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul, mul_one_div]
      _ ≤ √x / Real.log 2 ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  -- second piece
  have hb2 : (∫ t in √x..x, (1 / (Real.log t) ^ 2 : ℝ)) ≤ 4 * x / Real.log x ^ 2 := by
    calc (∫ t in √x..x, (1 / (Real.log t) ^ 2 : ℝ))
        ≤ ∫ t in √x..x, (4 / Real.log x ^ 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hint √x x hsx hsxle)
            (continuousOn_const.intervalIntegrable) ?_
          intro t ht
          have hlt0 : (0 : ℝ) < Real.log t := by
            refine Real.log_pos ?_
            have : (2 : ℝ) ≤ √x := hsx
            have := ht.1
            linarith
          have hlogt : Real.log x / 2 ≤ Real.log t := by
            rw [← Real.log_sqrt hx0]
            exact Real.log_le_log hsx0 ht.1
          have hsq : (Real.log x / 2) ^ 2 ≤ (Real.log t) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlogt 2
          rw [div_le_div_iff₀ (sq_pos_of_pos hlt0) (sq_pos_of_pos hlogx)]
          nlinarith
      _ = (x - √x) * (4 / Real.log x ^ 2) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
      _ = (4 / Real.log x ^ 2) * (x - √x) := by ring
      _ ≤ (4 / Real.log x ^ 2) * x := by
          have h4 : (0 : ℝ) ≤ 4 / Real.log x ^ 2 := by positivity
          have h5 : x - √x ≤ x := by linarith
          exact mul_le_mul_of_nonneg_left h5 h4
      _ = 4 * x / Real.log x ^ 2 := by ring
  -- combine
  have hli := li_eq x h2x
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) / Real.log 2 := by positivity
  rw [← hsplit] at hli
  have hcomb : li x ≤ x / Real.log x + √x / Real.log 2 ^ 2 + 4 * x / Real.log x ^ 2 := by linarith
  linarith

end TLMC.P00000000002
