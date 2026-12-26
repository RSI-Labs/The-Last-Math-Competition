import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
open Real Filter
namespace Lil4025
noncomputable section
def time (n : ℕ) : ℝ := 100^n
def radius (n : ℕ) := √(time n * log (log (time n)))
def scale (n : ℕ) := √(time (n+1) - time n)

lemma next_time (n : ℕ) : time (n+1) = time n * 100 := pow_succ _ _
lemma time_pos (n : ℕ) : 0 < time n := by unfold time; positivity
lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  rw [next_time]
  exact sqrt_pos.2 (by linarith [time_pos n])

lemma growth : ∀ᶠ n : ℕ in atTop, radius n ≤ radius (n+1) / 10 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ht : 1 < time n := one_lt_pow₀ (by norm_num) (by omega)
  have hlt : time n < time (n+1) := by rw [next_time]; linarith
  have h := log_le_log (log_pos ht) (log_le_log (time_pos n) hlt.le)
  have hm := mul_le_mul_of_nonneg_left h (time_pos (n+1)).le
  unfold radius
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).2
  rw [← show √(100:ℝ) = 10 by norm_num, ← sqrt_mul' _ (by norm_num : (0:ℝ) ≤ 100)]
  apply sqrt_le_sqrt
  rw [next_time] at hm ⊢
  linarith

lemma jump : ∀ᶠ n : ℕ in atTop,
    radius (n+1) < scale n * (√(2*log n) - 1) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 100),
    hl.eventually (eventually_ge_atTop (10 * log (2 * log 100))),
    eventually_ge_atTop 1] with n hn hc h1
  change 100 ≤ log (n:ℝ) at hn
  change 10 * log (2 * log 100) ≤ log (n:ℝ) at hc
  have hpos : 0 < log 100 := log_pos (by norm_num)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hu : log (log (time (n+1))) ≤ 11/10 * log n := by
    unfold time
    rw [log_pow, Nat.cast_add, Nat.cast_one]
    have he : ((n:ℝ)+1)*log 100 ≤ n*(2*log 100) := by nlinarith
    have hh := log_le_log (by positivity) he
    rw [log_mul (by positivity : (n:ℝ) ≠ 0) (by positivity : 2 * log 100 ≠ 0)] at hh
    linarith
  have hs := sq_sqrt (show 0 ≤ 2*log n by linarith)
  have ha : 10 ≤ √(2*log n) := by nlinarith [sqrt_nonneg (2*log n)]
  have hb : (3/2)*log n < (√(2*log n)-1)^2 := by nlinarith [sq_nonneg (√(2*log n)-4)]
  have hp := time_pos n
  have hscale : scale n ^ 2 = 99*time n := by
    unfold scale
    rw [next_time, sq_sqrt (by linarith)]
    ring
  unfold radius
  apply sqrt_lt' (by exact mul_pos (scale_pos n) (by linarith)) |>.mpr
  rw [mul_pow, hscale, next_time]
  rw [next_time] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu hp.le, mul_lt_mul_of_pos_left hb hp,
    mul_pos hp (show 0 < log n by linarith)]
#print axioms growth
#print axioms jump
end
end Lil4025
