import Limit1565
import Scale1565

open Filter Topology
namespace Brown1565
noncomputable def center (d : ℕ) := Real.sqrt (Real.log (d : ℝ)) / d

theorem mean_gap :
    Tendsto (fun d => avg (d := d) (n := draws d) ratio - center d) atTop (𝓝 1) := by
  simpa [center] using mean_limit.sub Scale1565.tendsto_sqrt_log_div_atTop

noncomputable def far (d : ℕ) (s : Sample d (draws d)) : ℝ :=
  if 1 / 2 < |ratio s - center d| then 1 else 0

theorem deviation_probability :
    Tendsto (fun d => avg (far d)) atTop (𝓝 1) := by
  have hc : ∀ᶠ d in atTop, center d < 1/2 :=
    Scale1565.tendsto_sqrt_log_div_atTop.eventually (gt_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' full_probability tendsto_const_nhds ?_ ?_
  · filter_upwards [hc] with d hd
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    by_cases h : ratio s = 1
    · have hh : 1 / 2 < |ratio s - center d| :=
        lt_of_lt_of_le (by rw [h]; linarith) (le_abs_self _)
      rw [if_pos h, far, if_pos hh]
    · simp only [if_neg h, far]
      split <;> norm_num
  · filter_upwards with d
    unfold avg
    apply (div_le_iff₀ (by positivity)).mpr
    have h : ∀ s, far d s ≤ 1 := by intro s; unfold far; split <;> norm_num
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s)

#print axioms mean_gap
#print axioms full_probability
#print axioms deviation_probability
end Brown1565
