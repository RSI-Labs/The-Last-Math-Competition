import Mathlib

namespace TLMC.P00000000022

open Filter Asymptotics Real
open scoped Topology

noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

noncomputable section

def ap (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun q ↦ q.Prime ∧ q % 3 = 2

end

private theorem li_formula {x : ℝ} (hx : 2 ≤ x) :
    li x - x / log x = (∫ t in (2 : ℝ)..x, 1 / log t ^ 2) - 2 / log 2 := by
  have ht : ∀ t ∈ Set.uIcc (2 : ℝ) x, 1 < t := by
    rw [Set.uIcc_of_le hx]
    exact fun t h ↦ lt_of_lt_of_le (by norm_num) h.1
  have hi : IntervalIntegrable (fun t ↦ (log t)⁻¹) MeasureTheory.volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t h ↦ ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_log (ne_of_gt (zero_lt_one.trans (ht t h)))).inv₀ (log_pos (ht t h)).ne'
  have hj := Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le (by norm_num) hx)
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u ↦ u / log u) ((log t)⁻¹ - 1 / log t ^ 2) t := by
    intro t h
    have h0 := (zero_lt_one.trans (ht t h)).ne'
    have hl := (log_pos (ht t h)).ne'
    convert (hasDerivAt_id' t).div (hasDerivAt_log h0) hl using 1
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at he
  unfold li
  linarith

private theorem li_asymp : li ~[atTop] (fun x ↦ x / log x) := by
  have he : (fun x ↦ ∫ t in 2..x, 1 / log t ^ 2) =o[atTop] (fun x ↦ x / log x) := by
    refine Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO ?_
    refine isLittleO_iff_tendsto' (by simp) |>.mpr ?_
    refine Tendsto.congr' (f₁ := fun x ↦ (log x)⁻¹) ?_ tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 1] with x hx
    have h0 := zero_lt_one.trans hx
    have hl := log_pos hx
    field_simp
  have hc : (fun _ : ℝ ↦ 2 / log 2) =o[atTop] (fun x ↦ x / log x) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact fun h ↦ (div_ne_zero (zero_lt_one.trans hx).ne' (log_pos hx).ne' h).elim
    · simpa [div_div_eq_mul_div, id, mul_div_assoc] using
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / log 2)
  exact (he.sub hc).congr' ((eventually_ge_atTop 2).mono fun _ hx ↦ (li_formula hx).symm) .rfl

private theorem ap_asymp : (fun x ↦ ((ap x).card : ℝ)) ~[atTop] (fun x ↦ x / (2 * log x)) := by
  have hp := Nat.isEquivalent_card_prime_modEq (by decide : Nat.Coprime 2 3)
  norm_num [Nat.totient_prime (by decide : Nat.Prime 3)] at hp
  refine hp.congr_left (Eventually.of_forall fun x ↦ ?_)
  apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ))
  ext p
  simp only [ap, Finset.mem_filter, Nat.ModEq, Finset.mem_range, Nat.lt_succ_iff]
  grind [Nat.Prime.pos]

theorem tail_bound : ∃ T : ℝ, 2 < T ∧ ∀ x : ℝ, T ≤ x → |(ap x).card / (li x / 2) - 1| < 1/2 := by
  have h : Tendsto (fun x ↦ ((ap x).card : ℝ) / li x) atTop (𝓝 (1 / 2)) := by
    apply (ap_asymp.div li_asymp).symm.tendsto_nhds
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have h0 := zero_lt_one.trans hx
    have hl := log_pos hx
    simp only [Pi.div_apply]
    field_simp
  have h' : Tendsto (fun x ↦ ((ap x).card : ℝ) / (li x / 2)) atTop (𝓝 1) := by
    simpa only [div_div_eq_mul_div, mul_div_right_comm,
      div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop 2).and
    (Metric.tendsto_nhds.mp h' (1 / 2) (by norm_num)))
  exact ⟨T, (hT T le_rfl).1, fun x hx ↦ by simpa only [Real.dist_eq] using (hT x hx).2⟩

end TLMC.P00000000022
