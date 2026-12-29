import Mathlib

namespace TLMC.P00000000133

open Finset Filter Real
open scoped goldenRatio Topology

/-- The limiting moment inequality forces a unique slope at the golden ratio. -/
private lemma moment_slope (a d : ℝ)
    (h : ∀ r : ℝ, 1 < r → a * log φ + d * log (r ^ 2 - r) ≤ a * log r) :
    a * φ⁻¹ = d * (2 * φ - 1) := by
  have hφ : φ ^ 2 - φ = 1 := by rw [goldenRatio_sq, add_sub_cancel_left]
  have hm : IsLocalMin (fun r : ℝ ↦ a * log r - d * log (r ^ 2 - r)) φ := by
    filter_upwards [eventually_gt_nhds one_lt_goldenRatio] with r hr
    simpa [hφ] using (le_sub_iff_add_le.mpr (h r hr))
  have hd := (((hasDerivAt_id' φ).fun_pow 2).fun_sub (hasDerivAt_id' φ)).log
    (show φ ^ 2 - φ ≠ 0 by rw [hφ]; exact one_ne_zero)
  have he := hm.hasDerivAt_eq_zero
    (((hasDerivAt_log goldenRatio_ne_zero).const_mul a).fun_sub (hd.const_mul d))
  simpa [hφ, sub_eq_zero] using he

/-- Choose a prime whose weight is no larger than the average, and take logs. -/
private lemma small_weight_prime (j k : ℕ) (hk : 0 < k) (r : ℝ) (hr : 1 < r)
    (u : Finset ℕ) (hc : φ ^ (j * k) ≤ (u.card : ℝ) * (10000000000 * (k : ℝ)))
    (hp : ∀ n ∈ u, n.Prime ∧ φ ^ (200 * k) ≤ (n : ℝ) * (k : ℝ) ^ 2 ∧
      (n : ℝ) ≤ φ ^ (200 * k + 5000))
    (hs : ∑ n ∈ u, (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ (j * k + 5005)) :
    ∃ n : ℕ, n.Prime ∧
      200 * log φ - 2 * (log k / k) ≤ log n / k ∧
      log n / k ≤ 200 * log φ + (5000 * log φ) / k ∧
      (j : ℝ) * log φ + (n.zeckendorf.length : ℝ) / k * log (r ^ 2 - r) ≤
        j * log r + (5005 * log r + log 10000000000) / k + log k / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hφ := goldenRatio_pos
  have hr' : 0 < r := zero_lt_one.trans hr
  have hq : 0 < r ^ 2 - r := by rw [sq, ← mul_sub_one]; exact mul_pos hr' (sub_pos.mpr hr)
  have hu : u.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul] at hc
    exact (pow_pos hφ _).not_ge hc
  obtain ⟨n, hn, hmin⟩ := u.exists_min_image (fun n ↦ (r ^ 2 - r) ^ n.zeckendorf.length) hu
  obtain ⟨hprime, hlo, hhi⟩ := hp n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hprime.pos
  have hcard : (u.card : ℝ) * (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ (j * k + 5005) := by
    simpa only [nsmul_eq_mul] using (u.card_nsmul_le_sum _ _ hmin).trans hs
  have hw : φ ^ (j * k) * (r ^ 2 - r) ^ n.zeckendorf.length ≤
      r ^ (j * k + 5005) * (10000000000 * (k : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine ⟨n, hprime, ?_, ?_, ?_⟩
  · have h := log_le_log (by positivity) hlo
    rw [log_mul hn'.ne' (by positivity), log_pow, log_pow] at h
    push_cast at h
    field_simp
    linarith only [h]
  · have h := log_le_log hn' hhi
    rw [log_pow] at h
    push_cast at h
    field_simp
    linarith only [h]
  · have h := log_le_log (by positivity) hw
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num : (10000000000 : ℝ) ≠ 0) hk'.ne', log_pow, log_pow, log_pow] at h
    push_cast at h
    generalize log (r ^ 2 - r) = z at h ⊢
    field_simp
    linarith only [h]

/-- The putative asymptotic fixes the normalized length along every selected sequence. -/
private lemma length_limit (c : ℝ)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      n.Prime → |(n.zeckendorf.length : ℝ) / log n - c| < ε)
    (p : ℕ → ℕ) (hp : ∀ᶠ k : ℕ in atTop, (p k).Prime)
    (hlog : Tendsto (fun k : ℕ ↦ log (p k) / k) atTop (𝓝 (200 * log φ))) :
    Tendsto (fun k : ℕ ↦ ((p k).zeckendorf.length : ℝ) / k) atTop (𝓝 (c * (200 * log φ))) := by
  have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htop : Tendsto p atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine tendsto_atTop_mono' atTop ?_ (hlog.pos_mul_atTop
      (mul_pos (by norm_num) (log_pos one_lt_goldenRatio)) hcast)
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    change log (p k) / k * (k : ℝ) ≤ p k
    rw [div_mul_cancel₀ _ hk']
    exact log_le_self (by positivity)
  have hratio : Tendsto (fun k ↦ ((p k).zeckendorf.length : ℝ) / log (p k)) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hp, htop.eventually (hlim ε hε)] with k hpk he
    rw [dist_eq]
    exact he hpk
  refine (hratio.mul hlog).congr' ?_
  filter_upwards [hp] with k hpk
  have hn : 0 < log (p k) := log_pos (by exact_mod_cast hpk.one_lt)
  exact div_mul_div_cancel₀ hn.ne'

private lemma select_eventually (P : ℕ → ℕ → Prop) (h : ∀ᶠ k in atTop, ∃ n, P k n) :
    ∃ p : ℕ → ℕ, ∀ᶠ k in atTop, P k (p k) :=
  ⟨fun k ↦ Classical.epsilon (P k), h.mono fun _ hk ↦ Classical.epsilon_spec hk⟩

/-- The two families of weighted prime bounds force incompatible logarithmic slopes. -/
theorem obstruction (c : ℝ)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      n.Prime → |(n.zeckendorf.length : ℝ) / log n - c| < ε)
    (hs : ∀ j : ℕ, j = 199 ∨ j = 200 → ∀ᶠ k : ℕ in atTop, ∃ u : Finset ℕ,
      φ ^ (j * k) ≤ (u.card : ℝ) * (10000000000 * (k : ℝ)) ∧
      (∀ n ∈ u, n.Prime ∧ φ ^ (200 * k) ≤ (n : ℝ) * (k : ℝ) ^ 2 ∧
        (n : ℝ) ≤ φ ^ (200 * k + 5000)) ∧
      ∀ r : ℝ, 1 < r → ∑ n ∈ u, (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ (j * k + 5005)) :
    False := by
  have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ho : Tendsto (fun k : ℕ ↦ log k / k) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast
  have hsl : ∀ j : ℕ, j = 199 ∨ j = 200 →
      (j : ℝ) * φ⁻¹ = c * (200 * log φ) * (2 * φ - 1) := by
    intro j hj
    apply moment_slope
    intro r hr
    obtain ⟨p, hp⟩ := select_eventually _ (((hs j hj).and (eventually_gt_atTop 0)).mono
      (fun k ⟨⟨u, hc, hprime, hw⟩, hk⟩ ↦ small_weight_prime j k hk r hr u hc hprime (hw r hr)))
    have hlog : Tendsto (fun k : ℕ ↦ log (p k) / k) atTop (𝓝 (200 * log φ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
        (hp.mono fun _ hk ↦ hk.2.1) (hp.mono fun _ hk ↦ hk.2.2.1)
      · simpa only [mul_zero, sub_zero] using
          (tendsto_const_nhds (x := 200 * log φ)).sub (ho.const_mul 2)
      · simpa only [add_zero] using
          (tendsto_const_nhds (x := 200 * log φ)).add (hcast.const_div_atTop (5000 * log φ))
    have hlen := length_limit c hlim p (hp.mono fun _ hk ↦ hk.1) hlog
    refine le_of_tendsto_of_tendsto ?_ ?_ (hp.mono fun _ hk ↦ hk.2.2.2)
    · exact tendsto_const_nhds.add (hlen.mul_const _)
    · simpa only [add_zero] using (((tendsto_const_nhds (x := (j : ℝ) * log r)).add
        (hcast.const_div_atTop (5005 * log r + log 10000000000))).add ho)
  have h := (hsl 199 (Or.inl rfl)).trans (hsl 200 (Or.inr rfl)).symm
  exact (by norm_num : (199 : ℝ) ≠ 200) (by
    norm_cast at h
    exact mul_right_cancel₀ (inv_ne_zero goldenRatio_ne_zero) h)

end TLMC.P00000000133
