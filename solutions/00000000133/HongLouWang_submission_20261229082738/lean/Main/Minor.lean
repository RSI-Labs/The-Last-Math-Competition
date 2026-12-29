import Main.Convolution
import Main.Vaughan
import Main.Divisor
import Main.TypeI
import Main.TypeII
import Main.Geom

open Finset Filter
open scoped ArithmeticFunction goldenRatio

namespace TLMC.P00000000133

lemma twist_unit (T : ℕ) (ht : 1000 ≤ T) (z : ℂ) (b : ArithmeticFunction ℝ)
    (hb : ∀ m : ℕ, T^88 < m → b m = 0) :
    twist (T^200) z (b * ArithmeticFunction.zeta) =
      ∑ m ∈ Icc 1 (T^88), ∑ n ∈ Icc 1 (T^200 / m), (b m : ℂ) * z ^ (m*n) := by
  rw [twist_short _ _ (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 88 ≤ 200)) _ _ _ hb]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun n hn ↦ by
    simp [ArithmeticFunction.natCoe_apply, Nat.ne_of_gt (show 0 < n from (mem_Icc.mp hn).1)]

/-- Uniform cancellation in the first T nonconstant modes at scale T^200. -/
lemma minor :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ T →
      ‖∑ n ∈ Ioc 0 (T^200), (Λ n : ℂ) * wave (φ * n) ^ h‖ ≤ (T : ℝ)^196 := by
  filter_upwards [eventually_ge_atTop 1000, divisor_bound, log_scale] with T ht hd hl h hh hu
  obtain ⟨a,b,c,d,e,hv,he,he',hs,hs',hcd,hcd'⟩ := vaughan T ht hd hl
  let z := wave (φ * h)
  have hz : ‖z‖ = 1 := wave_norm _
  have hg := wave_geom T h hh hu
  have hphase (n : ℕ) : wave (φ * n) ^ h = z ^ n := by
    rw [← wave_nat, mul_right_comm, wave_nat _ n]
  simp_rw [hphase]
  change ‖twist (T^200) z Λ‖ ≤ _
  rw [hv, twist_decomp, twist_short _ _
    (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 88 ≤ 200)) z a _ (fun m hm ↦ (hs m hm).1),
    twist_unit T ht z b (fun m hm ↦ (hs m hm).2), twist_long _ _ z c d hcd]
  simp only [ArithmeticFunction.log_apply]
  have h₁ := twist_first T ht z hz e he he'
  have h₂ := typeI T ht z hz hg hl (fun m ↦ a m) fun m hm ↦ by
    simpa using (hs' m hm).1
  have h₃ := typeI' T ht z hz hg (fun m ↦ b m) fun m hm ↦ by
    simpa using (hs' m hm).2
  have h₄ := typeII T ht z hz hg (fun m ↦ c m) (fun n ↦ d n)
    (fun m hm ↦ by simpa using (hcd' m hm).1) (fun m hm ↦ by simpa using (hcd' m hm).2)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans ?_)
  rw [pow_succ _ 195]
  linarith only [mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ T by exact_mod_cast
    (show 4 ≤ T by omega)) (show 0 ≤ (T : ℝ)^195 by positivity)]

end TLMC.P00000000133
