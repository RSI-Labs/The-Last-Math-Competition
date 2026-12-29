import Mathlib

open Finset
open scoped ArithmeticFunction

namespace TLMC.P00000000133

noncomputable def twist (N : ℕ) (z : ℂ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 N, (f n : ℂ) * z ^ n

lemma twist_mul (N : ℕ) (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twist N z (f * g) = ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / m),
      (f m : ℂ) * g n * z ^ (m*n) := by
  simp only [twist, ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    sum_mul, sum_sigma']
  refine sum_bij' (fun x _ ↦ ⟨x.2.1, x.2.2⟩) (fun y _ ↦ ⟨y.1*y.2, (y.1, y.2)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl) ?_ <;>
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal, Sigma.forall, Prod.forall]
  · rintro _ a b ⟨⟨hp,h⟩,rfl,_⟩
    have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
    have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')
    exact ⟨⟨ha, (Nat.le_mul_of_pos_right a hb).trans h⟩, hb,
      (Nat.le_div_iff_mul_le ha).mpr ((mul_comm b a).le.trans h)⟩
  · exact fun a b ⟨⟨ha,_⟩,hb,h⟩ ↦ ⟨⟨Nat.mul_pos ha hb, (mul_comm a b).le.trans
      ((Nat.le_div_iff_mul_le ha).mp h)⟩, trivial, (Nat.mul_pos ha hb).ne'⟩
  · rintro _ _ _ ⟨_,rfl,_⟩; rfl
  · rintro _ _ _ ⟨_,rfl,_⟩; rfl

lemma twist_short (N U : ℕ) (hU : U ≤ N) (z : ℂ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ m : ℕ, U < m → f m = 0) :
    twist N z (f * g) = ∑ m ∈ Icc 1 U, ∑ n ∈ Icc 1 (N / m),
      (f m : ℂ) * g n * z ^ (m*n) := by
  simp only [twist_mul, show ∀ n : ℕ, Ioc 0 n = Icc 1 n from fun _ ↦ rfl]
  exact (sum_subset (Icc_subset_Icc le_rfl hU) fun m hm h ↦ by
    simp [hf m (lt_of_not_ge fun h' ↦ h (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, h'⟩))]).symm

lemma twist_long (N U : ℕ) (z : ℂ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ m : ℕ, m ≤ U → f m = 0 ∧ g m = 0) :
    twist N z (f * g) = ∑ m ∈ Ioc U N, ∑ n ∈ Ioc U (N / m),
      (f m : ℂ) * g n * z ^ (m*n) := by
  rw [twist_mul]
  have cut (M : ℕ) (w : ℕ → ℂ) (hw : ∀ m ≤ U, w m = 0) :
      ∑ m ∈ Ioc 0 M, w m = ∑ m ∈ Ioc U M, w m :=
    (sum_subset (Ioc_subset_Ioc (Nat.zero_le U) le_rfl) fun m hm h ↦
      hw m (le_of_not_gt fun h' ↦ h (mem_Ioc.mpr ⟨h', (mem_Ioc.mp hm).2⟩))).symm
  rw [cut N _ (fun m hm ↦ by simp [(hf m hm).1])]
  exact sum_congr rfl fun m _ ↦ cut _ _ fun n hn ↦ by simp [(hf n hn).2]

lemma twist_decomp (N : ℕ) (z : ℂ) (a b c d e : ArithmeticFunction ℝ) :
    twist N z (e + a * ArithmeticFunction.log - b * ArithmeticFunction.zeta + c * d) =
      twist N z e + twist N z (a * ArithmeticFunction.log) -
      twist N z (b * ArithmeticFunction.zeta) + twist N z (c * d) := by
  simp [twist, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]

lemma twist_first (T : ℕ) (ht : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (e : ArithmeticFunction ℝ) (h : ∀ m : ℕ, T^44 < m → e m = 0)
    (he : ∀ m ∈ Icc 1 (T^44), |e m| ≤ (T : ℝ)) :
    ‖twist (T^200) z e‖ ≤ (T : ℝ)^195 := by
  have ht' : 1 ≤ T := by omega
  have hs := Nat.pow_le_pow_right ht' (show 44 ≤ 200 by decide)
  calc
    _ = ‖∑ n ∈ Ioc 0 (T^44), (e n : ℂ) * z ^ n‖ := congrArg norm
      (sum_subset (Ioc_subset_Ioc le_rfl hs) fun m hm hn ↦ by
        simp [h m (lt_of_not_ge fun h' ↦ hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,h'⟩))]).symm
    _ ≤ ∑ _n ∈ Ioc 0 (T^44), (T : ℝ) := norm_sum_le_of_le _ fun m hm ↦ by
      simpa [norm_mul, norm_pow, hz] using he m hm
    _ = (T : ℝ)^45 := by simp [Nat.card_Ioc, pow_succ _ 44]
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast ht') (by decide)

open Filter in
lemma log_scale : ∀ᶠ T : ℕ in atTop, Real.log ((T : ℝ)^200) ≤ T := by
  have h := (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/200 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  simp only [Real.norm_eq_abs, id_eq, Nat.abs_cast] at hT
  rw [Real.log_pow]
  norm_num
  linarith [le_abs_self (Real.log T)]

end TLMC.P00000000133
