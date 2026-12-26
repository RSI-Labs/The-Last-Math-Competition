import Mathlib

open AddCircle (haarAddCircle)
open Finset MeasureTheory
open scoped NNReal ComplexConjugate Real

namespace TLMC.P00000000076
noncomputable section

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "𝓗" => (@haarAddCircle 1 _)

private lemma chord_bound (z : 𝕋) : 2 * ‖z‖ ≤ ‖AddCircle.fourier 1 z - 1‖ := by
  obtain ⟨u, -, rfl⟩ := AddCircle.eq_coe_Ico z
  let v : ℝ := u - round u
  have hv : (v : 𝕋) = (u : 𝕋) := by
    have hi : ((round u : ℝ) : 𝕋) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨round u, by simp⟩
    rw [show v = u - round u from rfl, AddCircle.coe_sub, hi, sub_zero]
  have hn : ‖(u : 𝕋)‖ = |v| := UnitAddCircle.norm_eq
  have hb : |v| ≤ 1 / 2 := by
    rw [← hn]
    simpa using AddCircle.norm_le_half_period (x := (u : 𝕋)) 1 one_ne_zero
  have hp : |π * v| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin (abs_nonneg _) hp
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
  rw [hn, ← hv, AddCircle.fourier_coe_apply,
    show 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * v / ((1 : ℝ) : ℂ) =
      Complex.I * ((2 * π * v : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show 2 * π * v / 2 = π * v by ring,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos]),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos Real.pi_pos]
  linarith [abs_nonneg v]

private def weight (H : ℕ) (z : 𝕋) : ℝ := ‖∑ i ∈ range H, AddCircle.fourier (i : ℤ) z‖ ^ 2

private lemma weight_nonneg (H : ℕ) (z : 𝕋) : 0 ≤ weight H z := sq_nonneg _

private lemma weight_cont (H : ℕ) : Continuous (weight H) := by
  unfold weight
  fun_prop

private lemma weight_expand (H : ℕ) (z : 𝕋) :
    (weight H z : ℂ) = ∑ i ∈ range H, ∑ j ∈ range H, AddCircle.fourier ((i : ℤ) - j) z := by
  unfold weight
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  simp_rw [AddCircle.fourier_sub]

private lemma weight_decay (H : ℕ) (z : 𝕋) : ‖z‖ ^ 2 * weight H z ≤ 1 := by
  let w := AddCircle.fourier 1 z
  have hw : ‖w‖ = 1 := by rw [show w = _ from AddCircle.fourier_one, Circle.norm_coe]
  have hw' (i : ℕ) : AddCircle.fourier (i : ℤ) z = w ^ i := by
    rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
    simp only [w, AddCircle.fourier_one]
  have h := norm_sub_le (w ^ H) 1
  rw [norm_pow, hw, one_pow, norm_one, ← geom_sum_mul, norm_mul] at h
  unfold weight
  simp_rw [hw']
  rw [← mul_pow]
  have b : ‖z‖ * ‖∑ i ∈ range H, w ^ i‖ ≤ 1 := by
    have hc : 2 * ‖z‖ ≤ ‖w - 1‖ := chord_bound z
    linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ i ∈ range H, w ^ i))]
  exact pow_le_one₀ (by positivity) b

private lemma int_cont {E : Type*} [NormedAddCommGroup E] {g : 𝕋 → E} (hg : Continuous g) :
    Integrable g 𝓗 := hg.integrable_of_hasCompactSupport (.of_compactSpace g)

private lemma weight_mass (H : ℕ) : (∫ z, weight H z ∂𝓗) = H := by
  have diag (i j : ℕ) : (∫ z, AddCircle.fourier ((i : ℤ) - j) z ∂𝓗) = if i = j then 1 else 0 := by
    split_ifs with hij
    · subst j
      simp only [sub_self, AddCircle.fourier_zero, integral_const, probReal_univ, one_smul]
    · exact integral_eq_zero_of_add_right_eq_neg
        (AddCircle.fourier_add_half_inv_index (n := (i : ℤ) - j) (by omega) zero_lt_one)
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, Complex.ofReal_natCast]
  simp_rw [weight_expand]
  rw [integral_finsetSum _ (fun _ _ ↦ int_cont (by fun_prop))]
  calc
    _ = ∑ _i ∈ range H, (1 : ℂ) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum _ (fun _ _ ↦ int_cont (by fun_prop))]
      simp_rw [diag]
      simp [hi]
    _ = _ := by simp

private lemma weight_first_moment (H : ℕ) (hh : 1 ≤ H) (z : 𝕋) :
    ‖z‖ * weight H z ≤ (weight H z + H) / √H := by
  have hH : 0 < (H : ℝ) := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos hH)).mpr
  have h := mul_nonneg (sq_nonneg (√(H : ℝ) * ‖z‖ - 1)) (weight_nonneg H z)
  rw [sub_sq, mul_pow, Real.sq_sqrt hH.le] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left (weight_decay H z) hH.le,
    weight_nonneg H z, hH]

private def ca (s : Finset ℕ) (g : ℕ → ℂ) : ℂ := (∑ n ∈ s, g n) / s.card
private def ra (s : Finset ℕ) (g : ℕ → ℝ) : ℝ := (∑ n ∈ s, g n) / s.card

private lemma ca_sum (s : Finset ℕ) (H : ℕ) (g : ℕ → ℕ → ℂ) :
    ca s (fun n ↦ ∑ i ∈ range H, g n i) = ∑ i ∈ range H, ca s (fun n ↦ g n i) := by
  unfold ca
  rw [sum_comm, sum_div]

private lemma ca_orbit (s : Finset ℕ) (a b : 𝕋) (k : ℤ) :
    ca s (fun n ↦ AddCircle.fourier k (b + n • a)) =
      AddCircle.fourier k b * ca s (fun n ↦ AddCircle.fourier k a ^ n) := by
  have horb (n : ℕ) : AddCircle.fourier k (b + n • a) =
      AddCircle.fourier k b * AddCircle.fourier k a ^ n := by
    simp only [AddCircle.fourier_apply, smul_add, smul_comm k n a, AddCircle.toCircle_add,
      Circle.coe_mul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  unfold ca
  simp_rw [horb, ← mul_sum, mul_div_assoc]

private lemma ca_conj (s : Finset ℕ) (a : 𝕋) (k : ℤ) :
    ca s (fun n ↦ AddCircle.fourier (-k) a ^ n) =
      conj (ca s (fun n ↦ AddCircle.fourier k a ^ n)) := by
  simp only [ca, AddCircle.fourier_neg, map_div₀, map_sum, map_pow, map_natCast]

private lemma ca_zero (s : Finset ℕ) (hs : s.Nonempty) (a : 𝕋) :
    ca s (fun n ↦ AddCircle.fourier 0 a ^ n) = 1 := by
  have hn : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  simp only [ca, AddCircle.fourier_zero, one_pow, sum_const, nsmul_eq_mul, mul_one, div_self hn]

private lemma ra_weight (s : Finset ℕ) (a b : 𝕋) (H : ℕ) :
    (ra s (fun n ↦ weight H (b + n • a)) : ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H, ca s
        (fun n ↦ AddCircle.fourier ((i : ℤ) - j) (b + n • a)) := by
  rw [show (ra s (fun n ↦ weight H (b + n • a)) : ℂ) =
      ca s (fun n ↦ (weight H (b + n • a) : ℂ)) by simp only [ra, ca, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_natCast]]
  simp_rw [weight_expand, ca_sum]

private lemma kernel_diff (s t : Finset ℕ) (hs : s.Nonempty) (ht : t.Nonempty)
    (a b : 𝕋) (H : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ H → ‖ca s (fun n ↦ AddCircle.fourier (k : ℤ) a ^ n) -
      ca t (fun n ↦ AddCircle.fourier (k : ℤ) a ^ n)‖ ≤ E) :
    |ra s (fun n ↦ weight H (b + n • a)) - ra t (fun n ↦ weight H (b + n • a))| ≤
      (H : ℝ) ^ 2 * E := by
  have hd (i j : ℕ) (hi : i < H) (hj : j < H) :
      ‖ca s (fun n ↦ AddCircle.fourier ((i : ℤ) - j) a ^ n) -
        ca t (fun n ↦ AddCircle.fourier ((i : ℤ) - j) a ^ n)‖ ≤ E := by
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [show (i : ℤ) - j = -((j - i : ℕ) : ℤ) by omega, ca_conj, ca_conj,
        ← map_sub, Complex.norm_conj]
      exact h (j - i) (by omega) (by omega)
    · subst j
      rw [sub_self, ca_zero s hs, ca_zero t ht, sub_self, norm_zero]
      exact hE
    · rw [← Int.natCast_sub hij.le]
      exact h (i - j) (by omega) (by omega)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ra_weight, ra_weight]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range H, ∑ _j ∈ range H, E := by
      refine norm_sum_le_of_le _ fun i hi ↦ norm_sum_le_of_le _ fun j hj ↦ ?_
      rw [ca_orbit, ca_orbit, ← mul_sub, norm_mul, AddCircle.fourier_apply, Circle.norm_coe,
        one_mul]
      exact hd i j (mem_range.mp hi) (mem_range.mp hj)
    _ = _ := by simp [sq, mul_assoc]

private def smooth (H : ℕ) (f : 𝕋 → ℝ) (z : 𝕋) : ℝ :=
  f 0 + (∫ y, (f y - f 0) * weight H (z - y) ∂𝓗) / H

private lemma smooth_near {K : ℝ≥0} {f : 𝕋 → ℝ} (hf : LipschitzWith K f)
    (H : ℕ) (hh : 1 ≤ H) (z : 𝕋) : |f z - smooth H f z| ≤ 2 * (K : ℝ) / √H := by
  have hH : (0 : ℝ) < H := by positivity
  have hw : Continuous (fun y ↦ weight H (z - y)) :=
    (weight_cont H).comp (continuous_const.sub continuous_id)
  have hm : (∫ y, weight H (z - y) ∂𝓗) = H :=
    (integral_sub_left_eq_self (weight H) 𝓗 z).trans (weight_mass H)
  have heq : f z - smooth H f z = (∫ y, (f z - f y) * weight H (z - y) ∂𝓗) / H := by
    have hfc := hf.continuous
    have hp (y : 𝕋) : (f z - f y) * weight H (z - y) =
        (f z - f 0) * weight H (z - y) - (f y - f 0) * weight H (z - y) := by ring
    simp_rw [hp]
    have i₁ : Integrable (fun y ↦ (f z - f 0) * weight H (z - y)) 𝓗 :=
      int_cont (continuous_const.mul hw)
    have i₂ : Integrable (fun y ↦ (f y - f 0) * weight H (z - y)) 𝓗 :=
      int_cont ((hfc.sub continuous_const).mul hw)
    rw [integral_sub i₁ i₂, integral_const_mul, hm]
    unfold smooth
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hH, ← Real.norm_eq_abs]
  apply (div_le_iff₀ hH).mpr
  calc
    _ ≤ ∫ y, (K : ℝ) * ((weight H (z - y) + H) / √H) ∂𝓗 := by
      refine norm_integral_le_of_norm_le
        (int_cont (continuous_const.mul ((hw.add continuous_const).div_const _)))
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (weight_nonneg H _)]
      have hl := hf.dist_le_mul z y
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact (mul_le_mul_of_nonneg_right hl (weight_nonneg H _)).trans
        (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (weight_first_moment H hh (z - y)) K.coe_nonneg)
    _ = _ := by
      rw [integral_const_mul, integral_div, integral_add (int_cont hw) (integrable_const _),
        hm, integral_const, probReal_univ, one_smul]
      ring

private lemma ra_near (s : Finset ℕ) (hs : s.Nonempty) {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, |f n - g n| ≤ C) : |ra s f - ra s g| ≤ C := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  unfold ra
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [nsmul_eq_mul, mul_comm C] using
      sum_le_card_nsmul s (fun n ↦ |f n - g n|) C (fun n _ ↦ h n))

private def integrand (s : Finset ℕ) (f : 𝕋 → ℝ) (x a : 𝕋) (H : ℕ) (y : 𝕋) : ℝ :=
  (f y - f 0) * ra s (fun n ↦ weight H (x - y + n • a))

private lemma integrand_cont (s : Finset ℕ) {f : 𝕋 → ℝ} (hf : Continuous f)
    (x a : 𝕋) (H : ℕ) : Continuous (integrand s f x a H) := by
  have hw := weight_cont H
  unfold integrand ra
  fun_prop

private lemma ra_smooth (s : Finset ℕ) (hs : s.Nonempty) {f : 𝕋 → ℝ} (hf : Continuous f)
    (x a : 𝕋) (H : ℕ) : ra s (fun n ↦ smooth H f (x + n • a)) =
      f 0 + (∫ y, integrand s f x a H y ∂𝓗) / H := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hw := weight_cont H
  have hi : (∫ y, integrand s f x a H y ∂𝓗) =
      (∑ n ∈ s, ∫ y, (f y - f 0) * weight H (x + n • a - y) ∂𝓗) / s.card := by
    have hp (y : 𝕋) (n : ℕ) : x - y + n • a = x + n • a - y := by abel
    unfold integrand ra
    simp_rw [hp, ← mul_div_assoc, mul_sum]
    rw [integral_div, integral_finsetSum _ (fun _ _ ↦ int_cont (by fun_prop))]
  rw [hi]
  unfold ra smooth
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, add_div, mul_div_cancel_left₀ _ hc.ne',
    div_right_comm]

/-- Compare orbit averages by controlling the first `H` positive Fourier modes. -/
theorem approx_means {K : ℝ≥0} (f : AddCircle (1 : ℝ) → ℝ) (hf : LipschitzWith K f)
    (x a : AddCircle (1 : ℝ)) (s t : Finset ℕ) (hs : s.Nonempty) (ht : t.Nonempty)
    (H : ℕ) (hh : 1 ≤ H) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      ‖(∑ n ∈ s, (AddCircle.fourier (k : ℤ) a : ℂ)^n) / (s.card : ℂ) -
        (∑ n ∈ t, (AddCircle.fourier (k : ℤ) a : ℂ)^n) / (t.card : ℂ)‖ ≤ E) :
    |(∑ n ∈ s, f (x + n • a)) / (s.card : ℝ) - (∑ n ∈ t, f (x + n • a)) / (t.card : ℝ)| ≤
      100 * (K : ℝ) * (1 / Real.sqrt H + (H : ℝ)^2 * E) := by
  let F := fun n : ℕ ↦ f (x + n • a)
  let G := fun n : ℕ ↦ smooth H f (x + n • a)
  have hg (n : ℕ) : |F n - G n| ≤ 2 * (K : ℝ) / √H := smooth_near hf H hh _
  have hH : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hh
  have hk (y : 𝕋) : |f y - f 0| ≤ (K : ℝ) := by
    have h1 := hf.dist_le_mul y 0
    rw [Real.dist_eq, dist_zero_right] at h1
    have h2 := AddCircle.norm_le_half_period (x := y) 1 one_ne_zero
    norm_num at h2
    exact h1.trans (mul_le_of_le_one_right K.coe_nonneg (by linarith))
  have hmid : |ra s G - ra t G| ≤ (K : ℝ) * ((H : ℝ)^2 * E) := by
    unfold G
    rw [ra_smooth s hs hf.continuous, ra_smooth t ht hf.continuous,
      add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ H by positivity),
      ← integral_sub (int_cont (integrand_cont s hf.continuous x a H))
        (int_cont (integrand_cont t hf.continuous x a H)), ← Real.norm_eq_abs]
    refine (div_le_self (norm_nonneg _) hH).trans ?_
    have aux (y : 𝕋) : ‖integrand s f x a H y - integrand t f x a H y‖ ≤
        (K : ℝ) * ((H : ℝ)^2 * E) := by
      unfold integrand
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hk y) (kernel_diff s t hs ht a (x - y) H E hE h)
        (abs_nonneg _) K.coe_nonneg
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := 𝓗) (Filter.Eventually.of_forall aux)
  change |ra s F - ra t F| ≤ _
  refine (abs_sub_le _ (ra s G) _).trans ?_
  have hr := abs_sub_le (ra s G) (ra t G) (ra t F)
  rw [abs_sub_comm (ra t G) (ra t F)] at hr
  have hsmall : 0 ≤ (K : ℝ) / √H := by positivity
  have hbig : 0 ≤ (K : ℝ) * ((H : ℝ)^2 * E) := by positivity
  have heq : 100 * (K : ℝ) * (1 / √H + (H : ℝ)^2 * E) =
      100 * ((K : ℝ) / √H) + 100 * ((K : ℝ) * ((H : ℝ)^2 * E)) := by ring
  rw [heq]
  have h₁ : |ra s F - ra s G| ≤ 2 * (K : ℝ) / √H := ra_near s hs hg
  have h₂ : |ra t F - ra t G| ≤ 2 * (K : ℝ) / √H := ra_near t ht hg
  rw [mul_div_assoc] at h₁ h₂
  linarith only [hr, h₁, h₂, hsmall, hbig, hmid]

end
end TLMC.P00000000076
