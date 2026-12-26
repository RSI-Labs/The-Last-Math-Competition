import Mathlib

noncomputable section
open Real Filter Finset
set_option exponentiation.threshold 1100
set_option maxRecDepth 4000
open scoped NNReal
namespace TLMC.P00000000076

abbrev Torus := AddCircle (1 : ℝ)

def BadlyApproximable (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ p : ℤ, c ≤ q * |q * a - p|

/-! A weak divisor estimate, in a form that avoids fractional powers. -/

lemma local_tau : ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^1000 ≤ C * 2^e := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1000
    (show (1 : ℝ) < 2 by norm_num)).bound zero_lt_one
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  refine ⟨2 + B^1000, by omega, fun e ↦ ?_⟩
  by_cases he : B ≤ e+1
  · have h' := hB (e+1) he
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((↑(e+1 : ℕ) : ℝ)^1000)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(e+1)), one_mul] at h'
    have hl : (e+1)^1000 ≤ 2^(e+1) := by exact_mod_cast h'
    rw [pow_succ' 2 e] at hl
    exact hl.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left (not_le.mp he).le 1000).trans
      (le_trans (Nat.le_add_left _ 2) (Nat.le_mul_of_pos_right _ (by positivity)))

lemma tau_constant : ∃ D : ℕ, ∀ m : ℕ, m.divisors.card ^ 1000 ≤ D * m := by
  obtain ⟨C, hC, hc⟩ := local_tau
  let b : ℕ → ℕ := fun p ↦ if p < 2^1000 then C else 1
  refine ⟨∏ p ∈ range (2^1000), b p, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  have hp (p : ℕ) (h : p ∈ m.primeFactors) :
      (m.factorization p + 1)^1000 ≤ b p * p^(m.factorization p) := by
    dsimp [b]
    split_ifs with hsmall
    · exact (hc _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mem_primeFactors.mp h).1.two_le _))
    · rw [one_mul]
      calc
        _ ≤ (2 ^ m.factorization p)^1000 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^1000)^m.factorization p := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (not_lt.mp hsmall) _
  have hb : (∏ p ∈ m.primeFactors, b p) ≤ ∏ p ∈ range (2^1000), b p := by
    have he : (∏ p ∈ m.primeFactors, b p) = ∏ p ∈ m.primeFactors ∩ range (2^1000), b p := by
      symm
      refine prod_subset inter_subset_left ?_
      intro p hpm hnot
      have hge : ¬ p < 2^1000 := fun h ↦ hnot (mem_inter.mpr ⟨hpm, mem_range.mpr h⟩)
      exact ite_eq_right hge
    rw [he]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ _ ↦ by
      dsimp [b]; split <;> omega)
  rw [Nat.card_divisors hm, ← prod_pow]
  have hh := prod_le_prod hp
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm] at hh
  exact hh.trans (Nat.mul_le_mul_right m hb)

lemma tau_eventually : ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, m ≤ T^1000 →
    (m.divisors.card : ℝ) ≤ (T : ℝ)^2 := by
  obtain ⟨D, hd⟩ := tau_constant
  filter_upwards [eventually_ge_atTop D] with T hT
  intro m hm
  have h : D ≤ T^1000 := hT.trans (Nat.le_self_pow (by decide) T)
  have e := (hd m).trans (Nat.mul_le_mul h hm)
  rw [← sq, ← pow_mul, show 1000 * 2 = 2 * 1000 by decide, pow_mul] at e
  exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp e

/-! Bounds at a low Fourier frequency. -/

def phase (a : ℝ) (k : ℕ) : ℂ := AddCircle.fourier (k : ℤ) (a : Torus)

lemma phase_norm (a : ℝ) (k : ℕ) : ‖phase a k‖ = 1 := by
  rw [phase, AddCircle.fourier_apply, Circle.norm_coe]

lemma chord_real (t : ℝ) : 2 * |t - round t| ≤
    ‖Complex.exp (2 * ↑π * Complex.I * (t : ℂ)) - 1‖ := by
  let y : ℝ := t - round t
  have h : Complex.exp (2 * ↑π * Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (↑(2 * π * y) : ℂ)) := by
    have e : 2 * ↑π * Complex.I * (t : ℂ) =
        Complex.I * (↑(2 * π * y) : ℂ) + (round t : ℂ) * (2 * ↑π * Complex.I) := by
      unfold y; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), show 2 * π * y / 2 = π * y by ring]
  have hy : |y| ≤ 1/2 := abs_sub_round t
  have hy' : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hy'
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hs
  change 2 * |y| ≤ _
  linarith [abs_nonneg y]

lemma chord_phase {a c : ℝ} (ha : ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ q * |q * a - p|)
    (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    2 * c ≤ (d : ℝ) * k * ‖phase a k ^ d - 1‖ := by
  have h := ha (d*k) (Nat.mul_pos hd hk) (round ((d:ℝ)*k*a))
  rw [Nat.cast_mul] at h
  have e : phase a k ^ d = Complex.exp (2 * ↑π * Complex.I * (↑((d:ℝ)*k*a) : ℂ)) := by
    rw [phase, AddCircle.fourier_coe_apply, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (chord_real ((d:ℝ)*k*a))
    (by positivity : (0:ℝ) ≤ d * (k:ℝ))]

lemma geo_phase {a c : ℝ} (hc : 0 < c)
    (ha : ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ q * |q * a - p|)
    {T k : ℕ} (hT : 1 ≤ c * (T:ℝ)^2) (hk : 1 ≤ k) (hk' : k ≤ T^2)
    (j d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ T^j) (L : ℕ) :
    ‖∑ m ∈ Icc 1 L, phase a k ^ (d*m)‖ ≤ (T:ℝ)^(j+4) := by
  let w := phase a k ^ d
  have hw : ‖w‖ = 1 := by rw [show w = phase a k ^ d from rfl, norm_pow, phase_norm, one_pow]
  have h : ‖∑ m ∈ Icc 1 L, w ^ m‖ * ‖w - 1‖ ≤ 2 := by
    rw [← norm_mul, show Icc 1 L = Ico 1 (L+1) by ext; simp,
      geom_sum_Ico_mul w (by omega : 1 ≤ L + 1)]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, hw]; norm_num
  simp only [pow_mul (phase a k) d]
  have e := mul_le_mul_of_nonneg_left (chord_phase ha k d hk hd)
    (norm_nonneg (∑ m ∈ Icc 1 L, w ^ m))
  have hs : ‖∑ m ∈ Icc 1 L, w ^ m‖ * c ≤ (d:ℝ) * k := by
    change _ ≤ _ * (_ * ‖w - 1‖) at e
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)*k)]
  apply (mul_le_mul_iff_left₀ hc).mp
  refine hs.trans ?_
  calc
    _ ≤ (T:ℝ)^j * (T:ℝ)^2 := by exact_mod_cast Nat.mul_le_mul hd' hk'
    _ ≤ (T:ℝ)^j * (T:ℝ)^2 * (c * (T:ℝ)^2) := le_mul_of_one_le_right (by positivity) hT
    _ = _ := by rw [pow_add]; ring

/-! Choice of integral scale and normalization of the averages. -/

def scale (N : ℕ) := ⌈(N : ℝ) ^ (1/1000 : ℝ)⌉₊

lemma scale_top : Tendsto scale atTop atTop := by
  have h : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1/1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [h.eventually (eventually_ge_atTop (b : ℝ))] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil _)

lemma scale_bounds (N : ℕ) (hN : 4 ≤ N) (hT : 2^1000 ≤ scale N) :
    N ≤ (scale N)^1000 ∧ (scale N : ℝ)^999 ≤ (N : ℝ) := by
  let R := (N : ℝ) ^ (1/1000 : ℝ)
  have r : R ^ 1000 = (N:ℝ) := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hr : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have he : R ≤ (scale N : ℝ) := Nat.le_ceil R
  have he' : (scale N : ℝ) ≤ 2 * R := by
    change (⌈R⌉₊ : ℝ) ≤ 2 * R
    linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)]
  constructor
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ R) he 1000
    rw [r] at h
    exact_mod_cast h
  · apply (mul_le_mul_iff_right₀ (show 0 < (scale N : ℝ) by linarith)).mp
    rw [← pow_succ']
    calc
      _ ≤ (2 * R)^1000 := pow_le_pow_left₀ (by positivity) he' _
      _ = 2^1000 * (N:ℝ) := by rw [mul_pow, r]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)

lemma scale_log {T : ℕ} (ht : 1000 ≤ T) : Real.log ((T:ℝ)^1000) ≤ (T:ℝ)^2 := by
  have h : (1000 : ℝ) ≤ T := by exact_mod_cast ht
  rw [Real.log_pow, Nat.cast_ofNat]
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < T by linarith)]

def primesTo (N : ℕ) := (Icc 1 N).filter Nat.Prime

lemma primesTo_eq (N : ℕ) : primesTo N = N.primesLE := by
  ext p
  simp only [primesTo, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

lemma many_primes {T N : ℕ} (ht : 2 ≤ T) (hn : 4 ≤ N)
    (hlo : (T:ℝ)^999 ≤ N) (hhi : N ≤ T^1000)
    (hlog : Real.log ((T:ℝ)^1000) ≤ (T:ℝ)^2) :
    (T:ℝ)^996 ≤ ((primesTo N).card : ℝ) := by
  rw [primesTo_eq, Nat.primesLE_card_eq_primeCounting]
  have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hn)
  apply (le_div_iff₀ (log_pos (by linarith))).mpr
  have hlog' := (log_le_log (by linarith : 0 < (N:ℝ))
    (by exact_mod_cast hhi : (N:ℝ) ≤ (T:ℝ)^1000)).trans hlog
  calc
    _ ≤ (T:ℝ)^996 * (T:ℝ)^2 := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = (T:ℝ)^998 := (pow_add _ 996 2).symm
    _ ≤ (T:ℝ)^998 * (T * log 2) := le_mul_of_one_le_right (by positivity)
        (by nlinarith only [ht', Real.log_two_gt_d9])
    _ = (T:ℝ)^999 * log 2 := by rw [← mul_assoc, ← pow_succ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)

lemma norm_average {S : Finset ℕ} {z : ℂ} {T : ℕ} (ht : 200000 ≤ T)
    (hs : (T:ℝ)^996 ≤ (S.card : ℝ))
    (h : ‖∑ n ∈ S, z^n‖ ≤ 100000 * (T:ℝ)^982) :
    ‖(∑ n ∈ S, z^n) / (S.card : ℂ)‖ ≤ (1 / (T:ℝ)^5) / 2 := by
  have hT : (200000:ℝ) ≤ T := by exact_mod_cast ht
  have tp : (0:ℝ) < T := by linarith
  have sp : (0:ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
  rw [norm_div, Complex.norm_natCast, div_div]
  apply (div_le_div_iff₀ sp (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ 100000 * (T:ℝ)^982 * ((T:ℝ)^5 * 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 200000 * (T:ℝ)^987 := by rw [show 987 = 982 + 5 by decide, pow_add]; ring
    _ ≤ (T:ℝ) * (T:ℝ)^987 := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = (T:ℝ)^988 := (pow_succ' _ 987).symm
    _ ≤ (T:ℝ)^996 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := hs

lemma scale_decay {N : ℕ} (hn : 4 ≤ N) :
    1 / (scale N : ℝ) ≤ 2000 * ((N:ℝ)^(-(1/2000:ℝ)) / log N) := by
  have hn' : (4 : ℝ) ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  have hl := log_pos (show (1:ℝ) < N by linarith)
  have h1 : (N:ℝ)^(1/1000:ℝ) ≤ (scale N : ℝ) := Nat.le_ceil _
  have h2 : 0 < (scale N : ℝ) := lt_of_lt_of_le (by positivity) h1
  have h3 := Real.log_le_rpow_div h0.le (show (0:ℝ) < 1/2000 by norm_num)
  rw [Real.rpow_neg h0.le, ← one_div, div_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ h2 (by positivity)).mpr
  calc
    _ ≤ 1 * ((N:ℝ)^(1/2000:ℝ) * ((N:ℝ)^(1/2000:ℝ) / (1/2000:ℝ))) := by gcongr
    _ = 2000 * 1 * (N:ℝ)^(1/1000:ℝ) := by
      rw [← mul_div_assoc, ← Real.rpow_add h0, show (1/2000:ℝ)+1/2000=1/1000 by norm_num]; ring
    _ ≤ _ := by gcongr

end TLMC.P00000000076
