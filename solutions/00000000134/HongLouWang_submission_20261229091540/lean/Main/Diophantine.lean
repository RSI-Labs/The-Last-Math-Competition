import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Real.GoldenRatio

noncomputable section

open Finset Real Complex
open scoped goldenRatio

namespace TLMC.P00000000134

/-!
# Diophantine approximation and exponential sum bounds for golden-ratio phases

This module establishes:
1. Basic properties of the distance-to-nearest-integer function `distInt`.
2. Geometric series and monotone summation-by-parts bounds for `eChar t = exp (2π i t)`.
3. The spacing bound `∑_{q=1}^Q (distInt (q β))⁻¹ ≤ C Q (1 + log Q)` for any real `β` satisfying a
   uniform quadratic Diophantine lower bound `distInt (q β) ≥ c / q`.
4. Verification of this quadratic Diophantine bound for `k / φ` and `k / φ²` (`k ∈ ℤ \ {0}`).
-/

/-- Distance from a real number `y` to the nearest integer: `‖y‖ = |y - ⌊y + 1/2⌋|`. -/
def distInt (y : ℝ) : ℝ := |y - (⌊y + 1 / 2⌋ : ℝ)|

lemma distInt_nonneg (y : ℝ) : 0 ≤ distInt y := abs_nonneg _

lemma distInt_le_half (y : ℝ) : distInt y ≤ 1 / 2 := by
  rw [distInt, abs_le]
  have h1 : (⌊y + 1 / 2⌋ : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
  have h2 : y + 1 / 2 < (⌊y + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
  constructor <;> linarith

/-- `distInt y` is the minimum of `|y - m|` over all integers `m : ℤ`. -/
lemma distInt_le_abs_sub_int (y : ℝ) (m : ℤ) : distInt y ≤ |y - (m : ℝ)| := by
  unfold distInt
  set a : ℤ := ⌊y + 1 / 2⌋
  have ha1 : (a : ℝ) ≤ y + 1 / 2 := Int.floor_le _
  have ha2 : y + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
  rcases lt_trichotomy m a with hma | rfl | ham
  · have hle : (m : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hma
    have hym : 0 ≤ y - (m : ℝ) := by linarith
    rw [abs_of_nonneg hym, abs_le]
    constructor <;> linarith
  · exact le_rfl
  · have hle : (a : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr ham
    have hym : y - (m : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hym, abs_le]
    constructor <;> linarith

lemma distInt_add_int (y : ℝ) (m : ℤ) : distInt (y + (m : ℝ)) = distInt y := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (y + (m : ℝ)) (⌊y + 1 / 2⌋ + m)
    push_cast at h
    rw [show y + (m : ℝ) - ((⌊y + 1 / 2⌋ : ℝ) + (m : ℝ)) = y - (⌊y + 1 / 2⌋ : ℝ) by ring] at h
    exact h
  · have h := distInt_le_abs_sub_int y (⌊y + (m : ℝ) + 1 / 2⌋ - m)
    push_cast at h
    rw [show y - ((⌊y + (m : ℝ) + 1 / 2⌋ : ℝ) - (m : ℝ)) =
      y + (m : ℝ) - (⌊y + (m : ℝ) + 1 / 2⌋ : ℝ) by ring] at h
    exact h

lemma distInt_sub_int (y : ℝ) (m : ℤ) : distInt (y - (m : ℝ)) = distInt y := by
  simpa [sub_eq_add_neg] using distInt_add_int y (-m)

lemma distInt_neg (y : ℝ) : distInt (-y) = distInt y := by
  have h1 : distInt (-y) ≤ distInt y := by
    have h := distInt_le_abs_sub_int (-y) (-⌊y + 1 / 2⌋)
    push_cast at h
    rw [show -y - -(⌊y + 1 / 2⌋ : ℝ) = -(y - (⌊y + 1 / 2⌋ : ℝ)) by ring, abs_neg] at h
    exact h
  have h2 : distInt y ≤ distInt (-y) := by
    have h := distInt_le_abs_sub_int y (-⌊-y + 1 / 2⌋)
    push_cast at h
    rw [show y - -(⌊-y + 1 / 2⌋ : ℝ) = -(-y - (⌊-y + 1 / 2⌋ : ℝ)) by ring, abs_neg] at h
    exact h
  exact le_antisymm h1 h2

lemma distInt_le_fract (y : ℝ) : distInt y ≤ Int.fract y := by
  have h := distInt_le_abs_sub_int y ⌊y⌋
  rwa [← Int.fract, abs_of_nonneg (Int.fract_nonneg y)] at h

lemma distInt_le_abs_fract_sub (x y : ℝ) : distInt (x - y) ≤ |Int.fract x - Int.fract y| := by
  have h := distInt_le_abs_sub_int (x - y) (⌊x⌋ - ⌊y⌋)
  push_cast at h
  rw [show x - y - ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)) = Int.fract x - Int.fract y by
    simp only [Int.fract]; ring] at h
  exact h

lemma inv_distInt_le_inv_fract_add_inv_fract_neg {y : ℝ} (hy : 0 < distInt y) :
    (distInt y)⁻¹ ≤ (Int.fract y)⁻¹ + (Int.fract (-y))⁻¹ := by
  have hf1 : 0 < Int.fract y := lt_of_lt_of_le hy (distInt_le_fract y)
  have hf2 : 0 < Int.fract (-y) := by
    rw [← distInt_neg] at hy
    exact lt_of_lt_of_le hy (distInt_le_fract (-y))
  rcases lt_trichotomy (Int.fract y) (1 / 2) with hlt | heq_half | hgt
  · have heq : distInt y = Int.fract y := by
      apply le_antisymm (distInt_le_fract y)
      unfold distInt
      have hfl : ⌊y + 1 / 2⌋ = ⌊y⌋ := by
        rw [Int.floor_eq_iff]
        have hfy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
        constructor <;> linarith [Int.fract_nonneg y]
      rw [hfl, ← Int.fract, abs_of_nonneg (Int.fract_nonneg y)]
    rw [heq]
    linarith [inv_pos.mpr hf2]
  · set b : ℤ := ⌊y⌋
    have hfy : y = (b : ℝ) + 1 / 2 := by
      have := (Int.floor_add_fract y).symm
      dsimp [b]
      linarith
    have hfl : ⌊y + 1 / 2⌋ = b + 1 := by
      rw [hfy, show (b : ℝ) + 1 / 2 + 1 / 2 = ((b + 1 : ℤ) : ℝ) by push_cast; ring,
        Int.floor_intCast]
    have hd : distInt y = 1 / 2 := by
      unfold distInt
      rw [hfl, hfy]
      push_cast
      rw [show (b : ℝ) + 1 / 2 - ((b : ℝ) + 1) = -(1 / 2 : ℝ) by ring, abs_neg]
      norm_num
    rw [hd, heq_half]
    linarith [inv_pos.mpr hf2]
  · have hfn : Int.fract (-y) = 1 - Int.fract y := Int.fract_neg (ne_of_gt hf1)
    have heq : distInt y = Int.fract (-y) := by
      rw [← distInt_neg]
      apply le_antisymm (distInt_le_fract (-y))
      unfold distInt
      have hfl : ⌊-y + 1 / 2⌋ = ⌊-y⌋ := by
        rw [Int.floor_eq_iff]
        have hfy : -y = (⌊-y⌋ : ℝ) + Int.fract (-y) := (Int.floor_add_fract (-y)).symm
        constructor <;> linarith [Int.fract_lt_one y]
      rw [hfl, ← Int.fract, abs_of_nonneg (Int.fract_nonneg (-y))]
    rw [heq]
    linarith [inv_pos.mpr hf1]

/-! ### Additive characters and geometric series bounds -/

/-- The standard additive character `e(t) = exp(2π i t)`. -/
def eChar (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma eChar_eq_exp_mul_I (t : ℝ) :
    eChar t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold eChar
  push_cast
  ring_nf

@[simp]
lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  rw [eChar_eq_exp_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

lemma eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  unfold eChar
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma eChar_sub (s t : ℝ) : eChar (s - t) = eChar s * eChar (-t) := by
  simpa [sub_eq_add_neg] using eChar_add s (-t)

lemma eChar_neg (t : ℝ) : eChar (-t) = (starRingEnd ℂ) (eChar t) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eChar_nat_mul (n : ℕ) (y : ℝ) : eChar ((n : ℝ) * y) = (eChar y) ^ n := by
  induction n with
  | zero => simp [eChar_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, eChar_add, ih, pow_succ]

lemma eChar_int (m : ℤ) : eChar (m : ℝ) = 1 := by
  unfold eChar
  push_cast
  have h : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma four_mul_distInt_le_norm_eChar_sub_one (y : ℝ) : 4 * distInt y ≤ ‖eChar y - 1‖ := by
  set m : ℤ := ⌊y + 1 / 2⌋
  set δ : ℝ := y - (m : ℝ)
  have hy : y = δ + (m : ℝ) := by simp [δ]
  have he : eChar y = eChar δ := by
    rw [hy, eChar_add, eChar_int, mul_one]
  rw [he]
  have hδ : |δ| = distInt y := rfl
  have hfac : eChar δ - 1 =
      Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) *
        ((2 : ℂ) * Complex.I * Real.sin (Real.pi * δ)) := by
    rw [eChar_eq_exp_mul_I, Complex.ofReal_sin]
    have h1 : (((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I) =
        2 * (((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1]
    set z : ℂ := ((Real.pi * δ : ℝ) : ℂ) * Complex.I
    have h2 : Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by
      rw [two_mul, Complex.exp_add]
    have h3 : Complex.exp z * Complex.exp (-z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      Complex.exp (2 * z) - 1
        = Complex.exp z * Complex.exp z - Complex.exp z * Complex.exp (-z) := by rw [h2, h3]
      _ = Complex.exp z * (Complex.exp z - Complex.exp (-z)) := by ring
      _ = Complex.exp z * ((2 : ℂ) * Complex.I * Complex.sin ((Real.pi * δ : ℝ) : ℂ)) := by
            congr 1
            simp only [Complex.sin, z]
            have hz1 : -((Real.pi * δ : ℝ) : ℂ) * Complex.I =
                -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by ring
            rw [hz1]
            field_simp [Complex.I_ne_zero]
            rw [Complex.I_sq]
            ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpiδ : |Real.pi * δ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, hδ]
    have := distInt_le_half y
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hpiδ
  rw [abs_mul, abs_of_pos Real.pi_pos, hδ] at hsin
  have h4 : 2 * (2 / Real.pi * (Real.pi * distInt y)) = 4 * distInt y := by
    field_simp [Real.pi_ne_zero]
    ring
  linarith

lemma norm_sum_range_eChar_le {y : ℝ} (hy : 0 < distInt y) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, eChar ((n : ℝ) * y)‖ ≤ (distInt y)⁻¹ := by
  have hne : eChar y - 1 ≠ 0 := by
    intro h0
    have h4 := four_mul_distInt_le_norm_eChar_sub_one y
    rw [h0, norm_zero] at h4
    linarith
  simp_rw [eChar_nat_mul]
  rw [geom_sum_eq (sub_ne_zero.mp hne), norm_div]
  have hnum : ‖eChar y ^ N - 1‖ ≤ 2 := by
    calc ‖eChar y ^ N - 1‖ ≤ ‖eChar y ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖eChar y‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_eChar, one_pow]; norm_num
  have hden : 4 * distInt y ≤ ‖eChar y - 1‖ := four_mul_distInt_le_norm_eChar_sub_one y
  calc ‖eChar y ^ N - 1‖ / ‖eChar y - 1‖
    _ ≤ 2 / (4 * distInt y) := div_le_div₀ (by norm_num) hnum (by positivity) hden
    _ = (1 / 2) * (distInt y)⁻¹ := by field_simp; ring
    _ ≤ 1 * (distInt y)⁻¹ := by gcongr; norm_num
    _ = (distInt y)⁻¹ := one_mul _

lemma norm_sum_Ico_eChar_le {y : ℝ} (hy : 0 < distInt y) (a b : ℕ) :
    ‖∑ n ∈ Finset.Ico a b, eChar ((n : ℝ) * y)‖ ≤ (distInt y)⁻¹ := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty (not_lt.mpr hba), Finset.sum_empty, norm_zero]
    positivity
  · have hrew : ∑ n ∈ Finset.Ico a b, eChar ((n : ℝ) * y) =
        eChar ((a : ℝ) * y) * ∑ k ∈ Finset.range (b - a), eChar ((k : ℝ) * y) := by
      rw [Finset.mul_sum, Finset.range_eq_Ico]
      refine Finset.sum_bij (fun n _ ↦ n - a) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨a + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hna : (n : ℝ) * y = (a : ℝ) * y + ((n - a : ℕ) : ℝ) * y := by
          rw [Nat.cast_sub hn.1]; ring
        rw [hna, eChar_add]
    rw [hrew, norm_mul, norm_eChar, one_mul]
    exact norm_sum_range_eChar_le hy (b - a)

lemma norm_sum_Ioc_eChar_le {y : ℝ} (hy : 0 < distInt y) (a b : ℕ) :
    ‖∑ n ∈ Finset.Ioc a b, eChar ((n : ℝ) * y)‖ ≤ (distInt y)⁻¹ := by
  have heq : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext n; simp [Finset.mem_Ioc, Finset.mem_Ico]
  rw [heq]
  exact norm_sum_Ico_eChar_le hy (a + 1) (b + 1)

lemma norm_sum_Icc_eChar_le {y : ℝ} (hy : 0 < distInt y) (a b : ℕ) :
    ‖∑ n ∈ Finset.Icc a b, eChar ((n : ℝ) * y)‖ ≤ (distInt y)⁻¹ := by
  have heq : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext n; simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [heq]
  exact norm_sum_Ico_eChar_le hy a (b + 1)

private lemma telescoping_weight (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    w n = w 1 + ∑ r ∈ Finset.Icc 2 n, (w r - w (r - 1)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | hk1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · have hk : 1 ≤ k := Nat.le_of_lt_succ hk1
      have hins : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext r; simp [Finset.mem_Icc]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp [Finset.mem_Icc]
      rw [hins, Finset.sum_insert hnotmem]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      linarith [ih hk]

/-- Summation by parts bound for `∑_{n=1}^L (log n) e(n y)`. -/
lemma norm_sum_Icc_log_mul_eChar_le {y : ℝ} (hy : 0 < distInt y) (L : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 L, (Real.log (n : ℝ) : ℂ) * eChar ((n : ℝ) * y)‖ ≤
      Real.log (L : ℝ) * (distInt y)⁻¹ := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
  let w : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hw1 : w 1 = 0 := by simp [w]
  have hrew : ∑ n ∈ Finset.Icc 1 L, (w n : ℂ) * eChar ((n : ℝ) * y) =
      ∑ r ∈ Finset.Icc 2 L, ((w r - w (r - 1) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc r L, eChar ((n : ℝ) * y) := by
    have hstep : ∀ n ∈ Finset.Icc 1 L,
        (w n : ℂ) * eChar ((n : ℝ) * y) =
          ∑ r ∈ Finset.Icc 2 n, ((w r - w (r - 1) : ℝ) : ℂ) * eChar ((n : ℝ) * y) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hwn := telescoping_weight w hn.1
      rw [hw1, zero_add] at hwn
      rw [hwn, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : (n : ℕ) × ℕ) _ ↦ (⟨p.2, p.1⟩ : (r : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
    · intro _ _; rfl
  change ‖∑ n ∈ Finset.Icc 1 L, (w n : ℂ) * eChar ((n : ℝ) * y)‖ ≤ w L * (distInt y)⁻¹
  rw [hrew]
  calc ‖∑ r ∈ Finset.Icc 2 L, ((w r - w (r - 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc r L, eChar ((n : ℝ) * y)‖
    _ ≤ ∑ r ∈ Finset.Icc 2 L, ‖((w r - w (r - 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc r L, eChar ((n : ℝ) * y)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 2 L, (w r - w (r - 1)) * (distInt y)⁻¹ := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        have hdiff : 0 ≤ w r - w (r - 1) := by
          dsimp [w]
          apply sub_nonneg.mpr
          apply Real.log_le_log
          · exact_mod_cast (show 0 < r - 1 by omega)
          · exact_mod_cast (show r - 1 ≤ r by omega)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (norm_sum_Icc_eChar_le hy r L) hdiff
    _ = (∑ r ∈ Finset.Icc 2 L, (w r - w (r - 1))) * (distInt y)⁻¹ := (Finset.sum_mul ..).symm
    _ = w L * (distInt y)⁻¹ := by
        have hwL := telescoping_weight w hL
        rw [hw1, zero_add] at hwL
        rw [← hwL]

/-! ### Quadratic Diophantine spacing bound -/

/-- A real number `β` satisfies a uniform quadratic Diophantine lower bound if
`distInt (q * β) ≥ c / q` for some `c > 0` and all integers `q ≥ 1`. -/
def HasQuadraticDiophantine (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c / (q : ℝ) ≤ distInt ((q : ℝ) * β)

private lemma sum_inv_fract_le_of_diophantine {γ c : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 1 / 4)
    (hγ : ∀ q : ℕ, 1 ≤ q → c / (q : ℝ) ≤ distInt ((q : ℝ) * γ))
    {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (Int.fract ((q : ℝ) * γ))⁻¹ ≤
      ((1 - Real.log c) / c) * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set δ : ℝ := c / (Q : ℝ)
  have hδpos : 0 < δ := div_pos hc0 hQpos
  have hδle : δ ≤ 1 / 4 := by
    calc c / (Q : ℝ) ≤ c / 1 := div_le_div_of_nonneg_left hc0.le zero_lt_one (by exact_mod_cast hQ)
      _ = c := div_one c
      _ ≤ 1 / 4 := hc4
  set M : ℕ := ⌊1 / δ⌋₊
  have h1δ : ((4 : ℕ) : ℝ) ≤ 1 / δ := by
    push_cast
    rw [le_div_iff₀ hδpos]
    linarith
  have hM1 : 1 ≤ M := by
    have h4M : 4 ≤ M := Nat.le_floor h1δ
    omega
  have hMle : (M : ℝ) ≤ (Q : ℝ) / c := by
    calc (M : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
      _ = (Q : ℝ) / c := by simp [δ]
  let idx : ℕ → ℕ := fun q ↦ ⌊Int.fract ((q : ℝ) * γ) / δ⌋₊
  have hidx_mem : ∀ q ∈ Finset.Icc 1 Q, idx q ∈ Finset.Icc 1 M := by
    intro q hq
    rw [Finset.mem_Icc] at hq ⊢
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
    have hfract_ge : δ ≤ Int.fract ((q : ℝ) * γ) := by
      calc δ = c / (Q : ℝ) := rfl
        _ ≤ c / (q : ℝ) := div_le_div_of_nonneg_left hc0.le hqpos (by exact_mod_cast hq.2)
        _ ≤ distInt ((q : ℝ) * γ) := hγ q hq.1
        _ ≤ Int.fract ((q : ℝ) * γ) := distInt_le_fract _
    constructor
    · rw [Nat.one_le_floor_iff, one_le_div hδpos]
      exact hfract_ge
    · apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hδpos.le
  have hidx_le : ∀ q ∈ Finset.Icc 1 Q,
      (Int.fract ((q : ℝ) * γ))⁻¹ ≤ δ⁻¹ * ((idx q : ℝ))⁻¹ := by
    intro q hq
    have hmem := Finset.mem_Icc.mp (hidx_mem q hq)
    have hidx_pos : (0 : ℝ) < (idx q : ℝ) := by exact_mod_cast hmem.1
    have hfl : (idx q : ℝ) ≤ Int.fract ((q : ℝ) * γ) / δ :=
      Nat.floor_le (div_nonneg (Int.fract_nonneg _) hδpos.le)
    have hmul : δ * (idx q : ℝ) ≤ Int.fract ((q : ℝ) * γ) := by
      rwa [le_div_iff₀' hδpos] at hfl
    have hrew : δ⁻¹ * ((idx q : ℝ))⁻¹ = (δ * (idx q : ℝ))⁻¹ := (mul_inv δ (idx q : ℝ)).symm
    rw [hrew]
    exact inv_anti₀ (mul_pos hδpos hidx_pos) hmul
  have hidx_inj : Set.InjOn idx (Finset.Icc 1 Q : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
    by_contra hne
    have hlt_or : q₁ < q₂ ∨ q₂ < q₁ := Nat.lt_or_gt_of_ne hne
    have hcontra : ∀ a b : ℕ, 1 ≤ a → b ≤ Q → a < b → idx a = idx b → False := by
      intro a b ha1 hbQ hab hij
      set u₁ : ℝ := Int.fract ((a : ℝ) * γ) / δ
      set u₂ : ℝ := Int.fract ((b : ℝ) * γ) / δ
      have hu₁0 : 0 ≤ u₁ := div_nonneg (Int.fract_nonneg _) hδpos.le
      have hu₂0 : 0 ≤ u₂ := div_nonneg (Int.fract_nonneg _) hδpos.le
      have h1 : (idx a : ℝ) ≤ u₁ := Nat.floor_le hu₁0
      have h2 : u₁ < (idx a : ℝ) + 1 := Nat.lt_floor_add_one u₁
      have h3 : (idx a : ℝ) ≤ u₂ := hij ▸ Nat.floor_le hu₂0
      have h4 : u₂ < (idx a : ℝ) + 1 := hij ▸ Nat.lt_floor_add_one u₂
      have habs_u : |u₂ - u₁| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have habs_f : |Int.fract ((b : ℝ) * γ) - Int.fract ((a : ℝ) * γ)| < δ := by
        have hdiv : |Int.fract ((b : ℝ) * γ) - Int.fract ((a : ℝ) * γ)| / δ = |u₂ - u₁| := by
          rw [← abs_of_pos hδpos, ← abs_div, sub_div]
        have hlt1 : |Int.fract ((b : ℝ) * γ) - Int.fract ((a : ℝ) * γ)| / δ < 1 := by
          rwa [hdiv]
        exact (div_lt_one hδpos).mp hlt1
      have hba1 : 1 ≤ b - a := by omega
      have hbaQ : b - a ≤ Q := by omega
      have hsub : (b : ℝ) * γ - (a : ℝ) * γ = ((b - a : ℕ) : ℝ) * γ := by
        rw [Nat.cast_sub hab.le]; ring
      have hlow : δ ≤ |Int.fract ((b : ℝ) * γ) - Int.fract ((a : ℝ) * γ)| := by
        calc δ = c / (Q : ℝ) := rfl
          _ ≤ c / ((b - a : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left hc0.le (by exact_mod_cast hba1) (by exact_mod_cast hbaQ)
          _ ≤ distInt (((b - a : ℕ) : ℝ) * γ) := hγ (b - a) hba1
          _ = distInt ((b : ℝ) * γ - (a : ℝ) * γ) := by rw [hsub]
          _ ≤ |Int.fract ((b : ℝ) * γ) - Int.fract ((a : ℝ) * γ)| :=
              distInt_le_abs_fract_sub _ _
      linarith
    rcases hlt_or with h12 | h21
    · exact hcontra q₁ q₂ hq₁.1 hq₂.2 h12 heq
    · exact hcontra q₂ q₁ hq₂.1 hq₁.2 h21 heq.symm
  calc ∑ q ∈ Finset.Icc 1 Q, (Int.fract ((q : ℝ) * γ))⁻¹
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, δ⁻¹ * ((idx q : ℝ))⁻¹ := Finset.sum_le_sum hidx_le
    _ = δ⁻¹ * ∑ q ∈ Finset.Icc 1 Q, ((idx q : ℝ))⁻¹ := (Finset.mul_sum ..).symm
    _ = δ⁻¹ * ∑ j ∈ (Finset.Icc 1 Q).image idx, (j : ℝ)⁻¹ := by
        rw [Finset.sum_image hidx_inj]
    _ ≤ δ⁻¹ * ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
          exact hidx_mem q hq
        · intro j _ _; positivity
    _ = δ⁻¹ * (harmonic M : ℝ) := by
        congr 1
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ δ⁻¹ * (1 + Real.log (M : ℝ)) := by
        gcongr
        exact harmonic_le_one_add_log M
    _ ≤ δ⁻¹ * ((1 - Real.log c) * (1 + Real.log (Q : ℝ))) := by
        gcongr
        have hlogM : Real.log (M : ℝ) ≤ Real.log (Q : ℝ) - Real.log c := by
          calc Real.log (M : ℝ) ≤ Real.log ((Q : ℝ) / c) :=
                Real.log_le_log (by exact_mod_cast hM1) hMle
            _ = Real.log (Q : ℝ) - Real.log c := Real.log_div hQpos.ne' hc0.ne'
        have hlogc : Real.log c < 0 := Real.log_neg hc0 (by linarith)
        have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
        nlinarith
    _ = ((1 - Real.log c) / c) * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
        have hδinv : δ⁻¹ = (Q : ℝ) / c := by simp [δ]
        rw [hδinv]
        ring

/-- For any `β` satisfying `HasQuadraticDiophantine`, the reciprocal sum of `distInt (q * β)`
for `1 ≤ q ≤ Q` grows at most as `C * Q * (1 + log Q)`. -/
theorem HasQuadraticDiophantine.sum_inv_distInt_le {β : ℝ} (hβ : HasQuadraticDiophantine β) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∑ q ∈ Finset.Icc 1 Q, (distInt ((q : ℝ) * β))⁻¹ ≤
        C * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
  rcases hβ with ⟨c₀, hc₀, hdist₀⟩
  set c : ℝ := min c₀ (1 / 4)
  have hcpos : 0 < c := lt_min hc₀ (by norm_num)
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  have hdist : ∀ q : ℕ, 1 ≤ q → c / (q : ℝ) ≤ distInt ((q : ℝ) * β) := by
    intro q hq
    calc c / (q : ℝ) ≤ c₀ / (q : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg q)
      _ ≤ distInt ((q : ℝ) * β) := hdist₀ q hq
  have hdist_neg : ∀ q : ℕ, 1 ≤ q → c / (q : ℝ) ≤ distInt ((q : ℝ) * (-β)) := by
    intro q hq
    rw [mul_neg, distInt_neg]
    exact hdist q hq
  have hlogc : Real.log c < 0 := Real.log_neg hcpos (by linarith)
  have h1log : 0 < 1 - Real.log c := by linarith
  refine ⟨2 * ((1 - Real.log c) / c), by positivity, fun Q hQ ↦ ?_⟩
  have h1 := sum_inv_fract_le_of_diophantine hcpos hc4 hdist hQ
  have h2 := sum_inv_fract_le_of_diophantine hcpos hc4 hdist_neg hQ
  calc ∑ q ∈ Finset.Icc 1 Q, (distInt ((q : ℝ) * β))⁻¹
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
          ((Int.fract ((q : ℝ) * β))⁻¹ + (Int.fract (-((q : ℝ) * β)))⁻¹) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq1 := (Finset.mem_Icc.mp hq).1
        have hpos : 0 < distInt ((q : ℝ) * β) :=
          lt_of_lt_of_le (div_pos hcpos (by exact_mod_cast hq1)) (hdist q hq1)
        exact inv_distInt_le_inv_fract_add_inv_fract_neg hpos
    _ = (∑ q ∈ Finset.Icc 1 Q, (Int.fract ((q : ℝ) * β))⁻¹) +
          ∑ q ∈ Finset.Icc 1 Q, (Int.fract ((q : ℝ) * (-β)))⁻¹ := by
        rw [Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun q _ ↦ by rw [mul_neg]
    _ ≤ ((1 - Real.log c) / c) * (Q : ℝ) * (1 + Real.log (Q : ℝ)) +
          ((1 - Real.log c) / c) * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := add_le_add h1 h2
    _ = 2 * ((1 - Real.log c) / c) * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by ring

/-! ### Golden ratio Diophantine bounds -/

lemma distInt_int_mul_goldenRatio {m : ℤ} (hm : m ≠ 0) :
    (1 : ℝ) / (16 * |(m : ℝ)|) ≤ distInt ((m : ℝ) * φ) := by
  set a : ℤ := ⌊(m : ℝ) * φ + 1 / 2⌋
  set D : ℤ := (m - 2 * a) ^ 2 - 5 * m ^ 2
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hsq : ((m : ℝ) - 2 * (a : ℝ)) ^ 2 = 5 * (m : ℝ) ^ 2 := by
      have hDR : (D : ℝ) = 0 := by exact_mod_cast hD0
      have hDR' : ((m : ℝ) - 2 * (a : ℝ)) ^ 2 - 5 * (m : ℝ) ^ 2 = 0 := by
        simpa [D] using hDR
      linarith
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    set r : ℚ := ((m - 2 * a : ℤ) : ℚ) / (m : ℚ)
    have hrR : (r : ℝ) = ((m : ℝ) - 2 * (a : ℝ)) / (m : ℝ) := by
      simp [r]
    have hrat_sq : (r : ℝ) ^ 2 = (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), hrR, div_pow, hsq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hmR)]
    have hirr : Irrational (Real.sqrt 5) :=
      Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrat_sq with heq | heq
    · exact hirr.ne_rat r heq.symm
    · have heq' : ((-r : ℚ) : ℝ) = Real.sqrt 5 := by
        push_cast; linarith
      exact hirr.ne_rat (-r) heq'.symm
  have hD1 : (1 : ℝ) ≤ |(D : ℝ)| := by
    have : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
    exact_mod_cast this
  have hD_fac : (D : ℝ) =
      2 * ((m : ℝ) * φ - (a : ℝ)) *
        (2 * ((m : ℝ) * φ - (a : ℝ)) - 2 * (m : ℝ) * Real.sqrt 5) := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [D, Real.goldenRatio]
    push_cast
    nlinarith [h5]
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    exact_mod_cast this
  have hsqrt5 : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hconj_le :
      |2 * ((m : ℝ) * φ - (a : ℝ)) - 2 * (m : ℝ) * Real.sqrt 5| ≤ 8 * |(m : ℝ)| := by
    have habs1 : |2 * ((m : ℝ) * φ - (a : ℝ))| = 2 * distInt ((m : ℝ) * φ) := by
      rw [abs_mul, abs_of_pos two_pos]
      rfl
    have habs2 : |2 * (m : ℝ) * Real.sqrt 5| = 2 * |(m : ℝ)| * Real.sqrt 5 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg 5)]
    calc |2 * ((m : ℝ) * φ - (a : ℝ)) - 2 * (m : ℝ) * Real.sqrt 5|
      _ ≤ |2 * ((m : ℝ) * φ - (a : ℝ))| + |2 * (m : ℝ) * Real.sqrt 5| := abs_sub _ _
      _ = 2 * distInt ((m : ℝ) * φ) + 2 * |(m : ℝ)| * Real.sqrt 5 := by rw [habs1, habs2]
      _ ≤ 2 * (1 / 2) + 2 * |(m : ℝ)| * 3 := by
          have hd := distInt_le_half ((m : ℝ) * φ)
          nlinarith [abs_nonneg (m : ℝ)]
      _ ≤ 8 * |(m : ℝ)| := by linarith
  have hprod : (1 : ℝ) ≤ 16 * |(m : ℝ)| * distInt ((m : ℝ) * φ) := by
    calc (1 : ℝ) ≤ |(D : ℝ)| := hD1
      _ = 2 * distInt ((m : ℝ) * φ) *
            |2 * ((m : ℝ) * φ - (a : ℝ)) - 2 * (m : ℝ) * Real.sqrt 5| := by
          rw [hD_fac, abs_mul, abs_mul, abs_of_pos two_pos]
          rfl
      _ ≤ 2 * distInt ((m : ℝ) * φ) * (8 * |(m : ℝ)|) := by
          gcongr
          exact mul_nonneg zero_le_two (distInt_nonneg _)
      _ = 16 * |(m : ℝ)| * distInt ((m : ℝ) * φ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem hasQuadraticDiophantine_div_goldenRatio {k : ℤ} (hk : k ≠ 0) :
    HasQuadraticDiophantine ((k : ℝ) / φ) := by
  have hk_abs : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  refine ⟨1 / (16 * |(k : ℝ)|), by positivity, fun q hq ↦ ?_⟩
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hqk : (q : ℤ) * k ≠ 0 := mul_ne_zero hq0 hk
  have hphi_inv : φ⁻¹ = φ - 1 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [Real.goldenRatio_sq]
  have hrew : (q : ℝ) * ((k : ℝ) / φ) =
      (((q : ℤ) * k : ℤ) : ℝ) * φ - (((q : ℤ) * k : ℤ) : ℝ) := by
    rw [div_eq_mul_inv, hphi_inv]
    push_cast
    ring
  rw [hrew, distInt_sub_int]
  have hlow := distInt_int_mul_goldenRatio hqk
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_nonneg (Nat.cast_nonneg q)
  have hqk_abs : |(((q : ℤ) * k : ℤ) : ℝ)| = (q : ℝ) * |(k : ℝ)| := by
    push_cast
    rw [abs_mul, hq_abs]
  calc (1 / (16 * |(k : ℝ)|)) / (q : ℝ)
    _ = 1 / (16 * |(((q : ℤ) * k : ℤ) : ℝ)|) := by
        rw [hqk_abs]
        field_simp
    _ ≤ distInt ((((q : ℤ) * k : ℤ) : ℝ) * φ) := hlow

theorem hasQuadraticDiophantine_div_goldenRatio_sq {k : ℤ} (hk : k ≠ 0) :
    HasQuadraticDiophantine ((k : ℝ) / φ ^ 2) := by
  have hk_abs : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  refine ⟨1 / (16 * |(k : ℝ)|), by positivity, fun q hq ↦ ?_⟩
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hqk : (q : ℤ) * k ≠ 0 := mul_ne_zero hq0 hk
  have hphi2_inv : (φ ^ 2)⁻¹ = 2 - φ := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [Real.goldenRatio_sq]
  have hrew : (q : ℝ) * ((k : ℝ) / φ ^ 2) =
      -((((q : ℤ) * k : ℤ) : ℝ) * φ - (((2 * (q : ℤ) * k : ℤ) : ℝ))) := by
    rw [div_eq_mul_inv, hphi2_inv]
    push_cast
    ring
  rw [hrew, distInt_neg, distInt_sub_int]
  have hlow := distInt_int_mul_goldenRatio hqk
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_nonneg (Nat.cast_nonneg q)
  have hqk_abs : |(((q : ℤ) * k : ℤ) : ℝ)| = (q : ℝ) * |(k : ℝ)| := by
    push_cast
    rw [abs_mul, hq_abs]
  calc (1 / (16 * |(k : ℝ)|)) / (q : ℝ)
    _ = 1 / (16 * |(((q : ℤ) * k : ℤ) : ℝ)|) := by
        rw [hqk_abs]
        field_simp
    _ ≤ distInt ((((q : ℤ) * k : ℤ) : ℝ) * φ) := hlow

end TLMC.P00000000134
