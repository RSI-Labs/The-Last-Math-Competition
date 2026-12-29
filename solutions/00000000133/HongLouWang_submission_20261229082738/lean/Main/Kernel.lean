import Mathlib

namespace TLMC.P00000000133
open Finset
open scoped ComplexConjugate

namespace KernelProof

noncomputable def D (J : ℕ) (x : ℂ) := ∑ i ∈ range J, x ^ i

variable {T : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} {z : ℕ → ℂ} {E : ℝ}

private lemma unit_cancel {x : ℂ} (hx : ‖x‖ = 1) {i j : ℕ} (h : j ≤ i) :
    x ^ i * conj (x ^ j) = x ^ (i - j) := by
  calc
    _ = x ^ (i - j) * (x ^ j * conj (x ^ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    _ = _ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hx]
      simp

private lemma entry (hz : ∀ n ∈ s, ‖z n‖ = 1) (hE : 0 ≤ E)
    (he : ∀ h : ℕ, 0 < h → h ≤ T → ‖∑ n ∈ s, (w n : ℂ) * z n ^ h‖ ≤ E)
    {i j : ℕ} (hi : i < T) (hj : j < T) :
    |(∑ n ∈ s, w n * (z n ^ i * conj (z n ^ j)).re) -
      (if i = j then ∑ n ∈ s, w n else 0)| ≤ E := by
  have bound (k : ℕ) (hk : 0 < k) (hkt : k ≤ T) :
      |∑ n ∈ s, w n * (z n ^ k).re| ≤ E := by
    simpa [Complex.re_sum, Complex.mul_re] using
      (Complex.abs_re_le_norm _).trans (he k hk hkt)
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne, sub_zero]
    refine le_trans (le_of_eq ?_) (bound (j - i) (by omega) (by omega))
    congr 1
    refine sum_congr rfl fun n hn ↦ ?_
    rw [← unit_cancel (hz n hn) h.le, ← Complex.conj_re (z n ^ i * _), map_mul,
      starRingEnd_self_apply, mul_comm (conj _)]
  · rw [ite_eq_left rfl]
    have hd : (∑ n ∈ s, w n * (z n ^ i * conj (z n ^ i)).re) = ∑ n ∈ s, w n := by
      exact sum_congr rfl fun n hn ↦ by
        rw [unit_cancel (hz n hn) (le_refl i)]
        simp
    simpa only [hd, sub_self, abs_zero] using hE
  · rw [ite_eq_right h.ne', sub_zero]
    refine le_trans (le_of_eq ?_) (bound (i - j) (by omega) (by omega))
    congr 1
    exact sum_congr rfl fun n hn ↦ by rw [unit_cancel (hz n hn) h.le]

private lemma row (hz : ∀ n ∈ s, ‖z n‖ = 1) (hE : 0 ≤ E)
    (he : ∀ h : ℕ, 0 < h → h ≤ T → ‖∑ n ∈ s, (w n : ℂ) * z n ^ h‖ ≤ E)
    (hsmall : T * E ≤ (∑ n ∈ s, w n) / 2) {i J : ℕ} (hi : i < J) (hJ : J ≤ T) :
    |(∑ n ∈ s, w n * (z n ^ i * conj (D J (z n))).re) - ∑ n ∈ s, w n| ≤
      (∑ n ∈ s, w n) / 2 := by
  have diag : (∑ j ∈ range J, if i = j then ∑ n ∈ s, w n else 0) = ∑ n ∈ s, w n := by
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr hi)]
  simp only [D, map_sum, mul_sum, Complex.re_sum]
  rw [sum_comm, ← diag, ← sum_sub_distrib, diag]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range J, E := sum_le_sum fun j hj ↦
      entry hz hE he (hi.trans_le hJ) ((mem_range.mp hj).trans_le hJ)
    _ = J * E := by simp
    _ ≤ T * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hE
    _ ≤ _ := hsmall

section
variable {H : ℕ}
variable (hrow : ∀ {i J : ℕ}, i < J → J ≤ T →
    |(∑ n ∈ s, w n * (z n ^ i * conj (D J (z n))).re) - ∑ n ∈ s, w n| ≤
      (∑ n ∈ s, w n) / 2)
include hrow

private lemma second (hH : H ≤ T) :
    (∑ n ∈ s, w n * ‖D H (z n)‖ ^ 2) ≤ (H : ℝ) * (2 * ∑ n ∈ s, w n) := by
  have expand (x : ℂ) : ‖D H x‖ ^ 2 = ∑ i ∈ range H, (x ^ i * conj (D H x)).re := by
    rw [← Complex.re_sum, ← sum_mul]
    change ‖D H x‖ ^ 2 = (D H x * conj (D H x)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [expand, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range H, (2 * ∑ n ∈ s, w n) := by
      refine sum_le_sum fun i hi ↦ ?_
      have h := abs_le.mp (hrow (mem_range.mp hi) hH)
      linarith only [h.1, h.2]
    _ = _ := by simp [← mul_sum]

private lemma mixed (hH : H + H ≤ T) :
    (H : ℝ) ^ 2 * ((∑ n ∈ s, w n) / 2) ≤
      ∑ n ∈ s, w n * ((D H (z n)) ^ 2 * conj (D T (z n))).re := by
  have expand (x : ℂ) : ((D H x) ^ 2 * conj (D T x)).re =
      ∑ i ∈ range H, ∑ j ∈ range H, (x ^ (i + j) * conj (D T x)).re := by
    rw [sq, D, sum_mul_sum]
    simp only [sum_mul, Complex.re_sum, pow_add]
  simp only [expand, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ range H, ∑ _ ∈ range H, (∑ n ∈ s, w n) / 2 := by simp [sq, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [sum_comm (s := s)]
      refine sum_le_sum fun j hj ↦ ?_
      have hij : i + j < T := (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj)).trans_le hH
      linarith only [(abs_le.mp (hrow hij (le_refl T))).1]

end
private lemma trivial_bound (J : ℕ) {x : ℂ} (hx : ‖x‖ = 1) : ‖D J x‖ ≤ J := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hx]

private lemma off_arc (ht : 0 < (T : ℝ)) {x : ℂ} (hx : ‖x‖ = 1)
    (hoff : 100 / (T : ℝ) ≤ ‖x - 1‖) : ‖D T x‖ ≤ (T : ℝ) / 50 := by
  have h : ‖D T x‖ * (100 / (T : ℝ)) ≤ 2 := by
    calc
      _ ≤ ‖D T x‖ * ‖x - 1‖ := mul_le_mul_of_nonneg_left hoff (norm_nonneg _)
      _ = ‖x ^ T - 1‖ := by rw [← norm_mul, D, geom_sum_mul]
      _ ≤ ‖x ^ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hx, one_pow, norm_one]; norm_num
  rw [← mul_div_assoc, div_le_iff₀ ht] at h
  linarith only [h]

private lemma pointwise (ht : 0 < (T : ℝ)) (H : ℕ) {x : ℂ} (hx : ‖x‖ = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    a * ((D H x) ^ 2 * conj (D T x)).re ≤
      (T : ℝ) / 50 * (a * ‖D H x‖ ^ 2) +
      (H : ℝ) ^ 2 * T * (if ‖x - 1‖ < 100 / (T : ℝ) then a else 0) := by
  refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ha).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_conj]
  split_ifs with h
  · have hprod := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (trivial_bound H hx) 2)
      (trivial_bound T hx) (norm_nonneg _) (by positivity)
    rw [mul_comm a]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hprod ha)
  · rw [mul_zero, add_zero, mul_comm ((T : ℝ) / 50), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (off_arc ht hx (le_of_not_gt h)) (sq_nonneg _)) ha

private lemma combine {t h W A : ℝ} (ht : 0 < t) (hh : 0 < h) (ht3 : t ≤ 3 * h)
    (hm : t ^ 200 / 4 ≤ W)
    (hmom : h ^ 2 * (W / 2) ≤ t / 50 * (h * (2 * W)) + h ^ 2 * t * A) :
    t ^ 199 / 10000 ≤ A := by
  have hw : 0 ≤ W := le_trans (by positivity) hm
  have hmass : W / 4 ≤ t * A := by
    apply le_of_mul_le_mul_left _ (pow_pos hh 2)
    linarith only [hmom, mul_le_mul_of_nonneg_right ht3 (mul_nonneg hh.le hw),
      mul_nonneg (sq_nonneg h) hw]
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_div_assoc, ← pow_succ']
  have hpos : 0 ≤ t ^ 200 := (pow_pos ht _).le
  generalize t ^ 200 = b at hm hpos ⊢
  linarith only [hmass, hm, hpos]

end KernelProof

open KernelProof in
/-- Small Fourier coefficients through frequency `T` force weight near `1`. -/
theorem kernel (T : ℕ) (ht : 1000 ≤ T) (s : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℂ)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hz : ∀ n ∈ s, ‖z n‖ = 1)
    (hm : (T : ℝ) ^ 200 / 4 ≤ ∑ n ∈ s, w n)
    (he : ∀ h : ℕ, 0 < h → h ≤ T → ‖∑ n ∈ s, (w n : ℂ) * z n ^ h‖ ≤ (T : ℝ) ^ 196) :
    (T : ℝ) ^ 199 / 10000 ≤
      ∑ n ∈ s, if ‖z n - 1‖ < 100 / (T : ℝ) then w n else 0 := by
  let H := T / 2
  have ht' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hh : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have ht3 : (T : ℝ) ≤ 3 * H := by exact_mod_cast (show T ≤ 3 * H by omega)
  have hsmall : (T : ℝ) * (T : ℝ) ^ 196 ≤ (∑ n ∈ s, w n) / 2 := by
    have hcube : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
      have ht2 : (2 : ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by omega)
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) ht2 3
    have hp := mul_le_mul_of_nonneg_right hcube (pow_nonneg (le_of_lt ht') 197)
    rw [← pow_add] at hp
    rw [← pow_succ']
    change 8 * (T : ℝ) ^ 197 ≤ (T : ℝ) ^ 200 at hp
    generalize (T : ℝ) ^ 200 = b at hp hm
    generalize (T : ℝ) ^ 197 = a at hp ⊢
    linarith only [hp, hm]
  have hrow := @row T s w z ((T : ℝ) ^ 196) hz (by positivity) he hsmall
  refine combine ht' hh ht3 hm ?_
  calc
    _ ≤ _ := mixed hrow (show H + H ≤ T by omega)
    _ ≤ ∑ n ∈ s, ((T : ℝ) / 50 * (w n * ‖D H (z n)‖ ^ 2) +
        (H : ℝ) ^ 2 * T * (if ‖z n - 1‖ < 100 / (T : ℝ) then w n else 0)) :=
      sum_le_sum fun n hn ↦ pointwise ht' H (hz n hn) (hw n hn)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (second hrow (show H ≤ T by omega))
        (by positivity)) _

end TLMC.P00000000133
