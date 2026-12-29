import Mathlib

namespace TLMC.P00000000133

open Finset Filter Real
open scoped goldenRatio

theorem scale_tendsto : Tendsto (fun k : ℕ ↦ ⌈φ ^ (k + 20)⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio).comp (tendsto_add_atTop_nat 20))

theorem scales (j : ℕ) (hj : j = 199 ∨ j = 200) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Finset ℕ,
      (∀ n ∈ s, n ≤ (⌈φ ^ (k + 20)⌉₊ : ℕ) ^ 200) →
      (∀ m : ℕ, ((s.filter fun n : ℕ ↦ (n : ℝ) ≤ φ ^ ((200 - j) * k + m)).card : ℝ) ≤
        φ ^ (m + 5)) →
      (↑⌈φ ^ (k + 20)⌉₊ : ℝ) ^ j ≤ (s.card : ℝ) *
        (100000 * Real.log ((↑⌈φ ^ (k + 20)⌉₊ : ℝ) ^ 200)) →
      ∃ u : Finset ℕ, u ⊆ s ∧ φ ^ (j * k) ≤ (u.card : ℝ) * (10000000000 * (k : ℝ)) ∧
        ∀ n ∈ u, φ ^ (200 * k) ≤ (n : ℝ) * (k : ℝ) ^ 2 ∧
          (n : ℝ) ≤ φ ^ (200 * k + 5000) := by
  filter_upwards [eventually_ge_atTop 10000000000,
    (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_goldenRatio).eventually
      (gt_mem_nhds zero_lt_one)] with k hk hpow s hupper hsparse hlarge
  have hφ := goldenRatio_pos
  have h1 := one_lt_goldenRatio.le
  have hkr : 10000000000 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := lt_of_lt_of_le (by norm_num) hkr
  have hkj : k ≤ j * k := Nat.le_mul_of_pos_left k (by omega)
  have hratio : 1 ≤ φ ^ (j * k) / (k : ℝ) ^ 2 :=
    (one_le_div (pow_pos hkpos 2)).mpr (((div_lt_one (pow_pos hφ k)).mp hpow).le.trans
      (pow_le_pow_right₀ h1 hkj))
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hratio one_lt_goldenRatio
  let p := fun n : ℕ ↦ (n : ℝ) ≤ φ ^ ((200 - j) * k + (m + 1))
  let u := s.filter fun n ↦ ¬ p n
  have hcard : ((s.filter p).card : ℝ) + (u.card : ℝ) = (s.card : ℝ) :=
    by exact_mod_cast card_filter_add_card_filter_not (s := s) p
  have hsmall : ((s.filter p).card : ℝ) * (80000000 * (k : ℝ)) ≤ φ ^ (j * k) :=
    calc
      _ ≤ φ ^ (m + 1 + 5) * (80000000 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsparse (m + 1)) (by positivity)
      _ = φ ^ m * (φ ^ 6 * (80000000 * (k : ℝ))) :=
        by rw [Nat.add_assoc, pow_add, mul_assoc]
      _ ≤ φ ^ m * (k : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hφ.le _)
        rw [← mul_assoc, sq]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hkr, pow_le_pow_left₀ hφ.le goldenRatio_lt_two.le 6]) hkpos.le
      _ ≤ _ := (le_div_iff₀ (pow_pos hkpos 2)).mp hm
  have ht : (↑⌈φ ^ (k + 20)⌉₊ : ℝ) ≤ φ ^ (k + 22) := by
    calc
      _ ≤ φ ^ (k + 20) + 1 := (Nat.ceil_lt_add_one (pow_nonneg hφ.le _)).le
      _ ≤ φ ^ (k + 20) * 2 := by linarith only [one_le_pow₀ h1 (n := k + 20)]
      _ ≤ φ ^ (k + 20) * φ ^ 2 := mul_le_mul_of_nonneg_left
        (by linarith only [goldenRatio_sq, h1]) (pow_nonneg hφ.le _)
      _ = _ := (pow_add φ (k + 20) 2).symm
  have hlog : Real.log ((↑⌈φ ^ (k + 20)⌉₊ : ℝ) ^ 200) ≤ 400 * (k : ℝ) := by
    have htpos := (pow_pos hφ (k + 20)).trans_le (Nat.le_ceil _)
    have hb := Real.log_le_log htpos ht
    rw [Real.log_pow] at hb ⊢
    push_cast at hb ⊢
    have hlogφ : log φ ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos hφ, goldenRatio_lt_two]
    linarith only [hkr, hb, mul_le_mul_of_nonneg_left hlogφ (show 0 ≤ (k : ℝ) + 22 by positivity)]
  refine ⟨u, filter_subset _ _, ?_, ?_⟩
  · have hs : φ ^ (j * k) ≤ (s.card : ℝ) * (40000000 * (k : ℝ)) := calc
      _ = (φ ^ k) ^ j := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (↑⌈φ ^ (k + 20)⌉₊ : ℝ) ^ j := pow_le_pow_left₀ (pow_nonneg hφ.le k)
        ((pow_le_pow_right₀ h1 (Nat.le_add_right k 20)).trans (Nat.le_ceil _)) j
      _ ≤ _ := hlarge.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity))
    rw [← hcard] at hs
    linarith only [hs, hsmall, pow_pos hφ (j * k)]
  · intro n hn
    obtain ⟨hns, hnp⟩ := mem_filter.mp hn
    constructor
    · have hsplit : 200 * k = (200 - j) * k + j * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      calc
        _ = φ ^ ((200 - j) * k) * φ ^ (j * k) := by rw [hsplit, pow_add]
        _ ≤ φ ^ ((200 - j) * k) * (φ ^ (m + 1) * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ((div_lt_iff₀ (pow_pos hkpos 2)).mp hm').le
            (pow_nonneg hφ.le _)
        _ = φ ^ ((200 - j) * k + (m + 1)) * (k : ℝ) ^ 2 := by rw [← mul_assoc, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge hnp) (sq_nonneg _)
    · calc
        _ ≤ (↑⌈φ ^ (k + 20)⌉₊ : ℝ) ^ 200 := by exact_mod_cast hupper n hns
        _ ≤ (φ ^ (k + 22)) ^ 200 := pow_le_pow_left₀ (by positivity) ht _
        _ = φ ^ ((k + 22) * 200) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

end TLMC.P00000000133
