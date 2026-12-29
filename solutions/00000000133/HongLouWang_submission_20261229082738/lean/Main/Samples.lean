import Main.Digits
import Main.Trailing
import Main.Minor
import Main.Kernel
import Main.Primes
import Main.Scale

open Finset Filter Real
open scoped ArithmeticFunction goldenRatio

namespace TLMC.P00000000133

private lemma arc_digits (k n : ℕ)
    (h : ‖wave (φ * n) - 1‖ < 100 / (↑⌈φ ^ (k + 20)⌉₊ : ℝ)) :
    ∀ i ∈ n.zeckendorf, k + 2 ≤ i := by
  obtain ⟨a, ha⟩ := wave_dist (φ * n)
  have hp := goldenRatio_pos
  have hφ : 25 ≤ φ^16 := by
    have h₁ : (3:ℝ)/2 ≤ φ := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
    exact le_trans (by norm_num : (25:ℝ) ≤ (3/2:ℝ)^16) (pow_le_pow_left₀ (by norm_num) h₁ _)
  have hT : 25 * φ^(k+4) ≤ (↑⌈φ ^ (k + 20)⌉₊ : ℝ) := calc
    _ ≤ φ^16 * φ^(k+4) := mul_le_mul_of_nonneg_right hφ (by positivity)
    _ = φ^(k+20) := by rw [← pow_add, show 16+(k+4) = k+20 by omega]
    _ ≤ _ := Nat.le_ceil _
  have ht : 0 < (↑⌈φ ^ (k + 20)⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hT
  refine trailing k n ⟨a, ?_⟩
  have h' := (lt_div_iff₀ ht).mp (ha.trans_lt h)
  rw [lt_div_iff₀ (by positivity)]
  linarith only [h', mul_le_mul_of_nonneg_left hT (abs_nonneg (φ * n - a))]

private lemma sparse (s : Finset ℕ) (k : ℕ)
    (hs : ∀ n ∈ s, ∀ i ∈ n.zeckendorf, k + 2 ≤ i) (m : ℕ) :
    ((s.filter fun n : ℕ ↦ (n : ℝ) ≤ φ ^ (k + m)).card : ℝ) ≤ φ ^ (m + 5) := by
  have hh := digits (s.filter fun n : ℕ ↦ (n : ℝ) ≤ φ ^ (k + m)) k (m + 4) φ
    one_lt_goldenRatio (fun n hn i hi ↦ ⟨hs n (mem_filter.mp hn).1 i hi, by
      have := digit_lt n (k + m) (mem_filter.mp hn).2 i hi
      omega⟩)
  simpa [goldenRatio_sq] using hh

/-- Two families of large primes, with respectively 199k and 200k free positions
up to a bounded number of extra digits. -/
theorem samples (j : ℕ) (hj : j = 199 ∨ j = 200) :
    ∀ᶠ k : ℕ in atTop, ∃ u : Finset ℕ,
      φ ^ (j * k) ≤ (u.card : ℝ) * (10000000000 * (k : ℝ)) ∧
      (∀ n ∈ u, n.Prime ∧ φ ^ (200 * k) ≤ (n : ℝ) * (k : ℝ) ^ 2 ∧
        (n : ℝ) ≤ φ ^ (200 * k + 5000)) ∧
      ∀ r : ℝ, 1 < r → ∑ n ∈ u, (r ^ 2 - r) ^ n.zeckendorf.length ≤ r ^ (j * k + 5005) := by
  classical
  filter_upwards [scales j hj, scale_tendsto.eventually minor,
    scale_tendsto.eventually (eventually_ge_atTop 1000000)] with k hscale hminor ht
  let T := ⌈φ^(k+20)⌉₊
  change 1000000 ≤ T at ht
  let P (n : ℕ) := j = 200 ∨ ‖wave (φ * n) - 1‖ < 100 / (T : ℝ)
  have hm := total_mass T ht
  have hmass : (T : ℝ)^j / 10000 ≤ ∑ n ∈ Ioc 0 (T^200), if P n then Λ n else 0 := by
    rcases hj with rfl | rfl
    · have hk := kernel T (by omega) (Ioc 0 (T^200)) (fun n ↦ Λ n)
        (fun n ↦ wave (φ * n)) (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        (fun _ _ ↦ wave_norm _) hm hminor
      simpa [P] using hk
    · simp only [P, true_or, ↓reduceIte]
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)).trans hm
  let s := (Ioc 0 (T^200)).filter fun n ↦ P n ∧ n.Prime
  have hc := prime_mass T ht j hj P hmass
  have hlow : ∀ n ∈ s, ∀ i ∈ n.zeckendorf, (200-j)*k + 2 ≤ i := by
    intro n hn i hi
    rcases (mem_filter.mp hn).2.1 with h | h
    · simp only [h, Nat.sub_self, zero_mul, zero_add]
      exact (List.pairwise_cons.mp (trail_pair n)).1 i (List.mem_reverse.mpr hi)
    · exact le_trans (Nat.add_le_add_right (by
        have := Nat.mul_le_mul_right k (show 200 - j ≤ 1 by omega)
        simpa using this) 2) (arc_digits k n h i hi)
  obtain ⟨u,hu,hcard,hsize⟩ := hscale s (fun n hn ↦ (mem_Ioc.mp (mem_filter.mp hn).1).2)
    (sparse s _ hlow) hc
  refine ⟨u,hcard,fun n hn ↦ ⟨(mem_filter.mp (hu hn)).2.2, hsize n hn⟩, ?_⟩
  intro r hr
  refine digits u ((200-j)*k) (j*k+5004) r hr (fun n hn i hi ↦ ⟨hlow n (hu hn) i hi, ?_⟩)
  have htop := digit_lt n _ (hsize n hn).2 i hi
  rw [← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (show j ≤ 200 by omega)]
  exact htop.trans_le (Nat.le_add_right _ 2)

end TLMC.P00000000133
