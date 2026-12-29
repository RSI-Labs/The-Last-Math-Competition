import Mathlib

namespace TLMC.P00000000133

open Finset
open scoped ArithmeticFunction

/-- The nonprime contribution is negligible even at the smaller mass scale. -/
private lemma prime_power_error {x : ℝ} (hx : 1000000 ≤ x) (j : ℕ) (hj : 199 ≤ j) :
    2 * Real.sqrt (x ^ 200) * Real.log (x ^ 200) ≤ x ^ j / 20000 := by
  have hx1 : 1 ≤ x := by linarith
  have hroot : Real.sqrt (x ^ 200) = x ^ 100 :=
    (congrArg Real.sqrt (pow_mul x 100 2)).trans (Real.sqrt_sq (by positivity))
  rw [hroot, Real.log_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 20000)]
  have hs : 8000000 ≤ x ^ 2 := (show (8000000 : ℝ) ≤ 1000000 ^ 2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hx 2)
  calc
    _ ≤ 2 * x ^ 100 * ((200 : ℕ) * x) * 20000 := by gcongr; exact Real.log_le_self (by positivity)
    _ = 8000000 * x ^ 101 := by ring
    _ ≤ x ^ 2 * x ^ 101 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = x ^ 103 := (pow_add x 2 101).symm
    _ ≤ x ^ j := pow_le_pow_right₀ hx1 (by omega)

/-- Bound the nonprime part by dropping the predicate, and each prime weight by `log N`. -/
private lemma filtered_mass_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ Ioc 0 N, if P n then Λ n else 0) ≤
      (((Ioc 0 N).filter fun n ↦ P n ∧ n.Prime).card : ℝ) * Real.log N +
        (Chebyshev.psi N - Chebyshev.theta N) := by
  rw [← sum_filter, ← sum_filter_add_sum_filter_not _ Nat.Prime, filter_filter,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (filter_subset _ _)) (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun n hn ↦ ?_
  obtain ⟨hn, _, hp⟩ := mem_filter.mp hn
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hn).2)

/-- A lower bound for selected von Mangoldt mass yields a lower bound for selected primes. -/
theorem prime_mass (T : ℕ) (ht : 1000000 ≤ T) (j : ℕ) (hj : j = 199 ∨ j = 200)
    (P : ℕ → Prop) [DecidablePred P]
    (hm : (T : ℝ)^j / 10000 ≤ ∑ n ∈ Ioc 0 (T^200), if P n then Λ n else 0) :
    (T : ℝ)^j ≤ (((Ioc 0 (T^200)).filter fun n ↦ P n ∧ n.Prime).card : ℝ) *
      (100000 * Real.log ((T : ℝ)^200)) := by
  have hm' := hm.trans (filtered_mass_le (T^200) P)
  rw [Nat.cast_pow] at hm'
  have he := (Chebyshev.psi_sub_theta_le (x := (T : ℝ)^200)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ T by omega)))).trans
      (prime_power_error (by exact_mod_cast ht) j (by omega))
  linarith only [hm', he, show 0 ≤ (T : ℝ)^j by positivity]

/-- Chebyshev's lower bound on the total von Mangoldt mass at the working scale. -/
theorem total_mass (T : ℕ) (ht : 1000000 ≤ T) :
    (T : ℝ)^200 / 4 ≤ ∑ n ∈ Ioc 0 (T^200), Λ n := by
  have h := Chebyshev.psi_ge_of_seven_le (n := T^200)
    ((show 7 ≤ T by omega).trans (le_self_pow₀ (by omega) (by decide)))
  rw [Chebyshev.psi, Nat.floor_natCast, Nat.cast_pow] at h
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)).trans h

end TLMC.P00000000133
