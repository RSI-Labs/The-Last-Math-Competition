import Mathlib

open Finset Filter

namespace TLMC.P00000000133

private theorem divisor_local_bound {r p : ℕ} (hr : 0 < r) (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ r ≤ (if p < 2 ^ r then r ^ r else 1) * p ^ a :=
  if h : p < 2 ^ r then
    -- With q = ⌊a/r⌋ we have a+1 ≤ r(q+1) ≤ r p^q and qr ≤ a.
    calc
      _ ≤ (r * p ^ (a / r)) ^ r := Nat.pow_le_pow_left
        ((Nat.succ_le_of_lt (Nat.lt_mul_div_succ a hr)).trans
          (Nat.mul_le_mul_left r (Nat.succ_le_of_lt (Nat.lt_pow_self hp.one_lt)))) _
      _ = r ^ r * p ^ (a / r * r) := by rw [mul_pow, pow_mul]
      _ ≤ r ^ r * p ^ a := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self a r))
      _ = _ := by rw [ite_eq_left h]
  else
    calc
      _ ≤ (2 ^ a) ^ r := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _
      _ = (2 ^ r) ^ a := pow_right_comm _ _ _
      _ ≤ p ^ a := Nat.pow_le_pow_left (le_of_not_gt h) _
      _ = _ := by rw [ite_eq_right h, one_mul]

private theorem divisor_power_bound (r : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ r ≤ C * m :=
  ⟨(r ^ r) ^ (2 ^ r), fun m hm ↦
    have hcard : (m.primeFactors.filter (· < 2 ^ r)).card ≤ 2 ^ r := calc
      _ ≤ (range (2 ^ r)).card := card_le_card fun _ hx ↦ mem_range.mpr (mem_filter.mp hx).2
      _ = _ := card_range _
    calc
      _ = ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ r :=
        congrArg (· ^ r) (Nat.card_divisors hm) |>.trans (prod_pow _ _ _).symm
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ r then r ^ r else 1) * p ^ m.factorization p :=
        prod_le_prod fun p hp ↦ divisor_local_bound hr (Nat.prime_of_mem_primeFactors hp) _
      _ = (r ^ r) ^ (m.primeFactors.filter (· < 2 ^ r)).card * m := by
        rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm,
          ← prod_filter (fun p ↦ p < 2 ^ r) (fun _ ↦ r ^ r), prod_const]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos hr) hcard)⟩

/-- Uniform divisor bound on the interval used in the exponential sum estimate. -/
theorem divisor_bound : ∀ᶠ T : ℕ in atTop, ∀ m ∈ Icc 1 (T^200), ((m.divisors.card : ℝ) + 1) ≤ T :=
  let ⟨C, hC⟩ := divisor_power_bound (200 + 200) (by decide)
  (eventually_gt_atTop C).mono fun T hT m hm ↦
    have hpos : 0 < T := lt_of_le_of_lt (Nat.zero_le C) hT
    have hlt : m.divisors.card ^ (200 + 200) < T ^ (200 + 200) := calc
      _ ≤ C * m := hC m (Nat.ne_of_gt (mem_Icc.mp hm).1)
      _ ≤ C * T ^ 200 := Nat.mul_le_mul_left C (mem_Icc.mp hm).2
      _ < T ^ 200 * T ^ 200 := Nat.mul_lt_mul_of_pos_right
        (hT.trans_le (Nat.le_self_pow (by decide) T)) (Nat.pow_pos hpos)
      _ = _ := (pow_add T 200 200).symm
    have h : m.divisors.card + 1 ≤ T :=
      Nat.succ_le_of_lt (lt_of_pow_lt_pow_left (200 + 200) hlt)
    by exact_mod_cast h

end TLMC.P00000000133
