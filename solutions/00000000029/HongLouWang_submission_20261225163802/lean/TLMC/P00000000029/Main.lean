/-
Main theorem (conjecture 00000000029): the limit `lim_n cap(F₃ⁿ)^{1/n}` exists and is strictly
smaller than `3`.

* Existence of the limit: Fekete's lemma (`Subadditive.tendsto_lim`) applied to the superadditive
  sequence `u n = -log (cap n)`, using the supermultiplicativity of the cap-set numbers.
* The limit is below 3: the Ellenberg–Gijswijt bound `cap (F₃¹⁵ⁿ) ≤ 3 ρⁿ` with
  `ρ = 7³⁰ / (3¹⁰ 5²⁰)`, combined with `cap (F₃ⁿ)¹⁵ ≤ cap (F₃¹⁵ⁿ)`, gives
  `u n / n ≥ -(log 3 + log ρ) / 15` for all `n ≥ 1`, and `(log 3 + log ρ)/15 < log 3` because
  `ρ < 3¹⁴`.
-/
import Mathlib
import TLMC.P00000000029.EG

namespace TLMC.P00000000029

open Filter Topology

/-- **Conjecture 00000000029.** The limit `lim_n cap (F₃ⁿ)^{1/n}` exists and is strictly
less than `3`. -/
theorem main : ∃ L : ℝ, L < 3 ∧ Tendsto (fun n : ℕ => ((cap n : ℝ)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 L) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < cap n := fun n => Nat.cast_pos.2 (one_le_cap n)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  -- the sequence `u n = - log (cap n)` is subadditive, by supermultiplicativity
  have hsub : Subadditive (fun n => -Real.log (cap n)) := by
    intro m n
    have h0 : ((cap m * cap n : ℕ) : ℝ) ≤ ((cap (m + n) : ℕ) : ℝ) := Nat.cast_le.2 (cap_mul_le m n)
    rw [Nat.cast_mul] at h0
    have h1 : Real.log ((cap m : ℝ) * cap n) ≤ Real.log (cap (m + n)) :=
      Real.log_le_log (mul_pos (hpos m) (hpos n)) h0
    rw [Real.log_mul (ne_of_gt (hpos m)) (ne_of_gt (hpos n))] at h1
    rw [← neg_add]
    exact neg_le_neg h1
  -- it is bounded below by `- log 3` after division, since `cap n ≤ 3ⁿ`
  have hbdd : BddBelow (Set.range fun n : ℕ => (-Real.log (cap n)) / n) := by
    refine ⟨-Real.log 3, ?_⟩
    rintro y ⟨n, rfl⟩
    have hlog : Real.log (cap n) ≤ (n : ℝ) * Real.log 3 := by
      have h := Real.log_le_log (hpos n) (Nat.cast_le.2 (cap_le_pow n))
      push_cast at h
      rwa [Real.log_pow] at h
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, div_zero]
      exact neg_nonpos.2 hlog3.le
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      rw [le_div_iff₀ hn0, neg_mul]
      linarith
  have htendsto := hsub.tendsto_lim hbdd
  -- the Ellenberg–Gijswijt bound translated into a lower bound for `u n / n`
  have hρpos : (0 : ℝ) < ρ := by
    unfold ρ
    positivity
  have hbound : ∀ n : ℕ, 1 ≤ n →
      -((Real.log 3 + Real.log ρ) / 15) ≤ (-Real.log (cap n)) / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hpow : Real.log ((cap n : ℝ) ^ 15) ≤ Real.log (3 * ρ ^ n) := by
      refine Real.log_le_log (pow_pos (hpos n) 15) ?_
      calc
        (cap n : ℝ) ^ 15 ≤ (cap (n * 15) : ℝ) := by
          have h0 : ((cap n ^ 15 : ℕ) : ℝ) ≤ ((cap (n * 15) : ℕ) : ℝ) :=
            Nat.cast_le.2 (cap_pow_le n 15)
          rw [Nat.cast_pow] at h0
          exact h0
        _ = (cap (15 * n) : ℝ) := by rw [Nat.mul_comm]
        _ ≤ 3 * ρ ^ n := cap_15 n
    rw [Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero n (ne_of_gt hρpos)), Real.log_pow]
      at hpow
    have h1 : Real.log 3 ≤ (n : ℝ) * Real.log 3 :=
      le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (Nat.one_le_cast.2 hn)
    rw [le_div_iff₀ hn0, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 15)]
    calc
      Real.log (cap n) * 15 = 15 * Real.log (cap n) := by ring
      _ ≤ Real.log 3 + n * Real.log ρ := hpow
      _ ≤ (n : ℝ) * (Real.log 3 + Real.log ρ) := by rw [mul_add]; linarith
      _ = (Real.log 3 + Real.log ρ) * n := by ring
  have hlow : -((Real.log 3 + Real.log ρ) / 15) ≤ hsub.lim :=
    ge_of_tendsto htendsto (eventually_atTop.2 ⟨1, hbound⟩)
  refine ⟨Real.exp (-hsub.lim), ?_, ?_⟩
  · -- the limit is below 3
    have h1 : Real.exp (-hsub.lim) ≤ Real.exp ((Real.log 3 + Real.log ρ) / 15) :=
      Real.exp_le_exp.mpr (neg_le.2 hlow)
    refine h1.trans_lt ?_
    have h2 : Real.log ρ < Real.log ((3 : ℝ) ^ 14) :=
      (Real.log_lt_log_iff hρpos (by positivity)).2 rho_lt
    rw [Real.log_pow] at h2
    push_cast at h2
    have h4 : (Real.log 3 + Real.log ρ) / 15 < Real.log 3 :=
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 15)).2 (by linarith)
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr h4) (le_of_eq (Real.exp_log (by norm_num)))
  · -- the sequence of roots is `exp (- u n / n)`
    have htendsto' : Tendsto (fun n : ℕ => Real.exp (-((-Real.log (cap n)) / n))) atTop
        (𝓝 (Real.exp (-hsub.lim))) :=
      (Real.continuous_exp.tendsto _).comp htendsto.neg
    refine htendsto'.congr' (Eventually.of_forall fun n => ?_)
    show Real.exp (-(-Real.log (cap n) / (n : ℝ))) = (cap n : ℝ) ^ ((n : ℝ)⁻¹)
    rw [neg_div, neg_neg, div_eq_mul_inv, Real.rpow_def_of_pos (hpos n)]

end TLMC.P00000000029
