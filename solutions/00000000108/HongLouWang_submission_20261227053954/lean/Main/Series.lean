module

public import Mathlib

@[expose] public noncomputable section

open Finset

namespace TLMC.P00000000108

private lemma series_pow_ge_two {q : ℝ} (hq : 2 ≤ q) (k : ℕ) : 2 ≤ q ^ (k + 1) :=
  hq.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k))

private lemma series_geometric {q : ℝ} (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦ 1 / q ^ (k + 1)) := by
  simpa only [one_div, inv_pow] using (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith : 0 ≤ q))
      (inv_lt_one_of_one_lt₀ (by linarith)))

theorem hasSum_plus {q : ℝ} (hq : 2 ≤ q) :
    HasSum (fun k : ℕ ↦ 1 / (q ^ (k + 1) + 1)) (∑' k : ℕ, 1 / (q ^ (k + 1) + 1)) :=
  have hq0 : 0 < q := by linarith
  Summable.hasSum (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun _ ↦ one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one))
    (series_geometric hq))

private lemma summable_minus {q : ℝ} (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦ 1 / (q ^ (k + 1) - 1)) :=
  have hp (k : ℕ) : 0 < q ^ (k + 1) - 1 := by linarith [series_pow_ge_two hq k]
  have hq0 : 0 < q := by linarith
  Summable.of_nonneg_of_le (fun k ↦ one_div_nonneg.mpr (hp k).le)
    (fun k ↦ by
      rw [mul_one_div, div_le_div_iff₀ (hp k) (by positivity)]
      linarith [series_pow_ge_two hq k])
    ((series_geometric hq).mul_left 2)

private lemma series_frac {x : ℝ} (hx : 2 ≤ x) :
    1 / (x + 1) = 1 / (x - 1) - 2 * (1 / (x ^ 2 - 1)) :=
  have hm : 0 < x - 1 := by linarith
  have hp : 0 < x + 1 := by linarith
  have hs : 0 < x ^ 2 - 1 := by nlinarith
  by field_simp; ring

/-- Subtract twice the odd-indexed subseries to obtain alternating signs. -/
theorem hasSum_alt {q : ℝ} (hq : 2 ≤ q) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (1 / (q ^ (k + 1) - 1)))
      (∑' k : ℕ, 1 / (q ^ (k + 1) + 1)) :=
  let f (k : ℕ) := 1 / (q ^ (k + 1) - 1)
  have hf : Summable f := summable_minus hq
  have he : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (i := fun k ↦ 2 * k) (by intro a b h; dsimp at h; omega)
  have ho : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective (i := fun k ↦ 2 * k + 1) (by intro a b h; dsimp at h; omega)
  let E := ∑' k : ℕ, f (2 * k)
  let O := ∑' k : ℕ, f (2 * k + 1)
  have hfull : HasSum f (E + O) := HasSum.even_add_odd he.hasSum ho.hasSum
  have hplus : HasSum (fun k : ℕ ↦ 1 / (q ^ (k + 1) + 1)) (E + O - 2 * O) :=
    (hfull.sub (ho.hasSum.mul_left 2)).congr_fun fun k ↦ by
      simp only [f, show 2 * k + 1 + 1 = (k + 1) * 2 by omega, pow_mul]
      exact series_frac (series_pow_ge_two hq k)
  have halt : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * f k) (E + -O) :=
    HasSum.even_add_odd
      (he.hasSum.congr_fun fun k ↦ by simp [pow_mul])
      (ho.hasSum.neg.congr_fun fun k ↦ by simp [pow_add, pow_mul])
  by rwa [hplus.tsum_eq, show E + O - 2 * O = E + -O by ring]

theorem shifted_alt {q : ℝ} (hq : 2 ≤ q) (i : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (1 / (q ^ (k + i + 1) - 1)))
      ((-1 : ℝ) ^ i * ((∑' k : ℕ, 1 / (q ^ (k + 1) + 1)) -
        ∑ k ∈ range i, (-1 : ℝ) ^ k * (1 / (q ^ (k + 1) - 1)))) :=
  (((hasSum_nat_add_iff' i).mpr (hasSum_alt hq)).mul_left ((-1 : ℝ) ^ i)).congr_fun
    fun k ↦ by
      rw [pow_add (-1 : ℝ) k i, ← mul_assoc, mul_left_comm ((-1 : ℝ) ^ i), ← sq, ← pow_mul,
        Nat.mul_comm i 2, pow_mul, neg_one_sq, one_pow, mul_one]

theorem hasSum_alt_geom {q : ℝ} (hq : 2 ≤ q) (l : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (1 / q ^ (k + 1)) ^ (l + 1))
      (1 / (q ^ (l + 1) + 1)) :=
  let x := q ^ (l + 1)
  have hx : 1 < x := lt_of_lt_of_le (by norm_num) (series_pow_ge_two hq l)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hr : |-(1 / x)| < 1 := by
    rw [abs_neg, abs_of_pos (by positivity), one_div]
    exact inv_lt_one_of_one_lt₀ hx
  have hs : 1 / (q ^ (l + 1) + 1) = (1 - -(1 / x))⁻¹ * (1 / x) := by
    change 1 / (x + 1) = _
    rw [sub_neg_eq_add]
    field_simp
  by
    rw [hs]
    exact ((hasSum_geometric_of_abs_lt_one hr).mul_right (1 / x)).congr_fun fun k ↦ by
      rw [one_div_pow, pow_right_comm q, neg_eq_neg_one_mul (1 / x), mul_pow, mul_assoc,
        ← pow_succ, one_div_pow]

end TLMC.P00000000108
