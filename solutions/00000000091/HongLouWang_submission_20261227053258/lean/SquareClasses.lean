import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation

namespace TLMC.P00000000091

/-- The signed divisors of six, used as representatives modulo rational squares. -/
def squareClass : Fin 8 → ℚ := ![1, -1, 2, -2, 3, -3, 6, -6]

theorem squareClass_nonzero : ∀ i : Fin 8, squareClass i ≠ 0 := by decide

private theorem class_of_dvd_six {d : ℤ} (h : d ∣ 6) : ∃ i, squareClass i = d :=
  have hu : d ≤ 6 := Int.le_of_dvd (by decide) h
  have hl : -6 ≤ d := neg_le.mp (Int.le_of_dvd (by decide) (neg_dvd.mpr h))
  by interval_cases d <;> revert h <;> decide

/-- If d is squarefree and db a rational square, then d divides b. -/
private theorem dvd_of_square {d b : ℤ} (hd : Squarefree d) (h : IsSquare (↑(d * b) : ℚ)) :
    d ∣ b :=
  let ⟨z, hz⟩ := (Rat.isSquare_intCast_iff.mp h).exists_sq
  have hz' : d ∣ z := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (hz ▸ dvd_mul_right d b)
  (mul_dvd_mul_iff_left hd.ne_zero).mp (show d * d ∣ d * b by
    rw [hz, sq]
    exact mul_dvd_mul hz' hz')

/-- A Bézout identity for the cubes removes all primes away from six. -/
private theorem dvd_six {d u v : ℤ} (hd : Squarefree d) (hc : IsCoprime u v)
    (h₁ : d ∣ u * v) (h₂ : d ∣ u ^ 2 - 36 * v ^ 2) : d ∣ 6 :=
  let ⟨a, b, h⟩ := hc.pow (m := 3) (n := 3)
  have he : (6 : ℤ) ^ 2 = (36 * a * u - b * v) * (u ^ 2 - 36 * v ^ 2) +
      (36 ^ 2 * a * v + b * u) * (u * v) := by linear_combination -36 * h
  (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (he.symm ▸ dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _))

/-- All rational abscissae on the curve belong to the eight indicated square classes. -/
theorem exists_square_class (x y : ℚ) (h : y ^ 2 = x ^ 3 - 36 * x) :
    ∃ i : Fin 8, ∃ t : ℚ, x = squareClass i * t ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  let u := x.num
  let v : ℤ := x.den
  have hv : v ≠ 0 := Int.ofNat_ne_zero.mpr x.den_ne_zero
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hu : x * (v : ℚ) = u := by simp [v, u]
  obtain ⟨e, d, hde, hd⟩ := exists_sq_mul_squarefree (u * v)
  have he : (e : ℚ) ≠ 0 := by
    have hn : e ^ 2 * d ≠ 0 := hde ▸ mul_ne_zero (Rat.num_ne_zero.mpr hx) hv
    exact Int.cast_ne_zero.mpr (fun he0 ↦ hn (by simp [he0]))
  have hde' : (e : ℚ) ^ 2 * d = (u : ℚ) * v := by exact_mod_cast hde
  have hs : IsSquare (Int.cast (d * (u ^ 2 - 36 * v ^ 2)) : ℚ) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨y * (v : ℚ) ^ 2 / e, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 he), Int.cast_mul, mul_right_comm, mul_comm (d : ℚ),
      hde', Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow, ← hu, mul_pow y, h]
    norm_num
    ring
  have h₁ : d ∣ u * v := hde ▸ dvd_mul_left d (e ^ 2)
  obtain ⟨i, hi⟩ := class_of_dvd_six (dvd_six hd x.isCoprime_num_den h₁ (dvd_of_square hd hs))
  refine ⟨i, (e : ℚ) / v, ?_⟩
  rw [hi, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hvq), mul_comm (d : ℚ),
    hde', ← hu, sq, mul_assoc]

end TLMC.P00000000091
