import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace Prony3188

theorem two_atom_unique (a b z w c d u v : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hzw : z ≠ w)
    (h0 : a * z ^ 0 + b * w ^ 0 = c * u ^ 0 + d * v ^ 0)
    (h1 : a * z ^ 1 + b * w ^ 1 = c * u ^ 1 + d * v ^ 1)
    (h2 : a * z ^ 2 + b * w ^ 2 = c * u ^ 2 + d * v ^ 2)
    (h3 : a * z ^ 3 + b * w ^ 3 = c * u ^ 3 + d * v ^ 3) :
    ((z, a) = (u, c) ∧ (w, b) = (v, d)) ∨
    ((z, a) = (v, d) ∧ (w, b) = (u, c)) := by
  have hm0 : a + b = c + d := by simpa using h0
  have hm1 : a * z + b * w = c * u + d * v := by simpa using h1
  have hm2 : a * z ^ 2 + b * w ^ 2 = c * u ^ 2 + d * v ^ 2 := by simpa using h2
  have hm3 : a * z ^ 3 + b * w ^ 3 = c * u ^ 3 + d * v ^ 3 := by simpa using h3

  have annih0 : a * ((z - u) * (z - v)) + b * ((w - u) * (w - v)) = 0 := by
    calc
      a * ((z - u) * (z - v)) + b * ((w - u) * (w - v)) =
          (a * z ^ 2 + b * w ^ 2) - (u + v) * (a * z + b * w) + u * v * (a + b) := by ring
      _ = (c * u ^ 2 + d * v ^ 2) - (u + v) * (c * u + d * v) + u * v * (c + d) := by
            rw [hm2, hm1, hm0]
      _ = 0 := by ring

  have annih1 : a * z * ((z - u) * (z - v)) + b * w * ((w - u) * (w - v)) = 0 := by
    calc
      a * z * ((z - u) * (z - v)) + b * w * ((w - u) * (w - v)) =
          (a * z ^ 3 + b * w ^ 3) - (u + v) * (a * z ^ 2 + b * w ^ 2) +
            u * v * (a * z + b * w) := by ring
      _ = (c * u ^ 3 + d * v ^ 3) - (u + v) * (c * u ^ 2 + d * v ^ 2) +
            u * v * (c * u + d * v) := by rw [hm3, hm2, hm1]
      _ = 0 := by ring

  have hzprod : a * (w - z) * ((z - u) * (z - v)) = 0 := by
    linear_combination w * annih0 - annih1
  have hzroot : (z - u) * (z - v) = 0 := by
    rcases mul_eq_zero.mp hzprod with h | h
    · rcases mul_eq_zero.mp h with ha0 | hwz
      · exact (ha ha0).elim
      · exact (sub_ne_zero.mpr (Ne.symm hzw) hwz).elim
    · exact h
  have hwroot : (w - u) * (w - v) = 0 := by
    have h := annih0
    rw [hzroot, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hb

  rcases mul_eq_zero.mp hzroot with hzu | hzv
  · have hwv : w = v := by
      rcases mul_eq_zero.mp hwroot with hwu | hwv
      · exact (hzw ((sub_eq_zero.mp hzu).trans (sub_eq_zero.mp hwu).symm)).elim
      · exact sub_eq_zero.mp hwv
    have hzu' : z = u := sub_eq_zero.mp hzu
    have hcoeff : a = c := by
      have heq : (a - c) * (z - w) = 0 := by
        rw [← hzu', ← hwv] at hm1
        linear_combination hm1 - w * hm0
      rcases mul_eq_zero.mp heq with h | h
      · exact sub_eq_zero.mp h
      · exact (hzw (sub_eq_zero.mp h)).elim
    have hcoeff' : b = d := by
      rw [hcoeff] at hm0
      exact add_left_cancel hm0
    left
    exact ⟨Prod.ext hzu' hcoeff, Prod.ext hwv hcoeff'⟩
  · have hwu : w = u := by
      rcases mul_eq_zero.mp hwroot with hwu | hwv
      · exact sub_eq_zero.mp hwu
      · exact (hzw ((sub_eq_zero.mp hzv).trans (sub_eq_zero.mp hwv).symm)).elim
    have hzv' : z = v := sub_eq_zero.mp hzv
    have hcoeff : b = c := by
      have heq : (b - c) * (w - z) = 0 := by
        rw [← hzv', ← hwu] at hm1
        linear_combination hm1 - z * hm0
      rcases mul_eq_zero.mp heq with h | h
      · exact sub_eq_zero.mp h
      · exact (hzw (sub_eq_zero.mp h).symm).elim
    have hcoeff' : a = d := by
      rw [hcoeff, add_comm a c] at hm0
      exact add_left_cancel hm0
    right
    exact ⟨Prod.ext hzv' hcoeff', Prod.ext hwu hcoeff⟩

end Prony3188
