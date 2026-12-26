import Mathlib

namespace TLMC.P00000000068

open scoped BigOperators

noncomputable section

abbrev MP (F : Type) [CommSemiring F] (n : ℕ) := MvPolynomial (Fin n) (Polynomial F)

variable {F : Type} [Field F] {n : ℕ}

/-- Substitute `X j + v j * t` for `X j`, with `t` in the coefficient ring. -/
def shift (p : MP F n) (v : Fin n → F) : MP F n :=
  MvPolynomial.aeval (fun j ↦ MvPolynomial.X j +
    MvPolynomial.C (Polynomial.C (v j) * Polynomial.X)) p

private def exponentWeight (d : Fin n →₀ ℕ) : ℕ := ∑ j, d j

private theorem exponentWeight_add (d e : Fin n →₀ ℕ) :
    exponentWeight (d + e) = exponentWeight d + exponentWeight e := by
  simp [exponentWeight, Finset.sum_add_distrib]

private theorem exponentWeight_single (j : Fin n) (l : ℕ) :
    exponentWeight (Finsupp.single j l) = l := by
  simp [exponentWeight, Finsupp.single_apply]

private def Low (m : ℕ) (p : MP F n) : Prop :=
  ∀ (d : Fin n →₀ ℕ) (k : ℕ), exponentWeight d + k < m → (p.coeff d).coeff k = 0

open MvPolynomial

private theorem low_mul_shift {m : ℕ} {p : MP F n} (hp : Low m p) (j : Fin n) (b : F) :
    Low (m + 1) (p * (X j + C (Polynomial.C b * Polynomial.X))) := by
  intro d k hk
  rw [mul_add, AddMonoidAlgebra.coeff_add, add_apply, Polynomial.coeff_add, coeff_mul_X',
    mul_comm p (C _), coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
  suffices h₁ : (if j ∈ d.support then p.coeff (d - Finsupp.single j 1) else 0).coeff k = 0 by
    rw [h₁, zero_add]
    cases k with
    | zero => simp
    | succ k => rw [Polynomial.coeff_X_mul, hp d k (by omega), mul_zero]
  split_ifs with hj
  · have hle : Finsupp.single j 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    have hw : exponentWeight (d - Finsupp.single j 1) + 1 = exponentWeight d := by
      simpa only [exponentWeight_add, exponentWeight_single] using
        congrArg exponentWeight (tsub_add_cancel_of_le hle)
    exact hp _ _ (by omega)
  · simp

private theorem shift_monomial (v : Fin n → F) (d : Fin n →₀ ℕ) (l : ℕ) (b : F) :
    Low (exponentWeight d + l) (shift (monomial d (Polynomial.monomial l b)) v) := by
  induction d using Finsupp.induction₂ with
  | zero =>
    intro e k hk
    by_cases he : e = 0
    · subst e
      have hkl : k < l := by simpa [exponentWeight] using hk
      simp [shift, algebraMap_eq, Nat.ne_of_lt hkl]
    · simp [shift, algebraMap_eq, coeff_C, he]
  | add_single j a d _ _ ih =>
    clear ‹j ∉ d.support› ‹a ≠ 0›
    induction a with
    | zero => simpa using ih
    | succ a ha =>
      rw [Finsupp.single_add, ← add_assoc, exponentWeight_add,
        exponentWeight_single, monomial_add_single, pow_one, shift, map_mul, aeval_X]
      rw [Nat.add_right_comm]
      exact low_mul_shift ha j (v j)

/-- The shear preserves the vanishing of all coefficients of total degree below `m`. -/
theorem shift_low (p : MP F n) (v : Fin n → F) (m : ℕ)
    (h : ∀ i : Fin n → ℕ, ∀ k : ℕ, (∑ j, i j) + k < m →
      (p.coeff (Finsupp.equivFunOnFinite.symm i)).coeff k = 0)
    (i : Fin n → ℕ) (k : ℕ) (hk : (∑ j, i j) + k < m) :
    ((shift p v).coeff (Finsupp.equivFunOnFinite.symm i)).coeff k = 0 := by
  conv_lhs => rw [shift, p.as_sum]
  rw [map_sum, coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  conv_lhs => rw [(p.coeff d).as_sum_support]
  rw [map_sum, map_sum, coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hm : m ≤ exponentWeight d + l := by
    by_contra! hlt
    exact (Polynomial.mem_support_iff.mp hl) (by simpa using h d l hlt)
  exact shift_monomial v d l _ _ _ (lt_of_lt_of_le hk hm)

/-- Translate the multivariate variables by `a` and the coefficient variable by `t`. -/
def translate (p : MP F n) (a : Fin n → F) (t : F) : MP F n :=
  eval₂Hom (C.comp (Polynomial.compRingHom (Polynomial.X + Polynomial.C t)))
    (fun j ↦ X j + C (Polynomial.C (a j))) p

/-- Substitute `X j + a j + v j * t` for each multivariate variable. -/
def line (p : MP F n) (a v : Fin n → F) : MP F n :=
  aeval (fun j ↦ X j + C (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X)) p

/-- Recenter the line parameter at `t`, then express the result as a shear. -/
theorem line_comp (p : MP F n) (a v : Fin n → F) (t : F) :
    map (Polynomial.compRingHom (Polynomial.X + Polynomial.C t)) (line p a v) =
      shift (translate p (a + t • v) t) v := by
  let f := Polynomial.compRingHom (Polynomial.X + Polynomial.C t)
  let L : MP F n →+* MP F n :=
    (aeval (fun j ↦ X j + C (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X))).toRingHom
  let S : MP F n →+* MP F n :=
    (aeval (fun j ↦ X j + C (Polynomial.C (v j) * Polynomial.X))).toRingHom
  let T : MP F n →+* MP F n :=
    eval₂Hom (C.comp f) (fun j ↦ X j + C (Polynomial.C ((a + t • v) j)))
  suffices hh : (map f).comp L = S.comp T from DFunLike.congr_fun hh p
  apply ringHom_ext
  · intro r
    simp [L, S, T, algebraMap_eq]
  · intro j
    simp [L, S, T, f, algebraMap_eq, Polynomial.coe_compRingHom_apply]
    ring

/-- Vanishing at a point of the line gives vanishing after recentering the line parameter. -/
theorem line_comp_low (p : MP F n) (a v : Fin n → F) (t : F) (m : ℕ)
    (h : ∀ i : Fin n → ℕ, ∀ k : ℕ, (∑ j, i j) + k < m →
      ((translate p (a + t • v) t).coeff (Finsupp.equivFunOnFinite.symm i)).coeff k = 0)
    (i : Fin n → ℕ) (k : ℕ) (hk : (∑ j, i j) + k < m) :
    (((line p a v).coeff (Finsupp.equivFunOnFinite.symm i)).comp
      (Polynomial.X + Polynomial.C t)).coeff k = 0 := by
  have hl := shift_low _ v m h i k hk
  rwa [← line_comp, coeff_map, Polynomial.coe_compRingHom_apply] at hl

end

end TLMC.P00000000068
