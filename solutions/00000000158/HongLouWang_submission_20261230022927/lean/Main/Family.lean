import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Main.Alexander

namespace TLMC.P00000000158

open LaurentPolynomial Polynomial

/-! ### 1. Explicit infinite family of 3-strand closed braids `Kₘ` -/

/-- Generator `σ₁` on 3 strands. -/
def g1Pos : BraidGen 3 := BraidGen.sigmaPos 0 (by omega)

/-- Generator `σ₁⁻¹` on 3 strands. -/
def g1Neg : BraidGen 3 := BraidGen.sigmaNeg 0 (by omega)

/-- Generator `σ₂` on 3 strands. -/
def g2Pos : BraidGen 3 := BraidGen.sigmaPos 1 (by omega)

/-- The 3-strand braid word `σ₁^r σ₂ σ₁⁻¹ σ₂`. For `r = 2(m + 1) + 1`, its closure is the
2-bridge / double-twist knot `C(2(m + 1), 3)` (`m = 0` gives `5₂`, `m = 1` gives `7₃`, etc.). -/
def twistWord (r : ℕ) : BraidWord 3 :=
  List.replicate r g1Pos ++ [g2Pos, g1Neg, g2Pos]

/-- Our infinite sequence of 3-strand braid words `wₘ = σ₁^{2(m+1)+1} σ₂ σ₁⁻¹ σ₂` (`m : ℕ`). -/
def familyWord (m : ℕ) : BraidWord 3 :=
  twistWord (2 * (m + 1) + 1)

private theorem strandPerm_replicate_odd (k : ℕ) :
    strandPerm (List.replicate (2 * k + 1) g1Pos) = genPerm g1Pos := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrep : List.replicate (2 * (k + 1) + 1) g1Pos =
        g1Pos :: g1Pos :: List.replicate (2 * k + 1) g1Pos := rfl
    rw [hrep, strandPerm_cons, strandPerm_cons, ih, mul_assoc, genPerm_mul_self, mul_one]

private theorem familyWord_isSingleCycle (m : ℕ) :
    IsSingleCycle (strandPerm (familyWord m)) := by
  have hperm : strandPerm (familyWord m) = strandPerm [g1Pos, g2Pos, g1Neg, g2Pos] := by
    unfold familyWord twistWord
    rw [strandPerm_append, strandPerm_replicate_odd (m + 1)]
    simp [mul_assoc]
  rw [hperm]
  have h0 : strandPerm [g1Pos, g2Pos, g1Neg, g2Pos] 0 = 1 := by
    simp [strandPerm, genPerm, Equiv.swap_apply_def, g1Pos, g1Neg, g2Pos,
      BraidGen.sigmaPos, BraidGen.sigmaNeg]
  have h1 : strandPerm [g1Pos, g2Pos, g1Neg, g2Pos] 1 = 2 := by
    simp [strandPerm, genPerm, Equiv.swap_apply_def, g1Pos, g1Neg, g2Pos,
      BraidGen.sigmaPos, BraidGen.sigmaNeg]
  have h2 : strandPerm [g1Pos, g2Pos, g1Neg, g2Pos] 2 = 0 := by
    simp [strandPerm, genPerm, Equiv.swap_apply_def, g1Pos, g1Neg, g2Pos,
      BraidGen.sigmaPos, BraidGen.sigmaNeg]
  generalize strandPerm [g1Pos, g2Pos, g1Neg, g2Pos] = π₀ at h0 h1 h2 ⊢
  intro x y
  have hp0 : ∀ z : Fin 3, (π₀ ^ 0) z = z := fun _ => rfl
  have hp1 : ∀ z : Fin 3, (π₀ ^ 1) z = π₀ z := fun _ => rfl
  have hp2 : ∀ z : Fin 3, (π₀ ^ 2) z = π₀ (π₀ z) := fun _ => rfl
  fin_cases x <;> fin_cases y <;> dsimp
  · exact ⟨0, by simp [hp0]⟩
  · exact ⟨1, by simp [hp1, h0]⟩
  · exact ⟨2, by simp [hp2, h0, h1]⟩
  · exact ⟨2, by simp [hp2, h1, h2]⟩
  · exact ⟨0, by simp [hp0]⟩
  · exact ⟨1, by simp [hp1, h1]⟩
  · exact ⟨1, by simp [hp1, h2]⟩
  · exact ⟨2, by simp [hp2, h2, h0]⟩
  · exact ⟨0, by simp [hp0]⟩

/-- The `m`-th 1-component closed braid in our family (`m : ℕ`). -/
def familyKnotBraid (m : ℕ) : KnotBraid :=
  ⟨⟨2, familyWord m⟩, familyWord_isSingleCycle m⟩

/-- The `m`-th oriented knot `Kₘ` (`m : ℕ`). -/
def familyOrientedKnot (m : ℕ) : OrientedKnot :=
  Quotient.mk orientedKnotSetoid (familyKnotBraid m)

/-- The `m`-th unoriented knot `Kₘ` (`m : ℕ`). -/
def familyKnot (m : ℕ) : Knot :=
  Quotient.mk knotSetoid (familyKnotBraid m)

/-! ### 2. Explicit Alexander polynomial of `Kₘ` -/

/-- Alternating geometric sum `altSum r = ∑_{j=0}^{r-1} (-X)^j ∈ ℤ[X]`. -/
noncomputable def altSum : ℕ → Polynomial ℤ
  | 0 => 0
  | r + 1 => 1 - Polynomial.X * altSum r

/-- Target Alexander polynomial `Δ_{K_{d-1}}(X) = 1 + (1 - 2X) · altSum (2d)` (`d ≥ 1`),
which expands to `2 X^{2d} - 3 X^{2d-1} + 3 X^{2d-2} - ⋯ - 3 X + 2`. -/
noncomputable def familyPoly (d : ℕ) : Polynomial ℤ :=
  1 + (1 - 2 * Polynomial.X) * altSum (2 * d)

private noncomputable def aL (r : ℕ) : LPoly :=
  Polynomial.toLaurent (altSum r)

private theorem aL_zero : aL 0 = 0 := by
  simp [aL, altSum]

private theorem aL_succ (r : ℕ) : aL (r + 1) = 1 - T 1 * aL r := by
  simp [-T_mul, aL, altSum]

private theorem aL_step (r : ℕ) :
    (1 - T 1) * aL (r + 1) + T 1 * aL r = aL (r + 2) := by
  rw [aL_succ (r + 1), aL_succ r]
  ring

private theorem burauWord_replicate_g1Pos (r : ℕ) :
    burauWord (List.replicate r g1Pos) =
      Matrix.of fun i j : Fin 3 =>
        if i = 0 then (if j = 0 then aL (r + 1) else if j = 1 then 1 - aL (r + 1) else 0)
        else if i = 1 then (if j = 0 then aL r else if j = 1 then 1 - aL r else 0)
        else (if j = 2 then 1 else 0) := by
  induction r with
  | zero =>
    apply Matrix.ext; intro i j
    rw [List.replicate_zero, burauWord_nil, Matrix.of_apply, aL_succ, aL_zero]
    fin_cases i <;> fin_cases j <;> simp
  | succ r ih =>
    rw [List.replicate_succ, burauWord_cons, ih]
    apply Matrix.ext; intro i j
    rw [burauGen_mul_apply, Matrix.of_apply]
    have hpos : g1Pos.pos = true := rfl
    have hi0 : g1Pos.i0 = 0 := rfl
    have hi1 : g1Pos.i1 = 1 := rfl
    rw [hpos, hi0, hi1]
    simp only [↓reduceIte, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [-T_mul]
    · exact aL_step r
    · rw [← aL_step r]; ring

private theorem alexMinor_twistWord_odd (d : ℕ) :
    alexMinor (twistWord (2 * d + 1)) = Polynomial.toLaurent (familyPoly d) := by
  rw [alexMinor_eq_det_one_sub_burau]
  let P : Matrix (Fin 3) (Fin 3) LPoly := burauWord (List.replicate (2 * d + 1) g1Pos)
  let Q : Matrix (Fin 3) (Fin 3) LPoly := burauWord [g2Pos, g1Neg, g2Pos]
  have hbw : burauWord (twistWord (2 * d + 1)) = P * Q := by
    unfold twistWord
    rw [burauWord_append]
  rw [hbw, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.sub_apply,
    Matrix.one_apply]
  have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
  have hT : (T 1 : LPoly) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have hT' : (T (-1) : LPoly) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hQ01 : Q 0 1 = 1 - T 1 := by
    dsimp [Q]; simp [-T_mul, burauGen_mul_apply, burauGen_apply, g2Pos, g1Neg, BraidGen.sigmaPos,
      BraidGen.sigmaNeg, BraidGen.i0, BraidGen.i1]
  have hQ02 : Q 0 2 = T 1 := by
    dsimp [Q]; simp [-T_mul, burauGen_mul_apply, burauGen_apply, g2Pos, g1Neg, BraidGen.sigmaPos,
      BraidGen.sigmaNeg, BraidGen.i0, BraidGen.i1]
  have hQ11 : Q 1 1 = (1 - T 1) * ((1 - T (-1)) * (1 - T 1)) + T 1 := by
    dsimp [Q]; simp [-T_mul, burauGen_mul_apply, burauGen_apply, g2Pos, g1Neg, BraidGen.sigmaPos,
      BraidGen.sigmaNeg, BraidGen.i0, BraidGen.i1]
  have hQ12 : Q 1 2 = (1 - T 1) * ((1 - T (-1)) * T 1) := by
    dsimp [Q]; simp [-T_mul, burauGen_mul_apply, burauGen_apply, g2Pos, g1Neg, BraidGen.sigmaPos,
      BraidGen.sigmaNeg, BraidGen.i0, BraidGen.i1]
  have hQ21 : Q 2 1 = (1 - T (-1)) * (1 - T 1) := by
    dsimp [Q]; simp [-T_mul, burauGen_mul_apply, burauGen_apply, g2Pos, g1Neg, BraidGen.sigmaPos,
      BraidGen.sigmaNeg, BraidGen.i0, BraidGen.i1]
  have hQ22 : Q 2 2 = (1 - T (-1)) * T 1 := by
    dsimp [Q]; simp [-T_mul, burauGen_mul_apply, burauGen_apply, g2Pos, g1Neg, BraidGen.sigmaPos,
      BraidGen.sigmaNeg, BraidGen.i0, BraidGen.i1]
  have hP := burauWord_replicate_g1Pos (2 * d + 1)
  have hPQ11 : (P * Q) 1 1 = aL (2 * d + 1) * Q 0 1 + (1 - aL (2 * d + 1)) * Q 1 1 := by
    dsimp [P]; rw [Matrix.mul_apply, Fin.sum_univ_three, hP]; simp [-T_mul]
  have hPQ12 : (P * Q) 1 2 = aL (2 * d + 1) * Q 0 2 + (1 - aL (2 * d + 1)) * Q 1 2 := by
    dsimp [P]; rw [Matrix.mul_apply, Fin.sum_univ_three, hP]; simp [-T_mul]
  have hPQ21 : (P * Q) 2 1 = Q 2 1 := by
    dsimp [P]; rw [Matrix.mul_apply, Fin.sum_univ_three, hP]; simp [-T_mul]
  have hPQ22 : (P * Q) 2 2 = Q 2 2 := by
    dsimp [P]; rw [Matrix.mul_apply, Fin.sum_univ_three, hP]; simp [-T_mul]
  have ha_rel0 : aL (2 * d + 1) = 1 - T 1 * aL (2 * d) := aL_succ (2 * d)
  simp only [↓reduceIte, h12, h21, hPQ11, hPQ12, hPQ21, hPQ22, ha_rel0,
    hQ01, hQ02, hQ11, hQ12, hQ21, hQ22]
  have hfam : Polynomial.toLaurent (familyPoly d) = 1 + (1 - 2 * T 1) * aL (2 * d) := by
    unfold familyPoly aL
    simp [-T_mul, map_add, map_sub, map_mul, map_ofNat]
  rw [hfam]
  have h1m : ((1 : LPoly) - T (-1)) * T 1 = T 1 - 1 := by
    calc ((1 : LPoly) - T (-1)) * T 1 = T 1 - T (-1) * T 1 := by ring
      _ = T 1 - 1 := by rw [hT']
  have h2m : T 1 * ((1 : LPoly) - T (-1)) = T 1 - 1 := by
    calc T 1 * ((1 : LPoly) - T (-1)) = T 1 - T 1 * T (-1) := by ring
      _ = T 1 - 1 := by rw [hT]
  let u : LPoly := aL (2 * d)
  change (1 - ((1 - T 1 * u) * (1 - T 1) +
            (1 - (1 - T 1 * u)) * ((1 - T 1) * ((1 - T (-1)) * (1 - T 1)) + T 1))) *
          (1 - (1 - T (-1)) * T 1) -
        (0 - ((1 - T 1 * u) * T 1 +
            (1 - (1 - T 1 * u)) * ((1 - T 1) * ((1 - T (-1)) * T 1)))) *
          (0 - (1 - T (-1)) * (1 - T 1)) =
        1 + (1 - 2 * T 1) * u
  calc
    (1 - ((1 - T 1 * u) * (1 - T 1) +
        (1 - (1 - T 1 * u)) * ((1 - T 1) * ((1 - T (-1)) * (1 - T 1)) + T 1))) *
      (1 - (1 - T (-1)) * T 1) -
    (0 - ((1 - T 1 * u) * T 1 +
        (1 - (1 - T 1 * u)) * ((1 - T 1) * ((1 - T (-1)) * T 1)))) *
      (0 - (1 - T (-1)) * (1 - T 1))
      = (1 - ((1 - T 1 * u) * (1 - T 1) +
          u * ((1 - T 1) * ((T 1 * (1 - T (-1))) * (1 - T 1)) + T 1 * T 1))) *
          (1 - ((1 - T (-1)) * T 1)) -
        ((1 - T 1 * u) * ((1 - T (-1)) * T 1) +
          u * ((1 - T 1) * ((T 1 * (1 - T (-1))) * ((1 - T (-1)) * T 1)))) *
          (1 - T 1) := by ring
    _ = (1 - ((1 - T 1 * u) * (1 - T 1) +
          u * ((1 - T 1) * ((T 1 - 1) * (1 - T 1)) + T 1 * T 1))) *
          (1 - (T 1 - 1)) -
        ((1 - T 1 * u) * (T 1 - 1) +
          u * ((1 - T 1) * ((T 1 - 1) * (T 1 - 1)))) *
          (1 - T 1) := by rw [h1m, h2m]
    _ = 1 + (1 - 2 * T 1) * u := by ring

/-! ### 3. Coefficient structure, degrees, and primality -/

private theorem coeff_altSum (n k : ℕ) :
    (altSum n).coeff k = if k < n then (-1 : ℤ) ^ k else 0 := by
  induction n generalizing k with
  | zero => simp [altSum]
  | succ n ih =>
    rw [altSum]
    cases k with
    | zero =>
      simp
    | succ k =>
      rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Polynomial.coeff_X_mul, ih k]
      split_ifs with h1 h2
      · rw [pow_succ]; ring
      · omega
      · omega
      · simp

theorem coeff_familyPoly {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (familyPoly d).coeff k =
      if k = 0 then 2
      else if k < 2 * d then (-1 : ℤ) ^ k * 3
      else if k = 2 * d then 2
      else 0 := by
  have hexpand : familyPoly d =
      1 + altSum (2 * d) - (Polynomial.X * altSum (2 * d) + Polynomial.X * altSum (2 * d)) := by
    unfold familyPoly; ring
  rw [hexpand, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add]
  cases k with
  | zero =>
    have hlt : 0 < 2 * d := by omega
    simp [coeff_altSum, hlt]
  | succ j =>
    rw [Polynomial.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_X_mul, coeff_altSum]
    by_cases hj1 : j + 1 < 2 * d
    · have hj0 : j < 2 * d := by omega
      simp only [hj1, hj0, ↓reduceIte, pow_succ]
      ring
    · by_cases hj2 : j + 1 = 2 * d
      · have hj0 : j < 2 * d := by omega
        have hpow : (-1 : ℤ) ^ j = -1 := by
          have hodd : j = 2 * (d - 1) + 1 := by omega
          rw [hodd, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        simp only [hj2, hj0, lt_irrefl, ↓reduceIte, hpow]
        ring
      · have hj0 : ¬(j < 2 * d) := by omega
        simp [hj1, hj2, hj0]

theorem alexanderPolynomial_familyKnot (m : ℕ) :
    alexanderPolynomial (familyKnot m) = familyPoly (m + 1) := by
  change normalizeLaurent (alexMinor (familyWord m)) = familyPoly (m + 1)
  unfold familyWord
  rw [alexMinor_twistWord_odd (m + 1)]
  apply normalizeLaurent_toLaurent
  rw [coeff_familyPoly (by omega : 1 ≤ m + 1) 0]
  simp

/-- Sanity check matching the explicit example `2t² - 3t + 2` in `problem/ORIGINAL.md`
(realized at `m = 0` by the three-twist knot `5₂`). -/
theorem alexanderPolynomial_familyKnot_zero :
    alexanderPolynomial (familyKnot 0) = 2 * Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
  rw [alexanderPolynomial_familyKnot 0]
  simp only [familyPoly, altSum]
  ring

theorem natDegree_familyPoly {d : ℕ} (hd : 1 ≤ d) :
    (familyPoly d).natDegree = 2 * d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_familyPoly hd k]
    have h1 : k ≠ 0 := by omega
    have h2 : ¬(k < 2 * d) := by omega
    have h3 : k ≠ 2 * d := by omega
    simp [h1, h2, h3]
  · rw [coeff_familyPoly hd (2 * d)]
    have h1 : 2 * d ≠ 0 := by omega
    simp [h1]

/-- The knots `familyKnot m` (`m : ℕ`) have strictly increasing Alexander polynomial degrees
`2(m + 1)`, so they are pairwise distinct (non-isotopic) knots! -/
theorem injective_familyKnot : Function.Injective familyKnot := by
  intro m₁ m₂ h
  have hdeg := congrArg (fun K => (alexanderPolynomial K).natDegree) h
  rw [alexanderPolynomial_familyKnot, alexanderPolynomial_familyKnot,
    natDegree_familyPoly (by omega), natDegree_familyPoly (by omega)] at hdeg
  omega

private theorem neg_one_pow_cases (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h]; ring
    · left; rw [pow_succ, h]; ring

/-- Every coefficient `c₀, c₁, …, c_{deg Δ}` of `Δ_{familyKnot m}` is `±p` for a prime `p`
(specifically `±2` or `±3`). -/
theorem familyKnot_all_coeffs_pm_prime (m : ℕ) :
    ∀ k ≤ (alexanderPolynomial (familyKnot m)).natDegree,
      ∃ p : ℕ, Nat.Prime p ∧
        ((alexanderPolynomial (familyKnot m)).coeff k = (p : ℤ) ∨
         (alexanderPolynomial (familyKnot m)).coeff k = -(p : ℤ)) := by
  rw [alexanderPolynomial_familyKnot m, natDegree_familyPoly (by omega : 1 ≤ m + 1)]
  intro k hk
  rw [coeff_familyPoly (by omega : 1 ≤ m + 1) k]
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨2, Nat.prime_two, Or.inl (by simp)⟩
  · by_cases hk_lt : k < 2 * (m + 1)
    · simp only [hk0, hk_lt, ↓reduceIte]
      refine ⟨3, Nat.prime_three, ?_⟩
      rcases neg_one_pow_cases k with hpow | hpow
      · left; rw [hpow]; norm_num
      · right; rw [hpow]; norm_num
    · have hk_eq : k = 2 * (m + 1) := by omega
      subst hk_eq
      simp only [hk0, lt_irrefl, ↓reduceIte]
      exact ⟨2, Nat.prime_two, Or.inl (by norm_num)⟩

end TLMC.P00000000158
