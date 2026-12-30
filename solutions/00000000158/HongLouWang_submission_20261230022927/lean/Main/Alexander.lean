import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Block
import Main.FoxBurau

namespace TLMC.P00000000158

open LaurentPolynomial

/-! ### 1. Sum-free left and right multiplication formulas for Burau generators -/

theorem burauGen_apply {n : ℕ} (g : BraidGen n) (r c : Fin n) :
    burauGen g r c =
      if g.pos then
        if r = g.i0 then (if c = g.i0 then 1 - T 1 else if c = g.i1 then T 1 else 0)
        else if r = g.i1 then (if c = g.i0 then 1 else 0)
        else (if r = c then 1 else 0)
      else
        if r = g.i0 then (if c = g.i1 then 1 else 0)
        else if r = g.i1 then (if c = g.i0 then T (-1) else if c = g.i1 then 1 - T (-1) else 0)
        else (if r = c then 1 else 0) := by
  unfold burauGen
  cases g.pos <;> rfl

theorem burauGen_mul_apply {n : ℕ} (g : BraidGen n) (M : Matrix (Fin n) (Fin n) LPoly)
    (r c : Fin n) :
    (burauGen g * M) r c =
      if g.pos then
        if r = g.i0 then (1 - T 1) * M g.i0 c + T 1 * M g.i1 c
        else if r = g.i1 then M g.i0 c
        else M r c
      else
        if r = g.i0 then M g.i1 c
        else if r = g.i1 then T (-1) * M g.i0 c + (1 - T (-1)) * M g.i1 c
        else M r c := by
  have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
  rw [Matrix.mul_apply]
  simp_rw [burauGen_apply]
  cases hpos : g.pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hr0 : r = g.i0
    · simp only [hr0, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
    · simp only [hr0, ↓reduceIte]
      by_cases hr1 : r = g.i1
      · simp only [hr1, ↓reduceIte]
        have hsplit : ∀ k : Fin n,
            (if k = g.i0 then T (-1) else if k = g.i1 then 1 - T (-1) else 0) * M k c =
            (if k = g.i0 then T (-1) * M g.i0 c else 0) +
            (if k = g.i1 then (1 - T (-1)) * M g.i1 c else 0) := by
          intro k
          by_cases hk0 : k = g.i0
          · subst hk0; simp [hne]
          · by_cases hk1 : k = g.i1
            · subst hk1; simp [Ne.symm hne]
            · simp [hk0, hk1]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp
      · simp only [hr1, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ]
  · simp only [↓reduceIte]
    by_cases hr0 : r = g.i0
    · simp only [hr0, ↓reduceIte]
      have hsplit : ∀ k : Fin n,
          (if k = g.i0 then 1 - T 1 else if k = g.i1 then T 1 else 0) * M k c =
          (if k = g.i0 then (1 - T 1) * M g.i0 c else 0) +
          (if k = g.i1 then T 1 * M g.i1 c else 0) := by
        intro k
        by_cases hk0 : k = g.i0
        · subst hk0; simp [hne]
        · by_cases hk1 : k = g.i1
          · subst hk1; simp [Ne.symm hne]
          · simp [hk0, hk1]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp
    · simp only [hr0, ↓reduceIte]
      by_cases hr1 : r = g.i1
      · simp only [hr1, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
      · simp only [hr1, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ]

theorem mul_burauGen_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) LPoly) (g : BraidGen n)
    (r c : Fin n) :
    (M * burauGen g) r c =
      if g.pos then
        if c = g.i0 then M r g.i0 * (1 - T 1) + M r g.i1
        else if c = g.i1 then M r g.i0 * T 1
        else M r c
      else
        if c = g.i0 then M r g.i1 * T (-1)
        else if c = g.i1 then M r g.i0 + M r g.i1 * (1 - T (-1))
        else M r c := by
  have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
  rw [Matrix.mul_apply]
  simp_rw [burauGen_apply]
  cases hpos : g.pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : c = g.i0
    · subst hc0
      have hterm : ∀ k : Fin n,
          M r k * (if k = g.i0 then if g.i0 = g.i1 then 1 else 0
                   else if k = g.i1 then T (-1)
                   else if k = g.i0 then 1 else 0) =
          if k = g.i1 then M r g.i1 * T (-1) else 0 := by
        intro k
        by_cases hk0 : k = g.i0
        · subst hk0; simp [hne]
        · by_cases hk1 : k = g.i1
          · subst hk1; simp [Ne.symm hne]
          · simp [hk0, hk1]
      simp [hterm]
    · simp only [hc0, ↓reduceIte]
      by_cases hc1 : c = g.i1
      · subst hc1
        refine (Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) =>
          (show _ = (if k = g.i0 then M r g.i0 else 0) +
                    (if k = g.i1 then M r g.i1 * (1 - T (-1)) else 0) from ?_)).trans ?_
        · by_cases hk0 : k = g.i0
          · subst hk0; simp [hne]
          · by_cases hk1 : k = g.i1
            · subst hk1; simp [Ne.symm hne]
            · simp [hk0, hk1]
        · rw [Finset.sum_add_distrib]; simp
      · simp only [hc1, ↓reduceIte]
        have hterm : ∀ k : Fin n,
            M r k * (if k = g.i0 then 0
                     else if k = g.i1 then 0
                     else if k = c then 1 else 0) =
            if k = c then M r c else 0 := by
          intro k
          by_cases hk0 : k = g.i0
          · subst hk0; simp [Ne.symm hc0]
          · by_cases hk1 : k = g.i1
            · subst hk1; simp [Ne.symm hc1]
            · by_cases hkc : k = c
              · subst hkc; simp [hk0, hk1]
              · simp [hk0, hk1, hkc]
        simp [hterm]
  · simp only [↓reduceIte]
    by_cases hc0 : c = g.i0
    · subst hc0
      have hterm : ∀ k : Fin n,
          M r k * (if k = g.i0 then 1 - T 1
                   else if k = g.i1 then 1
                   else if k = g.i0 then 1 else 0) =
          (if k = g.i0 then M r g.i0 * (1 - T 1) else 0) +
          (if k = g.i1 then M r g.i1 else 0) := by
        intro k
        by_cases hk0 : k = g.i0
        · subst hk0; simp [hne]
        · by_cases hk1 : k = g.i1
          · subst hk1; simp [Ne.symm hne]
          · simp [hk0, hk1]
      simp only [↓reduceIte] at hterm ⊢
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp
    · simp only [hc0, ↓reduceIte]
      by_cases hc1 : c = g.i1
      · subst hc1
        have hterm : ∀ k : Fin n,
            M r k * (if k = g.i0 then T 1
                     else if k = g.i1 then 0
                     else if k = g.i1 then 1 else 0) =
            if k = g.i0 then M r g.i0 * T 1 else 0 := by
          intro k
          by_cases hk0 : k = g.i0
          · subst hk0; simp [hne]
          · by_cases hk1 : k = g.i1
            · subst hk1; simp [Ne.symm hne]
            · simp [hk0, hk1]
        simp only [Ne.symm hne, ↓reduceIte]
        simp_rw [hterm]; simp
      · simp only [hc1, ↓reduceIte]
        have hterm : ∀ k : Fin n,
            M r k * (if k = g.i0 then 0
                     else if k = g.i1 then 0
                     else if k = c then 1 else 0) =
            if k = c then M r c else 0 := by
          intro k
          by_cases hk0 : k = g.i0
          · subst hk0; simp [Ne.symm hc0]
          · by_cases hk1 : k = g.i1
            · subst hk1; simp [Ne.symm hc1]
            · by_cases hkc : k = c
              · subst hkc; simp [hk0, hk1]
              · simp [hk0, hk1, hkc]
        simp [hterm]

/-! ### 2. Artin braid group invariance of the Burau representation -/

theorem burauGen_mul_inv {n : ℕ} (g : BraidGen n) :
    burauGen g * burauGen g.inv = 1 := by
  have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
  have hgi0 : g.inv.i0 = g.i0 := rfl
  have hgi1 : g.inv.i1 = g.i1 := rfl
  have hginv_pos : g.inv.pos = !g.pos := rfl
  have hT : T 1 * T (-1) = (1 : LPoly) := by rw [← T_add, add_neg_cancel, T_zero]
  have hT' : T (-1) * T 1 = (1 : LPoly) := by rw [← T_add, neg_add_cancel, T_zero]
  apply Matrix.ext; intro r c
  rw [burauGen_mul_apply]
  simp only [burauGen_apply, hginv_pos, hgi0, hgi1, Matrix.one_apply]
  cases g.pos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · by_cases hr0 : r = g.i0
    · subst hr0
      by_cases hc0 : c = g.i0
      · subst hc0; simp [hne, Ne.symm hne]
      · simp [hc0, Ne.symm hc0, hne, Ne.symm hne]
    · by_cases hr1 : r = g.i1
      · subst hr1
        simp only [hr0, ↓reduceIte, hne, Ne.symm hne]
        by_cases hc0 : c = g.i0
        · subst hc0
          simp only [↓reduceIte, Ne.symm hne]
          calc
            (T (-1) : LPoly) * (1 - T 1) + (1 - T (-1)) * 1
              = 1 - T (-1) * T 1 := by ring
            _ = 0 := by rw [hT', sub_self]
        · by_cases hc1 : c = g.i1
          · subst hc1
            simp only [hc0, ↓reduceIte, mul_zero, add_zero]
            exact hT'
          · simp [hc0, hc1, Ne.symm hc0, Ne.symm hc1]
      · simp [hr0, hr1]
  · by_cases hr0 : r = g.i0
    · subst hr0
      simp only [↓reduceIte, hne, Ne.symm hne]
      by_cases hc0 : c = g.i0
      · subst hc0
        simp only [↓reduceIte, hne, mul_zero, zero_add]
        exact hT
      · by_cases hc1 : c = g.i1
        · subst hc1
          simp only [hc0, ↓reduceIte, hne]
          calc
            (1 - (T 1 : LPoly)) * 1 + T 1 * (1 - T (-1))
              = 1 - T 1 * T (-1) := by ring
            _ = 0 := by rw [hT, sub_self]
        · simp [hc0, hc1, Ne.symm hc0, Ne.symm hc1]
    · by_cases hr1 : r = g.i1
      · subst hr1
        simp only [hr0, ↓reduceIte]
        by_cases hc1 : c = g.i1
        · subst hc1; simp
        · simp [hc1, Ne.symm hc1]
      · simp [hr0, hr1]

theorem burauGen_far_comm {n : ℕ} (i j : ℕ) (hij : i + 2 ≤ j) (hj : j + 1 < n) :
    let gi := BraidGen.sigmaPos i (by omega : i + 1 < n)
    let gj := BraidGen.sigmaPos j hj
    burauGen gi * burauGen gj = burauGen gj * burauGen gi := by
  intro gi gj
  have h01 : gi.i0 ≠ gi.i1 := gi.i0_ne_i1
  have h23 : gj.i0 ≠ gj.i1 := gj.i0_ne_i1
  have h02 : gi.i0 ≠ gj.i0 := by intro h; have := congrArg Fin.val h; dsimp [gi, gj, BraidGen.i0, BraidGen.sigmaPos] at this; omega
  have h03 : gi.i0 ≠ gj.i1 := by intro h; have := congrArg Fin.val h; dsimp [gi, gj, BraidGen.i0, BraidGen.i1, BraidGen.sigmaPos] at this; omega
  have h12 : gi.i1 ≠ gj.i0 := by intro h; have := congrArg Fin.val h; dsimp [gi, gj, BraidGen.i0, BraidGen.i1, BraidGen.sigmaPos] at this; omega
  have h13 : gi.i1 ≠ gj.i1 := by intro h; have := congrArg Fin.val h; dsimp [gi, gj, BraidGen.i1, BraidGen.sigmaPos] at this; omega
  have hgi_pos : gi.pos = true := rfl
  have hgj_pos : gj.pos = true := rfl
  apply Matrix.ext; intro r c
  rw [burauGen_mul_apply, burauGen_mul_apply]
  simp only [burauGen_apply, hgi_pos, hgj_pos, ↓reduceIte]
  by_cases hr0 : r = gi.i0
  · subst hr0
    by_cases hc0 : c = gi.i0
    · subst hc0; simp [h01, Ne.symm h01, h02, h03, h12, h13]
    · by_cases hc1 : c = gi.i1
      · subst hc1; simp [h01, Ne.symm h01, h02, h03, h12, h13]
      · simp [hc0, hc1, Ne.symm hc0, Ne.symm hc1, h02, h03, h12, h13]
  · by_cases hr1 : r = gi.i1
    · subst hr1
      by_cases hc0 : c = gi.i0
      · subst hc0; simp [hr0, h02, h03, h12, h13]
      · simp [hr0, hc0, Ne.symm hc0, h02, h03, h12, h13]
    · by_cases hr2 : r = gj.i0
      · subst hr2
        by_cases hc2 : c = gj.i0
        · subst hc2; simp [hr0, hr1, h23, Ne.symm h23, Ne.symm h02, Ne.symm h12, Ne.symm h03, Ne.symm h13]
        · by_cases hc3 : c = gj.i1
          · subst hc3; simp [hr0, hr1, h23, Ne.symm h23, Ne.symm h02, Ne.symm h12, Ne.symm h03, Ne.symm h13]
          · simp [hr0, hr1, hc2, hc3, Ne.symm hc2, Ne.symm hc3, Ne.symm h02, Ne.symm h12, Ne.symm h03, Ne.symm h13]
      · by_cases hr3 : r = gj.i1
        · subst hr3
          by_cases hc2 : c = gj.i0
          · subst hc2; simp [hr0, hr1, hr2, Ne.symm h02, Ne.symm h12, Ne.symm h03, Ne.symm h13]
          · simp [hr0, hr1, hr2, hc2, Ne.symm hc2, Ne.symm h02, Ne.symm h12, Ne.symm h03, Ne.symm h13]
        · simp [hr0, hr1, hr2, hr3]

theorem burauGen_yang_baxter {n : ℕ} (i : ℕ) (hi : i + 2 < n) :
    let g1 := BraidGen.sigmaPos i (by omega : i + 1 < n)
    let g2 := BraidGen.sigmaPos (i + 1) hi
    burauGen g1 * (burauGen g2 * burauGen g1) = burauGen g2 * (burauGen g1 * burauGen g2) := by
  intro g1 g2
  let a : Fin n := g1.i0
  let b : Fin n := g1.i1
  let d : Fin n := g2.i1
  have hg1_i0 : g1.i0 = a := rfl
  have hg1_i1 : g1.i1 = b := rfl
  have hg2_i0 : g2.i0 = b := rfl
  have hg2_i1 : g2.i1 = d := rfl
  have hab : a ≠ b := g1.i0_ne_i1
  have hbd : b ≠ d := g2.i0_ne_i1
  have had : a ≠ d := by intro h; have := congrArg Fin.val h; dsimp [a, d, g1, g2, BraidGen.i0, BraidGen.i1, BraidGen.sigmaPos] at this; omega
  have hp1 : g1.pos = true := rfl
  have hp2 : g2.pos = true := rfl
  apply Matrix.ext; intro r c
  simp only [burauGen_mul_apply, burauGen_apply, hp1, hp2, hg1_i0, hg1_i1, hg2_i0, hg2_i1, ↓reduceIte]
  by_cases hra : r = a
  · subst hra
    simp only [↓reduceIte, hab, had, Ne.symm hab, Ne.symm had, Ne.symm hbd]
    by_cases hca : c = a
    · subst hca; simp [hab, had, Ne.symm had]; ring
    · by_cases hcb : c = b
      · subst hcb; simp [hab, Ne.symm hab, Ne.symm hbd]
      · by_cases hcd : c = d
        · subst hcd; simp [had, Ne.symm had, Ne.symm hbd]
        · simp [hca, hcb, hcd, Ne.symm hca, Ne.symm hcd]
  · by_cases hrb : r = b
    · subst hrb
      simp only [hra, ↓reduceIte, hab, had, Ne.symm had, Ne.symm hbd]
      by_cases hca : c = a
      · subst hca; simp [hab]
      · by_cases hcb : c = b
        · subst hcb; simp [hab, Ne.symm hab]
        · by_cases hcd : c = d
          · subst hcd; simp [had, Ne.symm had, Ne.symm hbd]
          · simp [hca, hcb, Ne.symm hca]
    · by_cases hrd : r = d
      · subst hrd
        simp only [hra, hrb, ↓reduceIte, hab, had, Ne.symm hab]
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca, Ne.symm hca]
      · simp only [hra, hrb, hrd, ↓reduceIte]

theorem BraidEquiv.burauWord_eq {n : ℕ} {w₁ w₂ : BraidWord n} (h : BraidEquiv w₁ w₂) :
    burauWord w₁ = burauWord w₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inv_cancel u v g =>
    simp only [List.append_assoc, List.cons_append, List.nil_append, burauWord_append,
      burauWord_cons]
    rw [← Matrix.mul_assoc (burauGen g), burauGen_mul_inv, Matrix.one_mul]
  | far_comm u v i j hij hj =>
    simp only [List.append_assoc, List.cons_append, List.nil_append, burauWord_append,
      burauWord_cons]
    rw [← Matrix.mul_assoc (burauGen _), burauGen_far_comm i j hij hj, Matrix.mul_assoc]
  | braid_rel u v i hi =>
    let g1 := BraidGen.sigmaPos i (by omega : i + 1 < n)
    let g2 := BraidGen.sigmaPos (i + 1) hi
    have hyb : burauGen g1 * (burauGen g2 * burauGen g1) =
        burauGen g2 * (burauGen g1 * burauGen g2) := burauGen_yang_baxter i hi
    simp only [List.append_assoc, List.cons_append, List.nil_append, burauWord_append,
      burauWord_cons]
    change burauWord u * (burauGen g1 * (burauGen g2 * (burauGen g1 * burauWord v))) =
      burauWord u * (burauGen g2 * (burauGen g1 * (burauGen g2 * burauWord v)))
    have hstep : burauGen g1 * (burauGen g2 * (burauGen g1 * burauWord v)) =
        burauGen g2 * (burauGen g1 * (burauGen g2 * burauWord v)) := by
      calc
        burauGen g1 * (burauGen g2 * (burauGen g1 * burauWord v))
          = (burauGen g1 * (burauGen g2 * burauGen g1)) * burauWord v := by
            simp [Matrix.mul_assoc]
        _ = (burauGen g2 * (burauGen g1 * burauGen g2)) * burauWord v := by rw [hyb]
        _ = burauGen g2 * (burauGen g1 * (burauGen g2 * burauWord v)) := by
            simp [Matrix.mul_assoc]
    rw [hstep]

theorem burauWord_mul_wordInv {n : ℕ} (u : BraidWord n) :
    burauWord u * burauWord (wordInv u) = 1 := by
  induction u with
  | nil => simp [wordInv]
  | cons g u ih =>
    simp only [wordInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      burauWord_cons, burauWord_append, burauWord_nil, Matrix.mul_one]
    calc
      (burauGen g * burauWord u) * (burauWord (wordInv u) * burauGen g.inv)
        = burauGen g * (burauWord u * burauWord (wordInv u)) * burauGen g.inv := by
          simp [Matrix.mul_assoc]
      _ = burauGen g * burauGen g.inv := by rw [ih, Matrix.mul_one]
      _ = 1 := burauGen_mul_inv g

theorem burauWord_wordInv_mul {n : ℕ} (u : BraidWord n) :
    burauWord (wordInv u) * burauWord u = 1 := by
  have hinv : wordInv (wordInv u) = u := by
    simp [wordInv, List.map_reverse, Function.comp_def]
  simpa [hinv] using burauWord_mul_wordInv (wordInv u)

/-! ### 3. The unnormalized Alexander minor and Markov I (conjugation) invariance -/

/-- The `(0, 0)`-cofactor of the Alexander matrix `A(w)` of Artin's knot group presentation
`⟨x₀, …, xₘ | xᵢ · β(xᵢ)⁻¹ = 1⟩` in `ℤ[T, T⁻¹]`. -/
noncomputable def alexMinor {m : ℕ} (w : BraidWord (m + 1)) : LPoly :=
  ((alexanderMatrix w).submatrix Fin.succ Fin.succ).det

theorem alexMinor_eq_det_one_sub_burau {m : ℕ} (w : BraidWord (m + 1)) :
    alexMinor w = ((1 - burauWord w).submatrix Fin.succ Fin.succ).det := by
  rw [alexMinor, alexanderMatrix_eq_one_sub_burau]

theorem BraidEquiv.alexMinor_eq {m : ℕ} {w₁ w₂ : BraidWord (m + 1)} (h : BraidEquiv w₁ w₂) :
    alexMinor w₁ = alexMinor w₂ := by
  rw [alexMinor_eq_det_one_sub_burau, alexMinor_eq_det_one_sub_burau, h.burauWord_eq]

/-- Right eigenvector `(1, …, 1)ᵀ` of `Ψ(w)`: every row of `burauWord w` sums to `1`. -/
theorem burauWord_row_sum {n : ℕ} (w : BraidWord n) (r : Fin n) :
    ∑ c : Fin n, burauWord w r c = 1 := by
  induction w generalizing r with
  | nil => simp [Matrix.one_apply]
  | cons g w ih =>
    simp only [burauWord_cons, burauGen_mul_apply]
    cases g.pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split_ifs
      · exact ih g.i1
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]; ring
      · exact ih r
    · split_ifs
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]; ring
      · exact ih g.i0
      · exact ih r

/-- Left eigenvector `(1, T, T², …, T^{n-1})` of `Ψ(w)`. -/
theorem burauWord_weighted_col_sum {n : ℕ} (w : BraidWord n) (c : Fin n) :
    ∑ r : Fin n, T (r.val : ℤ) * burauWord w r c = T (c.val : ℤ) := by
  induction w with
  | nil => simp [Matrix.one_apply]
  | cons g w ih =>
    have hstep : ∑ r : Fin n, (T (r.val : ℤ) * (burauGen g * burauWord w) r c -
        T (r.val : ℤ) * burauWord w r c) = 0 := by
      have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
      have hi1_val : (g.i1.val : ℤ) = (g.i0.val : ℤ) + 1 := Int.natCast_add g.idx 1
      have hT1 : (T (g.i1.val : ℤ) : LPoly) = T (g.i0.val : ℤ) * T 1 := by
        rw [hi1_val, T_add]
      have hT2 : (T (g.i1.val : ℤ) : LPoly) * T (-1) = T (g.i0.val : ℤ) := by
        rw [hT1, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
      let diff : Fin n → LPoly := fun r =>
        T (r.val : ℤ) * (burauGen g * burauWord w) r c - T (r.val : ℤ) * burauWord w r c
      have hdecomp : ∀ r : Fin n,
          diff r = (if r = g.i0 then diff g.i0 else 0) + (if r = g.i1 then diff g.i1 else 0) := by
        intro r
        by_cases hr0 : r = g.i0
        · subst hr0; simp only [↓reduceIte, hne, add_zero]
        · by_cases hr1 : r = g.i1
          · subst hr1; simp only [↓reduceIte, Ne.symm hne, zero_add]
          · simp only [hr0, hr1, ↓reduceIte, add_zero, diff, burauGen_mul_apply]
            cases g.pos <;> simp only [Bool.false_eq_true, ↓reduceIte, hr0, hr1, sub_self]
      change ∑ r : Fin n, diff r = 0
      rw [Finset.sum_congr rfl fun r _ => hdecomp r, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diff, burauGen_mul_apply]
      cases hpos : g.pos <;> simp only [Bool.false_eq_true, ↓reduceIte, hne, Ne.symm hne]
      · calc
          (T (g.i0.val : ℤ) * burauWord w g.i1 c - T (g.i0.val : ℤ) * burauWord w g.i0 c) +
            (T (g.i1.val : ℤ) * (T (-1) * burauWord w g.i0 c + (1 - T (-1)) * burauWord w g.i1 c) -
              T (g.i1.val : ℤ) * burauWord w g.i1 c)
            = (T (g.i1.val : ℤ) * T (-1) - T (g.i0.val : ℤ)) * burauWord w g.i0 c +
              (T (g.i0.val : ℤ) - T (g.i1.val : ℤ) * T (-1)) * burauWord w g.i1 c := by ring
          _ = 0 := by rw [hT2]; ring
      · rw [hT1]; ring
    rw [burauWord_cons]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hstep
    exact hstep.trans ih

private noncomputable def basisP (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) LPoly :=
  fun r c => if c = 0 then 1 else if r = c then 1 else 0

private noncomputable def basisPInv (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) LPoly :=
  fun r c => if c = 0 then (if r = 0 then 1 else -1) else if r = c then 1 else 0

private theorem basisP_mul_inv (m : ℕ) : basisP m * basisPInv m = 1 := by
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold basisP basisPInv
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    by_cases hr : r = 0
    · subst hr
      have h : ∀ k : Fin (m + 1),
          (if k = 0 then (1 : LPoly) else if 0 = k then 1 else 0) * (if k = 0 then 1 else -1) =
          if k = 0 then 1 else 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      simp_rw [h]; simp
    · have h : ∀ k : Fin (m + 1),
          (if k = 0 then (1 : LPoly) else if r = k then 1 else 0) * (if k = 0 then 1 else -1) =
          (if k = 0 then 1 else 0) + (if k = r then -1 else 0) := by
        intro k
        by_cases hk0 : k = 0
        · subst hk0; simp [hr, Ne.symm hr]
        · by_cases hkr : k = r
          · subst hkr; simp [hr]
          · simp [hk0, hkr, Ne.symm hkr]
      simp_rw [h]; rw [Finset.sum_add_distrib]; simp [hr]
  · simp only [hc, ↓reduceIte]
    have h : ∀ k : Fin (m + 1),
        (if k = 0 then (1 : LPoly) else if r = k then 1 else 0) * (if k = c then 1 else 0) =
        if k = c then (if r = c then 1 else 0) else 0 := by
      intro k
      by_cases hkc : k = c
      · subst hkc; simp [hc]
      · simp [hkc]
    simp_rw [h]; simp

private theorem basisPInv_mul (m : ℕ) : basisPInv m * basisP m = 1 := by
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold basisP basisPInv
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, mul_one]
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte]
      have h : ∀ k : Fin (m + 1),
          (if k = 0 then (1 : LPoly) else if 0 = k then 1 else 0) = if k = 0 then 1 else 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      simp_rw [h]; simp
    · have h : ∀ k : Fin (m + 1),
          (if k = 0 then (if r = 0 then (1 : LPoly) else -1) else if r = k then 1 else 0) =
          (if k = 0 then -1 else 0) + (if k = r then 1 else 0) := by
        intro k
        by_cases hk0 : k = 0
        · subst hk0; simp [hr, Ne.symm hr]
        · by_cases hkr : k = r
          · subst hkr; simp [hr]
          · simp [hk0, hkr, Ne.symm hkr]
      simp_rw [h]; rw [Finset.sum_add_distrib]; simp [hr]
  · simp only [hc, ↓reduceIte]
    have h : ∀ k : Fin (m + 1),
        (if k = 0 then (if r = 0 then (1 : LPoly) else -1) else if r = k then 1 else 0) *
          (if k = c then 1 else 0) =
        if k = c then (if r = c then 1 else 0) else 0 := by
      intro k
      by_cases hkc : k = c
      · subst hkc; simp [hc]
      · simp [hkc]
    simp_rw [h]; simp

private noncomputable def conjBurau {m : ℕ} (w : BraidWord (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) LPoly :=
  basisPInv m * burauWord w * basisP m

private theorem conjBurau_col_zero {m : ℕ} (w : BraidWord (m + 1)) (i : Fin m) :
    conjBurau w i.succ 0 = 0 := by
  have hcol : ∀ k : Fin (m + 1), (burauWord w * basisP m) k 0 = 1 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [basisP, ↓reduceIte, mul_one]
    exact burauWord_row_sum w k
  unfold conjBurau
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hcol, mul_one]
  unfold basisPInv
  have h : ∀ k : Fin (m + 1),
      (if k = 0 then (if i.succ = 0 then (1 : LPoly) else -1) else if i.succ = k then 1 else 0) =
      (if k = 0 then -1 else 0) + (if k = i.succ then 1 else 0) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
    · by_cases hki : k = i.succ
      · subst hki; simp [Fin.succ_ne_zero]
      · simp [hk0, hki, Ne.symm hki]
  simp_rw [h]; rw [Finset.sum_add_distrib]; simp

private noncomputable def redBurau {m : ℕ} (w : BraidWord (m + 1)) : Matrix (Fin m) (Fin m) LPoly :=
  (conjBurau w).submatrix Fin.succ Fin.succ

private theorem redBurau_nil {m : ℕ} : redBurau ([] : BraidWord (m + 1)) = 1 := by
  unfold redBurau conjBurau
  rw [burauWord_nil, Matrix.mul_one, basisPInv_mul]
  apply Matrix.ext; intro i j
  simp [Matrix.one_apply]

private theorem redBurau_append {m : ℕ} (u v : BraidWord (m + 1)) :
    redBurau (u ++ v) = redBurau u * redBurau v := by
  have hconj : conjBurau (u ++ v) = conjBurau u * conjBurau v := by
    unfold conjBurau
    rw [burauWord_append]
    calc
      basisPInv m * (burauWord u * burauWord v) * basisP m
        = basisPInv m * burauWord u * (basisP m * basisPInv m) * burauWord v * basisP m := by
          rw [basisP_mul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (basisPInv m * burauWord u * basisP m) * (basisPInv m * burauWord v * basisP m) := by
          simp [Matrix.mul_assoc]
  apply Matrix.ext; intro i j
  simp only [redBurau, Matrix.submatrix_apply, hconj, Matrix.mul_apply]
  rw [Fin.sum_univ_succ, conjBurau_col_zero u i, zero_mul, zero_add]

private noncomputable def scaleMat (m : ℕ) : Matrix (Fin m) (Fin m) LPoly :=
  fun i k => (if i = k then 1 else 0) + T ((k.val : ℤ) + 1)

private theorem one_sub_redBurau_eq_scaleMat_mul {m : ℕ} (w : BraidWord (m + 1)) :
    1 - redBurau w = scaleMat m * ((1 - burauWord w).submatrix Fin.succ Fin.succ) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) LPoly := 1 - burauWord w
  have hcol_wt : ∀ j : Fin m, -A 0 j.succ = ∑ k : Fin m, T ((k.val : ℤ) + 1) * A k.succ j.succ := by
    intro j
    have hsum : ∑ r : Fin (m + 1), T (r.val : ℤ) * A r j.succ = 0 := by
      simp only [A, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        burauWord_weighted_col_sum, sub_self]
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, Int.ofNat_zero, T_zero, one_mul, Fin.val_succ, Nat.cast_add,
      Nat.cast_one] at hsum
    calc
      -A 0 j.succ
        = -(A 0 j.succ + ∑ k : Fin m, T ((k.val : ℤ) + 1) * A k.succ j.succ) +
          ∑ k : Fin m, T ((k.val : ℤ) + 1) * A k.succ j.succ := by ring
      _ = ∑ k : Fin m, T ((k.val : ℤ) + 1) * A k.succ j.succ := by rw [hsum]; ring
  apply Matrix.ext; intro i j
  have hred : (1 - redBurau w) i j = A i.succ j.succ - A 0 j.succ := by
    have h1 : (basisPInv m * A * basisP m) i.succ j.succ =
        ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) LPoly) - conjBurau w) i.succ j.succ := by
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, basisPInv_mul]; rfl
    rw [show (1 - redBurau w) i j =
        ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) LPoly) - conjBurau w) i.succ j.succ by
      simp [redBurau, Matrix.one_apply, Fin.succ_inj]]
    rw [← h1, Matrix.mul_assoc, Matrix.mul_apply]
    have hAp : ∀ r : Fin (m + 1), (A * basisP m) r j.succ = A r j.succ := by
      intro r
      rw [Matrix.mul_apply]
      unfold basisP
      simp only [Fin.succ_ne_zero, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
    simp_rw [hAp]
    unfold basisPInv
    have hsplit : ∀ r : Fin (m + 1),
        (if r = 0 then (if i.succ = 0 then (1 : LPoly) else -1) else if i.succ = r then 1 else 0) *
          A r j.succ =
        (if r = 0 then -A 0 j.succ else 0) + (if r = i.succ then A i.succ j.succ else 0) := by
      intro r
      by_cases hr0 : r = 0
      · subst hr0; simp [Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
      · by_cases hri : r = i.succ
        · subst hri; simp [Fin.succ_ne_zero]
        · simp [hr0, hri, Ne.symm hri]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp [sub_eq_add_neg, add_comm]
  rw [hred, sub_eq_add_neg, hcol_wt j, Matrix.mul_apply]
  simp only [scaleMat, Matrix.submatrix_apply, A, add_mul, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem det_scaleMat_ne_zero (m : ℕ) : (scaleMat m).det ≠ 0 := by
  let Mpoly : Matrix (Fin m) (Fin m) (Polynomial ℤ) :=
    Matrix.of fun i k => (if i = k then 1 else 0) + Polynomial.X ^ (k.val + 1)
  have hmap : Polynomial.toLaurent.mapMatrix Mpoly = scaleMat m := by
    apply Matrix.ext; intro i k
    simp [Mpoly, scaleMat, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.toLaurent_X_pow,
      Nat.cast_add]
  have heval0 : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix Mpoly = 1 := by
    apply Matrix.ext; intro i k
    by_cases hik : i = k <;>
      simp [Mpoly, hik, Matrix.one_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        zero_pow (Nat.succ_ne_zero k.val)]
  have hdet_poly_ne : Mpoly.det ≠ 0 := by
    intro hzero
    have h1 : (Polynomial.evalRingHom (0 : ℤ)) Mpoly.det = 1 := by
      rw [RingHom.map_det, heval0, Matrix.det_one]
    rw [hzero, map_zero] at h1
    exact zero_ne_one h1
  rw [← hmap, ← RingHom.map_det]
  exact Polynomial.toLaurent_ne_zero.mpr hdet_poly_ne

/-- Markov Move I Invariance: conjugation (cyclic shift `u ++ v ↔ v ++ u`) leaves `alexMinor`
identically unchanged in `ℤ[T, T⁻¹]`. -/
theorem alexMinor_conj {m : ℕ} (u v : BraidWord (m + 1)) :
    alexMinor (u ++ v) = alexMinor (v ++ u) := by
  have hred_inv : redBurau u * redBurau (wordInv u) = 1 := by
    rw [← redBurau_append]
    have hbur : burauWord (u ++ wordInv u) = burauWord [] := by
      rw [burauWord_append, burauWord_mul_wordInv, burauWord_nil]
    have hconj_eq : redBurau (u ++ wordInv u) = redBurau [] := by
      simp only [redBurau, conjBurau, hbur]
    rw [hconj_eq, redBurau_nil]
  have hconj_red : 1 - redBurau (u ++ v) =
      redBurau u * (1 - redBurau (v ++ u)) * redBurau (wordInv u) := by
    simp only [redBurau_append, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    calc
      1 - redBurau u * redBurau v
        = redBurau u * redBurau (wordInv u) -
          redBurau u * redBurau v * (redBurau u * redBurau (wordInv u)) := by
            rw [hred_inv, Matrix.mul_one]
      _ = redBurau u * redBurau (wordInv u) -
          redBurau u * (redBurau v * redBurau u) * redBurau (wordInv u) := by
            simp [Matrix.mul_assoc]
  have hdet_red : (1 - redBurau (u ++ v)).det = (1 - redBurau (v ++ u)).det := by
    rw [hconj_red, Matrix.det_mul, Matrix.det_mul]
    have hdet_unit : (redBurau u).det * (redBurau (wordInv u)).det = 1 := by
      rw [← Matrix.det_mul, hred_inv, Matrix.det_one]
    calc
      (redBurau u).det * (1 - redBurau (v ++ u)).det * (redBurau (wordInv u)).det
        = (1 - redBurau (v ++ u)).det * ((redBurau u).det * (redBurau (wordInv u)).det) := by ring
      _ = (1 - redBurau (v ++ u)).det := by rw [hdet_unit, mul_one]
  rw [one_sub_redBurau_eq_scaleMat_mul, one_sub_redBurau_eq_scaleMat_mul,
    Matrix.det_mul, Matrix.det_mul] at hdet_red
  rw [alexMinor_eq_det_one_sub_burau, alexMinor_eq_det_one_sub_burau]
  exact mul_left_cancel₀ (det_scaleMat_ne_zero m) hdet_red

/-! ### 4. Orientation reversal invariance -/

private noncomputable def diagT (n : ℕ) : Matrix (Fin n) (Fin n) LPoly :=
  Matrix.diagonal (fun i => T (i.val : ℤ))

private theorem burauGen_transpose_mul_diagT {n : ℕ} (g : BraidGen n) :
    (burauGen g).transpose * diagT n = diagT n * burauGen g := by
  have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
  have hi1_val : (g.i1.val : ℤ) = (g.i0.val : ℤ) + 1 := Int.natCast_add g.idx 1
  have hT1 : (T (g.i1.val : ℤ) : LPoly) = T (g.i0.val : ℤ) * T 1 := by rw [hi1_val, T_add]
  have hT2 : (T (g.i0.val : ℤ) : LPoly) = T (g.i1.val : ℤ) * T (-1) := by
    rw [hT1, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  apply Matrix.ext; intro r c
  simp only [diagT, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    burauGen_apply]
  cases g.pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hr0 : r = g.i0
    · subst hr0
      by_cases hc0 : c = g.i0
      · subst hc0; simp [-T_mul, hne]
      · by_cases hc1 : c = g.i1
        · subst hc1; simp [-T_mul, Ne.symm hne]; rw [hT2]; ring
        · simp [-T_mul, hc0, hc1]
    · by_cases hr1 : r = g.i1
      · subst hr1
        by_cases hc0 : c = g.i0
        · subst hc0; simp [-T_mul, hr0]; rw [hT2]
        · by_cases hc1 : c = g.i1
          · subst hc1; simp [-T_mul, hr0]; ring
          · simp [-T_mul, hr0, hc0, hc1, Ne.symm hc1]
      · by_cases hrc : r = c
        · subst hrc; simp [-T_mul, hr0, hr1]
        · simp [-T_mul, hr0, hr1, hrc, Ne.symm hrc]
  · by_cases hr0 : r = g.i0
    · subst hr0
      by_cases hc0 : c = g.i0
      · subst hc0; simp [-T_mul]; ring
      · by_cases hc1 : c = g.i1
        · subst hc1; simp [-T_mul, hne, Ne.symm hne]; rw [hT1]
        · simp [-T_mul, hc0, hc1]
    · by_cases hr1 : r = g.i1
      · subst hr1
        by_cases hc0 : c = g.i0
        · subst hc0; simp [-T_mul, hr0, Ne.symm hne]; rw [hT1]; ring
        · by_cases hc1 : c = g.i1
          · subst hc1; simp [-T_mul, hr0]
          · simp [-T_mul, hr0, hc0, hc1]
      · by_cases hrc : r = c
        · subst hrc; simp [-T_mul, hr0, hr1]
        · simp [-T_mul, hr0, hr1, hrc, Ne.symm hrc]

private theorem burauWord_reverse_transpose_mul_diagT {n : ℕ} (w : BraidWord n) :
    (burauWord w.reverse).transpose * diagT n = diagT n * burauWord w := by
  induction w with
  | nil => simp [Matrix.transpose_one]
  | cons g w ih =>
    simp only [List.reverse_cons, burauWord_append, burauWord_cons, burauWord_nil, Matrix.mul_one,
      Matrix.transpose_mul]
    calc
      (burauGen g).transpose * (burauWord w.reverse).transpose * diagT n
        = (burauGen g).transpose * ((burauWord w.reverse).transpose * diagT n) := by
          rw [Matrix.mul_assoc]
      _ = ((burauGen g).transpose * diagT n) * burauWord w := by
          rw [ih, Matrix.mul_assoc]
      _ = diagT n * (burauGen g * burauWord w) := by
          rw [burauGen_transpose_mul_diagT, Matrix.mul_assoc]

/-- Orientation Reversal Invariance: reversing a braid word leaves `alexMinor` identically
unchanged in `ℤ[T, T⁻¹]`. -/
theorem alexMinor_reverse {m : ℕ} (w : BraidWord (m + 1)) :
    alexMinor w.reverse = alexMinor w := by
  let S : Matrix (Fin m) (Fin m) LPoly := (1 - burauWord w).submatrix Fin.succ Fin.succ
  let Srev : Matrix (Fin m) (Fin m) LPoly := (1 - burauWord w.reverse).submatrix Fin.succ Fin.succ
  let D' : Matrix (Fin m) (Fin m) LPoly := Matrix.diagonal (fun i : Fin m => T ((i.val : ℤ) + 1))
  have hrel : Srev.transpose * D' = D' * S := by
    have hfull : (1 - burauWord w.reverse).transpose * diagT (m + 1) =
        diagT (m + 1) * (1 - burauWord w) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, burauWord_reverse_transpose_mul_diagT]
    apply Matrix.ext; intro i j
    have hij := congrFun (congrFun hfull i.succ) j.succ
    simp only [diagT, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.one_apply, Fin.succ_inj, Fin.val_succ, Nat.cast_add,
      Nat.cast_one] at hij
    dsimp only [S, Srev, D']
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Fin.succ_inj]
    by_cases hji : j = i
    · subst hji; simpa using hij
    · have hij_ne : i ≠ j := Ne.symm hji
      simpa [hji, hij_ne] using hij
  have hdetD : D'.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    exact (isUnit_T ((i.val : ℤ) + 1)).ne_zero
  have hdet_eq : D'.det * Srev.det = D'.det * S.det := by
    have h := congrArg Matrix.det hrel
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm Srev.det D'.det] at h
    exact h
  rw [alexMinor_eq_det_one_sub_burau, alexMinor_eq_det_one_sub_burau]
  exact mul_left_cancel₀ hdetD hdet_eq

/-! ### 5. Markov II (stabilization) invariance -/

private noncomputable def liftMat {n : ℕ} (M : Matrix (Fin n) (Fin n) LPoly) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) LPoly :=
  Fin.lastCases
    (Fin.lastCases 1 (fun _ => 0))
    (fun i => Fin.lastCases 0 (fun j => M i j))

@[simp]
private theorem liftMat_castSucc_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) LPoly)
    (i j : Fin n) : liftMat M i.castSucc j.castSucc = M i j := by
  simp [liftMat]

@[simp]
private theorem liftMat_castSucc_last {n : ℕ} (M : Matrix (Fin n) (Fin n) LPoly) (i : Fin n) :
    liftMat M i.castSucc (Fin.last n) = 0 := by
  simp [liftMat]

@[simp]
private theorem liftMat_last_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) LPoly) (j : Fin n) :
    liftMat M (Fin.last n) j.castSucc = 0 := by
  simp [liftMat]

@[simp]
private theorem liftMat_last_last {n : ℕ} (M : Matrix (Fin n) (Fin n) LPoly) :
    liftMat M (Fin.last n) (Fin.last n) = 1 := by
  simp [liftMat]

private theorem burauWord_liftWord {n : ℕ} (w : BraidWord n) :
    burauWord (liftWord w) = liftMat (burauWord w) := by
  induction w with
  | nil =>
    apply Matrix.ext; intro r c
    refine Fin.lastCases ?_ (fun i => ?_) r <;>
      refine Fin.lastCases ?_ (fun j => ?_) c <;>
      simp [liftWord, Matrix.one_apply, Fin.castSucc_inj, Fin.ne_of_lt (Fin.castSucc_lt_last _),
        Fin.ne_of_gt (Fin.castSucc_lt_last _)]
  | cons g w ih =>
    change burauGen g.castSucc * burauWord (liftWord w) = liftMat (burauGen g * burauWord w)
    rw [ih]
    have hi0 : g.castSucc.i0 = g.i0.castSucc := rfl
    have hi1 : g.castSucc.i1 = g.i1.castSucc := rfl
    have hpos_eq : g.castSucc.pos = g.pos := rfl
    apply Matrix.ext; intro r c
    rw [burauGen_mul_apply, hpos_eq, hi0, hi1]
    refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c
    · have hne0 : Fin.last n ≠ g.i0.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last _)
      have hne1 : Fin.last n ≠ g.i1.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last _)
      cases g.pos <;> simp [hne0, hne1]
    · have hne0 : Fin.last n ≠ g.i0.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last _)
      have hne1 : Fin.last n ≠ g.i1.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last _)
      cases g.pos <;> simp [hne0, hne1]
    · cases g.pos <;> simp [Fin.castSucc_inj]
    · simp only [liftMat_castSucc_castSucc, burauGen_mul_apply, Fin.castSucc_inj]

/-- Markov Move II Invariance: positive stabilization leaves `alexMinor` unchanged, while negative
stabilization multiplies `alexMinor` by the monomial unit `T⁻¹`. -/
theorem alexMinor_stab {m : ℕ} (w : BraidWord (m + 1)) (pos : Bool) :
    alexMinor (liftWord w ++ [lastGen m pos]) =
      (if pos then 1 else T (-1)) * alexMinor w := by
  rw [alexMinor_eq_det_one_sub_burau, alexMinor_eq_det_one_sub_burau]
  cases m with
  | zero =>
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons g _ => exact absurd g.h_idx (by omega)
    subst hw
    rw [Matrix.det_fin_zero, mul_one, Matrix.det_fin_one]
    simp only [liftWord, List.map_nil, List.nil_append, burauWord_cons, burauWord_nil,
      Matrix.mul_one, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Matrix.sub_apply,
      Matrix.one_apply, burauGen_apply]
    cases pos <;> simp [lastGen, BraidGen.i0, BraidGen.i1]
  | succ k =>
    let M : Matrix (Fin (k + 2)) (Fin (k + 2)) LPoly := burauWord w
    let gl : BraidGen (k + 3) := lastGen (k + 1) pos
    let S : Matrix (Fin (k + 1)) (Fin (k + 1)) LPoly := (1 - M).submatrix Fin.succ Fin.succ
    let S' : Matrix (Fin (k + 2)) (Fin (k + 2)) LPoly :=
      (1 - (liftMat M * burauGen gl)).submatrix Fin.succ Fin.succ
    have hbw : burauWord (liftWord w ++ [gl]) = liftMat M * burauGen gl := by
      rw [burauWord_append, burauWord_cons, burauWord_nil, Matrix.mul_one, burauWord_liftWord]
    rw [show lastGen (k + 1) pos = gl from rfl, hbw]
    change S'.det = (if pos then 1 else T (-1)) * S.det
    let a : Fin (k + 2) := Fin.castSucc (Fin.last k)
    let b : Fin (k + 2) := Fin.last (k + 1)
    have hab : a ≠ b := Fin.ne_of_lt (Fin.castSucc_lt_last _)
    have hgl0 : gl.i0 = a.succ := by
      ext; simp [gl, lastGen, BraidGen.i0, a]
    have hgl1 : gl.i1 = b.succ := by
      ext; simp [gl, lastGen, BraidGen.i1, b]
    have hb_succ : b.succ = Fin.last (k + 2) := by
      ext; simp [b]
    have ha_succ : a.succ = (Fin.last (k + 1)).castSucc := by
      ext; simp [a]
    let E : Matrix (Fin (k + 2)) (Fin (k + 2)) LPoly :=
      Matrix.of fun r c => (if r = c then 1 else 0) + (if r = b ∧ c = a then 1 else 0)
    have hE_lower : E.IsLowerTriangular := by
      intro r c hrc
      have hne : r ≠ c := ne_of_lt hrc
      have hnot : ¬(r = b ∧ c = a) := by
        rintro ⟨rfl, rfl⟩
        exact not_lt_of_ge (Fin.le_last a) hrc
      simp [E, hne, hnot]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular E hE_lower]
      refine Finset.prod_eq_one fun i _ => ?_
      have hnot : ¬(i = b ∧ i = a) := by rintro ⟨rfl, h⟩; exact hab h.symm
      simp [E, hnot]
    let N : Matrix (Fin (k + 2)) (Fin (k + 2)) LPoly := S' * E
    have hN_apply : ∀ r c : Fin (k + 2), N r c = S' r c + (if c = a then S' r b else 0) := by
      intro r c
      dsimp only [N]
      rw [Matrix.mul_apply]
      simp only [E, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      by_cases hca : c = a
      · subst hca
        have h : ∀ x : Fin (k + 2), (if x = b ∧ a = a then S' r x else 0) =
            if x = b then S' r b else 0 := by
          intro x; by_cases hxb : x = b <;> simp [hxb]
        simp [h]
      · simp [hca]
    have hN_last : ∀ c : Fin (k + 2),
        N b c = if c = b then (if pos then 1 else T (-1)) else 0 := by
      intro c
      rw [hN_apply]
      have hgl_pos : gl.pos = pos := rfl
      dsimp only [S']
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
        mul_burauGen_apply, hgl_pos, hgl0, hgl1, Fin.succ_inj]
      rw [hb_succ, ha_succ]
      simp only [liftMat_last_castSucc, liftMat_last_last]
      by_cases hcb : c = b
      · subst hcb
        simp only [Ne.symm hab, ↓reduceIte, add_zero]
        cases pos <;> simp <;> ring
      · by_cases hca : c = a
        · subst hca
          simp only [hab, Ne.symm hab, ↓reduceIte]
          cases pos <;> simp <;> ring
        · have hc_ne1 : c.succ ≠ Fin.last (k + 2) := by
            rw [← hb_succ]; exact fun h => hcb (Fin.succ_inj.mp h)
          obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hc_ne1
          simp only [hcb, Ne.symm hcb, hca, ↓reduceIte, add_zero]
          rw [← hj, liftMat_last_castSucc]
          cases pos <;> simp
    have hN_sub : N.submatrix Fin.castSucc Fin.castSucc = S := by
      apply Matrix.ext; intro i j
      simp only [Matrix.submatrix_apply, hN_apply]
      have hgl_pos : gl.pos = pos := rfl
      have hisucc : i.castSucc.succ = i.succ.castSucc := by ext; simp
      have hjsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
      have hj_ne_b : j.castSucc ≠ b := Fin.ne_of_lt (Fin.castSucc_lt_last j)
      have hi_ne_b : i.castSucc ≠ b := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      by_cases hja : j.castSucc = a
      · have hj_last : j = Fin.last k := Fin.castSucc_inj.mp hja
        have hj_succ_last : j.succ = Fin.last (k + 1) := by ext; simp [hj_last]
        have hi_eq : (i.castSucc = a) ↔ (i = j) := by
          dsimp [a]; rw [hj_last, Fin.castSucc_inj]
        dsimp only [S', S]
        simp only [hja, ↓reduceIte, Matrix.submatrix_apply, Matrix.sub_apply,
          Matrix.one_apply, mul_burauGen_apply, hgl_pos, hgl0, hgl1, Fin.succ_inj,
          Ne.symm hab, hi_ne_b, hi_eq]
        rw [hisucc, ha_succ, hb_succ, liftMat_castSucc_castSucc, liftMat_castSucc_last,
          hj_succ_last]
        cases pos <;> simp <;> ring
      · dsimp only [S', S]
        simp only [hja, hj_ne_b, ↓reduceIte, add_zero, Matrix.submatrix_apply, Matrix.sub_apply,
          Matrix.one_apply, mul_burauGen_apply, hgl_pos, hgl0, hgl1, Fin.succ_inj, Fin.castSucc_inj]
        rw [hisucc, hjsucc, liftMat_castSucc_castSucc]
        cases pos <;> rfl
    have hN_det : N.det = (if pos then 1 else T (-1)) * S.det := by
      rw [Matrix.det_succ_row N b]
      have hterm : ∀ j : Fin (k + 2),
          (-1 : LPoly) ^ (b.val + j.val) * N b j * (N.submatrix b.succAbove j.succAbove).det =
          if j = b then (if pos then 1 else T (-1)) * S.det else 0 := by
        intro j
        rw [hN_last j]
        by_cases hjb : j = b
        · subst hjb
          have hsign : (-1 : LPoly) ^ (b.val + b.val) = 1 := by
            rw [← two_mul, pow_mul, neg_one_sq, one_pow]
          have hsub : N.submatrix b.succAbove b.succAbove = S := by
            dsimp [b]; rw [Fin.succAbove_last]; exact hN_sub
          simp [hsign, hsub]
        · simp [hjb]
      simp_rw [hterm]; simp
    have hdet_mul : N.det = S'.det := by
      dsimp [N]; rw [Matrix.det_mul, hE_det, mul_one]
    exact hdet_mul.symm.trans hN_det

/-! ### 6. Evaluation at `T = 1` for single-cycle braids (knots) -/

/-- Ring homomorphism `ℤ[T, T⁻¹] →+* ℤ` evaluating at `T = 1`. -/
noncomputable def evalAtOne : LPoly →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

@[simp]
theorem evalAtOne_T (k : ℤ) : evalAtOne (T k) = 1 := by
  simp [evalAtOne]

@[simp]
theorem evalAtOne_C (c : ℤ) : evalAtOne (C c) = c := by
  simp [evalAtOne]

@[simp]
theorem evalAtOne_toLaurent (p : Polynomial ℤ) :
    evalAtOne (Polynomial.toLaurent p) = p.eval 1 := by
  rw [evalAtOne, LaurentPolynomial.eval₂_toLaurent]
  rfl

private theorem evalAtOne_burauWord {n : ℕ} (w : BraidWord n) (r c : Fin n) :
    evalAtOne (burauWord w r c) = if strandPerm w r = c then 1 else 0 := by
  induction w generalizing r c with
  | nil =>
    by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  | cons g w ih =>
    have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
    have hgp : genPerm g = Equiv.swap g.i0 g.i1 := rfl
    rw [burauWord_cons, burauGen_mul_apply, strandPerm_cons, Equiv.Perm.mul_apply, hgp]
    cases g.pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hr0 : r = g.i0
      · subst hr0; simp [ih]
      · by_cases hr1 : r = g.i1
        · subst hr1; simp [hr0, ih]
        · simp [hr0, hr1, ih, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
    · by_cases hr0 : r = g.i0
      · subst hr0; simp [ih]
      · by_cases hr1 : r = g.i1
        · subst hr1; simp [hr0, ih]
        · simp [hr0, hr1, ih, Equiv.swap_apply_of_ne_of_ne hr0 hr1]

private theorem det_singleCycle_laplacian {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (hcyc : IsSingleCycle π) :
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun r c => if π r = c then 1 else 0
    ((1 - P).submatrix Fin.succ Fin.succ).det = 1 := by
  intro P
  let x0 : Fin (m + 1) := 0
  let f : Fin (m + 1) → Fin (m + 1) := fun k => (π ^ k.val) x0
  have hno_small_period : ∀ d : ℕ, 0 < d → d ≤ m → (π ^ d) x0 ≠ x0 := by
    intro d hd_pos hd_le hfix
    have hmod : ∀ r : ℕ, (π ^ r) x0 = (π ^ (r % d)) x0 := by
      intro r
      have hdiv : r = r % d + d * (r / d) := (Nat.mod_add_div r d).symm
      have hpow_d : ∀ q : ℕ, ((π ^ d) ^ q) x0 = x0 := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Equiv.Perm.mul_apply, hpow_d]
    let S : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m)
    have hsub : Finset.univ ⊆ S.image f := by
      intro y _
      obtain ⟨r, hr⟩ := hcyc x0 y
      rw [Finset.mem_image]
      have hlt : r % d < m + 1 := Nat.lt_of_lt_of_le (Nat.mod_lt r hd_pos) (by omega)
      refine ⟨⟨r % d, hlt⟩, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hlast
        have := congrArg Fin.val hlast
        dsimp at this
        have := Nat.mod_lt r hd_pos
        omega
      · dsimp [f]; rw [← hmod r, hr]
    have hcard := Finset.card_le_card hsub
    have himg := Finset.card_image_le (s := S) (f := f)
    have hScard : S.card = m := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have huniv : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := by simp
    omega
  have hcancel_pow : ∀ (t : ℕ) (z : Fin (m + 1)), (π⁻¹ ^ t) ((π ^ t) z) = z := by
    intro t z
    change ((π⁻¹ ^ t * π ^ t) z) = z
    rw [inv_pow, inv_mul_cancel]
    rfl
  have hf_lt_ne : ∀ a b : Fin (m + 1), a.val < b.val → f a ≠ f b := by
    intro a b hlt hab
    have hfix : (π ^ (b.val - a.val)) x0 = x0 := by
      have hb_eq : b.val = a.val + (b.val - a.val) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
      dsimp [f] at hab
      rw [hb_eq, pow_add, Equiv.Perm.mul_apply] at hab
      have h1 := congrArg (⇑(π⁻¹ ^ a.val)) hab.symm
      rw [hcancel_pow, hcancel_pow] at h1
      exact h1
    exact hno_small_period (b.val - a.val) (by omega) (by omega) hfix
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact absurd hab (hf_lt_ne a b hlt)
    · exact Fin.ext heq
    · exact absurd hab.symm (hf_lt_ne b a hgt)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective f hf_bij
  have hτ_apply : ∀ k : Fin (m + 1), τ k = (π ^ k.val) x0 := fun _ => rfl
  have hτ0 : τ 0 = 0 := by simp [hτ_apply, x0]
  have hpow_full : (π ^ (m + 1)) x0 = x0 := by
    obtain ⟨k, hk⟩ := τ.surjective ((π ^ (m + 1)) x0)
    rw [hτ_apply] at hk
    by_cases hk0 : k.val = 0
    · simpa [hk0] using hk.symm
    · exfalso
      have hlt : k.val < m + 1 := k.isLt
      have hfix : (π ^ (m + 1 - k.val)) x0 = x0 := by
        have hm_eq : m + 1 = k.val + (m + 1 - k.val) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
        have hrhs : (π ^ (m + 1)) x0 = (π ^ k.val) ((π ^ (m + 1 - k.val)) x0) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, ← hm_eq]
        rw [hrhs] at hk
        have h1 := congrArg (⇑(π⁻¹ ^ k.val)) hk.symm
        rw [hcancel_pow, hcancel_pow] at h1
        exact h1
      exact hno_small_period (m + 1 - k.val) (by omega) (by omega) hfix
  have hsucc_ne0 : ∀ a : Fin m, τ a.succ ≠ 0 := by
    intro a h
    exact Fin.succ_ne_zero a (τ.injective (h.trans hτ0.symm))
  have hsymm_ne0 : ∀ b : Fin m, τ.symm b.succ ≠ 0 := by
    intro b h
    have := congrArg τ h
    rw [Equiv.apply_symm_apply, hτ0] at this
    exact Fin.succ_ne_zero b this
  let τ' : Equiv.Perm (Fin m) :=
    { toFun := fun a => (τ a.succ).pred (hsucc_ne0 a)
      invFun := fun b => (τ.symm b.succ).pred (hsymm_ne0 b)
      left_inv := fun a => by simp [Fin.succ_pred]
      right_inv := fun b => by simp [Fin.succ_pred] }
  have hτ'_succ : ∀ a : Fin m, (τ' a).succ = τ a.succ := fun a => Fin.succ_pred (τ a.succ) (hsucc_ne0 a)
  let S : Matrix (Fin m) (Fin m) ℤ := (1 - P).submatrix Fin.succ Fin.succ
  rw [← Matrix.det_submatrix_equiv_self τ' S]
  have hno_hit : ∀ a b : Fin m, b ≤ a → π (τ a.succ) ≠ τ b.succ := by
    intro a b hba hhit
    by_cases hlast : a.val + 1 = m
    · have h1 : π (τ a.succ) = x0 := by
        rw [hτ_apply, Fin.val_succ, ← Equiv.Perm.mul_apply, ← pow_succ',
          show a.val + 1 + 1 = m + 1 by omega, hpow_full]
      rw [h1] at hhit
      exact hsucc_ne0 b hhit.symm
    · have hlt : a.val + 2 < m + 1 := by omega
      let next : Fin (m + 1) := ⟨a.val + 2, hlt⟩
      have h1 : π (τ a.succ) = τ next := by
        rw [hτ_apply, hτ_apply, Fin.val_succ, ← Equiv.Perm.mul_apply, ← pow_succ']
      rw [h1] at hhit
      have hidx := congrArg Fin.val (τ.injective hhit)
      dsimp [next] at hidx
      have : b.val ≤ a.val := hba
      omega
  have hupper : (S.submatrix τ' τ').IsUpperTriangular := by
    intro a b hba
    have hne : a ≠ b := ne_of_gt hba
    have hne' : τ a.succ ≠ τ b.succ := fun h => hne (Fin.succ_inj.mp (τ.injective h))
    have hnh : π (τ a.succ) ≠ τ b.succ := hno_hit a b (le_of_lt hba)
    dsimp only [S]
    simp [P, hτ'_succ, hne', hnh]
  rw [Matrix.det_of_isUpperTriangular hupper]
  refine Finset.prod_eq_one fun a _ => ?_
  have hnh : π (τ a.succ) ≠ τ a.succ := hno_hit a a (le_refl a)
  dsimp only [S]
  simp [P, hτ'_succ, hnh]

/-- For every closed braid `w` representing a knot (1-component link), the unnormalized Alexander
minor evaluates at `T = 1` to `+1` (and in particular is nonzero). -/
theorem evalAtOne_alexMinor_eq_one {m : ℕ} (w : BraidWord (m + 1))
    (hknot : IsSingleCycle (strandPerm w)) :
    evalAtOne (alexMinor w) = 1 := by
  rw [alexMinor_eq_det_one_sub_burau, RingHom.map_det]
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun r c => if strandPerm w r = c then 1 else 0
  have hmat : evalAtOne.mapMatrix ((1 - burauWord w).submatrix Fin.succ Fin.succ) =
      (1 - P).submatrix Fin.succ Fin.succ := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j <;>
      simp [P, hij, evalAtOne_burauWord, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.one_apply, Fin.succ_inj]
  rw [hmat]
  exact det_singleCycle_laplacian (strandPerm w) hknot

theorem alexMinor_ne_zero {m : ℕ} (w : BraidWord (m + 1))
    (hknot : IsSingleCycle (strandPerm w)) :
    alexMinor w ≠ 0 := by
  intro h0
  have h1 := evalAtOne_alexMinor_eq_one w hknot
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-! ### 7. Canonical shift normalization `ℤ[T, T⁻¹] → ℤ[X]` -/

/-- Minimum exponent in the support of a Laurent polynomial (or `0` for `0`). -/
noncomputable def minExp (f : LPoly) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.min' h else 0

/-- Shift a Laurent polynomial `f ∈ ℤ[T, T⁻¹]` by `T^{-minExp f}` into an ordinary polynomial
in `ℤ[X]` whose constant term is nonzero whenever `f ≠ 0`. -/
noncomputable def normalizeLaurent (f : LPoly) : Polynomial ℤ :=
  LaurentPolynomial.trunc (f * T (-minExp f))

private theorem coeff_mul_T (f : LPoly) (r k : ℤ) :
    (f * T r).coeff k = f.coeff (k - r) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul]
    change (p * T r).coeff k + (q * T r).coeff k = p.coeff (k - r) + q.coeff (k - r)
    rw [hp, hq]
  | C_mul_T n a =>
    rw [mul_T_assoc, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    change Finsupp.single (n + r) a k = Finsupp.single n a (k - r)
    simp only [Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

private theorem coeff_trunc (g : LPoly) (d : ℕ) :
    (LaurentPolynomial.trunc g).coeff d = g.coeff (d : ℤ) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    rfl
  | C_mul_T n a =>
    rw [trunc_C_mul_T]
    rw [← single_eq_C_mul_T]
    change (if 0 ≤ n then Polynomial.monomial n.toNat a else 0).coeff d = Finsupp.single n a (d : ℤ)
    split_ifs with hn
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs <;> first | rfl | omega
    · simp only [Polynomial.coeff_zero, Finsupp.single_apply]
      split_ifs <;> first | rfl | omega

private theorem coeff_toLaurent_apply (p : Polynomial ℤ) (k : ℤ) :
    (Polynomial.toLaurent p).coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (Polynomial.toLaurent p).coeff k + (Polynomial.toLaurent q).coeff k = _
    rw [hp, hq]
    split_ifs <;> simp
  | monomial d a =>
    rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T]
    change Finsupp.single (d : ℤ) a k = if 0 ≤ k then (Polynomial.monomial d a).coeff k.toNat else 0
    simp only [Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

theorem toLaurent_normalizeLaurent (f : LPoly) :
    Polynomial.toLaurent (normalizeLaurent f) = f * T (-minExp f) := by
  by_cases hf : f = 0
  · subst hf; simp [normalizeLaurent]
  · have hsupp : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hc
      exact hf (LaurentPolynomial.ext fun k => by rw [hc]; rfl)
    ext k
    rw [normalizeLaurent, coeff_toLaurent_apply]
    split_ifs with hk
    · rw [coeff_trunc, Int.toNat_of_nonneg hk]
    · rw [coeff_mul_T, sub_neg_eq_add]
      have hlt : k + minExp f < f.coeff.support.min' hsupp := by
        simp only [minExp, hsupp, ↓reduceDIte]
        omega
      symm
      by_contra hne
      have hmem : k + minExp f ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
      exact not_le_of_gt hlt (Finset.min'_le _ _ hmem)

theorem normalizeLaurent_mul_T (f : LPoly) (r : ℤ) :
    normalizeLaurent (f * T r) = normalizeLaurent f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hfr : f * T r ≠ 0 := fun h => hf ((mul_eq_zero.mp h).resolve_right (isUnit_T r).ne_zero)
    have hsupp : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hc
      exact hf (LaurentPolynomial.ext fun k => by rw [hc]; rfl)
    have hsupp_r : (f * T r).coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hc
      exact hfr (LaurentPolynomial.ext fun k => by rw [hc]; rfl)
    have hmin : minExp (f * T r) = minExp f + r := by
      simp only [minExp, hsupp, hsupp_r, ↓reduceDIte]
      apply le_antisymm
      · apply Finset.min'_le
        rw [Finsupp.mem_support_iff, coeff_mul_T, add_sub_cancel_right]
        exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
      · have hmem := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp_r)
        rw [coeff_mul_T] at hmem
        have hle' : f.coeff.support.min' hsupp ≤ (f * T r).coeff.support.min' hsupp_r - r :=
          Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hmem)
        omega
    unfold normalizeLaurent
    rw [hmin, mul_T_assoc]
    have hexp : r + -(minExp f + r) = -minExp f := by omega
    rw [hexp]

theorem normalizeLaurent_toLaurent {p : Polynomial ℤ} (hp : p.coeff 0 ≠ 0) :
    normalizeLaurent (Polynomial.toLaurent p) = p := by
  have hf0 : (Polynomial.toLaurent p).coeff 0 ≠ 0 := by
    rw [coeff_toLaurent_apply]; simpa using hp
  have hmem0 : (0 : ℤ) ∈ (Polynomial.toLaurent p).coeff.support := Finsupp.mem_support_iff.mpr hf0
  have hsupp : (Polynomial.toLaurent p).coeff.support.Nonempty := ⟨0, hmem0⟩
  have hmin0 : minExp (Polynomial.toLaurent p) = 0 := by
    simp only [minExp, hsupp, ↓reduceDIte]
    apply le_antisymm (Finset.min'_le _ 0 hmem0)
    have hmem := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
    rw [coeff_toLaurent_apply] at hmem
    split_ifs at hmem with hnonneg
    · exact hnonneg
    · exact absurd rfl hmem
  unfold normalizeLaurent
  rw [hmin0, neg_zero, T_zero, mul_one]
  exact Polynomial.trunc_toLaurent p

theorem eval_one_normalizeLaurent (f : LPoly) :
    (normalizeLaurent f).eval 1 = evalAtOne f := by
  rw [← evalAtOne_toLaurent, toLaurent_normalizeLaurent, map_mul, evalAtOne_T, mul_one]

theorem coeff_zero_normalizeLaurent_ne_zero {f : LPoly} (hf : f ≠ 0) :
    (normalizeLaurent f).coeff 0 ≠ 0 := by
  have hsupp : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hc
    exact hf (LaurentPolynomial.ext fun k => by rw [hc]; rfl)
  rw [normalizeLaurent, coeff_trunc, coeff_mul_T]
  simp only [Nat.cast_zero, zero_sub, neg_neg, minExp, hsupp, ↓reduceDIte]
  exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)

/-! ### 8. The Alexander polynomial invariant on `OrientedKnot` and `Knot` -/

/-- Normalized Alexander polynomial `Δ(X) ∈ ℤ[X]` of a closed braid (with `Δ(0) ≠ 0` and
`Δ(1) = 1` for every knot). -/
noncomputable def braidAlexanderPoly (B : ClosedBraid) : Polynomial ℤ :=
  normalizeLaurent (alexMinor B.word)

/-- Topological invariance: `braidAlexanderPoly` is invariant under all unoriented Markov moves
(Artin braid relations, Markov conjugation, positive/negative Markov stabilization, and
orientation reversal). -/
theorem MarkovEquiv.braidAlexanderPoly_eq {B₁ B₂ : ClosedBraid} (h : MarkovEquiv B₁ B₂) :
    braidAlexanderPoly B₁ = braidAlexanderPoly B₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | braid hb =>
    simp only [braidAlexanderPoly, hb.alexMinor_eq]
  | conj m u v =>
    simp only [braidAlexanderPoly, alexMinor_conj]
  | stab m w pos =>
    simp only [braidAlexanderPoly, alexMinor_stab]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, T_mul, normalizeLaurent_mul_T]
    · simp only [↓reduceIte, one_mul]
  | rev m w =>
    simp only [braidAlexanderPoly, alexMinor_reverse]

/-- The Alexander polynomial `Δ_K ∈ ℤ[X]` of an oriented tame knot `K`, normalized so that
`Δ_K(0) ≠ 0` and `Δ_K(1) = 1`. -/
noncomputable def orientedAlexanderPolynomial : OrientedKnot → Polynomial ℤ :=
  Quotient.lift (fun B : KnotBraid => braidAlexanderPoly B.1)
    (fun _ _ h => h.toMarkovEquiv.braidAlexanderPoly_eq)

/-- The Alexander polynomial `Δ_K ∈ ℤ[X]` of an unoriented tame knot `K`, normalized so that
`Δ_K(0) ≠ 0` and `Δ_K(1) = 1` (matching the normalization `2t² - 3t + 2` in Conjecture 158). -/
noncomputable def alexanderPolynomial : Knot → Polynomial ℤ :=
  Quotient.lift (fun B : KnotBraid => braidAlexanderPoly B.1)
    (fun _ _ h => h.braidAlexanderPoly_eq)

@[simp]
theorem alexanderPolynomial_toKnot (K : OrientedKnot) :
    alexanderPolynomial K.toKnot = orientedAlexanderPolynomial K := by
  induction K using Quotient.inductionOn
  rfl

/-- Every knot `K` satisfies `Δ_K(1) = 1`. -/
theorem alexanderPolynomial_eval_one (K : Knot) :
    (alexanderPolynomial K).eval 1 = 1 := by
  induction K using Quotient.inductionOn with
  | h B =>
    change (braidAlexanderPoly B.1).eval 1 = 1
    unfold braidAlexanderPoly
    rw [eval_one_normalizeLaurent]
    exact evalAtOne_alexMinor_eq_one B.1.word B.2

/-- Every knot `K` has nonzero constant term `Δ_K(0) ≠ 0`. -/
theorem alexanderPolynomial_coeff_zero_ne_zero (K : Knot) :
    (alexanderPolynomial K).coeff 0 ≠ 0 := by
  induction K using Quotient.inductionOn with
  | h B =>
    change (braidAlexanderPoly B.1).coeff 0 ≠ 0
    exact coeff_zero_normalizeLaurent_ne_zero (alexMinor_ne_zero B.1.word B.2)

/-- Every knot `K` has nonzero Alexander polynomial `Δ_K ≠ 0`. -/
theorem alexanderPolynomial_ne_zero (K : Knot) :
    alexanderPolynomial K ≠ 0 := by
  intro h0
  have := alexanderPolynomial_coeff_zero_ne_zero K
  rw [h0, Polynomial.coeff_zero] at this
  exact this rfl

end TLMC.P00000000158
