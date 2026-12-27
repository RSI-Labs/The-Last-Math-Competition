import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace TLMC.P00000000091

open WeierstrassCurve WeierstrassCurve.Affine

/-- The rational curve `y² = x³ - 36x`. -/
def counterCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -36, 0⟩

theorem counterCurve_elliptic : counterCurve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [counterCurve, Δ, b₂, b₄, b₆, b₈])⟩

private theorem val_four : padicValRat 2 4 = 2 := by
  norm_num [padicValRat_def, show padicValInt 2 4 = 2 from
    (padicValInt.of_nat (p := 2) (n := 4)).trans (Nat.multiplicity_prime_pow 2)]

private theorem val_initial : padicValRat 2 (25 / 4) = -2 := by
  norm_num [padicValRat_def, padicValInt.eq_zero_of_not_dvd (show ¬ ((2 : ℕ) : ℤ) ∣ 25 by norm_num),
    show multiplicity 2 4 = 2 from Nat.multiplicity_prime_pow (p := 2) 2]

private theorem val_shift {x c : ℚ} (hx : padicValRat 2 x < 0) (hc : c ≠ 0)
    (hvc : 0 ≤ padicValRat 2 c) :
    x ^ 2 + c ≠ 0 ∧ padicValRat 2 (x ^ 2 + c) = 2 * padicValRat 2 x :=
  have hsq : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
    simpa only [Nat.cast_ofNat] using padicValRat.pow (p := 2) (k := 2) x
  have hlt : padicValRat 2 (x ^ 2) < padicValRat 2 c := by omega
  have hne : x ^ 2 + c ≠ 0 := fun h ↦ hlt.ne
    ((congrArg (padicValRat 2) (add_eq_zero_iff_eq_neg.mp h)).trans (padicValRat.neg c))
  have hx0 : x ≠ 0 := ne_of_apply_ne (padicValRat 2) (hx.ne.trans_eq padicValRat.zero.symm)
  ⟨hne, (padicValRat.add_eq_of_lt hne (pow_ne_zero 2 hx0) hc hlt).trans hsq⟩

private theorem duplication_den (x : ℚ) :
    4 * x ^ 3 + counterCurve.b₂ * x ^ 2 + 2 * counterCurve.b₄ * x + counterCurve.b₆ =
      4 * (x * (x ^ 2 + -36)) := by
  norm_num [counterCurve, b₂, b₄, b₆]
  ring

private theorem duplication_x {x y : ℚ} (h : counterCurve.toAffine.Nonsingular x y)
    (hd : 4 * (x * (x ^ 2 + -36)) ≠ 0) :
    ((2 : ℕ) • Point.some x y h).xRep 0 = (x ^ 2 + 36) ^ 2 / (4 * (x * (x ^ 2 + -36))) :=
  have hy : y ≠ counterCurve.toAffine.negY x y :=
    (den_duplication_eq_zero_iff h.1).not.mp (ne_of_eq_of_ne (duplication_den x) hd)
  have hnum : x ^ 4 - counterCurve.b₄ * x ^ 2 - 2 * counterCurve.b₆ * x - counterCurve.b₈ =
      (x ^ 2 + 36) ^ 2 := by
    norm_num [counterCurve, b₄, b₆, b₈]
    ring
  calc
    _ = (Point.some x y h + Point.some x y h).xRep 0 :=
      congrArg (fun Q : counterCurve.toAffine.Point ↦ Q.xRep 0) (two_smul ℕ _)
    _ = _ := (congrFun (Point.xRep_add_self_of_Y_ne h hy) 0).trans
      (congrArg₂ (· / ·) hnum (duplication_den x))

-- At infinity `xRep 0` is 1, so negative valuation forces an affine point.
private theorem val_double (Q : counterCurve.toAffine.Point)
    (hv : padicValRat 2 (Q.xRep 0) < 0) :
    padicValRat 2 (((2 : ℕ) • Q).xRep 0) = padicValRat 2 (Q.xRep 0) - 2 :=
  match Q with
  | .zero => False.elim ((padicValRat.one (p := 2)).not_lt hv)
  | .some x y h =>
    have hx : padicValRat 2 x < 0 := hv
    have hx0 : x ≠ 0 := ne_of_apply_ne (padicValRat 2) (hx.ne.trans_eq padicValRat.zero.symm)
    have hc : 0 ≤ padicValRat 2 36 := by
      simpa only [Nat.cast_ofNat] using zero_le_padicValRat_of_nat (p := 2) 36
    have hp := val_shift hx (c := 36) (by norm_num) hc
    have hm := val_shift hx (c := -36) (by norm_num) ((padicValRat.neg _).symm ▸ hc)
    have h4 : (4 : ℚ) ≠ 0 := by norm_num
    have hd := mul_ne_zero h4 (mul_ne_zero hx0 hm.1)
    calc
      _ = padicValRat 2 ((x ^ 2 + 36) ^ 2 / (4 * (x * (x ^ 2 + -36)))) :=
        congrArg (padicValRat 2) (duplication_x h hd)
      _ = padicValRat 2 x - 2 := by
        rw [padicValRat.div (pow_ne_zero 2 hp.1) hd, padicValRat.pow,
          padicValRat.mul h4 (mul_ne_zero hx0 hm.1), padicValRat.mul hx0 hm.1,
          hp.2, hm.2, val_four, Nat.cast_ofNat]
        ring

private theorem base_nonsingular : counterCurve.toAffine.Nonsingular 12 36 := by
  norm_num [nonsingular_iff, equation_iff, counterCurve, toAffine]

private def basePoint : counterCurve.toAffine.Point := .some 12 36 base_nonsingular

private theorem base_double : ((2 : ℕ) • basePoint).xRep 0 = 25 / 4 :=
  (duplication_x base_nonsingular (by norm_num)).trans (by norm_num)

private theorem val_iterate (k : ℕ) :
    padicValRat 2 (((2 ^ (k + 1) : ℕ) • basePoint).xRep 0) = -2 * (k + 1 : ℤ) := by
  induction k with
  | zero => norm_num [base_double, val_initial]
  | succ k ih =>
    rw [pow_succ, mul_nsmul, val_double _ (by omega), ih, Nat.cast_succ]
    ring

private theorem smul_mod_of_killed {P : counterCurve.toAffine.Point} {n : ℕ}
    (h : n • P = 0) (m : ℕ) : m • P = (m % n) • P :=
  calc
    _ = (m % n + n * (m / n)) • P := congrArg (· • P) (Nat.mod_add_div m n).symm
    _ = _ := by rw [add_smul, mul_nsmul, h, nsmul_zero, add_zero]

/-- The point `(12, 36)` is not killed by any positive integer. -/
theorem counterCurve_infinite_order :
    ∃ P : counterCurve.toAffine.Point, ∀ n : ℕ, 0 < n → n • P ≠ 0 :=
  ⟨basePoint, fun n hn h ↦
    let f : ℕ → Fin n := fun k ↦ ⟨2 ^ (k + 1) % n, Nat.mod_lt _ hn⟩
    have ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
    have heq : (2 ^ (i + 1) : ℕ) • basePoint = (2 ^ (j + 1) : ℕ) • basePoint :=
      (smul_mod_of_killed h _).trans ((congrArg (fun a : Fin n ↦ a.val • basePoint) hf).trans
        (smul_mod_of_killed h _).symm)
    have hv := (val_iterate i).symm.trans
      ((congrArg (fun Q : counterCurve.toAffine.Point ↦ padicValRat 2 (Q.xRep 0)) heq).trans
        (val_iterate j))
    hij (by omega)⟩

end TLMC.P00000000091
