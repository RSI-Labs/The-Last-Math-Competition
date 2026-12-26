import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace Congruence82

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) (ZMod 3)

/-- The principal congruence kernel at level three, in its entrywise form. -/
def PrincipalCongruence3 (A : Mat) : Prop :=
  ∃ B : Mat, A = 1 + (3 : ℤ) • B

def reduce3 (A : Mat) : Mat3 := A.map (Int.castRingHom (ZMod 3))

def geomSum (A : Mat) (n : ℕ) : Mat := ∑ i ∈ Finset.range n, A ^ i

theorem geom_factor (A : Mat) (n : ℕ) :
    (A - 1) * geomSum A n = A ^ n - 1 := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
      have hs : geomSum A (n + 1) = geomSum A n + A ^ n := by
        simp [geomSum, Finset.sum_range_succ]
      rw [hs, mul_add, ih]
      rw [pow_succ']
      noncomm_ring

theorem right_cancel_of_det_ne_zero {B S : Mat} (hdet : S.det ≠ 0)
    (h : B * S = 0) : B = 0 := by
  have hmul := congrArg (fun M : Mat => M * Matrix.adjugate S) h
  have hmul' : B * (S * Matrix.adjugate S) = 0 := by simpa [mul_assoc] using hmul
  rw [Matrix.mul_adjugate] at hmul'
  have hsmul : S.det • B = 0 := by
    simpa only [Matrix.mul_smul, Matrix.mul_one] using hmul'
  ext i j
  have hij := congrArg (fun M : Mat => M i j) hsmul
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
  exact (mul_eq_zero.mp hij).resolve_left hdet

theorem det_ne_zero_of_reduce3_eq_one {A : Mat} (hA : reduce3 A = 1) :
    A.det ≠ 0 := by
  intro hdet
  have hcast : (A.det : ZMod 3) = 0 := by simp [hdet]
  have hmap := (Int.castRingHom (ZMod 3)).map_det A
  change (A.det : ZMod 3) = (reduce3 A).det at hmap
  rw [hA] at hmap
  have h01 : (0 : ZMod 3) = 1 := by
    calc
      0 = (A.det : ZMod 3) := hcast.symm
      _ = (1 : Mat3).det := hmap
      _ = 1 := by simp
  exact (one_ne_zero : (1 : ZMod 3) ≠ 0) h01.symm

theorem reduce3_principal {A : Mat} (hA : PrincipalCongruence3 A) :
    reduce3 A = 1 := by
  rcases hA with ⟨B, rfl⟩
  change (Int.castRingHom (ZMod 3)).mapMatrix (1 + (3 : ℤ) • B) = 1
  rw [map_add,map_one,map_zsmul]
  ext i j
  change (1 : Mat3) i j + (3 : ℤ) • (((B i j : ℤ) : ZMod 3)) = (1 : Mat3) i j
  norm_num
  left; decide

theorem reduce3_geomSum {A : Mat} (hA : reduce3 A = 1) (p : ℕ) :
    reduce3 (geomSum A p) = (p : ZMod 3) • (1 : Mat3) := by
  let f : Mat →+* Mat3 := (Int.castRingHom (ZMod 3)).mapMatrix
  have he : f A = 1 := hA
  change f (∑ i ∈ Finset.range p, A ^ i) = _
  simp [map_sum, map_pow, he, Nat.cast_smul_eq_nsmul]

theorem principal_congruence_prime_torsion {A : Mat} {p : ℕ}
    (hA : PrincipalCongruence3 A) (hp : p.Prime) (hpow : A ^ p = 1) :
    A = 1 := by
  have hred := reduce3_principal hA
  have hfactor : (A - 1) * geomSum A p = 0 := by
    have h := geom_factor A p
    rw [hpow] at h
    simpa using h
  by_cases hp3 : p = 3
  · subst p
    rcases hA with ⟨B, hB⟩
    subst A
    let T : Mat := 1 + (3 : ℤ) • B + (3 : ℤ) • (B ^ 2)
    have hgeom : geomSum (1 + (3 : ℤ) • B) 3 = (3 : ℤ) • T := by
      simp only [geomSum, T, Finset.sum_range_succ, Finset.sum_range_zero,
        pow_zero, pow_one, zero_add, zsmul_eq_mul, Int.cast_ofNat]
      noncomm_ring
    have hprod : B * T = 0 := by
      have hAminus : (1 + (3 : ℤ) • B) - 1 = (3 : ℤ) • B := by noncomm_ring
      rw [hAminus, hgeom] at hfactor
      have hfactored : ((3 : ℤ) • B) * ((3 : ℤ) • T) = 0 := by
        simpa only [hAminus, hgeom] using hfactor
      have hmul : ((9 : ℤ) • (B * T)) = 0 := by
        calc
          (9 : ℤ) • (B * T) = ((3 : ℤ) • B) * ((3 : ℤ) • T) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            norm_num
          _ = 0 := hfactored
      ext i j
      have hij := congrArg (fun M : Mat => M i j) hmul
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
      exact (mul_eq_zero.mp hij).resolve_left (by norm_num)
    have hTpc : PrincipalCongruence3 T := by
      refine ⟨B + B ^ 2, ?_⟩
      dsimp [T]
      rw [smul_add]
      exact add_assoc _ _ _
    have hT : reduce3 T = 1 := reduce3_principal hTpc
    have hdetT : T.det ≠ 0 := det_ne_zero_of_reduce3_eq_one hT
    have hB0 := right_cancel_of_det_ne_zero hdetT hprod
    simp [hB0]
  · have hSred := reduce3_geomSum hred p
    have hcastdet : ((geomSum A p).det : ZMod 3) = (p : ZMod 3) ^ 3 := by
      have hmap := (Int.castRingHom (ZMod 3)).map_det (geomSum A p)
      change ((geomSum A p).det : ZMod 3) = (reduce3 (geomSum A p)).det at hmap
      rw [hSred] at hmap
      simpa [Matrix.det_smul] using hmap
    have hpCast : (p : ZMod 3) ≠ 0 := by
      intro hz
      have hdiv : 3 ∣ p := (ZMod.natCast_eq_zero_iff p 3).mp hz
      rcases (Nat.dvd_prime hp).mp hdiv with h | h
      · norm_num at h
      · exact hp3 h.symm
    have hdetS : (geomSum A p).det ≠ 0 := by
      intro hzero
      have hzero' : ((geomSum A p).det : ZMod 3) = 0 := by simp [hzero]
      have hp2 : (p : ZMod 3) ^ 3 ≠ 0 := pow_ne_zero 3 hpCast
      have hcontr : (p : ZMod 3) ^ 3 = 0 := by
        rw [← hcastdet]
        exact hzero'
      exact hp2 hcontr
    have hAone := right_cancel_of_det_ne_zero hdetS hfactor
    exact sub_eq_zero.mp hAone

end Congruence82
