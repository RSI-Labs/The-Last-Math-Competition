import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Tactic

namespace Flat3219

local instance : Algebra (ZMod 4) (ZMod 2) :=
  ZMod.algebra' (R := ZMod 2) 2 (by norm_num : 2 ∣ 4)

private theorem cast_eq_zero_of_two_mul_eq_zero (r : ZMod 4)
    (hr : (2 : ZMod 4) * r = 0) : algebraMap (ZMod 4) (ZMod 2) r = 0 := by
  have hv : (2 * r.val) % 4 = 0 := by
    simpa [ZMod.val_mul, ZMod.val_ofNat] using congrArg ZMod.val hr
  have hrange : r.val < 4 := ZMod.val_lt r
  have hcases : r.val = 0 ∨ r.val = 2 := by omega
  change (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)) r = 0
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rcases hcases with h | h
  · simp [h]
  · rw [h]
    exact ZMod.natCast_self 2

theorem quotient_not_flat : ¬ Module.Flat (ZMod 4) (ZMod 2) := by
  intro hflat
  have hrel : ∑ i : Fin 1, (2 : ZMod 4) • (1 : ZMod 2) = 0 := by
    have hmap : algebraMap (ZMod 4) (ZMod 2) (2 : ZMod 4) = 0 :=
      cast_eq_zero_of_two_mul_eq_zero 2 (by
        have h : (2 : ZMod 4) * 2 = (4 : ZMod 4) := by norm_num
        rw [h]
        exact ZMod.natCast_self 4)
    simp only [Fin.sum_univ_one]
    change (2 : ZMod 4) • (1 : ZMod 2) = 0
    rw [Algebra.smul_def, hmap]
    simp
  have htrivial : Module.IsTrivialRelation (fun _ : Fin 1 => (2 : ZMod 4))
      (fun _ : Fin 1 => (1 : ZMod 2)) :=
    (Module.Flat.iff_forall_isTrivialRelation (R := ZMod 4) (M := ZMod 2)).mp hflat hrel
  obtain ⟨k, a, y, ha, hzero⟩ := htrivial
  have hcoeff (j : Fin k) : (2 : ZMod 4) * a 0 j = 0 := by
    simpa using hzero j
  have hdecomp : (1 : ZMod 2) = ∑ j, a 0 j • y j := by
    simpa using ha 0
  have hterms (j : Fin k) : a 0 j • y j = 0 := by
    rw [Algebra.smul_def, cast_eq_zero_of_two_mul_eq_zero (a 0 j) (hcoeff j)]
    simp
  rw [Finset.sum_eq_zero (fun j _ => hterms j)] at hdecomp
  norm_num at hdecomp

end Flat3219
