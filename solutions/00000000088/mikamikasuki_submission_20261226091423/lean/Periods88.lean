import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Real.Basic

open scoped Pointwise

namespace Periods88

theorem no_nsmul_map_eq_self (H : AddSubgroup ℝ) (hfg : H.FG) (hne : H ≠ ⊥)
    (p : ℕ) (hp : 2 ≤ p) : H.map (nsmulAddMonoidHom p) ≠ H := by
  classical
  let P := H.toIntSubmodule
  have hPfg : P.FG := by
    change (H.toIntSubmodule).FG
    rw [Submodule.fg_iff_addSubgroup_fg]
    simpa [P] using hfg
  let : Module.Finite ℤ P := Module.Finite.iff_fg.mpr hPfg
  let : Module.Free ℤ P := Module.free_of_finite_type_torsion_free'
  have hrankEq : Module.finrank ℤ H = Module.finrank ℤ P := by
    let e : H ≃ₗ[ℤ] P := {
      toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    exact e.finrank_eq
  have hrank : 0 < Module.finrank ℤ P := by
    by_contra hz
    have hzero : Module.finrank ℤ P = 0 := Nat.eq_zero_of_not_pos hz
    have hsub : Subsingleton P := (Module.finrank_eq_zero_iff_of_free ℤ P).mp hzero
    apply hne
    apply AddSubgroup.ext
    intro x
    constructor
    · intro hx
      have heq : (⟨x, hx⟩ : P) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val heq
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      simp [hx0]
  intro heq
  have hidx := AddSubgroup.relIndex_map_nsmul (M := ℝ) (S := H) p
  rw [heq, AddSubgroup.relIndex_self] at hidx
  have hp' : 1 < p := by omega
  have hrankH : 0 < Module.finrank ℤ H := by rw [hrankEq]; exact hrank
  have hpow : 1 < p ^ Module.finrank ℤ H := by
    exact Nat.one_lt_pow (Nat.ne_of_gt hrankH) hp'
  exact (ne_of_gt hpow) hidx.symm

end Periods88
