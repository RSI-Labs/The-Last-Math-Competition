module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000072.Index

/-- The absolute determinant of an integer matrix with finite cokernel is its index. -/
theorem index_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    [Finite ((Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin)] :
    M.det.natAbs = Nat.card ((Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin) := by
  let V := Fin n → ℤ
  let f : V →ₗ[ℤ] V := M.mulVecLin
  let N := LinearMap.range f
  let c : ℤ := Nat.card (V ⧸ N)
  have hc : c ≠ 0 := by
    change (Nat.card (V ⧸ N) : ℤ) ≠ 0
    exact_mod_cast (Nat.card_pos (α := V ⧸ N)).ne'
  have hmem (x : V) : c • x ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero N]
    change N.mkQ (c • x) = 0
    rw [map_smul]
    exact_mod_cast (card_nsmul_eq_zero' (x := N.mkQ x))
  let g : V →ₗ[ℤ] N := (c • (LinearMap.id : V →ₗ[ℤ] V)).codRestrict N hmem
  obtain ⟨b, hb⟩ := Module.projective_lifting_property f.rangeRestrict g
    f.surjective_rangeRestrict
  have he : f.comp b = c • LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hb x)
  have hf : f.det ≠ 0 := by
    intro hz
    have h := congrArg LinearMap.det he
    rw [LinearMap.det_comp, hz, zero_mul, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
    exact (pow_ne_zero _ hc) h.symm
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hf)
  let e : V ≃ₗ[ℤ] N := LinearEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hfinj (congrArg Subtype.val h), f.surjective_rangeRestrict⟩
  have hdet : LinearMap.det f = M.det := by
    change LinearMap.det M.mulVecLin = M.det
    rw [← LinearMap.det_toMatrix', Matrix.toMatrix'_mulVecLin]
  rw [← hdet]
  exact Submodule.natAbs_det_equiv N e.toAddEquiv

end TLMC.P00000000072.Index
