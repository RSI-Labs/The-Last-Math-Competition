import Mathlib.Topology.CompactOpen

namespace Period88

variable {Y : Type*} [TopologicalSpace Y]

def restrictComplement (f : Y ≃ₜ Y) (S : Set Y)
    (hS : ∀ y, f y ∈ S ↔ y ∈ S) : {y : Y // y ∉ S} ≃ₜ {y : Y // y ∉ S} where
  toEquiv := {
    toFun := fun y => ⟨f y.1, fun hf => y.2 ((hS y.1).mp hf)⟩
    invFun := fun y => ⟨f.symm y.1, fun hf => y.2 (by
      have hh := (hS (f.symm y.1)).2 hf
      simpa using hh)⟩
    left_inv := by
      intro y
      apply Subtype.ext
      exact f.left_inv y.1
    right_inv := by
      intro y
      apply Subtype.ext
      exact f.right_inv y.1 }
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem restrictComplement_val (f : Y ≃ₜ Y) (S : Set Y)
    (hS : ∀ y, f y ∈ S ↔ y ∈ S) (y : {y : Y // y ∉ S}) :
    (restrictComplement f S hS y).1 = f y.1 := rfl

@[simp] theorem restrictComplement_symm_val (f : Y ≃ₜ Y) (S : Set Y)
    (hS : ∀ y, f y ∈ S ↔ y ∈ S) (y : {y : Y // y ∉ S}) :
    ((restrictComplement f S hS).symm y).1 = f.symm y.1 := rfl

end Period88
