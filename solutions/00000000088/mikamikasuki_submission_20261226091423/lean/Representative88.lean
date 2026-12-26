import Charts88
import Mathlib.Tactic.FieldSimp

namespace Period88
variable {X I J : Type} [TopologicalSpace X]

/-- Singular-flat equations in arbitrary source and target charts on the
regular locus. Independent axis signs allow orientation reversal. -/
structure Representative (C : RegularCharts X I J) (p : ℝ) where
  action : X ≃ₜ X
  direction : X → Bool
  diagonal : ∀ i j x, x ∈ (C.chart i).source → action x ∈ (C.chart j).source →
    ∃ e d : Bool, ∃ v : ℝ × ℝ, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ U ⊆ (C.chart i).source ∧
      ∀ y ∈ U, action y ∈ (C.chart j).source ∧
        (C.axis i y ^^ direction y ^^ C.axis j (action y)) = e ∧
        C.chart j (action y) =
          (signR e * p * (C.chart i y).1, signR d * p⁻¹ * (C.chart i y).2) + v

variable [Fintype I] [Fintype J] [Nonempty X] {C : RegularCharts X I J} {p : ℝ}

theorem Representative.forward (f : Representative C p) :
    SignedAffine C.signed f.action f.direction p := by
  intro i x hx
  obtain ⟨j,hj⟩ := C.cover (f.action x)
  obtain ⟨e,d,v,U,ho,hu,hs,he⟩ := f.diagonal i j x hx hj
  exact ⟨j,e,v.1,U,ho,hu,hs,fun y hy =>
    ⟨(he y hy).1,(he y hy).2.1,congrArg Prod.fst (he y hy).2.2⟩⟩

theorem Representative.backward (f : Representative C p) (hp : p ≠ 0) :
    SignedAffine C.signed f.action.symm (fun x => f.direction (f.action.symm x)) p⁻¹ := by
  intro j x hx
  obtain ⟨i,hi⟩ := C.cover (f.action.symm x)
  have hj : f.action (f.action.symm x) ∈ (C.chart j).source := by
    rw [f.action.apply_symm_apply]; exact hx
  obtain ⟨e,d,v,U,ho,hu,hs,he⟩ := f.diagonal i j _ hi hj
  refine ⟨i,e,-(signR e * p⁻¹ * v.1), f.action '' U, f.action.isOpenMap _ ho,
    ⟨_,hu,f.action.apply_symm_apply x⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (he y hy).1
  · rintro _ ⟨y,hy,rfl⟩
    simp only [f.action.symm_apply_apply]
    refine ⟨hs hy,?_,?_⟩
    · change (C.axis j (f.action y) ^^ f.direction y ^^ C.axis i y) = e
      rw [← (he y hy).2.1]
      cases C.axis i y <;> cases C.axis j (f.action y) <;> cases f.direction y <;> rfl
    · change (C.chart i y).1 = signR e * p⁻¹ * (C.chart j (f.action y)).1 + _
      rw [(he y hy).2.2]
      cases e <;> simp [signR] <;> field_simp <;> ring

end Period88
