import Dynamics88
import Finite88
import Periods88

namespace Period88

/-- A scaling homeomorphism is impossible on an arbitrary finite-chart atlas,
possibly disconnected, if zero loops would force uniformly bounded travel. -/
theorem no_scaling {X I : Type} [Fintype I] (A : Atlas X I)
    (p : ℕ) (hp : 2 ≤ p) (f : X ≃ X)
    (h : Scales A f (p : ℝ))
    (k : Scales A f.symm (p : ℝ)⁻¹)
    (bound : (∀ x r, Travel A x x r → r = 0) →
      ∃ B : ℝ, ∀ x y r, Travel A x y r → |r| ≤ B) : False := by
  classical
  let loops : Set ℝ := {r | ∃ x, Travel A x x r}
  let H : AddSubgroup ℝ := AddSubgroup.closure loops
  have hle : H ≤ AddSubgroup.closure A.shifts := by
    refine (AddSubgroup.closure_le (AddSubgroup.closure A.shifts)).2 ?_
    intro r hr
    rcases hr with ⟨x, hx⟩
    obtain ⟨i, hi⟩ := A.cover x
    simpa using (telescope (A := A) hx i i hi hi)
  have hfg := finite_periods H A.shifts A.finite hle
  have hmul : ∀ {r : ℝ}, r ∈ H → (p : ℝ) * r ∈ H := by
    intro r hr
    induction hr using AddSubgroup.closure_induction with
    | mem r hr =>
        rcases hr with ⟨x, hx⟩
        have hg : (p : ℝ) * r ∈ H :=
          AddSubgroup.subset_closure (G := ℝ) (k := loops)
            ⟨f x, by simpa [nsmul_eq_mul] using h.travel hx⟩
        simpa [nsmulAddMonoidHom_apply, nsmul_eq_mul] using hg
    | zero => simp
    | add a b ha hb ia ib =>
        simpa [mul_add] using H.add_mem ia ib
    | neg a ha ia =>
        simpa using H.neg_mem ia
  have hsub : H.map (nsmulAddMonoidHom p) = H := by
    apply le_antisymm
    · intro r hr
      rcases AddSubgroup.mem_map.mp hr with ⟨s, hs, hrs⟩
      rw [← hrs]
      simpa [nsmulAddMonoidHom_apply, nsmul_eq_mul] using hmul hs
    · intro r hr
      induction hr using AddSubgroup.closure_induction with
      | mem r hr =>
          rcases hr with ⟨x, hx⟩
          let s : ℝ := (p : ℝ)⁻¹ * r
          have hs : s ∈ H :=
            AddSubgroup.subset_closure (G := ℝ) (k := loops)
              ⟨f.symm x, by simpa [s, nsmul_eq_mul] using k.travel hx⟩
          apply AddSubgroup.mem_map.mpr
          refine ⟨s, hs, ?_⟩
          rw [nsmulAddMonoidHom_apply]
          change p • s = r
          dsimp [s]
          rw [nsmul_eq_mul, ← mul_assoc]
          have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
          rw [mul_inv_cancel₀ hpne, one_mul]
      | zero => exact (H.map (nsmulAddMonoidHom p)).zero_mem
      | add a b ha hb ia ib => exact (H.map (nsmulAddMonoidHom p)).add_mem ia ib
      | neg a ha ia => exact (H.map (nsmulAddMonoidHom p)).neg_mem ia
  have hne : H ≠ ⊥ := by
    intro he
    obtain ⟨B, hB⟩ := bound (fun x r hx => by
      have hh : r ∈ H := AddSubgroup.subset_closure (G := ℝ) (k := loops) ⟨x, hx⟩
      rw [he] at hh
      simpa using hh)
    have hpR : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (show 1 < p by omega)
    obtain ⟨x, y, r, hr, hlarge⟩ := unbounded h hpR B
    exact (not_lt_of_ge (hB x y r hr)) hlarge
  exact (Periods88.no_nsmul_map_eq_self H hfg hne p hp) hsub

end Period88
#print axioms Period88.no_scaling
