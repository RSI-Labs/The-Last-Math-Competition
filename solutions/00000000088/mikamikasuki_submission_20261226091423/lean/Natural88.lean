import Surface88
namespace Period88
variable {X I : Type} [TopologicalSpace X]

theorem patch_bound (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (hc : IsCompact (closure e.target)) :
    ∃ r : ℝ, ∀ x ∈ e.source, |(e x).1| ≤ r := by
  by_cases h : e.source.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn
      ⟨_,subset_closure (e.map_source hx)⟩ continuous_fst.abs.continuousOn
    exact ⟨|z.1|,fun _ hy => hz (subset_closure (e.map_source hy))⟩
  exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩

structure Developments (patch : I → OpenPartialHomeomorph X (ℝ × ℝ))
    (axis : I → X → Bool) where
  dev : I → OpenPartialHomeomorph X (ℝ × ℝ)
  larger : ∀ i, closure (patch i).source ⊆ (dev i).source
  agrees : ∀ i, Set.EqOn (patch i) (dev i) (patch i).source
  transition : ∀ i j x, x ∈ (dev i).source → x ∈ (dev j).source →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ a b : Bool, ∃ v : ℝ × ℝ, ∀ y ∈ U,
      (axis i y ^^ axis j y) = a ∧
      dev j y = (signR a * (dev i y).1, signR b * (dev i y).2) + v

variable {patch : I → OpenPartialHomeomorph X (ℝ × ℝ)} {axis : I → X → Bool}

theorem Developments.flat (C : Developments patch axis) (i j : I) (x : X)
    (hx : x ∈ closure (patch i).source ∩ closure (patch j).source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ, ∀ y ∈ U,
      y ∈ (patch i).source → y ∈ (patch j).source →
      (patch j y).1 = signR (axis i y ^^ axis j y) * (patch i y).1 + c := by
  obtain ⟨U,ho,hm,a,b,v,h⟩ := C.transition i j x (C.larger i hx.1) (C.larger j hx.2)
  refine ⟨U,ho,hm,v.1,fun y hy hi hj => ?_⟩
  rw [C.agrees i hi, C.agrees j hj, (h y hy).1, (h y hy).2]
  rfl
end Period88
