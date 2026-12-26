import Dynamics88
import Mathlib.Topology.Connected.Basic

namespace Period88
variable {X I : Type} [TopologicalSpace X] {A : Atlas X I}

/-- A locally constant predicate on a connected open patch is constant. -/
theorem propagate {S : Set X} (hS : IsPreconnected S) (P : X → Prop)
    (step : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧ ∀ y ∈ U, (P x ↔ P y))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) (h : P a) : P b := by
  classical
  have pos : IsOpen {x | x ∈ S ∧ P x} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨hx,hp⟩
    obtain ⟨U,ho,hu,hs,he⟩ := step x hx
    exact ⟨U, fun y hy => ⟨hs hy,(he y hy).mp hp⟩,ho,hu⟩
  have neg : IsOpen {x | x ∈ S ∧ ¬P x} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨hx,hp⟩
    obtain ⟨U,ho,hu,hs,he⟩ := step x hx
    exact ⟨U, fun y hy => ⟨hs hy,fun t => hp ((he y hy).mpr t)⟩,ho,hu⟩
  by_contra hn
  have hv : S ⊆ {x | x ∈ S ∧ P x} ∪ {x | x ∈ S ∧ ¬P x} := by
    intro x hx
    by_cases hp : P x
    · exact Or.inl ⟨hx,hp⟩
    · exact Or.inr ⟨hx,hp⟩
  obtain ⟨x,_,hp,hnp⟩ := hS _ _ pos neg hv ⟨a,ha,ha,h⟩ ⟨b,hb,hb,hn⟩
  exact hnp.2 hp.2

end Period88
