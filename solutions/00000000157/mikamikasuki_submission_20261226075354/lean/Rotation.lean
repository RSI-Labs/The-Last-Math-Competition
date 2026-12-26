import Link

open Equiv
namespace Rings157

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Choose the unique outgoing neighbor supplied by a directed relation. -/
noncomputable def relationSuccessor (R : α → α → Prop)
    (hout : ∀ x, ∃! y, R x y) (x : α) : α :=
  Classical.choose (hout x)

omit [Fintype α] [DecidableEq α] in
theorem relationSuccessor_spec (R : α → α → Prop)
    (hout : ∀ x, ∃! y, R x y) (x : α) :
    R x (relationSuccessor R hout x) :=
  (Classical.choose_spec (hout x)).1

omit [Fintype α] [DecidableEq α] in
theorem relationSuccessor_unique (R : α → α → Prop)
    (hout : ∀ x, ∃! y, R x y) (x y : α) (hxy : R x y) :
    relationSuccessor R hout x = y := by
  exact (Classical.choose_spec (hout x)).2 y hxy |>.symm

/-- A relation with exactly one outgoing and incoming neighbor is the graph of
an equivariant successor permutation. -/
noncomputable def relationPermutation (R : α → α → Prop)
    (hout : ∀ x, ∃! y, R x y) (hin : ∀ y, ∃! x, R x y) : Equiv.Perm α := by
  let f : α → α := relationSuccessor R hout
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsource := (Classical.choose_spec (hin (f x))).2
    have hx : R x (f x) := relationSuccessor_spec R hout x
    have hy : R y (f x) := by
      simpa [f, hxy] using relationSuccessor_spec R hout y
    exact (hsource x hx).trans (hsource y hy).symm
  have hf_surj : Function.Surjective f := by
    intro y
    let x := Classical.choose (hin y)
    have hxy : R x y := Classical.choose_spec (hin y) |>.1
    refine ⟨x, ?_⟩
    exact relationSuccessor_unique R hout x y hxy
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

omit [Fintype α] [DecidableEq α] in
theorem relationPermutation_spec (R : α → α → Prop)
    (hout : ∀ x, ∃! y, R x y) (hin : ∀ y, ∃! x, R x y)
    (x y : α) :
    R x y ↔ relationPermutation R hout hin x = y := by
  constructor
  · intro hxy
    exact relationSuccessor_unique R hout x y hxy
  · intro hxy
    have hsucc : relationPermutation R hout hin x = relationSuccessor R hout x := rfl
    have hnext : relationSuccessor R hout x = y := by
      rw [← hsucc]
      exact hxy
    rw [← hnext]
    exact relationSuccessor_spec R hout x

theorem exists_single_cycle_permutation_of_unique_successors
    (R : α → α → Prop) (small : Fintype.card α ≤ 5)
    (hout : ∀ x, ∃! y, R x y) (hin : ∀ y, ∃! x, R x y)
    (hloop : ∀ x, ¬ R x x)
    (hmutual : ∀ x y, ¬ (R x y ∧ R y x)) :
    ∃ f : Equiv.Perm α,
      (∀ x y, R x y ↔ f x = y) ∧
      ∀ x y, f.SameCycle x y := by
  let f := relationPermutation R hout hin
  have hspec : ∀ x y, R x y ↔ f x = y := by
    intro x y
    exact relationPermutation_spec R hout hin x y
  have hone : ∀ x, f x ≠ x := by
    intro x hx
    have hR := (hspec x (f x)).mpr rfl
    exact hloop x (by simpa [hx] using hR)
  have htwo : ∀ x, f (f x) ≠ x := by
    intro x hxx
    have hxy : R x (f x) := (hspec x (f x)).mpr rfl
    have hyx : R (f x) x := (hspec (f x) x).mpr hxx
    exact hmutual x (f x) ⟨hxy, hyx⟩
  refine ⟨f, hspec, ?_⟩
  intro x y
  exact single_link f small hone htwo x y

end Rings157
