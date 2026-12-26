import Warning9497

namespace Warning9497
open MvPolynomial
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Pin the first d coordinates and leave m free. -/
noncomputable def pins (d m : ℕ) (i : Fin d) : MvPolynomial (Fin d ⊕ Fin m) K :=
  X (Sum.inl i)

omit [Fintype K] [DecidableEq K] in
theorem pins_degree (d m : ℕ) :
    ∑ i, (pins K d m i).totalDegree = d := by simp [pins]

theorem pins_count (d m : ℕ) :
    (solutions (pins K d m)).card = Fintype.card K ^ m := by
  let e : ↥(solutions (pins K d m)) ≃ (Fin m → K) := {
    toFun := fun x j => x.val (Sum.inr j)
    invFun := fun y => ⟨Sum.elim (fun _ => 0) y, by simp [solutions,pins]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      cases i with
      | inl i =>
        have h : ∀ i, x.val (Sum.inl i) = 0 := by simpa [solutions,pins] using x.property
        exact (h i).symm
      | inr => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

end Warning9497
#print axioms Warning9497.pins_count
#print axioms Warning9497.pins_degree
