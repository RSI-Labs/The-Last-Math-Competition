import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Period88
structure Atlas (X I : Type) where
  patch : I → Set X
  coord : I → X → ℝ
  cover : ∀ x, ∃ i, x ∈ patch i
  bound : ℝ
  bounded : ∀ i x, x ∈ patch i → |coord i x| ≤ bound
  shifts : Set ℝ
  finite : shifts.Finite
  transition : ∀ i j x, x ∈ patch i → x ∈ patch j → coord i x - coord j x ∈ shifts
  varies : ∃ i x y, x ∈ patch i ∧ y ∈ patch i ∧ coord i x ≠ coord i y

variable {X I : Type} (A : Atlas X I)
inductive Travel : X → X → ℝ → Prop
  | segment (i : I) (x y : X) (hx : x ∈ A.patch i) (hy : y ∈ A.patch i) :
      Travel x y (A.coord i y - A.coord i x)
  | join {x y z : X} {r s : ℝ} : Travel x y r → Travel y z s → Travel x z (r + s)

variable {A} {x y : X} {r : ℝ}
theorem Travel.reverse (h : Travel A x y r) : Travel A y x (-r) := by
  induction h with
  | segment i a b ha hb => rw [neg_sub]; exact .segment i b a hb ha
  | join _ _ ih ij => rw [neg_add_rev]; exact .join ij ih

def periods (A : Atlas X I) (o : X) : AddSubgroup ℝ where
  carrier := {r | Travel A o o r}
  zero_mem' := by
    obtain ⟨i,h⟩ := A.cover o
    simpa using Travel.segment (A := A) i o o h h
  add_mem' h k := Travel.join h k
  neg_mem' h := Travel.reverse h

theorem telescope (h : Travel A x y r) (i j : I) (hx : x ∈ A.patch i)
    (hy : y ∈ A.patch j) :
    r + A.coord i x - A.coord j y ∈ AddSubgroup.closure A.shifts := by
  induction h generalizing i j with
  | segment k a b ha hb =>
    have t := AddSubgroup.subset_closure (A.transition i k a hx ha)
    have u := AddSubgroup.subset_closure (A.transition k j b hb hy)
    convert (AddSubgroup.closure A.shifts).add_mem t u using 1
    ring
  | @join a b c v w _ _ ih ij =>
    obtain ⟨k,hk⟩ := A.cover b
    convert (AddSubgroup.closure A.shifts).add_mem (ih i k hx hk) (ij k j hk hy) using 1
    ring

theorem periods_le (A : Atlas X I) (o : X) : periods A o ≤ AddSubgroup.closure A.shifts := by
  intro r hr
  obtain ⟨i,h⟩ := A.cover o
  simpa using telescope (show Travel A o o r from hr) i i h h

end Period88
