import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace Prime81

noncomputable def count {α : Type*} (L : α → ℝ) (P : α → Prop) (t : ℝ) : ℝ :=
  ((({a | P a ∧ L a ≤ t ∧ ∃ p : ℕ, p.Prime ∧ L a = (p : ℝ)} : Set α).ncard : ℕ) : ℝ)

theorem flat {α : Type*} (L : α → ℝ) (P : α → Prop) (x d : ℕ)
    (h : ∀ p : ℕ, p.Prime → x < p → p ≤ x + d → False) :
    count L P (↑(x + d : ℕ)) = count L P (↑x) := by
  unfold count
  have hs :
      ({a | P a ∧ L a ≤ (x + d : ℕ) ∧ ∃ p : ℕ, p.Prime ∧ L a = (p : ℝ)} : Set α) =
      {a | P a ∧ L a ≤ (x : ℕ) ∧ ∃ p : ℕ, p.Prime ∧ L a = (p : ℝ)} := by
    ext a
    constructor
    · rintro ⟨hP, hLbound, p, hp, hLp⟩
      refine ⟨hP, ?_, p, hp, hLp⟩
      have hpxd : p ≤ x + d := by
        exact_mod_cast (hLp ▸ hLbound)
      have hpx : p ≤ x := by
        by_contra hnot
        exact (h p hp (Nat.lt_of_not_ge hnot) hpxd).elim
      rw [hLp]
      exact_mod_cast hpx
    · rintro ⟨hP, hLbound, p, hp, hLp⟩
      refine ⟨hP, ?_, p, hp, hLp⟩
      exact hLbound.trans (by exact_mod_cast Nat.le_add_right x d)
  rw [hs]

end Prime81
