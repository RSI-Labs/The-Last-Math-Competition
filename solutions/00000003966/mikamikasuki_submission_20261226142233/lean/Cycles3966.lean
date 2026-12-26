import Compare3966
namespace Graph3966
open Planar3966
private theorem patterns : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat = 3 →
    (a0 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a5) ∨
    (a0 ≠ a2 ∧ a1 ≠ a4 ∧ a3 ≠ a5 ∧ a0 ≠ a4 ∧ a1 ≠ a5) ∨
    (a0 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a4 ∧ a0 ≠ a3 ∧ a1 ≠ a5) ∨
    (a0 ≠ a4 ∧ a2 ≠ a5 ∧ a1 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a5) ∨
    (a0 ≠ a3 ∧ a1 ≠ a5 ∧ a0 ≠ a4 ∧ a3 ≠ a5 ∧ a2 ≠ a4) ∨
    (a0 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a5 ∧ a1 ≠ a4) ∨
    (a0 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a5 ∧ a0 ≠ a4 ∧ a1 ≠ a5) := by intro a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
private theorem odd3 : ∀ x0 x1 x2 : Fin 2,
    x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x0 → False := by decide
private theorem odd5 : ∀ x0 x1 x2 x3 x4 : Fin 2,
    x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 → False := by intro a b c d e; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide
theorem bipartite_lower : ¬ Fits K33 6 2 := by
  rintro ⟨o,p,h⟩
  let f : Bool × Fin 3 → ℕ := fun x => x.1.toNat
  have hs : (∑ i, f (o i)) = 3 := (o.sum_comp f).trans (by decide)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one] at hs
  simp only [← Nat.add_assoc] at hs
  rcases patterns (o 0).1 (o 1).1 (o 2).1 (o 3).1 (o 4).1 (o 5).1 hs with
    ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2,h3,h4⟩ |
    ⟨h0,h1,h2,h3,h4⟩ |
    ⟨h0,h1,h2,h3,h4⟩ |
    ⟨h0,h1,h2,h3,h4⟩ |
    ⟨h0,h1,h2,h3,h4⟩ |
    ⟨h0,h1,h2,h3,h4⟩
  · exact odd3 (p 0 3) (p 1 4) (p 2 5)
      (h 0 1 3 4 (by decide) (by decide) (by decide) h0 h1)
      (h 1 2 4 5 (by decide) (by decide) (by decide) h1 h2)
      (h 0 2 3 5 (by decide) (by decide) (by decide) h0 h2).symm
  · exact odd5 (p 0 2) (p 1 4) (p 3 5) (p 0 4) (p 1 5)
      (h 0 1 2 4 (by decide) (by decide) (by decide) h0 h1)
      (h 1 3 4 5 (by decide) (by decide) (by decide) h1 h2)
      (h 0 3 4 5 (by decide) (by decide) (by decide) h3 h2).symm
      (h 0 1 4 5 (by decide) (by decide) (by decide) h3 h4)
      (h 0 1 2 5 (by decide) (by decide) (by decide) h0 h4).symm
  · exact odd5 (p 0 2) (p 1 3) (p 2 4) (p 0 3) (p 1 5)
      (h 0 1 2 3 (by decide) (by decide) (by decide) h0 h1)
      (h 1 2 3 4 (by decide) (by decide) (by decide) h1 h2)
      (h 0 2 3 4 (by decide) (by decide) (by decide) h3 h2).symm
      (h 0 1 3 5 (by decide) (by decide) (by decide) h3 h4)
      (h 0 1 2 5 (by decide) (by decide) (by decide) h0 h4).symm
  · exact odd5 (p 0 4) (p 2 5) (p 1 3) (p 2 4) (p 3 5)
      (h 0 2 4 5 (by decide) (by decide) (by decide) h0 h1)
      (h 1 2 3 5 (by decide) (by decide) (by decide) h2 h1).symm
      (h 1 2 3 4 (by decide) (by decide) (by decide) h2 h3)
      (h 2 3 4 5 (by decide) (by decide) (by decide) h3 h4)
      (h 0 3 4 5 (by decide) (by decide) (by decide) h0 h4).symm
  · exact odd5 (p 0 3) (p 1 5) (p 0 4) (p 3 5) (p 2 4)
      (h 0 1 3 5 (by decide) (by decide) (by decide) h0 h1)
      (h 0 1 4 5 (by decide) (by decide) (by decide) h2 h1).symm
      (h 0 3 4 5 (by decide) (by decide) (by decide) h2 h3)
      (h 2 3 4 5 (by decide) (by decide) (by decide) h4 h3).symm
      (h 0 2 3 4 (by decide) (by decide) (by decide) h0 h4).symm
  · exact odd5 (p 0 2) (p 1 3) (p 2 4) (p 3 5) (p 1 4)
      (h 0 1 2 3 (by decide) (by decide) (by decide) h0 h1)
      (h 1 2 3 4 (by decide) (by decide) (by decide) h1 h2)
      (h 2 3 4 5 (by decide) (by decide) (by decide) h2 h3)
      (h 1 3 4 5 (by decide) (by decide) (by decide) h4 h3).symm
      (h 0 1 2 4 (by decide) (by decide) (by decide) h0 h4).symm
  · exact odd5 (p 0 2) (p 1 3) (p 2 5) (p 0 4) (p 1 5)
      (h 0 1 2 3 (by decide) (by decide) (by decide) h0 h1)
      (h 1 2 3 5 (by decide) (by decide) (by decide) h1 h2)
      (h 0 2 4 5 (by decide) (by decide) (by decide) h3 h2).symm
      (h 0 1 4 5 (by decide) (by decide) (by decide) h3 h4)
      (h 0 1 2 5 (by decide) (by decide) (by decide) h0 h4).symm
theorem comparison : LeastOrder K5 ∧ ThreePages K33 6 ∧ ¬ LeastOrder K33 :=
  ⟨minimum, ⟨bipartite_upper,bipartite_lower⟩,counterexample⟩
#print axioms comparison
end Graph3966
