import Representative88
import AllLoops88
import PairBound88

namespace Period88

/-- No regular singular-flat representative can expand by an integer
greater than one. This allows arbitrary topology and either axis sign. -/
theorem no_representative {X I J : Type} [TopologicalSpace X] [Nonempty X]
    [Fintype I] [Fintype J] (C : RegularCharts X I J)
    (p : ℕ) (hp : 2 ≤ p) (f : Representative C p) : False := by
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  exact no_scaling C.signed.lift p hp (liftedMap f.action f.direction)
    f.forward.scales (f.backward hn).scales (pair_bound C.signed.lift)

/-- Only the regular charts are needed. No restrictions on the number
or orders of prongs enter this broader class of candidate representatives. -/
def Realizable (p : ℝ) : Prop :=
  ∃ (X I J : Type) (_t : TopologicalSpace X) (_n : Nonempty X)
    (_i : Fintype I) (_j : Fintype J) (C : RegularCharts X I J), Nonempty (Representative C p)

theorem disproof : ¬ ∀ p : ℕ, Nat.Prime p → Realizable p := by
  intro h
  obtain ⟨X,I,J,t,n,i,j,C,⟨f⟩⟩ := h 2 Nat.prime_two
  exact no_representative C 2 le_rfl f

end Period88
#print axioms Period88.no_representative
#print axioms Period88.disproof
