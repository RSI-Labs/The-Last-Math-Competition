import Bands
import Block
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace Rings157

def Adj {k : ℕ} (v w : Site k) : Prop :=
  (v.1 = w.1 ∧ TLMC157.adjacent v.2 w.2) ∨
  (v.1.val+1 = w.1.val ∧ across v.2 w.2) ∨
  (w.1.val+1 = v.1.val ∧ across w.2 v.2)

theorem symmetric {k : ℕ} (v w : Site k) : Adj v w → Adj w v := by
  unfold Adj TLMC157.adjacent
  rintro (⟨h, e⟩ | h | h)
  · exact Or.inl ⟨h.symm, e.symm⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem no_loop {k : ℕ} (v : Site k) : ¬ Adj v v := by
  have aux : ∀ j : Fin 12, ¬ TLMC157.adjacent j j := by
    unfold TLMC157.adjacent
    decide
  simp [Adj, aux]

def graph (k : ℕ) : SimpleGraph (Site k) :=
  SimpleGraph.fromRel (@Adj k)

theorem graph_iff {k : ℕ} (v w : Site k) : (graph k).Adj v w ↔ Adj v w := by
  change (v ≠ w ∧ (Adj v w ∨ Adj w v)) ↔ Adj v w
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact symmetric w v h
  · intro h
    exact ⟨by rintro rfl; exact no_loop v h, Or.inl h⟩

def base (u : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter (fun v => (u,v) ∈ TLMC157.edges ∨ (v,u) ∈ TLMC157.edges)

theorem base_three (u : Fin 12) : (base u).card = 3 := by
  fin_cases u <;> decide

theorem extra_iff {k : ℕ} (i : Fin k) (u : Fin 12) (w : Site k) :
    w ∈ extra i u ↔
      (i.val+1 = w.1.val ∧ across u w.2) ∨
      (w.1.val+1 = i.val ∧ across w.2 u) := by
  unfold extra
  split
  · rw [row_mem]
    simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, across]
    omega
  · rename_i hfirst
    split
    · rename_i hsecond
      rw [row_mem]
      constructor
      · rintro ⟨hrow, hmem⟩
        right
        have hcross' : across w.2 u := (Finset.mem_filter.mp hmem).2
        have hrowval := congrArg Fin.val hrow
        simp only [Fin.val_mk] at hrowval
        exact ⟨by omega, hcross'⟩
      · rintro (⟨_, hcross⟩ | ⟨hrow, hcross⟩)
        · rcases hcross with ⟨hu9, _, _⟩
          have hu3 := hsecond.2
          omega
        · refine ⟨?_, ?_⟩
          · apply Fin.ext
            have hrowval : w.1.val = i.val - 1 := by omega
            exact hrowval
          · rw [inSet, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hcross⟩
    · rename_i hsecond
      simp only [Finset.notMem_empty]
      constructor
      · intro hfalse
        cases hfalse
      · rintro (⟨hidx, hcross⟩ | ⟨hidx, hcross⟩)
        · rcases hcross with ⟨hu9, _, _⟩
          exact hfirst ⟨by omega, hu9⟩
        · rcases hcross with ⟨_, hu3, _⟩
          exact hsecond ⟨by omega, hu3⟩

def neighbors {k : ℕ} (v : Site k) := row v.1 (base v.2) ∪ extra v.1 v.2

theorem neighbors_iff {k : ℕ} (v w : Site k) :
    w ∈ neighbors v ↔ (graph k).Adj v w := by
  rw [graph_iff, neighbors, Finset.mem_union, row_mem, extra_iff]
  simp only [base, Finset.mem_filter, Finset.mem_univ, true_and, Adj,
    TLMC157.adjacent]
  rw [show (w.1 = v.1) = (v.1 = w.1) from propext eq_comm]

theorem counts {k : ℕ} (v : Site k) :
    (neighbors v).card = 3 ∨ (neighbors v).card = 5 :=
  all_counts v.1 v.2 (base v.2) (base_three v.2)

end Rings157
#print axioms Rings157.neighbors_iff
#print axioms Rings157.counts
