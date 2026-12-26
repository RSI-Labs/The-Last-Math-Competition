import Family
import Chain

namespace Rings157

/-- Reverse a surviving-edge path when the underlying graph relation is symmetric. -/
theorem reach_symm {k : ℕ} (D : Finset (Site k)) {u v : Site k}
    (h : Reach (@Adj k) D u v) : Reach (@Adj k) D v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hedge ih =>
      have hrev : SurvivingEdge (@Adj k) D _ _ :=
        ⟨symmetric _ _ hedge.1, hedge.2.2, hedge.2.1⟩
      exact (Relation.ReflTransGen.single hrev).trans ih

/-- From any vertex in fiber `i`, one can reach any surviving vertex in a later
fiber `j`. The induction step crosses the seam from `j-1` to `j`, using local
connectivity to reach the seam endpoint and then to reach the target. -/
theorem reach_between_fibers_of_le {k : ℕ} (D : Finset (Site k))
    (localConnected : ∀ i, i < k → ∀ u v : Site k,
      u.1.val = i → u ∉ D → v.1.val = i → v ∉ D → Reach (@Adj k) D u v)
    (seam : ∀ i : ℕ, i + 1 < k → ∃ a b : Site k,
      a.1.val = i ∧ b.1.val = i + 1 ∧ Adj a b ∧ a ∉ D ∧ b ∉ D) :
    ∀ j, j < k → ∀ i, i ≤ j → ∀ u v : Site k,
      u.1.val = i → u ∉ D → v.1.val = j → v ∉ D → Reach (@Adj k) D u v := by
  intro j
  induction j with
  | zero =>
      intro hj i hij u v hui huD hvj hvD
      have hi : i = 0 := by omega
      have hui' : u.1.val = 0 := by omega
      exact localConnected 0 hj u v hui' huD hvj hvD
  | succ j ih =>
      intro hj i hij u v hui huD hvj hvD
      by_cases hlast : i = j + 1
      · have hui' : u.1.val = j + 1 := by omega
        exact localConnected (j + 1) hj u v hui' huD hvj hvD
      · have hij' : i ≤ j := by omega
        obtain ⟨a, b, ha, hb, hadj, haD, hbD⟩ := seam j (by omega)
        have hfirst : Reach (@Adj k) D u a :=
          ih (by omega) i hij' u a hui huD ha haD
        have hbridge : Reach (@Adj k) D a b :=
          Relation.ReflTransGen.single ⟨hadj, haD, hbD⟩
        have hlastPath : Reach (@Adj k) D b v :=
          localConnected (j + 1) hj b v hb hbD hvj hvD
        exact hfirst.trans (hbridge.trans hlastPath)

/-- All surviving vertices of the layered graph are connected, assuming each
fiber remains connected after deletion and each successive pair of fibers has
a surviving adjacent pair. -/
theorem reach_all_survivors {k : ℕ} (D : Finset (Site k))
    (localConnected : ∀ i, i < k → ∀ u v : Site k,
      u.1.val = i → u ∉ D → v.1.val = i → v ∉ D → Reach (@Adj k) D u v)
    (seam : ∀ i : ℕ, i + 1 < k → ∃ a b : Site k,
      a.1.val = i ∧ b.1.val = i + 1 ∧ Adj a b ∧ a ∉ D ∧ b ∉ D) :
    ∀ u v : Site k, u ∉ D → v ∉ D → Reach (@Adj k) D u v := by
  intro u v huD hvD
  by_cases huv : u.1.val ≤ v.1.val
  · exact reach_between_fibers_of_le D localConnected seam v.1.val v.1.isLt
      u.1.val huv u v rfl huD rfl hvD
  · have hvu : v.1.val ≤ u.1.val := by omega
    have hpath : Reach (@Adj k) D v u :=
      reach_between_fibers_of_le D localConnected seam u.1.val u.1.isLt
        v.1.val hvu v u rfl hvD rfl huD
    exact reach_symm D hpath

end Rings157
