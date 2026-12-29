import BinaryPoly.Pivot
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
Two counts for the graph metric. Disjoint subboxes give an exponential
lower bound on the number of vertices. Counting distance layers outside
the neighborhood of an endpoint gives an additive bound.
-/

noncomputable section
open scoped Classical
open SimpleGraph

namespace TLMC.P00000001467

section Layers
variable {V : Type} {G : SimpleGraph V}

/-- A walk between two distance layers visits all intermediate layers. -/
private theorem intermediate (hc : G.Connected) (x : V) (k : ℕ) {u v : V}
    (p : G.Walk u v) (hi : k ≤ G.dist x u) (lo : G.dist x v ≤ k) :
    ∃ w, G.dist x w = k := by
  induction p with
  | @nil v => exact ⟨v, le_antisymm lo hi⟩
  | @cons u v w adj _ ih =>
    by_cases e : G.dist x u = k
    · exact ⟨u, e⟩
    have step : G.dist x u ≤ G.dist x v + G.dist v u := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr adj.symm] at step
    exact ih (by omega) lo

/-- Every distance except 1 can be represented outside the neighbors of x. -/
theorem distance_plus_neighbors [Fintype V] (hc : G.Connected) (x y : V) :
    G.dist x y + Fintype.card {z // G.Adj x z} ≤ Fintype.card V := by
  let U := {z // ¬ G.Adj x z}
  let f : U → ℕ := fun z => G.dist x z.val
  have sub : Finset.range (G.dist x y + 1) ⊆ insert 1 (Finset.univ.image f) := by
    intro i hi
    by_cases e : i = 1
    · exact Finset.mem_insert.mpr (.inl e)
    obtain ⟨p⟩ := hc y x
    obtain ⟨w, hw⟩ := intermediate hc x i p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (by rw [dist_self]; exact Nat.zero_le _)
    have nw : ¬ G.Adj x w := fun a => e (hw.symm.trans (dist_eq_one_iff_adj.mpr a))
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
      ⟨⟨w, nw⟩, Finset.mem_univ _, hw⟩))
  have h := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_range] at h
  have b : (Finset.univ.image f).card ≤ Fintype.card U :=
    Finset.card_image_le.trans (Finset.card_le_univ _)
  have eq : Fintype.card U = Fintype.card V - Fintype.card {z // G.Adj x z} :=
    Fintype.card_subtype_compl (G.Adj x)
  have c := Fintype.card_subtype_le (G.Adj x)
  omega

end Layers

namespace Poly
variable {ι V : Type} [Fintype ι] [Fintype V] (P : Poly ι V)

omit [Fintype ι] [Fintype V] in
theorem differing {x y : V} (ne : x ≠ y) : ∃ i, P.pt x i ≠ P.pt y i := by
  by_contra! agree
  exact ne (P.inj (funext agree))

theorem reachable (x y : V) : P.graph.Reachable x y := by
  suffices ∀ k : ℕ, ∀ u : V, (P.box y u).card ≤ k → P.graph.Reachable u y from
    this _ x le_rfl
  intro k
  induction k with
  | zero =>
    intro u h
    have pos := Finset.one_le_card.mpr (show (P.box y u).Nonempty from ⟨y, P.left_mem y u⟩)
    omega
  | succ k ih =>
    intro u h
    by_cases same : u = y
    · subst u
      exact .rfl
    obtain ⟨i, ne⟩ := P.differing same
    obtain ⟨z, hz, adj, _⟩ := P.cross ne
    rw [P.box_symm] at hz
    have shrink := P.box_smaller hz adj.ne.symm
    exact adj.reachable.trans (ih z (by omega))

variable [Nonempty V]

theorem connected : P.graph.Connected := ⟨P.reachable⟩

/-- The two subboxes obtained by crossing coordinate i from opposite
ends are disjoint. Both still have endpoints at distance at least k. -/
theorem box_bound (k : ℕ) (x y : V) (h : k ≤ P.graph.dist x y) :
    2^k ≤ (P.box x y).card := by
  induction k generalizing x y with
  | zero => exact Finset.one_le_card.mpr ⟨x, P.left_mem x y⟩
  | succ k ih =>
    have ne : x ≠ y := by
      rintro rfl
      rw [dist_self] at h
      omega
    obtain ⟨i, diff⟩ := P.differing ne
    obtain ⟨u, hu, xu, ui⟩ := P.cross diff
    obtain ⟨v, hv, yv, vi⟩ := P.cross diff.symm
    rw [P.box_symm] at hv
    have disj : Disjoint (P.box u y) (P.box x v) := by
      apply Finset.disjoint_left.mpr
      intro w a b
      have p := P.mem_box.mp a i ui
      have q := P.mem_box.mp b i vi.symm
      exact diff (q.symm.trans (p.trans ui))
    have sub : P.box u y ∪ P.box x v ⊆ P.box x y :=
      Finset.union_subset (P.box_subset hu (P.right_mem x y))
        (P.box_subset (P.left_mem x y) hv)
    have a : P.graph.dist x y ≤ P.graph.dist x u + P.graph.dist u y :=
      P.connected.dist_triangle
    have b : P.graph.dist x y ≤ P.graph.dist x v + P.graph.dist v y :=
      P.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr xu] at a
    rw [dist_eq_one_iff_adj.mpr yv.symm] at b
    have total := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint disj] at total
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add (ih u y (by omega)) (ih x v (by omega))).trans total

theorem pow_diam_le : 2^P.graph.diam ≤ Fintype.card V := by
  obtain ⟨x, y, eq⟩ := SimpleGraph.exists_dist_eq_diam (G := P.graph)
  exact (P.box_bound _ x y eq.ge).trans (Finset.card_le_univ _)

end Poly
end TLMC.P00000001467
