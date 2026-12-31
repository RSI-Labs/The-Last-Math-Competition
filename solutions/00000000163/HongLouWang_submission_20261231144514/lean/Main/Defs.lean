import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.ConditionallyCompleteLattice.Basic

namespace TLMC.P00000000163

open SimpleGraph

/-- A graph `H` on vertex type `W` is a minor of a graph `G` on vertex type `V` if there exist
pairwise disjoint, nonempty, connected branch sets `B w ⊆ V` for `w : W` such that every edge of `H`
is realized by at least one edge of `G` between the corresponding branch sets. -/
def HasMinor {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V,
    Pairwise (fun w₁ w₂ => Disjoint (B w₁) (B w₂)) ∧
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ ⦃w₁ w₂⦄, H.Adj w₁ w₂ → ∃ v₁ ∈ B w₁, ∃ v₂ ∈ B w₂, G.Adj v₁ v₂)

/-- By Wagner's theorem (1937), a finite simple graph is planar if and only if it contains
neither `K₅` nor `K₃,₃` as a graph minor. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasMinor G (completeGraph (Fin 5)) ∧
  ¬ HasMinor G (completeBipartiteGraph (Fin 3) (Fin 3))

/-- A decomposition of `G` into `k` planar subgraphs: a family of `k` planar simple graphs on `V`
whose union (supremum in the lattice of simple graphs on `V`) equals `G`. -/
def HasPlanarDecomposition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V, (∀ i, IsPlanar (H i)) ∧ (⨆ i, H i) = G

/-- The thickness `θ(G)` of a simple graph `G`: the minimum number of planar subgraphs
in a decomposition of `G`. -/
noncomputable def thickness {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasPlanarDecomposition G k}

end TLMC.P00000000163
