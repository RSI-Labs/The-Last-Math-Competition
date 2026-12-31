import Main.Defs
import Main.MinorBound
import Main.PermOrbits
import Main.DartMap
import Main.CombPlanar
import Main.FacialTriang
import Main.Octahedral

namespace TLMC.P00000000163

open SimpleGraph

/-- An edge-disjoint planar decomposition of `G` into `k` planar subgraphs: `k` pairwise
edge-disjoint planar simple graphs on `V` whose union equals `G`. -/
def HasEdgeDisjointPlanarDecomposition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V,
    (∀ i, IsPlanar (H i)) ∧
    Pairwise (fun i j => Disjoint (H i) (H j)) ∧
    (⨆ i, H i) = G

/-- A simple graph `G` admits a decomposition as a union of `k` planar subgraphs if and only if
it admits a decomposition into `k` pairwise edge-disjoint planar subgraphs. -/
theorem hasPlanarDecomposition_iff_edgeDisjoint {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasPlanarDecomposition G k ↔ HasEdgeDisjointPlanarDecomposition G k := by
  constructor
  · rintro ⟨H, hplan, hsup⟩
    classical
    let H' : Fin k → SimpleGraph V := fun i =>
      { Adj := fun u v => (H i).Adj u v ∧ ∀ j : Fin k, j < i → ¬ (H j).Adj u v
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun j hj h3 => h2 j hj h3.symm⟩⟩
        loopless := ⟨fun u ⟨h1, _⟩ => (H i).loopless.irrefl u h1⟩ }
    refine ⟨H', ?_, ?_, ?_⟩
    · intro i
      exact (hplan i).mono (fun _ _ h => h.1)
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro u v hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hj.2 i hlt hi.1
      · exact hi.2 j hgt hj.1
    · ext u v
      rw [SimpleGraph.iSup_adj, ← hsup, SimpleGraph.iSup_adj]
      constructor
      · rintro ⟨i, hi, _⟩
        exact ⟨i, hi⟩
      · intro hex
        let S : Finset (Fin k) := Finset.univ.filter (fun i => (H i).Adj u v)
        have hSne : S.Nonempty := by
          rcases hex with ⟨i, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ := S.min' hSne
        have hi₀ : (H i₀).Adj u v := (Finset.mem_filter.mp (S.min'_mem hSne)).2
        refine ⟨i₀, hi₀, ?_⟩
        intro j hj hHj
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hHj⟩
        exact not_le_of_gt hj (S.min'_le j hj_mem)
  · rintro ⟨H, hplan, _, hsup⟩
    exact ⟨H, hplan, hsup⟩

/-- **Conjecture 00000000163 (Beineke's theorem at prime order).**
For every prime `p`, the thickness of the complete graph `K_p` (the minimum number of planar
subgraphs in a decomposition of `K_p`) equals `⌈(p + 2) / 6⌉`. -/
theorem main (p : ℕ) (hp : Nat.Prime p) :
    thickness (completeGraph (Fin p)) = ⌈(p + 2 : ℚ) / 6⌉₊ := by
  let S : Set ℕ := {k : ℕ | HasPlanarDecomposition (completeGraph (Fin p)) k}
  have hmem : ⌈(p + 2 : ℚ) / 6⌉₊ ∈ S :=
    upper_bound_planar_decomposition_completeGraph_prime hp
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow S) hmem
  · exact le_csInf ⟨⌈(p + 2 : ℚ) / 6⌉₊, hmem⟩ fun k hk =>
      lower_bound_planar_decomposition_completeGraph hp.two_le hk

end TLMC.P00000000163
