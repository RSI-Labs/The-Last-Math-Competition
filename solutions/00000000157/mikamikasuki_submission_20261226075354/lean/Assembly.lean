import Templates
import Mathlib.Algebra.BigOperators.Fin
namespace Rings157

theorem assemble_counts {n : ℕ} (p t b : Fin (n+1) → ℕ) (c : Fin n → ℕ) :
    (∑ i, p i) + ((∑ i : Fin n, (b i.castSucc + t i.succ + c i)) +
      (t 0 + b (Fin.last n))) =
    (∑ i, (t i + b i + p i)) + ∑ i, c i := by
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ t, Fin.sum_univ_castSucc b]
  omega

theorem band_sum {I V : Type} [Fintype I] [BEq V]
    (F : I → List (List V)) (d : V × V) :
    (faceDarts (Finset.univ.toList.flatMap F)).count d =
      ∑ i, (faceDarts (F i)).count d := by
  rw [count_dart_bands]
  simp

def rowDarts {k : ℕ} (i : Fin k) :=
  TLMC157.orientedFaceEdges.map (Prod.map (blockVertex i) (blockVertex i))

theorem row_count {k : ℕ} (i : Fin k) (a b : Site k) :
    (rowDarts i).count (a,b) =
    if a.1 = i ∧ b.1 = i ∧ TLMC157.adjacent a.2 b.2 then 1 else 0 := by
  rcases a with ⟨j,x⟩
  rcases b with ⟨l,y⟩
  by_cases hj : j = i
  · subst j
    by_cases hl : l = i
    · subst l
      have hi : Function.Injective (Prod.map (blockVertex i) (blockVertex i)) := by
        rintro ⟨u,v⟩ ⟨s,t⟩ e
        simpa [blockVertex] using e
      simpa [rowDarts, blockVertex, TLMC157.oriented_edge_coverage] using
        List.count_map_of_injective TLMC157.orientedFaceEdges _ hi (x,y)
    · simp [hl, List.count_eq_zero_of_not_mem, rowDarts, blockVertex, List.mem_map, Ne.symm hl]
  · simp [hj, List.count_eq_zero_of_not_mem, rowDarts, blockVertex, List.mem_map, Ne.symm hj]

theorem row_total {k : ℕ} (a b : Site k) :
    (∑ i : Fin k, (rowDarts i).count (a,b)) =
    if a.1 = b.1 ∧ TLMC157.adjacent a.2 b.2 then 1 else 0 := by
  rw [Finset.sum_eq_single a.1]
  · simp [row_count, eq_comm (a := b.1)]
  · intro i _ hi
    simp [row_count, Ne.symm hi]
  · simp

def capTop {k : ℕ} (i : Fin k) :=
  boundaryDarts ([0,2,1].map (blockVertex i))
def capBottom {k : ℕ} (i : Fin k) :=
  boundaryDarts ([9,10,11].map (blockVertex i))

theorem row_split {k : ℕ} (i : Fin k) (d : Site k × Site k) :
    (rowDarts i).count d = (capTop i).count d + (capBottom i).count d +
      (faceDarts (pentagonFaces.map (List.map (blockVertex i)))).count d := by
  rw [rowDarts, ← block_decomposition, capTop, capBottom, darts_map, darts_map, faceDarts_map]
  simp only [List.map_append, List.count_append]
end Rings157
#print axioms Rings157.row_total

namespace Rings157
theorem assembly {n : ℕ} (d : Site (n+1) × Site (n+1)) (c : Fin n → ℕ)
    (hs : ∀ i : Fin n,
      (faceDarts (lateralFaces.map (List.map (seamVertex (k := n+1) i)))).count d =
        (capBottom i.castSucc).count d + (capTop i.succ).count d + c i) :
    (faceDarts (faces (n+1))).count d =
      (∑ i : Fin (n+1), (rowDarts i).count d) + ∑ i, c i := by
  have he : (faceDarts (endCapFaces (n+1))).count d =
      (capTop 0).count d + (capBottom (Fin.last n)).count d := by
    rw [endCapFaces, dif_pos (Nat.succ_pos n)]
    simp only [faceDarts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
    rfl
  rw [faces]
  refine (dart_split (blockFaces (n+1)) (seamFaces (n+1) ++ endCapFaces (n+1)) d).trans ?_
  rw [dart_split, he, blockFaces, seamFaces, band_sum, band_sum]
  simp only [hs, row_split]
  exact assemble_counts
    (fun i => (faceDarts (pentagonFaces.map (List.map (blockVertex i)))).count d)
    (fun i => (capTop i).count d) (fun i => (capBottom i).count d) c
end Rings157
#print axioms Rings157.assembly
