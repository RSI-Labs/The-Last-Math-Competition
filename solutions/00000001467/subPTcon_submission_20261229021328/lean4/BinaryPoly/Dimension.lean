import BinaryPoly.Distance
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
A linear functional constant on x and its neighbors is constant at all
vertices. Duality then gives the full affine direction space from the
incident edges. This proves the dimension-sensitive diameter bound.
-/

noncomputable section
open scoped Classical
open Module Set SimpleGraph

namespace TLMC.P00000001467.Poly
variable {ι V : Type} (P : Poly ι V)

theorem direction (x : V) :
    (affineSpan ℝ P.hull).direction =
      Submodule.span ℝ (range fun y => P.pt y - P.pt x) := by
  rw [hull, affineSpan_convexHull, direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right ℝ P.pt x]
  rfl

variable [Fintype ι] [Fintype V]

theorem constant_on_vertices (x : V) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (flat : ∀ y, P.graph.Adj x y → f (P.pt y) = f (P.pt x)) (z : V) :
    f (P.pt z) = f (P.pt x) := by
  apply le_antisymm
  · by_contra! lt
    obtain ⟨y, _, xy, improve⟩ := P.pivot f lt
    exact improve.ne (flat y xy).symm
  · by_contra! lt
    obtain ⟨y, _, xy, improve⟩ := P.pivot (-f) (neg_lt_neg lt)
    simp only [LinearMap.neg_apply, flat y xy, lt_self_iff_false] at improve

theorem incident_span (x : V) :
    (affineSpan ℝ P.hull).direction ≤
      Submodule.span ℝ (range fun y : {z // P.graph.Adj x z} => P.pt y.val - P.pt x) := by
  rw [P.direction x, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  rw [map_sub, sub_eq_zero]
  apply P.constant_on_vertices x f _ z
  intro y xy
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.mem_dualAnnihilator f).mp hf _
    (Submodule.subset_span ⟨⟨y, xy⟩, rfl⟩)

theorem dim_le_degree (x : V) :
    P.dim ≤ Fintype.card {y // P.graph.Adj x y} :=
  (Submodule.finrank_mono (P.incident_span x)).trans
    (finrank_range_le_card (R := ℝ) (fun y : {z // P.graph.Adj x z} => P.pt y.val - P.pt x))

/-- The coefficient of the vertex count is at most one even with the
full subtraction of the affine dimension retained. -/
theorem diam_add_dim_le [Nonempty V] : P.graph.diam + P.dim ≤ Fintype.card V := by
  obtain ⟨x, y, eq⟩ := SimpleGraph.exists_dist_eq_diam (G := P.graph)
  rw [← eq]
  exact (Nat.add_le_add_left (P.dim_le_degree x) _).trans
    (distance_plus_neighbors P.connected x y)

theorem original_inequality [Nonempty V] :
    P.graph.diam ≤ 2 * Fintype.card V - P.dim := by
  have := P.diam_add_dim_le
  omega

end TLMC.P00000001467.Poly
