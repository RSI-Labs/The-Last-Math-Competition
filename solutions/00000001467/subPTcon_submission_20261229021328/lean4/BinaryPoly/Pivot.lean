import BinaryPoly.Geometry
import Mathlib.Data.Finset.Max

/-!
An improving step can be made along a genuine edge, even if some
coordinates must stay fixed. This supplies both connectivity and the
linear span of the incident directions.
-/

noncomputable section
open scoped Classical
open Set

namespace TLMC.P00000001467.Poly
variable {ι V : Type} [Fintype V] (P : Poly ι V)

/-- Vertices in the least coordinate subcube containing x and y. -/
def box (x y : V) : Finset V :=
  Finset.univ.filter fun z => ∀ i, P.pt x i = P.pt y i → P.pt z i = P.pt x i

theorem mem_box {x y z : V} :
    z ∈ P.box x y ↔ ∀ i, P.pt x i = P.pt y i → P.pt z i = P.pt x i := by
  simp only [box, Finset.mem_filter, Finset.mem_univ, true_and]

theorem left_mem (x y : V) : x ∈ P.box x y :=
  P.mem_box.mpr fun _ _ => rfl

theorem right_mem (x y : V) : y ∈ P.box x y :=
  P.mem_box.mpr fun _ h => h.symm

theorem box_symm (x y : V) : P.box x y = P.box y x := by
  ext z
  rw [mem_box, mem_box]
  exact ⟨fun h i e => (h i e.symm).trans e.symm, fun h i e => (h i e.symm).trans e.symm⟩

theorem box_subset {x y z w : V} (hz : z ∈ P.box x y) (hw : w ∈ P.box x y) :
    P.box z w ⊆ P.box x y := by
  intro u hu
  refine P.mem_box.mpr fun i e => ?_
  have a := P.mem_box.mp hz i e
  have b := P.mem_box.mp hw i e
  exact (P.mem_box.mp hu i (a.trans b.symm)).trans a

omit [Fintype V] in
theorem bit_choice {x y : V} {i : ι} (ne : P.pt x i ≠ P.pt y i) (z : V) :
    P.pt z i = P.pt x i ∨ P.pt z i = P.pt y i := by
  rcases P.bit x i with hx | hx <;> rcases P.bit y i with hy | hy <;>
    rcases P.bit z i with hz | hz <;> simp [hx, hy, hz] at ne ⊢

theorem box_smaller {x y z : V} (hz : z ∈ P.box x y) (ne : z ≠ y) :
    (P.box x z).card < (P.box x y).card := by
  apply Finset.card_lt_card
  refine ⟨P.box_subset (P.left_mem x y) hz, ?_⟩
  intro sub
  have hy := sub (P.right_mem x y)
  apply ne
  apply P.inj
  funext i
  by_cases e : P.pt x i = P.pt z i
  · exact e.symm.trans (P.mem_box.mp hy i e).symm
  rcases P.bit_choice e y with h | h
  · exact (e (P.mem_box.mp hz i h.symm).symm).elim
  · exact h.symm

variable [Fintype ι]

/-- A coordinate box cuts out a face of the actual hull. -/
theorem box_face (x y : V) :
    IsExtreme ℝ P.hull (convexHull ℝ (P.pt '' ↑(P.box x y))) := by
  let J := Finset.univ.filter fun i => P.pt x i = P.pt y i
  apply face_of_max (P.score x J) (P.score x J (P.pt x))
  · exact image_subset_range _ _
  · rintro _ ⟨z, rfl⟩
    exact (P.score_spec x z J).1
  · rintro _ ⟨z, rfl⟩
    rw [(P.score_spec x z J).2]
    simp [J, Set.mem_image, P.inj.eq_iff, mem_box]

/-- When y is the only vertex of the box better than x, tilt the
objective by x's strict peak. This exposes exactly their segment. -/
theorem edge_of_unique_improvement (x y : V) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (better : f (P.pt x) < f (P.pt y))
    (unique : ∀ z ∈ P.box x y, f (P.pt x) < f (P.pt z) → z = y) :
    P.graph.Adj x y := by
  have ne : x ≠ y := fun e => (ne_of_lt better) (by rw [e])
  let h := P.score x Finset.univ
  let a := h (P.pt x) - h (P.pt y)
  let b := f (P.pt y) - f (P.pt x)
  let g := a • f + b • h
  have ha : 0 < a := sub_pos.mpr (P.strict_peak ne.symm)
  have hb : 0 < b := sub_pos.mpr better
  have tie : g (P.pt y) = g (P.pt x) := by
    simp only [g, a, b, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have below (z : V) (hz : z ∈ P.box x y) (zx : z ≠ x) (zy : z ≠ y) :
      g (P.pt z) < g (P.pt x) := by
    have le : f (P.pt z) ≤ f (P.pt x) := le_of_not_gt fun e => zy (unique z hz e)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left le ha.le)
      (mul_lt_mul_of_pos_left (P.strict_peak zx) hb)
  refine ⟨ne, (P.box_face x y).trans ?_⟩
  rw [← convexHull_pair]
  apply face_of_max g (g (P.pt x))
  · exact insert_subset_iff.mpr ⟨⟨x, P.left_mem x y, rfl⟩,
      singleton_subset_iff.mpr ⟨y, P.right_mem x y, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    by_cases zx : z = x
    · exact zx ▸ le_rfl
    by_cases zy : z = y
    · exact zy.symm ▸ tie.le
    exact (below z hz zx zy).le
  · rintro _ ⟨z, hz, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff, P.inj.eq_iff]
    constructor
    · intro e
      by_contra! ex
      exact (below z hz ex.1 ex.2).ne e
    · rintro (rfl | rfl)
      · rfl
      · exact tie

/-- Pick a better vertex with smallest box. Every other better vertex
inside that box would have a strictly smaller one. -/
theorem pivot {x t : V} (f : (ι → ℝ) →ₗ[ℝ] ℝ) (better : f (P.pt x) < f (P.pt t)) :
    ∃ y ∈ P.box x t, P.graph.Adj x y ∧ f (P.pt x) < f (P.pt y) := by
  let A := (P.box x t).filter fun z => f (P.pt x) < f (P.pt z)
  have h : A.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨P.right_mem x t, better⟩⟩
  obtain ⟨y, hy, minimal⟩ := A.exists_min_image (fun z => (P.box x z).card) h
  obtain ⟨inside, improve⟩ := Finset.mem_filter.mp hy
  refine ⟨y, inside, P.edge_of_unique_improvement x y f improve ?_, improve⟩
  intro z hz ez
  by_contra ne
  have good : z ∈ A :=
    Finset.mem_filter.mpr ⟨P.box_subset (P.left_mem x t) inside hz, ez⟩
  exact not_le_of_gt (P.box_smaller hz ne) (minimal z good)

/-- Crossing any chosen differing coordinate without disturbing the
coordinates already shared with the target. -/
theorem cross {x t : V} {i : ι} (ne : P.pt x i ≠ P.pt t i) :
    ∃ y ∈ P.box x t, P.graph.Adj x y ∧ P.pt y i = P.pt t i := by
  let f : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have aux (g : (ι → ℝ) →ₗ[ℝ] ℝ) (better : g (P.pt x) < g (P.pt t))
      (fixed : ∀ y, P.pt y i = P.pt x i → g (P.pt y) = g (P.pt x)) :
      ∃ y ∈ P.box x t, P.graph.Adj x y ∧ P.pt y i = P.pt t i := by
    obtain ⟨y, hy, adj, h⟩ := P.pivot g better
    exact ⟨y, hy, adj, (P.bit_choice ne y).resolve_left fun e => h.ne (fixed y e).symm⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact aux f lt (fun _ e => e)
  · exact aux (-f) (neg_lt_neg gt) (fun _ e => congrArg Neg.neg e)

end TLMC.P00000001467.Poly
