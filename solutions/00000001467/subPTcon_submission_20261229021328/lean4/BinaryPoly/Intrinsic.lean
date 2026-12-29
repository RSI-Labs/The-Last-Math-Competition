import BinaryPoly.Cube
import BinaryPoly.Dimension

/-! The bounds are properties of the hull. Here the vertex type is literally
the set of extreme points, with no choice of labels and no input graph. -/

noncomputable section
open SimpleGraph Set Module

namespace TLMC.P00000001467
variable {ι V W : Type}

def skeleton (K : Set (ι → ℝ)) : SimpleGraph (K.extremePoints ℝ) where
  Adj x y := x ≠ y ∧ IsExtreme ℝ K (segment ℝ x.val y.val)
  symm := fun _ _ h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩
  loopless := fun _ h => h.1 rfl

def vertexCount (K : Set (ι → ℝ)) : ℕ := Nat.card (K.extremePoints ℝ)

def dimension (K : Set (ι → ℝ)) : ℕ := finrank ℝ (affineSpan ℝ K).direction

private theorem ediam_mono_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.ediam ≤ G.ediam := by
  apply ediam_le_of_edist_le
  intro a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  refine le_trans ?_ (edist_le_ediam (G := G) (u := x) (v := y))
  rw [edist_eq_sInf (G := G)]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  have h := edist_le (p.map e.toHom)
  rw [Walk.length_map] at h
  exact h

namespace Poly
variable [Fintype ι] (P : Poly ι V)

def graphIso : P.graph ≃g skeleton P.hull where
  toEquiv := P.vertexEquiv
  map_rel_iff' := by
    intro x y
    change (P.vertexEquiv x ≠ P.vertexEquiv y ∧ _) ↔ (x ≠ y ∧ _)
    rw [P.vertexEquiv.injective.ne_iff]
    rfl

theorem skeleton_diam : (skeleton P.hull).diam = P.graph.diam := by
  have eq := le_antisymm (ediam_mono_iso P.graphIso) (ediam_mono_iso P.graphIso.symm)
  rw [SimpleGraph.diam, SimpleGraph.diam, eq]

theorem vertex_count [Fintype V] : vertexCount P.hull = Fintype.card V :=
  (Nat.card_congr P.vertexEquiv).symm.trans Nat.card_eq_fintype_card

end Poly

/-- Every nonempty finite set of binary points gives a polytope of the
labelled form, by taking the points themselves as labels. -/
def Binary (S : Set (ι → ℝ)) : Prop := ∀ x ∈ S, ∀ i, x i = 0 ∨ x i = 1

def ofSet (S : Set (ι → ℝ)) (bits : Binary S) : Poly ι S where
  pt := Subtype.val
  inj := Subtype.val_injective
  bit := fun x i => bits x.val x.property i

theorem ofSet_hull (S : Set (ι → ℝ)) (bits : Binary S) :
    (ofSet S bits).hull = convexHull ℝ S := by
  have eq : range (ofSet S bits).pt = S := by
    ext x
    exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [Poly.hull, eq]

/-- Both diameter bounds on the intrinsic graph of every binary hull. -/
theorem intrinsic_bounds [Fintype ι] (S : Set (ι → ℝ))
    (fin : S.Finite) (ne : S.Nonempty) (bits : Binary S) :
    let K := convexHull ℝ S
    (skeleton K).Connected ∧
    (skeleton K).diam + dimension K ≤ vertexCount K ∧
    2^(skeleton K).diam ≤ vertexCount K := by
  letI := fin.fintype
  letI : Nonempty S := ne.to_subtype
  let P := ofSet S bits
  dsimp only
  rw [← ofSet_hull S bits, P.skeleton_diam, P.vertex_count]
  exact ⟨P.connected.map P.graphIso.toHom P.graphIso.surjective,
    P.diam_add_dim_le, P.pow_diam_le⟩

end TLMC.P00000001467
