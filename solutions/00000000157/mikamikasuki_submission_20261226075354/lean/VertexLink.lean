import Faces
import Corners
import Rotation
import Family
namespace Rings157
variable {k : ℕ}
def Turn (v : Site k) (x y : ↥(neighbors v)) : Prop :=
  (x.val,v,y.val) ∈ cornerFaceDarts (faces k)

theorem vertex_link (v : Site k) (hd : (faceDarts (faces k)).Nodup)
    (hm : ∀ a b : Site k, (a,b) ∈ faceDarts (faces k) ↔ b ∈ neighbors a)
    (asym : ∀ a b, (a,v,b) ∈ cornerFaceDarts (faces k) →
      (b,v,a) ∉ cornerFaceDarts (faces k)) :
    ∃ f : Equiv.Perm ↥(neighbors v), (∀ x y, Turn v x y ↔ f x = y) ∧
      ∀ x y, f.SameCycle x y := by
  have sym : ∀ a b : Site k, b ∈ neighbors a → a ∈ neighbors b := by
    intro a b
    rw [neighbors_iff, neighbors_iff, graph_iff, graph_iff]
    exact symmetric a b
  obtain ⟨p,q⟩ := face_projections (faces k)
  apply exists_single_cycle_permutation_of_unique_successors
  · rw [Fintype.card_coe]
    have := counts v
    omega
  · intro x
    obtain ⟨y,hy,hu⟩ := (unique_turns _ hd x.val v ((hm _ _).mpr (sym _ _ x.property))).1
    have h : y ∈ neighbors v := (hm _ _).mp (q.mem_iff.mp (List.mem_map.mpr ⟨_,hy,rfl⟩))
    exact ⟨⟨y,h⟩,hy,fun z hz => Subtype.ext (hu z.val hz)⟩
  · intro y
    obtain ⟨x,hx,hu⟩ := (unique_turns _ hd v y.val ((hm _ _).mpr y.property)).2
    have h : x ∈ neighbors v := by
      apply sym _ _
      apply (hm _ _).mp
      rw [← p]
      exact List.mem_map.mpr ⟨_,hx,rfl⟩
    exact ⟨⟨x,h⟩,hx,fun z hz => Subtype.ext (hu z.val hz)⟩
  · exact fun x h => asym _ _ h h
  · exact fun x y h => asym _ _ h.1 h.2
end Rings157
#print axioms Rings157.vertex_link
