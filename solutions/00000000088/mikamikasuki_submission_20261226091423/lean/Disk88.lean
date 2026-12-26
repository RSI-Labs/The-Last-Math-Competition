import Foliation88
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Normed.Module.Connected

open Filter Topology

namespace Period88

theorem shrink_disk {X : Type} [TopologicalSpace X] [T2Space X]
    (D : OpenPartialHomeomorph X (ℝ × ℝ)) (x : X) (hx : x ∈ D.source) :
    ∃ E : OpenPartialHomeomorph X (ℝ × ℝ),
      x ∈ E.source ∧ closure E.source ⊆ D.source ∧
      Set.EqOn E D E.source ∧ IsCompact (closure E.target) ∧
      IsPreconnected E.source ∧ IsCompact (closure E.source) := by
  have hDx : D x ∈ D.target := D.mapsTo hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp D.open_target (D x) hDx
  let q : ℝ × ℝ := D x
  let U : Set (ℝ × ℝ) := Metric.ball q (r / 2)
  let R : OpenPartialHomeomorph (ℝ × ℝ) X :=
    D.symm.restrOpen U Metric.isOpen_ball
  let E : OpenPartialHomeomorph X (ℝ × ℝ) := R.symm
  have hhalf : 0 < r / 2 := by linarith
  have hclosed : Metric.closedBall q (r / 2) ⊆ D.target :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans (by simpa [q] using hball)
  have hU : U ⊆ D.target := fun y hy => hclosed (Metric.ball_subset_closedBall hy)
  have hsource : E.source = D.symm '' U := by
    simp [E, R, U]
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      refine ⟨D y, hyU, ?_⟩
      exact D.left_inv hy
    · rintro ⟨z, hz, rfl⟩
      refine ⟨D.mapsTo_symm (hU hz), ?_⟩
      change D (D.symm z) ∈ U
      rw [D.right_inv (hU hz)]
      exact hz
  have htarget : E.target = U := by
    simp [E, R, U, hU]
  have hxE : x ∈ E.source := by
    rw [hsource]
    refine ⟨D x, ?_, D.left_inv hx⟩
    simp [U, q, hhalf]
  have hK : IsCompact (D.symm '' Metric.closedBall q (r / 2)) := by
    apply (isCompact_closedBall q (r / 2)).image_of_continuousOn
    exact D.continuousOn_symm.mono hclosed
  have hKclosed : IsClosed (D.symm '' Metric.closedBall q (r / 2)) := hK.isClosed
  have hsourceK : E.source ⊆ D.symm '' Metric.closedBall q (r / 2) := by
    rw [hsource]
    rintro y ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hclosureK : closure E.source ⊆ D.symm '' Metric.closedBall q (r / 2) :=
    closure_minimal hsourceK hKclosed
  have hKsubset : D.symm '' Metric.closedBall q (r / 2) ⊆ D.source := by
    rintro y ⟨z, hz, rfl⟩
    exact D.mapsTo_symm (hclosed hz)
  have htargetCompact : IsCompact (closure E.target) := by
    rw [htarget]
    exact (isCompact_closedBall q (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hpre : IsPreconnected E.source := by
    rw [hsource]
    simpa [U] using IsPreconnected.image
      (Metric.isPreconnected_ball : IsPreconnected (Metric.ball q (r / 2)))
      D.symm (D.continuousOn_symm.mono hU)
  refine ⟨E, hxE, hclosureK.trans hKsubset, ?_, htargetCompact, hpre, ?_⟩
  · intro y hy
    change R.symm y = D y
    rfl
  · exact hK.of_isClosed_subset isClosed_closure hclosureK

end Period88
