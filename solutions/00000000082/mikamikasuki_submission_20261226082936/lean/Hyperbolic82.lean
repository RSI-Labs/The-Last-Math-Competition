import SurfaceProof82
open scoped UpperHalfPlane
open Real
namespace Length82
noncomputable section

/-- Space-form model of a closed hyperbolic surface. The metric in every
covering chart is the hyperbolic metric with distances multiplied by scale. -/
structure HyperbolicSurface (G : Type) [Group G] [MulAction G ℍ]
    (M : Type) [TopologicalSpace M] where
  projection : ℍ → M
  covering : IsQuotientCoveringMap projection G
  compact : CompactSpace M
  isometries : ∀ g : G, Isometry (fun w : ℍ => g • w)
  scale : ℝ
  positive : 0 < scale

namespace HyperbolicSurface
variable {G M : Type} [Group G] [MulAction G ℍ] [TopologicalSpace M]
def curvature (S : HyperbolicSurface G M) : ℝ := -(S.scale^2)⁻¹

def vertical (u : ℝ) : ℍ := ⟨⟨0,exp u⟩,exp_pos u⟩

/-- Complete unit-speed geodesics of the quotient in the upper half-plane
model, parametrized by the isometry group acting on the vertical geodesic. -/
def geodesic (S : HyperbolicSurface G M) (F : ℍ ≃ᵢ ℍ) (t : ℝ) : M :=
  S.projection (F (vertical (t / S.scale)))

def HasClosedGeodesic (S : HyperbolicSurface G M) (T : ℝ) : Prop :=
  0 < T ∧ ∃ F : ℍ ≃ᵢ ℍ, Function.Periodic (S.geodesic F) T

theorem vertical_iso : Isometry vertical := UpperHalfPlane.isometry_vertical_line 0

theorem model_speed (S : HyperbolicSurface G M) (F : ℍ ≃ᵢ ℍ) (s t : ℝ) :
    S.scale * dist (F (vertical (s / S.scale))) (F (vertical (t / S.scale))) = |s-t| := by
  rw [F.dist_eq, vertical_iso.dist_eq, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos S.positive, mul_div_cancel₀ _ S.positive.ne']
end HyperbolicSurface

def exampleSurface (c : ℝ) (hc : 0 < c) : HyperbolicSurface Gamma Surface :=
  ⟨project,surface_cover gamma_free,compact_surface,fun g => deck_iso g.val,c,hc⟩

theorem from_geodesic (c T : ℝ) (hc : 0 < c)
    (h : (exampleSurface c hc).HasClosedGeodesic T) : ClosedLength c T := by
  obtain ⟨ht,F,hF⟩ := h
  refine ⟨ht,fun t => F (HyperbolicSurface.vertical (t/c)),?_,
    (exampleSurface c hc).model_speed F,hF⟩
  exact F.continuous.comp (HyperbolicSurface.vertical_iso.continuous.comp
    (continuous_id.div_const c))

theorem counterexample82 :
    ∃ S : HyperbolicSurface Gamma Surface, S.curvature < 0 ∧
      ∀ p : ℕ, p.Prime → ¬ S.HasClosedGeodesic p := by
  obtain ⟨_,_,_,c,hc,_,h⟩ := conjecture82
  have hp : 0 < c := by linarith
  refine ⟨exampleSurface c hp,?_,fun p hprime hgeo =>
    h p hprime.pos (from_geodesic c p hp hgeo)⟩
  change -(c^2)⁻¹ < 0
  exact neg_neg_of_pos (by positivity)
end
end Length82
#print axioms Length82.counterexample82
