import Proper82
import Mathlib.Topology.Covering.Quotient
open scoped UpperHalfPlane
namespace Length82

abbrev Surface := MulAction.orbitRel.Quotient Gamma ℍ
noncomputable def project : ℍ → Surface := Quotient.mk (MulAction.orbitRel Gamma ℍ)

instance gamma_cont : ContinuousConstSMul Gamma ℍ :=
  ⟨fun g => (deck_iso g.val).continuous⟩

theorem compact_surface : CompactSpace Surface := by
  obtain ⟨K,hK,h⟩ := compact_fundamental_for_level_kernel
  have he : project '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | _ w =>
      obtain ⟨g,hg⟩ := h w
      exact ⟨g • w,hg,Quotient.sound ⟨g,rfl⟩⟩
  have hc : Continuous project := continuous_quotient_mk'
  exact ⟨he ▸ hK.image hc⟩

theorem surface_cover (free : ∀ (g : Gamma) (w : ℍ), g • w = w → g = 1) :
    IsQuotientCoveringMap project Gamma := by
  have : IsCancelSMul Gamma ℍ := isCancelSMul_iff_eq_one_of_smul_eq.mpr free
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

def ClosedLength (c T : ℝ) : Prop :=
  0 < T ∧ ∃ γ : ℝ → ℍ, Continuous γ ∧
    (∀ s t, c * dist (γ s) (γ t) = |s-t|) ∧
    ∀ s, project (γ (s+T)) = project (γ s)

theorem lift_period (hc : IsQuotientCoveringMap project Gamma) {c T : ℝ}
    (hp : ClosedLength c T) : ∃ (g : Gamma) (γ : ℝ → ℍ), AxisPeriod g c T γ := by
  obtain ⟨ht,γ,hγ,hd,he⟩ := hp
  obtain ⟨g,hg⟩ := hc.apply_eq_iff_mem_orbit.mp (he 0)
  refine ⟨g,γ,ht,hd,?_⟩
  have h₁ : Continuous (fun s => g • γ s) := hγ.const_smul g
  have h₂ : Continuous (fun s => γ (s+T)) := hγ.comp (continuous_id.add continuous_const)
  have hcomp : project ∘ (fun s => g • γ s) = project ∘ (fun s => γ (s+T)) := by
    funext s
    exact (hc.apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩).trans (he s).symm
  exact congrFun (hc.isCoveringMap.eq_of_comp_eq h₁ h₂ hcomp 0 hg)

end Length82
