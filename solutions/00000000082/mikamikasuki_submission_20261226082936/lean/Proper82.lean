import Discrete82
import Bound82
import Level82
import Periods82
open scoped UpperHalfPlane
namespace Length82

instance deck_proper : ProperlyDiscontinuousSMul Deck ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    exact finite_hits _ (bounded_coords K L hK hL)

abbrev Gamma := ↥level.ker

instance gamma_proper : ProperlyDiscontinuousSMul Gamma ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have hf : Set.Finite {g : Deck | ((g • ·) '' K ∩ L).Nonempty} :=
      finite_disjoint_inter_image hK hL
    exact hf.preimage (f := fun g : Gamma => g.val) Subtype.val_injective.injOn

theorem no_integral_period :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ (g : Gamma) (γ : ℝ → ℍ) (n : ℕ),
      0 < n → ¬ AxisPeriod g c n γ :=
  avoids_all_axis_periods Gamma UpperHalfPlane.I (fun g => deck_iso g.val)

end Length82
#print axioms Length82.no_integral_period
