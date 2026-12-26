import Surface82
import Kernel82
import Congruence82

open scoped UpperHalfPlane
namespace Length82
theorem gamma_free (g : Gamma) (x : ℍ) (h : g • x = x) : g = 1 :=
  free_kernel (fun ha hp he => Congruence82.principal_congruence_prime_torsion ha hp he) g x h

theorem conjecture82 :
    CompactSpace Surface ∧ IsQuotientCoveringMap project Gamma ∧
      (∀ g : Gamma, Isometry (fun w : ℍ => g • w)) ∧
      ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ n : ℕ, 0 < n → ¬ ClosedLength c n := by
  have hc := surface_cover gamma_free
  obtain ⟨c,h₁,h₂,h⟩ := no_integral_period
  refine ⟨compact_surface,hc,fun g => deck_iso g.val,c,h₁,h₂,?_⟩
  intro n hn hp
  obtain ⟨g,γ,hγ⟩ := lift_period hc hp
  exact h g γ n hn hγ
end Length82
#print axioms Length82.conjecture82
