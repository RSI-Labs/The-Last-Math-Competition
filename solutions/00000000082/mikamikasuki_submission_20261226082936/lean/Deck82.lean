import Scale82
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Length82
open Set Metric
variable {X Γ : Type*} [MetricSpace X] [SMul Γ X]

theorem countable_deck (Γ : Type*) [SMul Γ X] [ProperSpace X]
    [ProperlyDiscontinuousSMul Γ X] (x : X) : Countable Γ := by
  let s (n : ℕ) := {g : Γ | ((g • ·) '' ({x} : Set X) ∩ closedBall x (n : ℝ)).Nonempty}
  have hs : ∀ n, (s n).Finite := fun n =>
    finite_disjoint_inter_image isCompact_singleton (isCompact_closedBall x (n : ℝ))
  have hall : (univ : Set Γ) ⊆ ⋃ n, s n := by
    intro g _
    obtain ⟨n,hn⟩ := exists_nat_gt (dist (g • x) x)
    exact mem_iUnion.mpr ⟨n, g • x, ⟨x, rfl, rfl⟩, mem_closedBall.mpr hn.le⟩
  exact countable_univ_iff.mp ((countable_iUnion fun n => (hs n).countable).mono hall)

/-- Minimum displacement for a deck transformation, allowing the infimum
to be unattained. -/
noncomputable def displacement (X : Type*) [MetricSpace X] [SMul Γ X] (g : Γ) :=
  ⨅ x : X, dist x (g • x)

theorem avoid_displacements (Γ : Type*) [SMul Γ X] [ProperSpace X]
    [ProperlyDiscontinuousSMul Γ X] (x : X) :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ g : Γ, 0 < displacement X g →
      ∀ n : ℕ, 0 < n → c * displacement X g ≠ (n : ℝ) := by
  have := countable_deck Γ x
  let B := range (displacement X : Γ → ℝ) ∩ Ioi 0
  have h : B.Countable := (countable_range _).mono inter_subset_left
  obtain ⟨c,h₁,h₂,hc⟩ := exists_scale_avoiding_integers B h (fun _ h => h.2)
  exact ⟨c,h₁,h₂,fun g hg => hc _ ⟨⟨g,rfl⟩,hg⟩⟩
end Length82
#print axioms Length82.avoid_displacements
