import Minimum82
import Mathlib.Data.Nat.Prime.Basic

namespace Length82
variable {X Γ : Type*} [MetricSpace X] [SMul Γ X]

/-- A unit-speed line for the distance scaled by c, periodic modulo g. -/
def AxisPeriod (g : Γ) (c T : ℝ) (γ : ℝ → X) : Prop :=
  0 < T ∧ (∀ s t, c * dist (γ s) (γ t) = |s-t|) ∧
    ∀ s, g • γ s = γ (s+T)

theorem period_eq (g : Γ) (hg : Isometry (fun z : X => g • z))
    {c T : ℝ} (hc : 0 < c) {γ : ℝ → X} (h : AxisPeriod g c T γ) :
    c * displacement X g = T := by
  obtain ⟨ht,hd,hgγ⟩ := h
  have hi (n : ℕ) : (fun z : X => g • z)^[n] (γ 0) = γ (n*T) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [hgγ, add_mul]
  have ha (n : ℕ) : dist (γ 0) ((fun z : X => g • z)^[n] (γ 0)) = n*(T/c) := by
    rw [hi, ← mul_div_assoc, eq_div_iff hc.ne', mul_comm, hd, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [axis_length g hg _ _ ha, mul_div_cancel₀ _ hc.ne']

theorem avoids_all_axis_periods (Γ : Type*) [SMul Γ X] [ProperSpace X]
    [ProperlyDiscontinuousSMul Γ X] (x : X)
    (his : ∀ g : Γ, Isometry (fun z : X => g • z)) :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ (g : Γ) (γ : ℝ → X) (n : ℕ),
      0 < n → ¬ AxisPeriod g c n γ := by
  obtain ⟨c,h₁,h₂,ha⟩ := avoid_displacements Γ x
  refine ⟨c,h₁,h₂,?_⟩
  intro g γ n hn h
  have hc : 0 < c := by linarith
  have he := period_eq g (his g) hc h
  have hp : 0 < displacement X g := pos_of_mul_pos_right (he.symm ▸ h.1) hc.le
  exact ha g hp n hn he

end Length82
#print axioms Length82.avoids_all_axis_periods
