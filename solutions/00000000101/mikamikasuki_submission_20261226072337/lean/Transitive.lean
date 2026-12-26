import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Tactic.Choose

namespace Window101
open Filter Topology

abbrev Config := ℤ → Bool

def step (x : Config) : Config := fun i => x (i+1)

theorem step_iter (n : ℕ) (x : Config) (i : ℤ) :
    (step^[n]) x i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (step^[n]) x (i+1) = _
    rw [ih]
    congr 1
    omega

/-- Ambient open sets intersected with X are precisely relative open sets. -/
def TransitiveOn (X : Set Config) : Prop :=
  ∀ U V : Set Config, IsOpen U → IsOpen V →
    (X ∩ U).Nonempty → (X ∩ V).Nonempty →
    ∃ n : ℕ, 0 < n ∧ ∃ z ∈ X ∩ U, (step^[n]) z ∈ V

theorem from_windows (X : Set Config)
    (join : ∀ x ∈ X, ∀ y ∈ X, ∀ r n : ℤ, 1 ≤ r → 6*r < n →
      ∃ z ∈ X, ∀ i : ℤ, -r ≤ i → i ≤ r → z i = x i ∧ z (i+n) = y i) :
    TransitiveOn X := by
  rintro U V hU hV ⟨x, hx, xu⟩ ⟨y, hy, yv⟩
  let N : ℕ → ℕ := fun k => 7*(k+1)
  have blocks (k : ℕ) : ∃ z ∈ X, ∀ i : ℤ, -((k : ℤ)+1) ≤ i → i ≤ (k : ℤ)+1 →
      z i = x i ∧ (step^[N k]) z i = y i := by
    obtain ⟨z, hz, h⟩ := join x hx y hy (k+1) (N k) (by omega)
      (by unfold N; omega)
    refine ⟨z, hz, fun i hi hj => ?_⟩
    rw [step_iter]
    exact h i hi hj
  choose z hz hz' using blocks
  have eventual (i : ℤ) : ∀ᶠ k : ℕ in atTop,
      z k i = x i ∧ (step^[N k]) (z k) i = y i := by
    filter_upwards [eventually_ge_atTop i.natAbs] with k hk
    exact hz' k i (by omega) (by omega)
  have tx : Tendsto z atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' ((eventual i).mono fun _ h => h.1.symm)
  have ty : Tendsto (fun k => (step^[N k]) (z k)) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' ((eventual i).mono fun _ h => h.2.symm)
  obtain ⟨k, hu, hv⟩ := ((tx.eventually (hU.mem_nhds xu)).and
    (ty.eventually (hV.mem_nhds yv))).exists
  exact ⟨N k, by unfold N; omega, z k, ⟨hz k, hu⟩, hv⟩

end Window101
#print axioms Window101.from_windows
