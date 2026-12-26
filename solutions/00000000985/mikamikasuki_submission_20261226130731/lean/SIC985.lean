import Frame985
import Cube985
import Phase985
namespace Orbit985
open Cube985 Phase985
noncomputable section
def cycle (v : Fin 3 × Fin 3 → V) :=
  inner3 (v (0,0)) (v (2,0)) * inner3 (v (2,0)) (v (1,0)) *
    inner3 (v (1,0)) (v (0,0))

theorem disproof : Nat.Prime 3 ∧ 3 < 50 ∧ w^3 = 1 ∧ w ≠ 1 ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧
    (∀ i, inner3 (orbit w z i) (orbit w z i) = 2) ∧
    (∀ i j, i ≠ j → ‖inner3 (orbit w z i) (orbit w z j)‖ = 1) ∧
    (∀ i j : Fin 3, (∑ b : Fin 3, entry (z*w^b.val) i j) = if i=j then 6 else 0) ∧
    Transcendental ℚ (cycle (orbit w z)) ∧
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → cycle (orbit w z) ∉ K := by
  obtain ⟨z,hz,_,ht⟩ := exists_phase
  have hw : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg w) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    rw [← norm_pow, w_cube, norm_one, one_pow]
  obtain ⟨ha,hb⟩ := angles w z hw one_add_w_add_w_sq hz
  refine ⟨by decide, by decide, w_cube, w_ne_one, z,hz,ha,hb,frame w z hw one_add_w_add_w_sq hz, ?_⟩
  have e : cycle (orbit w z) = -(z^3) := by simpa [cycle,orbit] using triple z
  rw [e]
  exact ⟨ht, fun K h => neg_cube_not_mem_finite_intermediate z ht K⟩
#print axioms disproof
end
end Orbit985
