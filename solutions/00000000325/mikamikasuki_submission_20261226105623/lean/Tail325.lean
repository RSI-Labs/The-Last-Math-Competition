import Lower325
open Filter
namespace Packing325
theorem tail_zero (u : ℕ → ℝ) (hu : ∀ q, 0 ≤ u q)
    (h : ∀ m N : ℕ, ∃ q ≥ N, u q < (m + 1 : ℝ)⁻¹) :
    liminf u atTop = 0 := by
  rw [liminf_eq]
  have h0 : (0 : ℝ) ∈ {b : ℝ | ∀ᶠ q in atTop, b ≤ u q} := Eventually.of_forall hu
  apply IsGreatest.csSup_eq
  refine ⟨h0,?_⟩
  intro b hb
  by_contra! hpos
  obtain ⟨m,hm⟩ := exists_nat_gt b⁻¹
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  obtain ⟨q,hq,he⟩ := h m N
  have hlt : (m + 1 : ℝ)⁻¹ < b := (inv_lt_comm₀ (by positivity) hpos).mpr (by linarith)
  exact (hN q hq).not_gt (he.trans hlt)
end Packing325
