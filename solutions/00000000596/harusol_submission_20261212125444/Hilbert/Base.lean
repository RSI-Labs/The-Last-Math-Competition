import Mathlib.RingTheory.Length
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Operations

/- The Z/16 base case via coheight in the actual ideal lattice. -/
namespace TLMC596

private abbrev B := ZMod 16
private def D (i : ℕ) : Ideal B := Ideal.span {(2 : B)^i}

private theorem step (i : ℕ)
    (strict : ∀ a : B, 2^i ≠ 2^(i+1)*a)
    (split : ∀ x : B, (∃ a, x = 2^(i+1)*a) ∨ (∃ a, 2^i = x*a)) :
    Order.coheight (D (i+1)) = Order.coheight (D i) + 1 := by
  have lt : D (i+1) < D i := by
    constructor
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr ⟨2, pow_succ _ _⟩)
    · intro h
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
        (h (Ideal.mem_span_singleton_self ((2 : B)^i)))
      exact strict a ha
  refine le_antisymm ?_ (Order.coheight_add_one_le lt)
  rw [Order.coheight_eq_iSup_gt_coheight]
  refine iSup_le fun J => iSup_le fun hj => add_le_add_left (Order.coheight_anti ?_) _
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (J : Set B) ⊆ D (i+1) from hj.not_ge)
  rcases split x with hx0 | ⟨a, ha⟩
  · exact (hx' (Ideal.mem_span_singleton.mpr hx0)).elim
  · rw [ha]
    exact Ideal.mul_mem_right _ _ hx

set_option maxHeartbeats 1300000 in
theorem base_length (n : ℕ) :
    Module.length B (B ⧸ (Ideal.span {(2 : B)})^n) = (↑(min n 4) : ℕ∞) := by
  rw [Module.length_quotient, Ideal.span_singleton_pow]
  change Order.coheight (D n) = _
  have h0 : Order.coheight (D 0) = 0 := by simp [D]
  have h1 : Order.coheight (D 1) = 1 := by
    rw [step 0 (by decide) (by decide), h0, zero_add]
  have h2 : Order.coheight (D 2) = 2 := by
    rw [step 1 (by decide) (by decide), h1]; rfl
  have h3 : Order.coheight (D 3) = 3 := by
    rw [step 2 (by decide) (by decide), h2]; rfl
  have h4 : Order.coheight (D 4) = 4 := by
    rw [step 3 (by decide) (by decide), h3]; rfl
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | k+4 =>
    have same : D (k+4) = D 4 := by
      simp only [D, pow_add, show (2:B)^4 = 0 by decide, mul_zero]
    rw [same, h4, min_eq_right (by omega)]
    rfl

end TLMC596
