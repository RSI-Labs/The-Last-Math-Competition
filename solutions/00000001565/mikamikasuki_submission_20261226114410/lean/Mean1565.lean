import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Mean1565

theorem mean_lower_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (bad : Ω → Prop) [DecidablePred bad] (hf : ∀ ω, 0 ≤ f ω)
    (hg : ∀ ω, ¬ bad ω → f ω = 1) :
    1 - (Fintype.card {ω // bad ω} : ℝ) / Fintype.card Ω ≤
      (∑ ω, f ω) / Fintype.card Ω := by
  classical
  let good : Ω → Prop := fun ω => ¬ bad ω
  have hgood : (∑ ω : Ω, (if bad ω then (0 : ℝ) else 1)) =
      (Fintype.card {ω // good ω} : ℝ) := by
    have hind : (∑ ω : Ω, (if bad ω then (0 : ℝ) else 1)) =
        ∑ ω : Ω, (if good ω then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro ω hω
      by_cases hb : bad ω <;> simp [good, hb]
    rw [hind]
    rw [← Finset.sum_filter, Fintype.card_subtype]
    simp
  have hsum : (Fintype.card {ω // good ω} : ℝ) ≤ ∑ ω : Ω, f ω := by
    rw [← hgood]
    apply Finset.sum_le_sum
    intro ω hω
    by_cases hb : bad ω
    · simp [hb, hf ω]
    · simp [hb, hg ω hb]
  have hcardNat : Fintype.card {ω // good ω} + Fintype.card {ω // bad ω} =
      Fintype.card Ω := by
    have hh : Fintype.card {ω // good ω} = Fintype.card Ω - Fintype.card {ω // bad ω} := by
      exact Fintype.card_subtype_compl bad
    have hle := Fintype.card_subtype_le (bad)
    omega
  have hcard : (Fintype.card {ω // good ω} : ℝ) + Fintype.card {ω // bad ω} =
      Fintype.card Ω := by exact_mod_cast hcardNat
  have hN : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty Ω›
  have hratio : (Fintype.card {ω // good ω} : ℝ) / Fintype.card Ω ≤
      (∑ ω : Ω, f ω) / Fintype.card Ω := (div_le_div_iff_of_pos_right hN).2 hsum
  have hidentity : (Fintype.card {ω // good ω} : ℝ) / Fintype.card Ω =
      1 - (Fintype.card {ω // bad ω} : ℝ) / Fintype.card Ω := by
    field_simp
    linarith [hcard]
  calc
    1 - (Fintype.card {ω // bad ω} : ℝ) / Fintype.card Ω =
        (Fintype.card {ω // good ω} : ℝ) / Fintype.card Ω := hidentity.symm
    _ ≤ (∑ ω : Ω, f ω) / Fintype.card Ω := hratio


end Mean1565
