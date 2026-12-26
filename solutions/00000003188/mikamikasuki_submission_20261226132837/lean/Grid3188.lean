import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace Prony3188
noncomputable section

def freq {M : ℕ} (j : Fin M) : ℝ := (j.val : ℝ) / M

lemma freq_mem {M : ℕ} (j : Fin M) : freq j ∈ Set.Ico (0:ℝ) 1 := by
  have hp : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  exact ⟨by unfold freq; positivity, (div_lt_one hp).mpr (by exact_mod_cast j.isLt)⟩

lemma freq_inj {M : ℕ} : Function.Injective (@freq M) := by
  intro i j h
  have hp : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  apply Fin.ext
  exact_mod_cast (div_left_inj' hp.ne').mp h

lemma close_grid (δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, 4 < M ∧ ∃ i j : Fin M, i ≠ j ∧ freq i = 0 ∧
      0 < freq j ∧ freq j < δ ∧ freq j < 1/4 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 4 (1/δ))
  have h4 : (4:ℝ) < M := (le_max_left _ _).trans_lt hM
  have h4' : 4 < M := by exact_mod_cast h4
  have hp : (0:ℝ) < M := by linarith
  refine ⟨M,h4',⟨0,by omega⟩,⟨1,by omega⟩,by simp,by simp [freq],?_⟩
  simp only [freq, Nat.cast_one]
  have hh := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hM)
  exact ⟨by positivity,(div_lt_iff₀ hp).mpr (by linarith),(div_lt_iff₀ hp).mpr (by linarith)⟩
end
end Prony3188
