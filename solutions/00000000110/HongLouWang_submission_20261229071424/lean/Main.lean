module

public import Basic
public import Bose
public import Construct
public import Average
public import Density
public import Scale

public section

namespace TLMC.P00000000110

open Filter

/-- For each order and each positive loss, every sufficiently large initial interval
contains a prime B_h set of the stated size. -/
theorem main (h : ℕ) (hh : 2 ≤ h) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ p ≤ N) ∧ IsBh h S ∧
      (N : ℝ) ^ (1 / (h : ℝ) - ε) ≤ (S.card : ℝ) := by
  filter_upwards [density ε he, eventually_ge_atTop (2 ^ h)] with N hπ hn
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  obtain ⟨k, hk, hsize, hroot⟩ := scale h N hh hn
  obtain ⟨A, hcard, hA, hB⟩ := bose h k hh hk
  obtain ⟨S, hS, hBh, hcount⟩ := average h N A (fun a ha ↦ (hA a ha).trans_le hsize) hB hn'
  refine ⟨S, hS, hBh, ?_⟩
  rw [hcard] at hcount
  have hav : (2 : ℝ) ^ k * Nat.primeCounting N ≤ 2 * (N : ℝ) * S.card := by
    exact_mod_cast hcount
  have hpos : 0 < (N : ℝ) := by positivity
  rw [Real.rpow_sub hpos, div_le_iff₀ (Real.rpow_pos_of_pos hpos ε)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * N by positivity)
  calc
    4 * (N : ℝ) * (N : ℝ) ^ (1 / (h : ℝ)) ≤
        ((Nat.primeCounting N : ℝ) * (N : ℝ) ^ ε) * (2 * (2 : ℝ) ^ k) :=
      mul_le_mul hπ hroot (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ k * Nat.primeCounting N) * (2 * (N : ℝ) ^ ε) := by ring
    _ ≤ (2 * (N : ℝ) * S.card) * (2 * (N : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_right hav (by positivity)
    _ = 4 * (N : ℝ) * (S.card * (N : ℝ) ^ ε) := by ring

end TLMC.P00000000110
