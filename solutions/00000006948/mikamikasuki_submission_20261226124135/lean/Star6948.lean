import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace QMC6948

/-- The one-point, one-dimensional star discrepancy of the point `x`.
It is the supremum over `0 ≤ t ≤ 1` of the absolute error in the
empirical CDF `1_{x<t}`. -/
noncomputable def onePointStarDiscrepancy (x : ℝ) : ℝ :=
  sSup (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
    |(if x < (t : ℝ) then (1 : ℝ) else 0) - t|)

theorem onePointStarDiscrepancy_ge_half (x : ℝ) (_hx0 : 0 ≤ x) (_hx1 : x < 1) :
    (1 / 2 : ℝ) ≤ onePointStarDiscrepancy x := by
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
      |(if x < (t : ℝ) then (1 : ℝ) else 0) - t|) := by
    refine ⟨1, ?_⟩
    rintro y ⟨t, rfl⟩
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    by_cases h : x < (t : ℝ)
    · simp only [if_pos h]
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (t : ℝ))]
      linarith
    · simp only [if_neg h]
      rw [abs_of_nonpos (by linarith : (0 : ℝ) - (t : ℝ) ≤ 0)]
      linarith
  have hmid : |(if x < (1 / 2 : ℝ) then (1 : ℝ) else 0) - (1 / 2 : ℝ)| = 1 / 2 := by
    split <;> norm_num
  have hmem : (1 / 2 : ℝ) ∈ Set.range (fun t : Set.Icc (0 : ℝ) 1 =>
      |(if x < (t : ℝ) then (1 : ℝ) else 0) - t|) := by
    refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
    exact hmid
  exact le_csSup hbdd hmem

end QMC6948
