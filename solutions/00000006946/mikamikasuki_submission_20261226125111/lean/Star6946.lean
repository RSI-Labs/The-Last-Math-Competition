import Cover6946
namespace QMC6946
open Cover6946
noncomputable def boxError (x y : ℝ) (b : Square) : ℝ :=
  |(if x < b.1.1 ∧ y < b.1.2 then (1 : ℝ) else 0) - b.1.1 * b.1.2|

noncomputable def starDiscrepancy (x y : ℝ) := sSup (Set.range (boxError x y))

lemma area (b : Square) : 0 ≤ b.1.1*b.1.2 ∧ b.1.1*b.1.2 ≤ 1 := by
  obtain ⟨h,k,l,m⟩ := b.2
  exact ⟨mul_nonneg h l, (mul_le_mul k m l zero_le_one).trans (by norm_num)⟩

theorem starDiscrepancy_half_half_ge :
    (279 / 400 : ℝ) ≤ starDiscrepancy (1/2) (1/2) := by
  have h : BddAbove (Set.range (boxError (1/2) (1/2))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, rfl⟩
    obtain ⟨l,u⟩ := area b
    unfold boxError
    rw [abs_le]
    split <;> constructor <;> linarith
  apply le_csSup h
  exact ⟨⟨(11/20,11/20), by norm_num⟩, by norm_num [boxError]⟩

theorem starDiscrepancy_three_fifths_le :
    starDiscrepancy (3/5) (3/5) ≤ 16/25 := by
  have b0 : Square := ⟨(0,0), by norm_num⟩
  apply csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨b0⟩)
  rintro _ ⟨b,rfl⟩
  obtain ⟨l,u⟩ := area b
  obtain ⟨ha,hb,hc,hd⟩ := b.2
  unfold boxError
  rw [abs_le]
  split
  next h =>
      have := mul_le_mul h.1.le h.2.le (by norm_num) ha
      constructor <;> linarith
  next h =>
      rcases not_and_or.mp h with h1|h2
      · have := mul_le_mul (le_of_not_gt h1) hd hc (by norm_num)
        constructor <;> linarith
      · have := mul_le_mul hb (le_of_not_gt h2) hc zero_le_one
        constructor <;> linarith
end QMC6946
