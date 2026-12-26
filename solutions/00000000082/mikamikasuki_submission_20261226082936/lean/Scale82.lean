import Mathlib.Analysis.Real.Cardinality

open Set

/-- A countable positive length spectrum admits a common rescaling that avoids
all positive integral lengths. -/
theorem exists_scale_avoiding_integers (B : Set ℝ) (hB : B.Countable)
    (hpos : ∀ b ∈ B, 0 < b) :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ b ∈ B, ∀ n : ℕ, 0 < n → c * b ≠ (n : ℝ) := by
  let P : Type := {b : ℝ // b ∈ B} × {n : ℕ // 0 < n}
  let scale : P → ℝ := fun p => (p.2.1 : ℝ) / p.1.1
  have hBsub : Countable {b : ℝ // b ∈ B} := hB.to_subtype
  have : Countable P := inferInstance
  have hbad : (Set.range scale).Countable := Set.countable_range scale
  have hnot : ¬ Set.Ioo (1 : ℝ) 2 ⊆ Set.range scale := by
    intro hsub
    have hcount : (Set.Ioo (1 : ℝ) 2).Countable := hbad.mono hsub
    have hle : Cardinal.mk (Set.Ioo (1 : ℝ) 2) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hcount
    rw [Cardinal.mk_Ioo_real (by norm_num)] at hle
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
  obtain ⟨c, hc, hcn⟩ := Set.not_subset.mp hnot
  refine ⟨c, hc.1, hc.2, ?_⟩
  intro b hb n hn hEq
  apply hcn
  refine ⟨⟨⟨b, hb⟩, ⟨n, hn⟩⟩, ?_⟩
  dsimp [scale]
  rw [← hEq]
  field_simp [ne_of_gt (hpos b hb)]
