import Lower325
namespace Packing325
/-- A bounded interval has a one-dimensional grid cover at every scale. -/
theorem boxBound_Icc (a b : ℝ) : BoxBound 1 (Set.Icc a b) := by
  classical
  refine ⟨|b - a| + 2, by positivity, ?_⟩
  intro r hr hsmall
  by_cases hab : a ≤ b
  · let q : ℝ := (b - a) / r
    let N : ℕ := ⌊q⌋₊
    let F : Finset ℝ := (Finset.range (N + 1)).image (fun k : ℕ => a + (k : ℝ) * r)
    refine ⟨F, ?_, ?_⟩
    · intro x hx
      have hxa : a ≤ x := hx.1
      have hxb : x ≤ b := hx.2
      have ht0 : 0 ≤ (x - a) / r := div_nonneg (sub_nonneg.mpr hxa) hr.le
      have htq : (x - a) / r ≤ q := by
        dsimp [q]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hxb _) hr.le
      let k : ℕ := ⌊(x - a) / r⌋₊
      have hkq : k ≤ N := by
        dsimp [k, N]
        exact Nat.floor_mono htq
      have hkin : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hkmem : a + (k : ℝ) * r ∈ F := Finset.mem_image.mpr ⟨k, hkin, rfl⟩
      refine Set.mem_iUnion.mpr ⟨a + (k : ℝ) * r, Set.mem_iUnion.mpr ⟨hkmem, ?_⟩⟩
      have hlow := Nat.floor_le ht0
      have hupp := Nat.lt_floor_add_one ((x - a) / r)
      have hlow' : (k : ℝ) ≤ (x - a) / r := by simpa [k] using hlow
      have hupp' : (x - a) / r < (k : ℝ) + 1 := by simpa [k] using hupp
      have hdiff : x - (a + (k : ℝ) * r) = ((x - a) / r - k) * r := by
        field_simp [hr.ne']
        ring
      have hdiff0 : 0 ≤ x - (a + (k : ℝ) * r) := by
        rw [hdiff]
        exact mul_nonneg (sub_nonneg.mpr hlow') hr.le
      have hdiffr : x - (a + (k : ℝ) * r) < r := by
        rw [hdiff]
        have : (x - a) / r - k < 1 := by linarith
        nlinarith
      rw [Set.mem_Icc]
      constructor <;> linarith
    · have hcard : (F.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        have hc : F.card ≤ N + 1 := Finset.card_image_le.trans (Finset.card_range _).le
        exact_mod_cast hc
      have hN : (N : ℝ) ≤ q := by
        dsimp [N]
        exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hr.le)
      rw [Real.rpow_one]
      calc
        (F.card : ℝ) * r ≤ ((N + 1 : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hcard hr.le
        _ ≤ (q + 1) * r := by push_cast; gcongr
        _ = (b - a) + r := by dsimp [q]; rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
        _ ≤ |b - a| + 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
          linarith
  · refine ⟨∅, ?_, by simp; positivity⟩
    intro x hx
    exact (hab (le_trans hx.1 hx.2)).elim

end Packing325
