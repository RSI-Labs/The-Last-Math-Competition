import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

open Filter Topology
namespace Graph1210

def segment : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)

noncomputable def gridPoint (m : ℕ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(m : ℝ) * p.1⌋, ⌊(m : ℝ) * p.2⌋)

noncomputable def grid (m : ℕ) : Set (ℤ × ℤ) := gridPoint m '' segment

theorem grid_eq (m : ℕ) (hm : 0 < m) :
    grid m = Set.Icc (0 : ℤ) (m : ℤ) ×ˢ ({0} : Set ℤ) := by
  ext z
  constructor
  · rintro ⟨p, hp, hz⟩
    rcases p with ⟨x,y⟩
    have hxy : (0 ≤ x ∧ x ≤ 1) ∧ y = 0 := by simpa [segment] using hp
    rcases hxy with ⟨⟨hx0,hx1⟩,hy⟩
    cases z with
    | mk a b =>
      have hz' : (⌊(m : ℝ) * x⌋, ⌊(m : ℝ) * y⌋) = (a,b) := hz
      cases hz'
      constructor
      · constructor
        · exact Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg m) hx0)
        · apply Int.floor_le_iff.2
          have hmul : (m : ℝ) * x ≤ (m : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg m) hx1
          exact lt_of_le_of_lt hmul (by exact_mod_cast (Nat.lt_succ_self m))
      · simp [hy]
  · intro hz
    have hz' : z.1 ∈ Set.Icc (0 : ℤ) (m : ℤ) ∧ z.2 = 0 := by simpa using hz
    rcases hz' with ⟨hz1,hz2⟩
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    let x : ℝ := (z.1 : ℝ) / (m : ℝ)
    let p : ℝ × ℝ := (x, 0)
    have hx0 : 0 ≤ x := by
      dsimp [x]
      exact div_nonneg (by exact_mod_cast hz1.1) hmR.le
    have hx1 : x ≤ 1 := by
      dsimp [x]
      rw [div_le_one hmR]
      exact_mod_cast hz1.2
    have hp : p ∈ segment := by simp [p, segment, hx0, hx1]
    have hmul : (m : ℝ) * x = (z.1 : ℝ) := by
      dsimp [x]
      field_simp
    refine ⟨p, hp, ?_⟩
    cases z with
    | mk a b =>
      have hb : b = 0 := by simpa using hz2
      subst b
      simp [gridPoint, p, x, hmul, Int.floor_intCast]

theorem grid_ncard (m : ℕ) (hm : 0 < m) : (grid m).ncard = m + 1 := by
  rw [grid_eq m hm, Set.ncard_prod]
  have hIcc : (Set.Icc (0 : ℤ) (m : ℤ)).ncard = m + 1 := by
    have hs : Set.Icc (0 : ℤ) (m : ℤ) = (Finset.Icc (0 : ℤ) (m : ℤ) : Set ℤ) := by
      ext z
      simp
    rw [hs, Set.ncard_coe_finset]
    simp [Int.card_Icc]
  simp [hIcc]

noncomputable def logRatio (m : ℕ) : ℝ := Real.log ((grid m).ncard) / Real.log (m : ℝ)

private noncomputable def mainRatio (m : ℕ) : ℝ :=
  Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)

private noncomputable def errorRatio (m : ℕ) : ℝ :=
  (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) / Real.log (m : ℝ)

theorem tendsto_mainRatio : Tendsto mainRatio atTop (𝓝 1) := by
  have hdiff : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) atTop (𝓝 0) :=
    Real.tendsto_log_nat_add_one_sub_log
  have hden : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto errorRatio atTop (𝓝 0) := by
    convert hdiff.div_atTop hden using 1; rfl
  have heq : ∀ᶠ m : ℕ in atTop, mainRatio m = 1 + errorRatio m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    dsimp [mainRatio, errorRatio]
    field_simp
    ring
  have hsum : Tendsto (fun m : ℕ => 1 + errorRatio m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add herr
  exact (tendsto_congr' heq).mpr hsum

theorem tendsto_logRatio : Tendsto logRatio atTop (𝓝 1) := by
  have heq : ∀ᶠ m : ℕ in atTop, logRatio m = mainRatio m := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp [logRatio, mainRatio, grid_ncard m hm, Nat.cast_add, Nat.cast_one]
  exact (tendsto_congr' heq).mpr tendsto_mainRatio

end Graph1210
