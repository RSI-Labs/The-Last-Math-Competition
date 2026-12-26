import Main.Upper

namespace TLMC.P00000000068

private theorem exists_kakeya_card (n : ℕ) (F : Type) [Field F] [Fintype F] :
    ∃ k : ℕ, ∃ S : Finset ((Fin n → F) × F), Kakeya S ∧ S.card = k := by
  obtain ⟨S, hS, _⟩ := upper n F
  exact ⟨S.card, S, hS, rfl⟩

/-- The least size of a Kakeya set in `F` to the power `n + 1`. -/
noncomputable def minCard (n : ℕ) (F : Type) [Field F] [Fintype F] : ℕ :=
  by
    classical
    exact Nat.find (exists_kakeya_card n F)

/-- The minimum is attained by a Kakeya set. -/
theorem exists_minCard (n : ℕ) (F : Type) [Field F] [Fintype F] :
    ∃ S : Finset ((Fin n → F) × F), Kakeya S ∧ S.card = minCard n F := by
  classical
  exact Nat.find_spec (exists_kakeya_card n F)

/-- No Kakeya set has smaller cardinality than `minCard`. -/
theorem minCard_le {n : ℕ} {F : Type} [Field F] [Fintype F]
    (S : Finset ((Fin n → F) × F)) (hS : Kakeya S) : minCard n F ≤ S.card := by
  classical
  exact Nat.find_min' (exists_kakeya_card n F) ⟨S, hS, rfl⟩

open Filter Topology

private theorem tendsto_upper_density (n : ℕ) :
    Tendsto (fun q : ℕ ↦ (1 + 1 / (q : ℝ)) ^ n / 2 ^ n + 1 / (q : ℝ))
      atTop (𝓝 ((1 : ℝ) / 2 ^ n)) := by
  have hinv : Tendsto (fun q : ℕ ↦ 1 / (q : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  simpa only [add_zero, one_pow] using (((hinv.const_add 1).pow n).div_const (2 ^ n)).add hinv

/-- The finite-field Kakeya lower bound and the quadratic construction squeeze the minimum
normalized cardinality to its limiting value, uniformly over fields of sufficiently large size. -/
theorem asymptotic (lower : ∀ (n : ℕ) (F : Type) [Field F] [Fintype F]
    (S : Finset ((Fin n → F) × F)), Kakeya S →
      (Fintype.card F : ℝ) ^ (n + 1) / 2 ^ n ≤ S.card) :
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      Q ≤ Fintype.card F →
        |(minCard n F : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) - (1 : ℝ) / 2 ^ n| < ε := by
  intro n ε hε
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp (tendsto_upper_density n) ε hε
  refine ⟨Q, ?_⟩
  intro F _ _ hF
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hqp : 0 < q ^ (n + 1) := pow_pos hq _
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨S, hS, hSc⟩ := exists_minCard n F
  have hlo : (1 : ℝ) / 2 ^ n ≤ (minCard n F : ℝ) / q ^ (n + 1) := by
    apply (le_div_iff₀ hqp).2
    calc
      _ = q ^ (n + 1) / 2 ^ n := by ring
      _ ≤ _ := by simpa only [hSc] using lower n F S hS
  obtain ⟨T, hT, hTc⟩ := upper n F
  have hmin : (minCard n F : ℝ) ≤ T.card := by exact_mod_cast minCard_le T hT
  have hTc' : (T.card : ℝ) * 2 ^ n ≤ q * (q + 1) ^ n + 2 ^ n * q ^ n := by
    dsimp [q]
    exact_mod_cast hTc
  have hup : (minCard n F : ℝ) / q ^ (n + 1) ≤ (1 + 1 / q) ^ n / 2 ^ n + 1 / q := by
    apply (div_le_iff₀ hqp).2
    apply le_of_mul_le_mul_right _ h2
    have hproduct : ((1 + 1 / q) ^ n / 2 ^ n + 1 / q) * q ^ (n + 1) * 2 ^ n =
        q * (q + 1) ^ n + 2 ^ n * q ^ n := by
      rw [one_add_div hq.ne', div_pow, pow_succ' q]
      field_simp
    rw [hproduct]
    exact (mul_le_mul_of_nonneg_right hmin h2.le).trans hTc'
  have hclose := hQ (Fintype.card F) hF
  rw [Real.dist_eq] at hclose
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (sub_le_sub_right hup _).trans_lt ((le_abs_self _).trans_lt hclose)

end TLMC.P00000000068
