import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational

namespace TLMC.P00000000137

open MeasureTheory Set GenContFract

/-- The Gauss continued-fraction map `T(x) = fract(1/x)` on `ℝ` (with `T(0) = 0`). -/
noncomputable def gaussMap (x : ℝ) : ℝ :=
  Int.fract x⁻¹

/-- The `n`-th partial quotient `a_n(α)` of the regular continued fraction expansion
`α = [a_0; a_1, a_2, ...]` computed by Mathlib's `GenContFract.of α` (for `n ≥ 1`),
returned as a natural number (`0` if the expansion terminates before index `n`). -/
noncomputable def partialQuotient (α : ℝ) (n : ℕ) : ℕ :=
  match IntFractPair.stream α n with
  | some p => p.b.toNat
  | none => 0

/-- The `k`-th open Gauss branch `J_k = (1 / (k + 1), 1 / k)` for `k ≥ 1`. -/
noncomputable def gaussBranch (k : ℕ) : Set ℝ :=
  Set.Ioo (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))

lemma measurableSet_gaussBranch (k : ℕ) : MeasurableSet (gaussBranch k) :=
  measurableSet_Ioo

lemma gaussBranch_subset_Ioo {k : ℕ} (hk : 1 ≤ k) : gaussBranch k ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast ( Nat.pos_of_ne_zero (by omega) )
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · exact lt_trans (by positivity) hx.1
  · refine lt_of_lt_of_le hx.2 ?_
    rw [div_le_iff₀ hkpos]
    linarith

lemma pairwiseDisjoint_gaussBranch :
    Pairwise (fun j l : ℕ => Disjoint (gaussBranch (j + 1)) (gaussBranch (l + 1))) := by
  intro j l hjl
  rw [Set.disjoint_iff]
  intro x ⟨hxj, hxl⟩
  rcases lt_trichotomy j l with hlt | rfl | hgt
  · have hle_nat : j + 1 + 1 ≤ l + 1 := by omega
    have hle : (((j + 1 : ℕ) : ℝ) + 1) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    have hpos1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv : 1 / ((l + 1 : ℕ) : ℝ) ≤ 1 / (((j + 1 : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos1 hle
    exact lt_irrefl x (lt_of_lt_of_le hxl.2 (le_trans hdiv hxj.1.le))
  · exact hjl rfl
  · have hle_nat : l + 1 + 1 ≤ j + 1 := by omega
    have hle : (((l + 1 : ℕ) : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    have hpos1 : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv : 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 / (((l + 1 : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos1 hle
    exact lt_irrefl x (lt_of_lt_of_le hxj.2 (le_trans hdiv hxl.1.le))

lemma gaussMap_nonneg (x : ℝ) : 0 ≤ gaussMap x :=
  Int.fract_nonneg _

lemma gaussMap_lt_one (x : ℝ) : gaussMap x < 1 :=
  Int.fract_lt_one _

@[fun_prop]
lemma measurable_gaussMap : Measurable gaussMap :=
  measurable_fract.comp measurable_inv

lemma measurable_gaussMap_iterate (m : ℕ) : Measurable (gaussMap^[m]) :=
  measurable_gaussMap.iterate m

@[simp]
lemma irrational_fract_iff {x : ℝ} : Irrational (Int.fract x) ↔ Irrational x := by
  rw [Int.fract, irrational_sub_intCast_iff]

lemma irrational_gaussMap {x : ℝ} (hx : Irrational x) : Irrational (gaussMap x) := by
  simpa [gaussMap] using hx.inv

lemma irrational_gaussMap_iterate {x : ℝ} (hx : Irrational x) (m : ℕ) :
    Irrational (gaussMap^[m] x) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact irrational_gaussMap ih

lemma irrational_fract_mem_Ioo {x : ℝ} (hx : Irrational x) :
    Int.fract x ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, Int.fract_lt_one x⟩
  have hne : Int.fract x ≠ 0 := (irrational_fract_iff.mpr hx).ne_zero
  exact lt_of_le_of_ne (Int.fract_nonneg x) hne.symm

lemma irrational_gaussMap_iterate_mem_Ioo {x : ℝ} (hx : Irrational x) (hx01 : x ∈ Set.Ioo (0 : ℝ) 1)
    (m : ℕ) : gaussMap^[m] x ∈ Set.Ioo (0 : ℝ) 1 := by
  cases m with
  | zero => simpa using hx01
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact irrational_fract_mem_Ioo (irrational_gaussMap_iterate hx m).inv

lemma stream_add_int (α : ℝ) (z : ℤ) (m : ℕ) :
    IntFractPair.stream (α + (z : ℝ)) (m + 1) = IntFractPair.stream α (m + 1) := by
  induction m with
  | zero =>
    simp [IntFractPair.stream, IntFractPair.of, Int.fract_add_intCast]
  | succ m ih =>
    rw [IntFractPair.stream, ih]
    rfl

lemma partialQuotient_add_int (α : ℝ) (z : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    partialQuotient (α + (z : ℝ)) n = partialQuotient α n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [partialQuotient, stream_add_int]

lemma partialQuotient_fract (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    partialQuotient (Int.fract α) n = partialQuotient α n := by
  have h : Int.fract α = α + ((-⌊α⌋ : ℤ) : ℝ) := by
    simp [Int.fract, sub_eq_add_neg]
  rw [h, partialQuotient_add_int α (-⌊α⌋) hn]

lemma irrational_stream_succ_eq {α : ℝ} (hα : Irrational α) (m : ℕ) :
    IntFractPair.stream α (m + 1) =
      some ⟨⌊(gaussMap^[m] (Int.fract α))⁻¹⌋,
        gaussMap^[m + 1] (Int.fract α)⟩ := by
  have hfr0 : Irrational (Int.fract α) := irrational_fract_iff.mpr hα
  induction m with
  | zero =>
    have hne : (IntFractPair.of α).fr ≠ 0 := by
      simpa [IntFractPair.of] using hfr0.ne_zero
    rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero α) hne]
    simp [IntFractPair.of, gaussMap]
  | succ m ih =>
    have hne : gaussMap^[m + 1] (Int.fract α) ≠ 0 :=
      (irrational_gaussMap_iterate hfr0 (m + 1)).ne_zero
    rw [IntFractPair.stream_succ_of_some ih hne]
    simp [IntFractPair.of, gaussMap, Function.iterate_succ_apply']

lemma irrational_partialQuotient_pos {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ partialQuotient α n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [partialQuotient, irrational_stream_succ_eq hα m]
  have hfr0 : Irrational (Int.fract α) := irrational_fract_iff.mpr hα
  have hy : gaussMap^[m] (Int.fract α) ∈ Set.Ioo (0 : ℝ) 1 :=
    irrational_gaussMap_iterate_mem_Ioo hfr0 (irrational_fract_mem_Ioo hα) m
  have h1 : (1 : ℝ) < (gaussMap^[m] (Int.fract α))⁻¹ :=
    one_lt_inv₀ hy.1 |>.mpr hy.2
  have hfloor : (1 : ℤ) ≤ ⌊(gaussMap^[m] (Int.fract α))⁻¹⌋ :=
    Int.le_floor.mpr (by norm_num; exact h1.le)
  dsimp only
  omega

lemma irrational_partialQuotient_cast_int {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (partialQuotient α n : ℤ) = ⌊(gaussMap^[n - 1] (Int.fract α))⁻¹⌋ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, partialQuotient, irrational_stream_succ_eq hα m]
  have hfr0 : Irrational (Int.fract α) := irrational_fract_iff.mpr hα
  have hy : gaussMap^[m] (Int.fract α) ∈ Set.Ioo (0 : ℝ) 1 :=
    irrational_gaussMap_iterate_mem_Ioo hfr0 (irrational_fract_mem_Ioo hα) m
  have hpos : (0 : ℝ) ≤ (gaussMap^[m] (Int.fract α))⁻¹ :=
    inv_nonneg.mpr hy.1.le
  have hfloor : (0 : ℤ) ≤ ⌊(gaussMap^[m] (Int.fract α))⁻¹⌋ :=
    Int.floor_nonneg.mpr hpos
  exact Int.toNat_of_nonneg hfloor

/-- For every irrational `α` and `n ≥ 1`, `partialQuotient α n` agrees with the `(n - 1)`-th
partial denominator of Mathlib's `GenContFract.of α`. -/
theorem irrational_partDens_eq_partialQuotient {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (GenContFract.of α).partDens.get? (n - 1) = some (partialQuotient α n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream (irrational_stream_succ_eq hα m)
  have hp : (GenContFract.of α).partDens.get? m =
      some ((⌊(gaussMap^[m] (Int.fract α))⁻¹⌋ : ℤ) : ℝ) := by
    simp [GenContFract.partDens, hs]
  rw [hp]
  congr 1
  have hcast := irrational_partialQuotient_cast_int hα (n := m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hcast
  exact_mod_cast hcast.symm

lemma irrational_partialQuotient_eq_iff_mem_gaussBranch {x : ℝ} (hx : Irrational x)
    (hx01 : x ∈ Set.Ioo (0 : ℝ) 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    partialQuotient x n = k ↔ gaussMap^[n - 1] x ∈ gaussBranch k := by
  have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx01.1.le, hx01.2⟩
  have hy_irr : Irrational (gaussMap^[n - 1] x) := irrational_gaussMap_iterate hx (n - 1)
  have hy_mem : gaussMap^[n - 1] x ∈ Set.Ioo (0 : ℝ) 1 :=
    irrational_gaussMap_iterate_mem_Ioo hx hx01 (n - 1)
  set y := gaussMap^[n - 1] x
  have hy_pos : 0 < y := hy_mem.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast := irrational_partialQuotient_cast_int hx hn
  rw [hfr] at hcast
  constructor
  · intro hpk
    have hfl : ⌊y⁻¹⌋ = (k : ℤ) := by
      rw [← hpk]
      exact hcast.symm
    have hle : ((k : ℤ) : ℝ) ≤ y⁻¹ := by
      rw [← hfl]; exact Int.floor_le y⁻¹
    have hlt1 : y⁻¹ < ((k : ℤ) : ℝ) + 1 := by
      rw [← hfl]; exact Int.lt_floor_add_one y⁻¹
    simp only [Int.cast_natCast] at hle hlt1
    have hne : (k : ℝ) ≠ y⁻¹ := by
      intro heq
      apply hy_irr.inv
      exact ⟨(k : ℚ), by simpa using heq⟩
    have hlt0 : (k : ℝ) < y⁻¹ := lt_of_le_of_ne hle hne
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hk1_pos]
      have : y⁻¹ * y < ((k : ℝ) + 1) * y := mul_lt_mul_of_pos_right hlt1 hy_pos
      rw [inv_mul_cancel₀ hy_pos.ne'] at this
      linarith
    · rw [lt_div_iff₀ hk_pos]
      have : (k : ℝ) * y < y⁻¹ * y := mul_lt_mul_of_pos_right hlt0 hy_pos
      rw [inv_mul_cancel₀ hy_pos.ne'] at this
      linarith
  · rintro ⟨h1, h2⟩
    have hle : ((k : ℤ) : ℝ) ≤ y⁻¹ := by
      simp only [Int.cast_natCast]
      rw [lt_div_iff₀ hk_pos] at h2
      have : (k : ℝ) < y⁻¹ := by
        rw [lt_inv_comm₀ hk_pos hy_pos, inv_eq_one_div, lt_div_iff₀ hk_pos]
        linarith
      exact this.le
    have hlt1 : y⁻¹ < ((k : ℤ) : ℝ) + 1 := by
      simp only [Int.cast_natCast]
      rw [div_lt_iff₀ hk1_pos] at h1
      rw [inv_lt_comm₀ hy_pos hk1_pos, inv_eq_one_div, div_lt_iff₀ hk1_pos]
      linarith
    have hfl : ⌊y⁻¹⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hle, hlt1⟩
    have : (partialQuotient x n : ℤ) = (k : ℤ) := hcast.trans hfl
    exact_mod_cast this

/-- Lebesgue-almost every real number is irrational. -/
theorem ae_irrational : ∀ᵐ α : ℝ ∂MeasureTheory.volume, Irrational α := by
  rw [ae_iff]
  have hsub : {α : ℝ | ¬ Irrational α} = Set.range ((↑) : ℚ → ℝ) := by
    ext α
    simp [Irrational]
  rw [hsub]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume

end TLMC.P00000000137
