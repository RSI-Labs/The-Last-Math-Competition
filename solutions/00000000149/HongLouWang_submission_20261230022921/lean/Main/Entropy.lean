module

public import Main.Defs
public import Main.Equidistribution

/-!
# Positive and Infinite Kolmogorov–Sinai Entropy of the i.i.d. Uniform Prime Orbit Limit

We evaluate the dynamical block complexity and Kolmogorov–Sinai measure-theoretic entropy of
`iidUniformMeasure` (`λ^{⊗ ℕ}` on `ℕ → HalfOpenUnitInterval`) under `shift`:
1. For every `m ≥ 2`, we construct the uniform `m`-ary measurable partition
   `uniformPartition m hm : FiniteMeasurablePartition (ℕ → HalfOpenUnitInterval)` splitting
   the time-0 coordinate `ω 0 ∈ [0, 1)` into `[k / m, (k + 1) / m)` for `k ∈ {0, ..., m - 1}`.
2. We prove that the `n`-step dynamical join `dynamicalJoin shift measurable_shift (uniformPartition m hm) n`
   consists of `m ^ n` non-empty disjoint cylinder atoms (exponential block complexity), each of
   `iidUniformMeasure`-measure `(1 / m) ^ n`, so its Shannon entropy is `(n : ℝ) * Real.log (m : ℝ)`.
3. Consequently, `partitionEntropy iidUniformMeasure shift measurable_shift (uniformPartition m hm) =
   ENNReal.ofReal (Real.log (m : ℝ))` (in particular `log 2 > 0` for the binary partition `m = 2`),
   and taking the supremum over all `m ≥ 2` yields
   `measureEntropy iidUniformMeasure shift measurable_shift = ⊤ ≠ 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory

namespace TLMC.P00000000149

/-! ### Part 1: Uniform `m`-ary Partition of `ℕ → HalfOpenUnitInterval` -/

/-- The `k`-th `m`-ary subinterval `[k / m, (k + 1) / m)` inside `HalfOpenUnitInterval`. -/
def halfOpenSlice (m k : ℕ) : Set HalfOpenUnitInterval :=
  { x : HalfOpenUnitInterval |
    ((k : ℝ) / (m : ℝ)) ≤ x.val ∧ x.val < (((k + 1 : ℕ) : ℝ) / (m : ℝ)) }

lemma measurableSet_halfOpenSlice (m k : ℕ) : MeasurableSet (halfOpenSlice m k) := by
  have heq : halfOpenSlice m k =
      Subtype.val ⁻¹' Set.Ico ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) := rfl
  rw [heq]
  exact measurableSet_Ico.preimage measurable_subtypeVal

lemma halfOpenSlice_nonempty {m k : ℕ} (hk : k < m) : (halfOpenSlice m k).Nonempty := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hx_mem : (k : ℝ) / (m : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_lt_one hm_pos).mpr ?_⟩
    exact_mod_cast hk
  refine ⟨⟨(k : ℝ) / (m : ℝ), hx_mem⟩, le_rfl, ?_⟩
  refine div_lt_div_of_pos_right ?_ hm_pos
  exact_mod_cast Nat.lt_add_one k

lemma halfOpenSlice_disjoint {m k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (halfOpenSlice m k₁) (halfOpenSlice m k₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  by_cases hm0 : m = 0
  · subst hm0
    simp [halfOpenSlice] at hx₁ hx₂
    linarith [hx₁.1, hx₁.2]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((k₁ + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (k₂ : ℝ) / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      exact_mod_cast hlt
    linarith [hx₁.2, hx₂.1]
  · have hle : ((k₂ + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (k₁ : ℝ) / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      exact_mod_cast hgt
    linarith [hx₂.2, hx₁.1]

lemma halfOpenLebesgue_halfOpenSlice {m k : ℕ} (hk : k < m) :
    halfOpenLebesgue (halfOpenSlice m k) = ENNReal.ofReal (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  rw [halfOpenLebesgue_apply (measurableSet_halfOpenSlice m k)]
  have himg : Subtype.val '' halfOpenSlice m k =
      Set.Ico ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have hsub : Set.Ico ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆
        Set.Ico (0 : ℝ) 1 := by
      intro t ht
      refine ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
      rw [div_le_one hm_pos]
      exact_mod_cast hk
    change Subtype.val '' (Subtype.val ⁻¹'
      Set.Ico ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ))) = _
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub]
  rw [himg, Real.volume_Ico]
  congr 1
  push_cast
  ring

/-- Time-0 cylinder set `{ ω | ω 0 ∈ halfOpenSlice m k }`. -/
def timeZeroSlice (m k : ℕ) : Set (ℕ → HalfOpenUnitInterval) :=
  (fun ω : ℕ → HalfOpenUnitInterval ↦ ω 0) ⁻¹' halfOpenSlice m k

lemma measurableSet_timeZeroSlice (m k : ℕ) : MeasurableSet (timeZeroSlice m k) :=
  (measurableSet_halfOpenSlice m k).preimage (measurable_pi_apply 0)

lemma timeZeroSlice_nonempty {m k : ℕ} (hk : k < m) : (timeZeroSlice m k).Nonempty := by
  obtain ⟨x, hx⟩ := halfOpenSlice_nonempty hk
  exact ⟨fun _ ↦ x, hx⟩

lemma timeZeroSlice_disjoint {m k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (timeZeroSlice m k₁) (timeZeroSlice m k₂) :=
  (halfOpenSlice_disjoint hne).preimage _

lemma timeZeroSlice_injOn (m : ℕ) :
    Set.InjOn (timeZeroSlice m) (range m : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ hEq
  rw [mem_coe, mem_range] at hk₁ hk₂
  by_contra hne
  obtain ⟨ω, hω⟩ := timeZeroSlice_nonempty hk₁
  have hω₂ : ω ∈ timeZeroSlice m k₂ := hEq ▸ hω
  exact Set.disjoint_left.mp (timeZeroSlice_disjoint hne) hω hω₂

/-- The uniform `m`-ary measurable partition of `ℕ → HalfOpenUnitInterval` (`1 ≤ m`). -/
def uniformPartition (m : ℕ) (hm : 1 ≤ m) :
    FiniteMeasurablePartition (ℕ → HalfOpenUnitInterval) where
  parts := by
    classical
    exact (range m).image (timeZeroSlice m)
  measurable_parts := by
    classical
    intro A hA
    rcases mem_image.mp hA with ⟨k, _, rfl⟩
    exact measurableSet_timeZeroSlice m k
  pairwiseDisjoint := by
    classical
    intro A hA B hB hAB
    rw [coe_image] at hA hB
    rcases hA with ⟨k₁, _, rfl⟩
    rcases hB with ⟨k₂, _, rfl⟩
    have hne : k₁ ≠ k₂ := fun h ↦ hAB (congrArg _ h)
    exact timeZeroSlice_disjoint hne
  sUnion_eq_univ := by
    classical
    ext ω
    simp only [coe_image, coe_range, Set.sUnion_image, Set.mem_iUnion, Set.mem_Iio,
      Set.mem_univ, iff_true]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let k : ℕ := ⌊(ω 0).val * (m : ℝ)⌋₊
    have hnn : 0 ≤ (ω 0).val * (m : ℝ) := mul_nonneg (ω 0).property.1 hm_pos.le
    have hk_lt : k < m := by
      rw [Nat.floor_lt hnn]
      calc (ω 0).val * (m : ℝ) < 1 * (m : ℝ) :=
            mul_lt_mul_of_pos_right (ω 0).property.2 hm_pos
        _ = (m : ℝ) := one_mul _
    refine ⟨k, hk_lt, ?_⟩
    dsimp [timeZeroSlice, halfOpenSlice]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hm_pos]
      exact Nat.floor_le hnn
    · rw [lt_div_iff₀ hm_pos, Nat.cast_add_one]
      exact Nat.lt_floor_add_one ((ω 0).val * (m : ℝ))

lemma card_uniformPartition_parts (m : ℕ) (hm : 1 ≤ m) :
    (uniformPartition m hm).parts.card = m := by
  classical
  dsimp [uniformPartition]
  rw [card_image_of_injOn (timeZeroSlice_injOn m), card_range]

/-! ### Part 2: `n`-Step Dynamical Atoms, Measure `(1 / m) ^ n`, and Block Complexity `m ^ n` -/

lemma dynamicalAtom_uniformPartition_nonempty {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (c : Fin n → (uniformPartition m hm).parts) :
    (dynamicalAtom shift (uniformPartition m hm) n c).Nonempty := by
  -- For each `j : Fin n`, `(c j).val = timeZeroSlice m (k_j)` for some `k_j < m`
  have hk_ex : ∀ j : Fin n, ∃ k < m, (c j).val = timeZeroSlice m k := by
    classical
    intro j
    have hmem := (c j).property
    dsimp [uniformPartition] at hmem
    rcases mem_image.mp hmem with ⟨k, hk, heq⟩
    exact ⟨k, mem_range.mp hk, heq.symm⟩
  choose k_of hk_lt hk_eq using hk_ex
  have hx_ex : ∀ j : Fin n, ∃ x : HalfOpenUnitInterval, x ∈ halfOpenSlice m (k_of j) :=
    fun j ↦ halfOpenSlice_nonempty (hk_lt j)
  choose x_of hx_mem using hx_ex
  let ω : ℕ → HalfOpenUnitInterval :=
    fun i ↦ if hi : i < n then x_of ⟨i, hi⟩ else ⟨0, by norm_num⟩
  refine ⟨ω, ?_⟩
  simp only [dynamicalAtom, Set.mem_iInter, Set.mem_preimage]
  intro j
  rw [hk_eq j, timeZeroSlice, Set.mem_preimage, shift_iterate_apply, Nat.add_zero]
  dsimp [ω]
  simp only [j.isLt]
  exact hx_mem j

lemma dynamicalAtom_uniformPartition_injective {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Function.Injective (dynamicalAtom shift (uniformPartition m hm) n) := by
  intro c₁ c₂ hEq
  by_contra hne
  have hdisj := dynamicalAtom_disjoint_of_ne shift (uniformPartition m hm) hne
  obtain ⟨ω, hω⟩ := dynamicalAtom_uniformPartition_nonempty hm n c₁
  exact Set.disjoint_left.mp hdisj hω (hEq ▸ hω)

/-- Exponential block complexity: the `n`-step dynamical join of `uniformPartition m hm`
has exactly `m ^ n` non-empty cylinder atoms. -/
theorem card_dynamicalJoin_uniformPartition (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    (dynamicalJoin shift measurable_shift (uniformPartition m hm) n).parts.card = m ^ n := by
  classical
  dsimp [dynamicalJoin]
  rw [card_image_of_injective _ (dynamicalAtom_uniformPartition_injective hm n), card_univ,
    Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, card_uniformPartition_parts]

/-- Under `iidUniformMeasure`, every `n`-step dynamical atom of `uniformPartition m hm`
has measure `((1 / m) ^ n : ℝ)`. -/
lemma iidUniformMeasure_dynamicalAtom_uniformPartition {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (c : Fin n → (uniformPartition m hm).parts) :
    iidUniformMeasure.real (dynamicalAtom shift (uniformPartition m hm) n c) =
      ((1 : ℝ) / (m : ℝ)) ^ n := by
  have hk_ex : ∀ j : Fin n, ∃ k < m, (c j).val = timeZeroSlice m k := by
    classical
    intro j
    have hmem := (c j).property
    dsimp [uniformPartition] at hmem
    rcases mem_image.mp hmem with ⟨k, hk, heq⟩
    exact ⟨k, mem_range.mp hk, heq.symm⟩
  choose k_of hk_lt hk_eq using hk_ex
  let t : ℕ → Set HalfOpenUnitInterval :=
    fun i ↦ if hi : i < n then halfOpenSlice m (k_of ⟨i, hi⟩) else Set.univ
  have hatom_eq : dynamicalAtom shift (uniformPartition m hm) n c =
      ((range n : Finset ℕ) : Set ℕ).pi t := by
    ext ω
    simp only [dynamicalAtom, Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, t]
    constructor
    · intro h i hi
      simp only [hi, ↓reduceDIte]
      have hj := h ⟨i, hi⟩
      rw [hk_eq ⟨i, hi⟩, timeZeroSlice, Set.mem_preimage, shift_iterate_apply, Nat.add_zero] at hj
      exact hj
    · intro h j
      rw [hk_eq j, timeZeroSlice, Set.mem_preimage, shift_iterate_apply, Nat.add_zero]
      have hj := h j.val j.isLt
      simpa only [j.isLt, ↓reduceDIte] using hj
  have ht_meas : ∀ i ∈ range n, MeasurableSet (t i) := by
    intro i hi
    rw [mem_range] at hi
    simp only [t, hi, ↓reduceDIte]
    exact measurableSet_halfOpenSlice m _
  rw [Measure.real, hatom_eq]
  change (Measure.infinitePi (fun _ : ℕ ↦ halfOpenLebesgue)
    (((range n : Finset ℕ) : Set ℕ).pi t)).toReal = _
  rw [Measure.infinitePi_pi _ ht_meas]
  have hterm : ∀ i ∈ range n, halfOpenLebesgue (t i) = ENNReal.ofReal ((1 : ℝ) / (m : ℝ)) := by
    intro i hi
    rw [mem_range] at hi
    simp only [t, hi, ↓reduceDIte]
    exact halfOpenLebesgue_halfOpenSlice (hk_lt ⟨i, hi⟩)
  rw [prod_congr rfl hterm, prod_const, card_range,
    ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-! ### Part 3: Shannon Entropy, Partition Entropy Rate `log m`, and `measureEntropy = ⊤` -/

/-- Exact `n`-step Shannon entropy of `uniformPartition m hm` under `iidUniformMeasure`:
`H(⋁_{j=0}^{n-1} σ^{-j} P_m) = n * log m`. -/
theorem shannonEntropy_dynamicalJoin_uniformPartition (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    shannonEntropy iidUniformMeasure
      (dynamicalJoin shift measurable_shift (uniformPartition m hm) n) =
      (n : ℝ) * Real.log (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  unfold shannonEntropy
  dsimp [dynamicalJoin]
  rw [sum_image fun c₁ _ c₂ _ h ↦ dynamicalAtom_uniformPartition_injective hm n h]
  simp_rw [iidUniformMeasure_dynamicalAtom_uniformPartition hm n]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    card_uniformPartition_parts, nsmul_eq_mul]
  rw [Real.negMulLog]
  have hlog : Real.log (((1 : ℝ) / (m : ℝ)) ^ n) = -((n : ℝ) * Real.log (m : ℝ)) := by
    rw [Real.log_pow, one_div, Real.log_inv, mul_neg]
  rw [hlog]
  push_cast
  have hpow_cancel : ((m : ℝ) ^ n) * (((1 : ℝ) / (m : ℝ)) ^ n) = 1 := by
    rw [← mul_pow, mul_one_div_cancel hm_pos.ne', one_pow]
  calc ((m : ℝ) ^ n) * (-(((1 : ℝ) / (m : ℝ)) ^ n) * -((n : ℝ) * Real.log (m : ℝ)))
      = (((m : ℝ) ^ n) * (((1 : ℝ) / (m : ℝ)) ^ n)) * ((n : ℝ) * Real.log (m : ℝ)) := by ring
    _ = (n : ℝ) * Real.log (m : ℝ) := by rw [hpow_cancel, one_mul]

/-- The normalized `n`-step Shannon entropy of `uniformPartition m hm` under `iidUniformMeasure`
converges (as a true limit, not merely `limsup`) to `ENNReal.ofReal (Real.log (m : ℝ))`. -/
theorem tendsto_shannonEntropy_div_uniformPartition (m : ℕ) (hm : 1 ≤ m) :
    Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal
        (shannonEntropy iidUniformMeasure
          (dynamicalJoin shift measurable_shift (uniformPartition m hm) n) / (n : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (Real.log (m : ℝ)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [shannonEntropy_dynamicalJoin_uniformPartition m hm n]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hn_ne]

/-- Both `limsup` (`partitionEntropy`) and `liminf` of the normalized `n`-step Shannon entropy
equal `ENNReal.ofReal (Real.log (m : ℝ))`. -/
theorem liminf_shannonEntropy_div_uniformPartition (m : ℕ) (hm : 1 ≤ m) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        (shannonEntropy iidUniformMeasure
          (dynamicalJoin shift measurable_shift (uniformPartition m hm) n) / (n : ℝ)))
      atTop = ENNReal.ofReal (Real.log (m : ℝ)) :=
  (tendsto_shannonEntropy_div_uniformPartition m hm).liminf_eq

/-- The asymptotic entropy rate of `uniformPartition m hm` under `(iidUniformMeasure, shift)`
is `ENNReal.ofReal (Real.log (m : ℝ))`. -/
theorem partitionEntropy_uniformPartition (m : ℕ) (hm : 1 ≤ m) :
    partitionEntropy iidUniformMeasure shift measurable_shift (uniformPartition m hm) =
      ENNReal.ofReal (Real.log (m : ℝ)) :=
  (tendsto_shannonEntropy_div_uniformPartition m hm).limsup_eq

/-- For the binary partition `uniformPartition 2`, the entropy rate is `log 2 > 0`. -/
theorem partitionEntropy_binary_pos :
    0 < partitionEntropy iidUniformMeasure shift measurable_shift
      (uniformPartition 2 (by norm_num)) := by
  rw [partitionEntropy_uniformPartition 2 (by norm_num)]
  push_cast
  exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)

/-- **Infinite Measure-Theoretic Entropy of `iidUniformMeasure`**:
The Kolmogorov–Sinai measure-theoretic entropy of `(iidUniformMeasure, shift)` equals `⊤`. -/
theorem measureEntropy_iidUniformMeasure_eq_top :
    measureEntropy iidUniformMeasure shift measurable_shift = ⊤ := by
  by_contra hne_top
  set H : ℝ := (measureEntropy iidUniformMeasure shift measurable_shift).toReal
  -- Choose `m ≥ 2` sufficiently large that `H < Real.log (m : ℝ)`
  have hlog_inf : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm2, hHm⟩ := ((eventually_ge_atTop 2).and
    (hlog_inf.eventually (eventually_gt_atTop H))).exists
  have hm1 : 1 ≤ m := by omega
  have hle : ENNReal.ofReal (Real.log (m : ℝ)) ≤
      measureEntropy iidUniformMeasure shift measurable_shift := by
    rw [← partitionEntropy_uniformPartition m hm1]
    exact le_iSup
      (fun P : FiniteMeasurablePartition (ℕ → HalfOpenUnitInterval) ↦
        partitionEntropy iidUniformMeasure shift measurable_shift P)
      (uniformPartition m hm1)
  have hlog_pos : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hm1)
  have hle_real : Real.log (m : ℝ) ≤ H := by
    have h1 := ENNReal.toReal_mono hne_top hle
    rwa [ENNReal.toReal_ofReal hlog_pos] at h1
  linarith

theorem measureEntropy_iidUniformMeasure_ne_zero :
    measureEntropy iidUniformMeasure shift measurable_shift ≠ 0 := by
  rw [measureEntropy_iidUniformMeasure_eq_top]
  exact ENNReal.top_ne_zero

/-! ### Part 4: Index-Shift Invariance (`0`-Indexed vs `1`-Indexed Prime Sequences) -/

/-- Shifting a sequence `ω` by one step (e.g. passing between `0`-indexed and `1`-indexed primes)
leaves `generatedInvariantMeasures` identically unchanged. -/
theorem generatedInvariantMeasures_shift (ω : ℕ → HalfOpenUnitInterval) :
    generatedInvariantMeasures (shift ω) = generatedInvariantMeasures ω := by
  have hdiff_zero : ∀ g : (ℕ → HalfOpenUnitInterval) →ᵇ ℝ,
      Tendsto (fun N : ℕ ↦
        (∫ y, g y ∂(empiricalProbMeasure (shift ω) N : Measure (ℕ → HalfOpenUnitInterval))) -
        (∫ y, g y ∂(empiricalProbMeasure ω N : Measure (ℕ → HalfOpenUnitInterval))))
        atTop (𝓝 0) := by
    intro g
    have hbnd : Bornology.IsBounded (Set.range (fun k : ℕ ↦ g (shift^[k] ω))) :=
      g.isBounded_range.subset (Set.range_comp_subset_range _ _)
    have h1 := tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder
      shift ω g hbnd
    refine h1.congr fun N ↦ ?_
    dsimp [empiricalProbMeasure]
    simp_rw [integral_empiricalMeasure_eq_birkhoffaverage]
    rw [show (fun y ↦ g (shift y)) = ⇑g ∘ shift from rfl, birkhoffAverage_comp_apply]
  ext μ
  simp only [generatedInvariantMeasures, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  simp only [mapClusterPt_iff_ultrafilter]
  constructor
  · rintro ⟨U, hU, hUtend⟩
    refine ⟨U, hU, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
    have hg1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend g
    have hg0 := (hdiff_zero g).mono_left hU
    simpa using hg1.sub hg0
  · rintro ⟨U, hU, hUtend⟩
    refine ⟨U, hU, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
    have hg1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend g
    have hg0 := (hdiff_zero g).mono_left hU
    simpa using hg0.add hg1

theorem generatedInvariantMeasures_shift_iterate (ω : ℕ → HalfOpenUnitInterval) (k : ℕ) :
    generatedInvariantMeasures (shift^[k] ω) = generatedInvariantMeasures ω := by
  induction k generalizing ω with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (shift ω), generatedInvariantMeasures_shift]

end TLMC.P00000000149
