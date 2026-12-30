module

public import Main.Defs
public import Main.LinearCombPrimes
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subsequential Equidistribution of Prime Orbits & i.i.d. Uniform Limit Measure

Building on `tendsto_weyl_L2_haarAddCircle` (`Main/LinearCombPrimes.lean`), we prove:
1. `iidUniformProbMeasure`: the infinite i.i.d. uniform Lebesgue probability measure
   `λ^{⊗ ℕ}` on `ℕ → HalfOpenUnitInterval`, together with shift-invariance
   `measurePreserving_shift_iidUniformMeasure`.
2. `exists_irrational_weyl_subseq`: via a diagonal Borel–Cantelli extraction over the countable
   family of all nonzero frequency vectors `(L, k)` (`k : Fin L → ℤ`, `k ≠ 0`), there exist a
   strictly increasing sequence `φ : ℕ → ℕ` and an irrational real number `α : ℝ` (indeed, a
   full-Lebesgue-measure set of irrationals) such that `primeWeylSum k (φ m) (α : UnitAddCircle) → 0`
   for every `L` and every `k ≠ 0`.
3. Multivariate Weyl equidistribution on `UnitAddTorus (Fin L)` via Stone–Weierstrass density of
   `UnitAddTorus.mFourier` (`UnitAddTorus.span_mFourier_closure_eq_top`), lifted to all bounded
   continuous functions on `Fin L → HalfOpenUnitInterval` via continuous periodic tent cutoffs.
4. Uniform compact-box tightness on `ℕ → HalfOpenUnitInterval` (`K = ∏_{i=0}^∞ [0, 1 - δ_i]`),
   yielding weak-* convergence `empiricalProbMeasure (primeOrbitSeq α) (φ m) → iidUniformProbMeasure`
   and hence `iidUniformProbMeasure ∈ generatedInvariantMeasures (primeOrbitSeq α)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory

namespace TLMC.P00000000149

/-! ### Part 1: Uniform Measure on `[0, 1)` and Infinite i.i.d. Product Measure -/

/-- Normalized Lebesgue measure restricted to the half-open unit interval `[0, 1)`. -/
def halfOpenLebesgue : Measure HalfOpenUnitInterval :=
  Measure.comap Subtype.val (volume : Measure ℝ)

lemma halfOpenLebesgue_apply {s : Set HalfOpenUnitInterval} (hs : MeasurableSet s) :
    halfOpenLebesgue s = volume (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ measurableSet_Ico.subtype_image ht) _ hs

instance : IsProbabilityMeasure halfOpenLebesgue where
  measure_univ := by
    rw [halfOpenLebesgue_apply MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Ico]
    norm_num

lemma integral_comp_continuous_real {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : Continuous g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

/-- The natural coercion `[0, 1) → UnitAddCircle` is measure-preserving from `halfOpenLebesgue`
to `(volume : Measure UnitAddCircle)`. -/
lemma measurePreserving_coe_halfOpenUnitInterval :
    MeasurePreserving (fun x : HalfOpenUnitInterval ↦ (x.val : UnitAddCircle))
      halfOpenLebesgue (volume : Measure UnitAddCircle) := by
  have hmeas : Measurable (fun x : HalfOpenUnitInterval ↦ (x.val : UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp measurable_subtypeVal
  refine ⟨hmeas, ?_⟩
  have hcomp : (fun x : HalfOpenUnitInterval ↦ (x.val : UnitAddCircle)) =
      ((↑) : ℝ → UnitAddCircle) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map AddCircle.measurable_mk' measurable_subtypeVal]
  have hmap_val : halfOpenLebesgue.map Subtype.val = volume.restrict (Set.Ico (0 : ℝ) 1) :=
    map_comap_subtypeVal measurableSet_Ico volume
  have h_ae : (Set.Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
  rw [hmap_val, Measure.restrict_congr_set h_ae]
  exact (UnitAddCircle.measurePreserving_mk 0).map_eq

lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- The infinite i.i.d. uniform product measure `λ^{⊗ ℕ}` on `ℕ → HalfOpenUnitInterval`. -/
def iidUniformMeasure : Measure (ℕ → HalfOpenUnitInterval) :=
  Measure.infinitePi (fun _ : ℕ ↦ halfOpenLebesgue)

instance : IsProbabilityMeasure iidUniformMeasure := by
  dsimp [iidUniformMeasure]; infer_instance

/-- `iidUniformMeasure` bundled as a `ProbabilityMeasure`. -/
def iidUniformProbMeasure : ProbabilityMeasure (ℕ → HalfOpenUnitInterval) :=
  ⟨iidUniformMeasure, inferInstance⟩

/-- `iidUniformMeasure` is shift-invariant (`MeasurePreserving shift`). -/
theorem measurePreserving_shift_iidUniformMeasure :
    MeasurePreserving shift iidUniformMeasure iidUniformMeasure := by
  refine ⟨measurable_shift, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ halfOpenLebesgue) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_shift (MeasurableSet.pi s.countable_toSet ht)]
  let s' : Finset ℕ := s.image (· + 1)
  let t' : ℕ → Set HalfOpenUnitInterval := fun k ↦ if k = 0 then Set.univ else t (k - 1)
  have hpre : shift ⁻¹' ((s : Set ℕ).pi t) = (s' : Set ℕ).pi t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image,
      forall_exists_index, and_imp]
    constructor
    · intro h k i hi hik
      subst hik
      simpa [t', shift] using h i hi
    · intro h i hi
      simpa [t', shift] using h (i + 1) i hi rfl
  have ht' : ∀ k ∈ s', MeasurableSet (t' k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    simpa [t'] using ht i hi
  rw [hpre]
  change Measure.infinitePi (fun _ : ℕ ↦ halfOpenLebesgue) ((s' : Set ℕ).pi t') = _
  rw [Measure.infinitePi_pi _ ht', Finset.prod_image (fun i _ j _ hij ↦ Nat.succ.inj hij)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [t']

/-- Projecting `iidUniformMeasure` onto the first `L` coordinates `(ω 0, ..., ω (L - 1))`
gives the `L`-fold product measure `Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue)`. -/
lemma measurePreserving_projFin_iidUniformMeasure (L : ℕ) :
    MeasurePreserving (fun (ω : ℕ → HalfOpenUnitInterval) (j : Fin L) ↦ ω j.val)
      iidUniformMeasure (Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue)) := by
  have hmeas : Measurable (fun (ω : ℕ → HalfOpenUnitInterval) (j : Fin L) ↦ ω j.val) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set HalfOpenUnitInterval := fun i ↦ if h : i < L then s ⟨i, h⟩ else Set.univ
  have hpre : (fun (ω : ℕ → HalfOpenUnitInterval) (j : Fin L) ↦ ω j.val) ⁻¹' (Set.univ.pi s) =
      ((range L : Finset ℕ) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range, t]
    constructor
    · intro h i hi
      simp only [hi, ↓reduceDIte]; exact h ⟨i, hi⟩
    · intro h ⟨i, hi⟩
      have hi' := h i hi
      simpa only [hi, ↓reduceDIte] using hi'
  have ht : ∀ i ∈ range L, MeasurableSet (t i) := by
    intro i hi
    rw [mem_range] at hi
    simp only [t, hi, ↓reduceDIte]
    exact hs ⟨i, hi⟩
  rw [hpre]
  change Measure.infinitePi (fun _ : ℕ ↦ halfOpenLebesgue) (((range L : Finset ℕ) : Set ℕ).pi t) = _
  rw [Measure.infinitePi_pi _ ht, ← Fin.prod_univ_eq_prod_range]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  simp only [t, j.isLt, ↓reduceDIte]

/-! ### Part 2: Borel–Cantelli Subsequence Extraction & Existence of Irrational `α` -/

private abbrev NonzeroFreq : Type := Σ L : ℕ, { k : Fin L → ℤ // k ≠ 0 }

private instance : Nonempty NonzeroFreq :=
  ⟨⟨1, ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0)⟩⟩⟩

/-- There exist a strictly increasing horizon subsequence `φ : ℕ → ℕ` and an irrational real
number `α` such that `primeWeylSum k (φ m) (α : UnitAddCircle) → 0` for all `L` and all `k ≠ 0`. -/
theorem exists_irrational_weyl_subseq :
    ∃ (φ : ℕ → ℕ) (α : ℝ), StrictMono φ ∧ Irrational α ∧
      ∀ (L : ℕ) (k : Fin L → ℤ), k ≠ 0 →
        Tendsto (fun m : ℕ ↦ primeWeylSum k (φ m) (α : UnitAddCircle)) atTop (𝓝 0) := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat NonzeroFreq
  let I_fn : ℕ → ℕ → ℝ := fun j N ↦
    ∫ z : UnitAddCircle, ‖primeWeylSum (enum j).2.1 N z‖ ^ 2 ∂AddCircle.haarAddCircle
  have hI_nonneg : ∀ j N, 0 ≤ I_fn j N := fun j N ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hI_tendsto : ∀ j, Tendsto (I_fn j) atTop (𝓝 0) := fun j ↦
    tendsto_weyl_L2_haarAddCircle (enum j).2.2
  -- For each `m`, eventually `∑ j ∈ range (m + 1), I_fn j N ≤ (1 / 2) ^ m`
  have hsum_ev : ∀ m : ℕ, ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ range (m + 1), I_fn j N) ≤ ((1 / 2 : ℝ) ^ m) := by
    intro m
    have ht : Tendsto (fun N : ℕ ↦ ∑ j ∈ range (m + 1), I_fn j N) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range (m + 1)) fun j _ ↦ hI_tendsto j
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hex : ∀ m N₀ : ℕ, ∃ N : ℕ, N₀ < N ∧
      (∑ j ∈ range (m + 1), I_fn j N) ≤ ((1 / 2 : ℝ) ^ m) := by
    intro m N₀
    exact ((eventually_gt_atTop N₀).and (hsum_ev m)).exists
  set φ : ℕ → ℕ := fun m ↦ Nat.recOn m (Classical.choose (hex 0 0))
    (fun m' prev ↦ Classical.choose (hex (m' + 1) prev))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    exact (Classical.choose_spec (hex (m + 1) (φ m))).1
  have hφ_bound : ∀ m : ℕ, (∑ j ∈ range (m + 1), I_fn j (φ m)) ≤ ((1 / 2 : ℝ) ^ m) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ m' => exact (Classical.choose_spec (hex (m' + 1) (φ m'))).2
  clear_value φ
  -- Show for each `j : ℕ`, for `haarAddCircle`-a.e. `z`, `primeWeylSum (enum j).2.1 (φ m) z → 0`
  have hae_single : ∀ j : ℕ, ∀ᵐ z : UnitAddCircle ∂AddCircle.haarAddCircle,
      Tendsto (fun m : ℕ ↦ primeWeylSum (enum j).2.1 (φ m) z) atTop (𝓝 0) := by
    intro j
    have hmeas_term : ∀ m : ℕ,
        Measurable (fun z : UnitAddCircle ↦
          ENNReal.ofReal (‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2)) := by
      intro m
      refine ENNReal.measurable_ofReal.comp ?_
      have hcont : Continuous (primeWeylSum (enum j).2.1 (φ m)) := by
        unfold primeWeylSum
        exact continuous_const.mul (continuous_finsetSum _ fun n _ ↦ (AddCircle.fourier _).continuous)
      exact (hcont.norm.pow 2).measurable
    have hint_term : ∀ m : ℕ,
        Integrable (fun z : UnitAddCircle ↦ ‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2)
          AddCircle.haarAddCircle := by
      intro m
      have hcont : Continuous (fun z : UnitAddCircle ↦ ‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2) := by
        unfold primeWeylSum
        exact (continuous_const.mul
          (continuous_finsetSum _ fun n _ ↦ (AddCircle.fourier _).continuous)).norm.pow 2
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- Bound the `lintegral` of the series `∑' m, ENNReal.ofReal (‖primeWeylSum ...‖^2)`
    have hlint_eq : ∀ m : ℕ,
        (∫⁻ z : UnitAddCircle,
          ENNReal.ofReal (‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2) ∂AddCircle.haarAddCircle) =
        ENNReal.ofReal (I_fn j (φ m)) := by
      intro m
      exact (ofReal_integral_eq_lintegral_ofReal (hint_term m)
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have hle_geom : ∀ m : ℕ, j ≤ m → I_fn j (φ m) ≤ (1 / 2 : ℝ) ^ m := by
      intro m hjm
      have hmem : j ∈ range (m + 1) := mem_range.mpr (by omega)
      exact (single_le_sum (fun i _ ↦ hI_nonneg i (φ m)) hmem).trans (hφ_bound m)
    have htsum_lt_top :
        (∑' m : ℕ, ∫⁻ z : UnitAddCircle,
          ENNReal.ofReal (‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2) ∂AddCircle.haarAddCircle) < ⊤ := by
      simp_rw [hlint_eq]
      -- Bound `ENNReal.ofReal (I_fn j (φ m))` for all `m` by a finitely supported part + geometric series
      let finPart : ℕ → ℝ≥0∞ := fun m ↦ if m < j then ENNReal.ofReal (I_fn j (φ m)) else 0
      have hdom_all : ∀ m : ℕ,
          ENNReal.ofReal (I_fn j (φ m)) ≤ finPart m + ((1 / 2 : ℝ≥0∞) ^ m) := by
        intro m
        by_cases hmj : m < j
        · simp only [finPart, hmj, ↓reduceIte]
          exact le_self_add
        · simp only [finPart, hmj, ↓reduceIte, zero_add]
          calc ENNReal.ofReal (I_fn j (φ m))
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
                ENNReal.ofReal_le_ofReal (hle_geom m (not_lt.mp hmj))
            _ = (1 / 2 : ℝ≥0∞) ^ m := by
                rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two,
                  ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      refine lt_of_le_of_lt (tsum_le_tsum hdom_all) ?_
      rw [tsum_add]
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · rw [tsum_eq_sum (s := range j) fun m hm ↦ by
          have : ¬ m < j := fun hlt ↦ hm (mem_range.mpr hlt)
          simp [finPart, this]]
        refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
        dsimp [finPart]
        split_ifs
        · exact ENNReal.ofReal_lt_top
        · exact ENNReal.zero_lt_top
      · rw [ENNReal.tsum_geometric]
        norm_num
    have hlint_tsum :
        (∫⁻ z : UnitAddCircle,
          (∑' m : ℕ, ENNReal.ofReal (‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2))
          ∂AddCircle.haarAddCircle) < ⊤ := by
      rwa [lintegral_tsum fun m ↦ (hmeas_term m).aemeasurable]
    have hae_fin := ae_lt_top' (AEMeasurable.tsum fun m ↦ (hmeas_term m).aemeasurable) hlint_tsum.ne
    filter_upwards [hae_fin] with z hz
    have hsumm : Summable (fun m : ℕ ↦ ‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2) := by
      have hs := ENNReal.summable_toReal hz.ne
      refine hs.congr fun m ↦ ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have hsq_zero : Tendsto (fun m : ℕ ↦ ‖primeWeylSum (enum j).2.1 (φ m) z‖ ^ 2) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hnorm_zero : Tendsto (fun m : ℕ ↦ ‖primeWeylSum (enum j).2.1 (φ m) z‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun m ↦ ?_
      exact Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  -- Intersect countably many full-measure sets
  have hae_all : ∀ᵐ z : UnitAddCircle ∂AddCircle.haarAddCircle,
      ∀ j : ℕ, Tendsto (fun m : ℕ ↦ primeWeylSum (enum j).2.1 (φ m) z) atTop (𝓝 0) :=
    ae_all_iff.mpr hae_single
  -- Upgrade to all `(L, k)` with `k ≠ 0` via surjectivity of `enum`
  let GoodCircle : Set UnitAddCircle :=
    { z | ∀ (L : ℕ) (k : Fin L → ℤ), k ≠ 0 →
        Tendsto (fun m : ℕ ↦ primeWeylSum k (φ m) z) atTop (𝓝 0) }
  have hGood_ae : ∀ᵐ z : UnitAddCircle ∂AddCircle.haarAddCircle, z ∈ GoodCircle := by
    filter_upwards [hae_all] with z hz L k hk
    obtain ⟨j, hj⟩ := henum ⟨L, ⟨k, hk⟩⟩
    have h1 := hz j
    have hL : (enum j).1 = L := congrArg Sigma.fst hj
    subst hL
    have hk_eq : (enum j).2.1 = k := by
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp hj).2)
    rwa [hk_eq] at h1
  have hcompl_zero : (volume : Measure UnitAddCircle) GoodCircleᶜ = 0 := by
    rw [volume_unitAddCircle_eq_haar]
    exact mem_ae_iff.mp hGood_ae
  -- Pull back `GoodCircleᶜ` to `ℝ` under `(volume.restrict (Set.Ioc 0 (0 + 1)))`
  let μIoc : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))
  have hpre_zero : μIoc (((↑) : ℝ → UnitAddCircle) ⁻¹' GoodCircleᶜ) = 0 :=
    (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.preimage_null hcompl_zero
  have hrat_zero : μIoc (Set.range ((↑) : ℚ → ℝ)) = 0 := by
    have hvol0 : (volume : Measure ℝ) (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
    exact Measure.restrict_le_self.absolutelyContinuous hvol0
  have hunion_zero :
      μIoc ((((↑) : ℝ → UnitAddCircle) ⁻¹' GoodCircleᶜ) ∪ Set.range ((↑) : ℚ → ℝ)) = 0 :=
    measure_union_null hpre_zero hrat_zero
  have huniv_one : μIoc Set.univ = 1 := by
    dsimp [μIoc]
    rw [Measure.restrict_apply_univ, zero_add, Real.volume_Ioc]
    norm_num
  have hnot_univ :
      ((((↑) : ℝ → UnitAddCircle) ⁻¹' GoodCircleᶜ) ∪ Set.range ((↑) : ℚ → ℝ)) ≠ Set.univ := by
    intro heq
    rw [heq, huniv_one] at hunion_zero
    exact one_ne_zero hunion_zero
  obtain ⟨α, hα⟩ := Set.nonempty_compl.mpr hnot_univ
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hα
  have hα_good : (α : UnitAddCircle) ∈ GoodCircle := by
    have h1 := hα.1
    rw [Set.mem_preimage, Set.mem_compl_iff, not_not] at h1
    exact h1
  have hα_irr : Irrational α := hα.2
  exact ⟨φ, α, hφ_mono, hα_irr, hα_good⟩

/-! ### Part 3: Multivariate Weyl Equidistribution on `UnitAddTorus (Fin L)` -/

/-- Embedded prime tuple on `UnitAddTorus (Fin L)` at shift `n`. -/
def primeTorusPt (α : ℝ) (L : ℕ) (n : ℕ) : UnitAddTorus (Fin L) :=
  fun j ↦ (((primeOrbitSeq α (n + j.val)).val : ℝ) : UnitAddCircle)

lemma mFourier_primeTorusPt (α : ℝ) {L : ℕ} (k : Fin L → ℤ) (n : ℕ) :
    UnitAddTorus.mFourier k (primeTorusPt α L n) =
      AddCircle.fourier (primeLinearComb k n) (α : UnitAddCircle) := by
  have hcoord : ∀ j : Fin L,
      AddCircle.fourier (k j) (primeTorusPt α L n j) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((α * (nthPrime (n + j.val) : ℝ) : ℝ) : ℂ)) := by
    intro j
    rw [primeTorusPt, primeOrbitSeq, AddCircle.coe_fract, AddCircle.fourier_coe_apply,
      Complex.ofReal_one, div_one]
  change (∏ j : Fin L, AddCircle.fourier (k j) (primeTorusPt α L n j)) =
    AddCircle.fourier (primeLinearComb k n) (α : UnitAddCircle)
  simp_rw [hcoord]
  rw [← Complex.exp_sum, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  rw [primeLinearComb]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Complex.ofReal_mul, Complex.ofReal_natCast,
    Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

lemma integral_mFourier_volume {L : ℕ} (k : Fin L → ℤ) :
    (∫ z : UnitAddTorus (Fin L), UnitAddTorus.mFourier k z ∂volume) =
      if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [UnitAddTorus.mFourier_zero, one_apply]
    have hprob1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
      rw [volume_unitAddCircle_eq_haar]; infer_instance
    have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin L))) := by
      dsimp [UnitAddTorus]; infer_instance
    simp
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hk
    change (∫ z : Fin L → UnitAddCircle, (∏ j : Fin L, AddCircle.fourier (k j) (z j)) ∂volume) = 0
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [volume_unitAddCircle_eq_haar]
    have horth := integral_conj_fourier_mul_fourier 0 (k j₀)
    have h0 : ∀ u : UnitAddCircle,
        conj (AddCircle.fourier 0 u) * AddCircle.fourier (k j₀) u =
          AddCircle.fourier (k j₀) u := by
      intro u; simp
    simp_rw [h0] at horth
    have h0ne : (0 : ℤ) ≠ k j₀ := hj₀.symm
    simp only [h0ne, ↓reduceIte] at horth
    exact horth

/-- Multivariate Weyl equidistribution on `UnitAddTorus (Fin L)` along `φ` for any continuous
real-valued function `H : C(UnitAddTorus (Fin L), ℝ)`. -/
theorem tendsto_torus_average_real {φ : ℕ → ℕ} {α : ℝ}
    (hweyl : ∀ (L : ℕ) (k : Fin L → ℤ), k ≠ 0 →
      Tendsto (fun m : ℕ ↦ primeWeylSum k (φ m) (α : UnitAddCircle)) atTop (𝓝 0))
    (L : ℕ) (H : C(UnitAddTorus (Fin L), ℝ)) :
    Tendsto (fun m : ℕ ↦
        (((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), H (primeTorusPt α L n))
      atTop (𝓝 (∫ z : UnitAddTorus (Fin L), H z ∂volume)) := by
  have hprob1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [volume_unitAddCircle_eq_haar]; infer_instance
  have hprobL : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin L))) := by
    dsimp [UnitAddTorus]; infer_instance
  -- First prove convergence for every monomial `UnitAddTorus.mFourier k`
  have hmono_tendsto : ∀ k : Fin L → ℤ,
      Tendsto (fun m : ℕ ↦
          (((φ m + 1 : ℕ) : ℂ)⁻¹) *
            ∑ n ∈ range (φ m + 1), UnitAddTorus.mFourier k (primeTorusPt α L n))
        atTop (𝓝 (∫ z : UnitAddTorus (Fin L), UnitAddTorus.mFourier k z ∂volume)) := by
    intro k
    rw [integral_mFourier_volume k]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, UnitAddTorus.mFourier_zero, one_apply,
        sum_const, card_range, nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have hne : ((φ m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact (inv_mul_cancel₀ hne).symm
    · simp only [hk, ↓reduceIte]
      simp_rw [mFourier_primeTorusPt]
      exact hweyl L k hk
  -- Complexify `H` into `HC : C(UnitAddTorus (Fin L), ℂ)`
  let HC : C(UnitAddTorus (Fin L), ℂ) := ⟨fun z ↦ (H z : ℂ), Complex.continuous_ofReal.comp H.continuous⟩
  -- Prove complex convergence for `HC`, then take real parts
  suffices hC : Tendsto (fun m : ℕ ↦
        (((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), HC (primeTorusPt α L n))
      atTop (𝓝 (∫ z : UnitAddTorus (Fin L), HC z ∂volume)) by
    have hre := (Complex.continuous_re.tendsto _).comp hC
    have hint_eq : (∫ z : UnitAddTorus (Fin L), HC z ∂volume).re =
        ∫ z : UnitAddTorus (Fin L), H z ∂volume := by
      dsimp [HC]
      rw [_root_.integral_complex_ofReal, Complex.ofReal_re]
    rw [hint_eq] at hre
    refine hre.congr fun m ↦ ?_
    dsimp [HC]
    have hcast : (((φ m + 1 : ℕ) : ℂ)⁻¹) * (∑ n ∈ range (φ m + 1), (H (primeTorusPt α L n) : ℂ)) =
        (((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), H (primeTorusPt α L n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  -- Approximate `HC` uniformly by a trigonometric polynomial via `span_mFourier_closure_eq_top`
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem_top : HC ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin L)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  have hmem_cl : HC ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin L))) :
      Set C(UnitAddTorus (Fin L), ℂ)) := by
    rwa [← Submodule.topologicalClosure_coe]
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨P, hP_span, hP_dist⟩ := hmem_cl (ε / 3) (by positivity)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, rfl⟩ := hP_span
  -- Pointwise uniform bound `‖(c.sum ...) z - HC z‖ < ε / 3`
  have hpt_bound : ∀ z : UnitAddTorus (Fin L),
      ‖(∑ k ∈ c.support, c k * UnitAddTorus.mFourier k z) - HC z‖ ≤ ε / 3 := by
    intro z
    have h1 : ‖(c.sum fun k a ↦ a • UnitAddTorus.mFourier k) z - HC z‖ ≤
        dist (c.sum fun k a ↦ a • UnitAddTorus.mFourier k) HC := by
      rw [dist_eq_norm]
      exact ContinuousMap.norm_coe_le_norm
        ((c.sum fun k a ↦ a • UnitAddTorus.mFourier k) - HC) z
    have h2 : (c.sum fun k a ↦ a • UnitAddTorus.mFourier k) z =
        ∑ k ∈ c.support, c k * UnitAddTorus.mFourier k z := by
      dsimp [Finsupp.sum]
      simp
    rw [← h2]
    rw [dist_comm] at h1
    exact h1.trans hP_dist.le
  -- Convergence of the trigonometric polynomial average to its integral
  let P_fun : UnitAddTorus (Fin L) → ℂ := fun z ↦ ∑ k ∈ c.support, c k * UnitAddTorus.mFourier k z
  have hP_avg_tendsto : Tendsto (fun m : ℕ ↦
        (((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), P_fun (primeTorusPt α L n))
      atTop (𝓝 (∫ z : UnitAddTorus (Fin L), P_fun z ∂volume)) := by
    have hrew : (fun m : ℕ ↦
        (((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), P_fun (primeTorusPt α L n)) =
        (fun m : ℕ ↦ ∑ k ∈ c.support, c k *
          ((((φ m + 1 : ℕ) : ℂ)⁻¹) *
            ∑ n ∈ range (φ m + 1), UnitAddTorus.mFourier k (primeTorusPt α L n))) := by
      ext m
      dsimp [P_fun]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sum, ← mul_assoc, mul_comm _ (c k), mul_assoc]
    have hint_P : (∫ z : UnitAddTorus (Fin L), P_fun z ∂volume) =
        ∑ k ∈ c.support, c k * (∫ z : UnitAddTorus (Fin L), UnitAddTorus.mFourier k z ∂volume) := by
      dsimp [P_fun]
      rw [integral_finsetSum _ fun k _ ↦ ?_]
      · refine sum_congr rfl fun k _ ↦ integral_const_mul (c k) _
      · exact (continuous_const.mul (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hrew, hint_P]
    exact tendsto_finsetSum c.support fun k _ ↦ (hmono_tendsto k).const_mul (c k)
  -- Bound integral difference `‖∫ P_fun - ∫ HC‖ ≤ ε / 3`
  have hint_diff : ‖(∫ z : UnitAddTorus (Fin L), P_fun z ∂volume) -
      (∫ z : UnitAddTorus (Fin L), HC z ∂volume)‖ ≤ ε / 3 := by
    have hP_int : Integrable P_fun volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous
    have hHC_int : Integrable HC volume :=
      HC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hP_int hHC_int]
    calc ‖∫ z : UnitAddTorus (Fin L), (P_fun z - HC z) ∂volume‖
        ≤ ∫ z : UnitAddTorus (Fin L), ‖P_fun z - HC z‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : UnitAddTorus (Fin L), (ε / 3) ∂volume :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ hpt_bound)
      _ = ε / 3 := by simp
  have hP_close := (Metric.tendsto_nhds.mp hP_avg_tendsto) (ε / 3) (by positivity)
  filter_upwards [hP_close] with m hm
  rw [dist_eq_norm] at hm ⊢
  -- Bound empirical average difference `‖avg(HC) - avg(P_fun)‖ ≤ ε / 3`
  have havg_diff : ‖((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), HC (primeTorusPt α L n)) -
      ((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), P_fun (primeTorusPt α L n))‖ ≤ ε / 3 := by
    rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < ((φ m + 1 : ℕ) : ℝ) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    calc ‖∑ n ∈ range (φ m + 1), (HC (primeTorusPt α L n) - P_fun (primeTorusPt α L n))‖
        ≤ ∑ n ∈ range (φ m + 1), ‖HC (primeTorusPt α L n) - P_fun (primeTorusPt α L n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ range (φ m + 1), (ε / 3) := by
          refine sum_le_sum fun n _ ↦ ?_
          rw [norm_sub_rev]
          exact hpt_bound (primeTorusPt α L n)
      _ = ((φ m + 1 : ℕ) : ℝ) * (ε / 3) := by simp [nsmul_eq_mul]
  calc ‖((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), HC (primeTorusPt α L n)) -
          (∫ z : UnitAddTorus (Fin L), HC z ∂volume)‖
      ≤ ‖((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), HC (primeTorusPt α L n)) -
          ((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), P_fun (primeTorusPt α L n))‖ +
        ‖((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), P_fun (primeTorusPt α L n)) -
          (∫ z : UnitAddTorus (Fin L), P_fun z ∂volume)‖ +
        ‖(∫ z : UnitAddTorus (Fin L), P_fun z ∂volume) -
          (∫ z : UnitAddTorus (Fin L), HC z ∂volume)‖ := by
        have h1 := dist_triangle
          ((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), HC (primeTorusPt α L n))
          (∫ z : UnitAddTorus (Fin L), P_fun z ∂volume)
          (∫ z : UnitAddTorus (Fin L), HC z ∂volume)
        have h2 := dist_triangle
          ((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), HC (primeTorusPt α L n))
          ((((φ m + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (φ m + 1), P_fun (primeTorusPt α L n))
          (∫ z : UnitAddTorus (Fin L), P_fun z ∂volume)
        simp only [dist_eq_norm] at h1 h2
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Part 4: Periodic Tent Cutoffs & Finite-Dimensional Marginal Equidistribution on `[0, 1)^L` -/

/-- Continuous 1D tent cutoff supported in `[δ, 1 - δ]` and equal to `1` on `[2δ, 1 - 2δ]`. -/
def cutoff1D (δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - δ) / δ) (((1 - δ) - t) / δ)))

lemma continuous_cutoff1D (δ : ℝ) : Continuous (cutoff1D δ) := by
  unfold cutoff1D; fun_prop

lemma cutoff1D_nonneg (δ t : ℝ) : 0 ≤ cutoff1D δ t := le_max_left _ _

lemma cutoff1D_le_one (δ t : ℝ) : cutoff1D δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff1D_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : cutoff1D δ t = 0 := by
  unfold cutoff1D
  have h1 : (t - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((t - δ) / δ) (((1 - δ) - t) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

lemma cutoff1D_eq_zero_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : 1 - δ ≤ t) : cutoff1D δ t = 0 := by
  unfold cutoff1D
  have h1 : ((1 - δ) - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((t - δ) / δ) (((1 - δ) - t) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

lemma cutoff1D_eq_one_of_mem {δ t : ℝ} (hδ : 0 < δ) (ht1 : 2 * δ ≤ t) (ht2 : t ≤ 1 - 2 * δ) :
    cutoff1D δ t = 1 := by
  unfold cutoff1D
  have h1 : 1 ≤ (t - δ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h2 : 1 ≤ ((1 - δ) - t) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h3 : min 1 (min ((t - δ) / δ) (((1 - δ) - t) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [h3]
  exact max_eq_right zero_le_one

/-- Lift of `cutoff1D δ` (`0 < δ`) to a continuous function on `UnitAddCircle`. -/
def cutoffCircle (δ : ℝ) : UnitAddCircle → ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (cutoff1D δ)

lemma continuous_cutoffCircle {δ : ℝ} (hδ : 0 < δ) : Continuous (cutoffCircle δ) := by
  refine AddCircle.liftIco_zero_continuous ?_ (continuous_cutoff1D δ).continuousOn
  rw [cutoff1D_eq_zero_of_le hδ hδ.le, cutoff1D_eq_zero_of_ge hδ (by linarith)]

lemma cutoffCircle_coe_halfOpen (δ : ℝ) (x : HalfOpenUnitInterval) :
    cutoffCircle δ (x.val : UnitAddCircle) = cutoff1D δ x.val :=
  AddCircle.liftIco_zero_coe_apply x.property

/-- Continuous map `ℝ → ℝ` taking values in `[δ, 1 - δ]`, agreeing with `id` on `[δ, 1 - δ]`,
and taking the same value `δ` at `t = 0` and `t = 1`. -/
def pClampVal (δ : ℝ) (t : ℝ) : ℝ :=
  max δ (min (1 - δ) (min t (δ + ((1 - t) / δ) * (1 - 2 * δ))))

lemma continuous_pClampVal (δ : ℝ) : Continuous (pClampVal δ) := by
  unfold pClampVal; fun_prop

lemma pClampVal_mem_Ico {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (t : ℝ) :
    pClampVal δ t ∈ Set.Ico (0 : ℝ) 1 := by
  unfold pClampVal
  refine ⟨(lt_of_lt_of_le hδ (le_max_left _ _)).le, ?_⟩
  have hle : max δ (min (1 - δ) (min t (δ + ((1 - t) / δ) * (1 - 2 * δ)))) ≤ 1 - δ :=
    max_le (by linarith) (min_le_left _ _)
  linarith

lemma pClampVal_eq_self {δ t : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    pClampVal δ t = t := by
  unfold pClampVal
  have hdiv : 1 ≤ (1 - t) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hpos : 0 ≤ 1 - 2 * δ := by linarith
  have hlin : t ≤ δ + ((1 - t) / δ) * (1 - 2 * δ) := by nlinarith
  rw [min_eq_left hlin, min_eq_right ht2, max_eq_right ht1]

lemma pClampVal_zero_eq_one {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    pClampVal δ 0 = pClampVal δ 1 := by
  unfold pClampVal
  have h0 : min (0 : ℝ) (δ + ((1 - 0) / δ) * (1 - 2 * δ)) ≤ 0 := min_le_left _ _
  have h0' : min (1 - δ) (min (0 : ℝ) (δ + ((1 - 0) / δ) * (1 - 2 * δ))) ≤ δ :=
    (min_le_right _ _).trans (h0.trans hδ.le)
  have lhs : max δ (min (1 - δ) (min (0 : ℝ) (δ + ((1 - 0) / δ) * (1 - 2 * δ)))) = δ :=
    max_eq_left h0'
  have h1 : δ + ((1 - (1 : ℝ)) / δ) * (1 - 2 * δ) = δ := by ring
  have hmin1 : min (1 : ℝ) δ = δ := min_eq_right (by linarith)
  rw [lhs, h1, hmin1, min_eq_right (by linarith), max_self]

/-- Continuous periodic clamp `UnitAddCircle → HalfOpenUnitInterval` agreeing with the identity
on `[δ, 1 - δ]`. -/
def pClampCircle (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    UnitAddCircle → HalfOpenUnitInterval :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ ⟨pClampVal δ t, pClampVal_mem_Ico hδ hδ4 t⟩)

lemma continuous_pClampCircle {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    Continuous (pClampCircle δ hδ hδ4) := by
  refine AddCircle.liftIco_zero_continuous ?_ ?_
  · ext; exact pClampVal_zero_eq_one hδ hδ4
  · exact (Continuous.subtype_mk (continuous_pClampVal δ) _).continuousOn

lemma pClampCircle_coe_eq_self {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : HalfOpenUnitInterval) (hx1 : δ ≤ x.val) (hx2 : x.val ≤ 1 - δ) :
    pClampCircle δ hδ hδ4 (x.val : UnitAddCircle) = x := by
  dsimp [pClampCircle]
  rw [AddCircle.liftIco_zero_coe_apply x.property]
  ext
  exact pClampVal_eq_self hδ hδ4 hx1 hx2

/-- Integral bound for `1 - cutoff1D η` over `halfOpenLebesgue`: `∫ (1 - cutoff1D η) ≤ 4 * η`. -/
lemma integral_one_sub_cutoff1D_le {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) :
    (∫ x : HalfOpenUnitInterval, (1 - cutoff1D η x.val) ∂halfOpenLebesgue) ≤ 4 * η := by
  -- Express as Lebesgue integral over `Ico (0 : ℝ) 1` via `map_comap_subtypeVal`
  have hmap : halfOpenLebesgue.map Subtype.val = volume.restrict (Set.Ico (0 : ℝ) 1) :=
    map_comap_subtypeVal measurableSet_Ico volume
  have hint_eq : (∫ x : HalfOpenUnitInterval, (1 - cutoff1D η x.val) ∂halfOpenLebesgue) =
      ∫ t : ℝ in Set.Ico (0 : ℝ) 1, (1 - cutoff1D η t) := by
    have hf : AEStronglyMeasurable (fun t : ℝ ↦ 1 - cutoff1D η t)
        (halfOpenLebesgue.map Subtype.val) :=
      (continuous_const.sub (continuous_cutoff1D η)).aestronglyMeasurable
    rw [← hmap, integral_map measurable_subtypeVal.aemeasurable hf]
  rw [hint_eq]
  -- Bound `1 - cutoff1D η t` by the indicator of `S := Ico 0 (2 * η) ∪ Ico (1 - 2 * η) 1`
  let S : Set ℝ := Set.Ico (0 : ℝ) (2 * η) ∪ Set.Ico (1 - 2 * η) 1
  have hS_meas : MeasurableSet S := measurableSet_Ico.union measurableSet_Ico
  have hS_sub : S ⊆ Set.Ico (0 : ℝ) 1 := by
    intro t ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hle_ind : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      1 - cutoff1D η t ≤ S.indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t ht
    by_cases htS : t ∈ S
    · rw [Set.indicator_of_mem htS]
      linarith [cutoff1D_nonneg η t]
    · rw [Set.indicator_of_notMem htS]
      have hmid1 : 2 * η ≤ t := by
        by_contra hlt
        exact htS (Or.inl ⟨ht.1, not_le.mp hlt⟩)
      have hmid2 : t ≤ 1 - 2 * η := by
        by_contra hgt
        exact htS (Or.inr ⟨(not_le.mp hgt).le, ht.2⟩)
      rw [cutoff1D_eq_one_of_mem hη hmid1 hmid2, sub_self]
  have hint1 : IntegrableOn (fun t : ℝ ↦ 1 - cutoff1D η t) (Set.Ico (0 : ℝ) 1) volume := by
    refine ContinuousOn.integrableOn_Icc (continuous_const.sub (continuous_cutoff1D η)).continuousOn |>.mono_set
      Set.Ico_subset_Icc_self
  have hint2 : IntegrableOn (S.indicator (fun _ ↦ (1 : ℝ))) (Set.Ico (0 : ℝ) 1) volume := by
    refine (integrableOn_const (hs := ?_)).indicator hS_meas
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
  calc (∫ t : ℝ in Set.Ico (0 : ℝ) 1, (1 - cutoff1D η t))
      ≤ ∫ t : ℝ in Set.Ico (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) t :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ico hle_ind
    _ = (volume (S ∩ Set.Ico (0 : ℝ) 1)).toReal := by
        rw [integral_indicator hS_meas]
        simp [Measure.restrict_restrict hS_meas, Measure.real]
    _ = (volume S).toReal := by rw [Set.inter_eq_left.mpr hS_sub]
    _ ≤ (volume (Set.Ico (0 : ℝ) (2 * η)) + volume (Set.Ico (1 - 2 * η) 1)).toReal := by
        refine ENNReal.toReal_mono ?_ (measure_union_le _ _)
        rw [Real.volume_Ico, Real.volume_Ico]
        exact (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩).ne
    _ = 4 * η := by
        rw [Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_add ENNReal.ofReal_lt_top.ne
          ENNReal.ofReal_lt_top.ne, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith)]
        ring

/-- **Finite-Dimensional Marginal Equidistribution on `[0, 1)^L`**:
For every `L : ℕ` and every bounded continuous function `F : (Fin L → HalfOpenUnitInterval) →ᵇ ℝ`,
the empirical average of `F` over `L`-tuples `(primeOrbitSeq α (n + j))_{j < L}` along `φ m`
converges to `∫ y, F y ∂Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue)`. -/
theorem tendsto_marginal_halfOpen_average {φ : ℕ → ℕ} {α : ℝ}
    (hweyl : ∀ (L : ℕ) (k : Fin L → ℤ), k ≠ 0 →
      Tendsto (fun m : ℕ ↦ primeWeylSum k (φ m) (α : UnitAddCircle)) atTop (𝓝 0))
    (L : ℕ) (F : (Fin L → HalfOpenUnitInterval) →ᵇ ℝ) :
    Tendsto (fun m : ℕ ↦
        (((φ m + 1 : ℕ) : ℝ)⁻¹) *
          ∑ n ∈ range (φ m + 1), F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)))
      atTop (𝓝 (∫ y : Fin L → HalfOpenUnitInterval, F y
        ∂Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue))) := by
  by_cases hL0 : L = 0
  · subst hL0
    have hconst : ∀ y : Fin 0 → HalfOpenUnitInterval, F y = F Fin.elim0 := fun y ↦
      congrArg F (Subsingleton.elim y Fin.elim0)
    simp_rw [hconst]
    simp only [sum_const, card_range, nsmul_eq_mul, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hne : ((φ m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
  let M_F : ℝ := ‖F‖ + 1
  have hMF_pos : 0 < M_F := by dsimp [M_F]; linarith [norm_nonneg F]
  -- Choose `δ > 0` small enough that boundary mass `8 * L * δ * (2 * M_F) < ε / 3`
  let δ : ℝ := min (1 / 16) (ε / (96 * (L : ℝ) * M_F))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2δ_pos : 0 < 2 * δ := by linarith
  have h2δ4 : 2 * δ < 1 / 4 := by
    have : δ ≤ 1 / 16 := min_le_left _ _
    linarith
  have hδ_small : 16 * (L : ℝ) * M_F * δ ≤ ε / 6 := by
    have hle : δ ≤ ε / (96 * (L : ℝ) * M_F) := min_le_right _ _
    calc 16 * (L : ℝ) * M_F * δ
        ≤ 16 * (L : ℝ) * M_F * (ε / (96 * (L : ℝ) * M_F)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 6 := by field_simp [hL_pos.ne', hMF_pos.ne']; ring
  -- Construct the periodic approximation `H : C(UnitAddTorus (Fin L), ℝ)`
  let H : C(UnitAddTorus (Fin L), ℝ) :=
    ⟨fun z ↦ (∏ j : Fin L, cutoffCircle δ (z j)) * F (fun j ↦ pClampCircle δ hδ_pos hδ4 (z j)),
      by
        have hc1 : Continuous (fun z : Fin L → UnitAddCircle ↦ ∏ j : Fin L, cutoffCircle δ (z j)) :=
          continuous_finsetProd _ fun j _ ↦
            (continuous_cutoffCircle hδ_pos).comp (continuous_apply j)
        have hc2 : Continuous (fun z : Fin L → UnitAddCircle ↦
            F (fun j ↦ pClampCircle δ hδ_pos hδ4 (z j))) :=
          F.continuous.comp (continuous_pi fun j ↦
            (continuous_pClampCircle hδ_pos hδ4).comp (continuous_apply j))
        exact hc1.mul hc2⟩
  -- Construct the continuous periodic boundary detector `B_torus : C(UnitAddTorus (Fin L), ℝ)`
  let B_torus : C(UnitAddTorus (Fin L), ℝ) :=
    ⟨fun z ↦ ∑ j : Fin L, (1 - cutoffCircle (2 * δ) (z j)),
      by
        have hc : Continuous (fun z : Fin L → UnitAddCircle ↦
            ∑ j : Fin L, (1 - cutoffCircle (2 * δ) (z j))) :=
          continuous_finsetSum _ fun j _ ↦
            continuous_const.sub ((continuous_cutoffCircle h2δ_pos).comp (continuous_apply j))
        exact hc⟩
  -- Pointwise comparison on `Fin L → HalfOpenUnitInterval`:
  -- `|F y - H (toTorus y)| ≤ (2 * M_F) * B_torus (toTorus y)`!
  let toTorus : (Fin L → HalfOpenUnitInterval) → UnitAddTorus (Fin L) :=
    fun y j ↦ ((y j).val : UnitAddCircle)
  have hpointwise_err : ∀ y : Fin L → HalfOpenUnitInterval,
      |F y - H (toTorus y)| ≤ (2 * M_F) * B_torus (toTorus y) := by
    intro y
    have hB_nonneg : 0 ≤ B_torus (toTorus y) := by
      dsimp [B_torus, toTorus]
      refine sum_nonneg fun j _ ↦ ?_
      rw [cutoffCircle_coe_halfOpen]
      linarith [cutoff1D_le_one (2 * δ) (y j).val]
    by_cases hall : ∀ j : Fin L, 2 * δ < (y j).val ∧ (y j).val < 1 - 2 * δ
    · -- Inside `(2δ, 1 - 2δ)^L`, `H (toTorus y) = F y`!
      have hH_eq : H (toTorus y) = F y := by
        dsimp [H, toTorus]
        have hprod1 : (∏ j : Fin L, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle)) = 1 := by
          refine prod_eq_one fun j _ ↦ ?_
          rw [cutoffCircle_coe_halfOpen]
          exact cutoff1D_eq_one_of_mem hδ_pos (hall j).1.le (hall j).2.le
        have hclamp_eq : (fun j : Fin L ↦ pClampCircle δ hδ_pos hδ4 (((y j).val : ℝ) : UnitAddCircle)) = y := by
          ext j
          rw [pClampCircle_coe_eq_self hδ_pos hδ4 (y j)
            (by linarith [(hall j).1]) (by linarith [(hall j).2])]
        rw [hprod1, one_mul, hclamp_eq]
      rw [hH_eq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) hB_nonneg
    · -- Outside `(2δ, 1 - 2δ)^L`, some coordinate `j₀` has `1 - cutoff1D (2 * δ) (y j₀).val = 1`,
      -- so `1 ≤ B_torus (toTorus y)` while `|F y - H (toTorus y)| ≤ 2 * ‖F‖ ≤ 2 * M_F`!
      have hex : ∃ j₀ : Fin L, ¬ (2 * δ < (y j₀).val ∧ (y j₀).val < 1 - 2 * δ) := by
        by_contra hno
        exact hall fun j ↦ Decidable.byContradiction fun hj ↦ hno ⟨j, hj⟩
      obtain ⟨j₀, hj₀⟩ := hex
      have hterm1 : 1 ≤ B_torus (toTorus y) := by
        dsimp [B_torus, toTorus]
        have hsingle : (1 : ℝ) = 1 - cutoffCircle (2 * δ) (((y j₀).val : ℝ) : UnitAddCircle) := by
          rw [cutoffCircle_coe_halfOpen]
          by_cases hleft : (y j₀).val ≤ 2 * δ
          · rw [cutoff1D_eq_zero_of_le h2δ_pos hleft, sub_zero]
          · have hright : 1 - 2 * δ ≤ (y j₀).val := by
              by_contra hlt
              exact hj₀ ⟨not_le.mp hleft, not_le.mp hlt⟩
            rw [cutoff1D_eq_zero_of_ge h2δ_pos hright, sub_zero]
        calc (1 : ℝ) = 1 - cutoffCircle (2 * δ) (((y j₀).val : ℝ) : UnitAddCircle) := hsingle
          _ ≤ ∑ j : Fin L, (1 - cutoffCircle (2 * δ) (((y j).val : ℝ) : UnitAddCircle)) :=
            single_le_sum
              (f := fun j : Fin L ↦ 1 - cutoffCircle (2 * δ) (((y j).val : ℝ) : UnitAddCircle))
              (fun j _ ↦ by
                rw [cutoffCircle_coe_halfOpen]; linarith [cutoff1D_le_one (2 * δ) (y j).val])
              (mem_univ j₀)
      have hprod_in : 0 ≤ (∏ j : Fin L, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle)) ∧
          (∏ j : Fin L, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle)) ≤ 1 := by
        refine ⟨prod_nonneg fun j _ ↦ ?_, ?_⟩
        · rw [cutoffCircle_coe_halfOpen]; exact cutoff1D_nonneg _ _
        · have hle1 : ∀ S : Finset (Fin L),
              (∏ j ∈ S, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle)) ≤ 1 := by
            intro S
            refine Finset.induction_on S (by simp) fun a s ha ih ↦ ?_
            rw [prod_insert ha]
            have ha0 : 0 ≤ cutoffCircle δ (((y a).val : ℝ) : UnitAddCircle) := by
              rw [cutoffCircle_coe_halfOpen]; exact cutoff1D_nonneg _ _
            have ha1 : cutoffCircle δ (((y a).val : ℝ) : UnitAddCircle) ≤ 1 := by
              rw [cutoffCircle_coe_halfOpen]; exact cutoff1D_le_one _ _
            have hs0 : 0 ≤ ∏ j ∈ s, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle) :=
              prod_nonneg fun j _ ↦ by rw [cutoffCircle_coe_halfOpen]; exact cutoff1D_nonneg _ _
            calc cutoffCircle δ (((y a).val : ℝ) : UnitAddCircle) *
                  (∏ j ∈ s, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle))
                ≤ 1 * 1 := mul_le_mul ha1 ih hs0 zero_le_one
              _ = 1 := one_mul 1
          exact hle1 univ
      have hH_le : |H (toTorus y)| ≤ ‖F‖ := by
        dsimp [H, toTorus]
        rw [abs_mul, abs_of_nonneg hprod_in.1]
        calc (∏ j : Fin L, cutoffCircle δ (((y j).val : ℝ) : UnitAddCircle)) *
              |F (fun j ↦ pClampCircle δ hδ_pos hδ4 (((y j).val : ℝ) : UnitAddCircle))|
            ≤ 1 * ‖F‖ := mul_le_mul hprod_in.2 (F.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
          _ = ‖F‖ := one_mul _
      have hF_le : |F y| ≤ ‖F‖ := F.norm_coe_le_norm y
      have hdiff_le : |F y - H (toTorus y)| ≤ 2 * M_F := by
        have htri := abs_sub (F y) (H (toTorus y))
        dsimp [M_F]
        linarith
      calc |F y - H (toTorus y)| ≤ (2 * M_F) * 1 := by linarith
        _ ≤ (2 * M_F) * B_torus (toTorus y) :=
          mul_le_mul_of_nonneg_left hterm1 (by positivity)
  -- Measure-preserving bridge between `Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue)` and `volume` on `UnitAddTorus (Fin L)`
  let μPi := Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue)
  have hprob_μPi : IsProbabilityMeasure μPi := by dsimp [μPi]; infer_instance
  have hcont_toTorus : Continuous toTorus :=
    continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtypeVal.comp
        (continuous_apply j : Continuous fun y : Fin L → HalfOpenUnitInterval ↦ y j))
  have hmp_toTorus : MeasurePreserving toTorus μPi (volume : Measure (UnitAddTorus (Fin L))) :=
    measurePreserving_pi _ _ (fun _ ↦ measurePreserving_coe_halfOpenUnitInterval)
  have hint_H_eq : (∫ z : UnitAddTorus (Fin L), H z ∂volume) =
      ∫ y : Fin L → HalfOpenUnitInterval, H (toTorus y) ∂μPi :=
    (integral_comp_continuous_real hmp_toTorus H.continuous).symm
  have hint_B_le : (∫ z : UnitAddTorus (Fin L), B_torus z ∂volume) ≤ 8 * (L : ℝ) * δ := by
    have heq : (∫ z : UnitAddTorus (Fin L), B_torus z ∂volume) =
        ∫ y : Fin L → HalfOpenUnitInterval, B_torus (toTorus y) ∂μPi :=
      (integral_comp_continuous_real hmp_toTorus B_torus.continuous).symm
    rw [heq]
    dsimp [B_torus, toTorus]
    have hint_coord : ∀ j : Fin L,
        Integrable (fun y : Fin L → HalfOpenUnitInterval ↦
          1 - cutoffCircle (2 * δ) (((y j).val : ℝ) : UnitAddCircle)) μPi := by
      intro j
      have hcont_j : Continuous (fun y : Fin L → HalfOpenUnitInterval ↦ y j) := continuous_apply j
      have hcont : Continuous (fun y : Fin L → HalfOpenUnitInterval ↦
          1 - cutoffCircle (2 * δ) (((y j).val : ℝ) : UnitAddCircle)) :=
        continuous_const.sub ((continuous_cutoffCircle h2δ_pos).comp
          ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtypeVal.comp hcont_j)))
      refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable ?_
      refine ae_of_all _ fun y ↦ ?_
      rw [cutoffCircle_coe_halfOpen, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [cutoff1D_le_one (2 * δ) (y j).val])]
      linarith [cutoff1D_nonneg (2 * δ) (y j).val]
    rw [integral_finsetSum _ fun j _ ↦ hint_coord j]
    calc (∑ j : Fin L, ∫ y : Fin L → HalfOpenUnitInterval,
            (1 - cutoffCircle (2 * δ) (((y j).val : ℝ) : UnitAddCircle)) ∂μPi)
        ≤ ∑ _j : Fin L, (8 * δ) := by
          refine sum_le_sum fun j _ ↦ ?_
          simp_rw [cutoffCircle_coe_halfOpen]
          have hmp_eval : MeasurePreserving (Function.eval j) μPi halfOpenLebesgue :=
            MeasureTheory.measurePreserving_eval (fun _ : Fin L ↦ halfOpenLebesgue) j
          have heval_eq :
              (∫ y : Fin L → HalfOpenUnitInterval, (1 - cutoff1D (2 * δ) (y j).val) ∂μPi) =
              ∫ x : HalfOpenUnitInterval, (1 - cutoff1D (2 * δ) x.val) ∂halfOpenLebesgue :=
            integral_comp_continuous_real hmp_eval
              (g := fun x : HalfOpenUnitInterval ↦ 1 - cutoff1D (2 * δ) x.val)
              (continuous_const.sub ((continuous_cutoff1D (2 * δ)).comp continuous_subtypeVal))
          rw [heval_eq]
          calc (∫ x : HalfOpenUnitInterval, (1 - cutoff1D (2 * δ) x.val) ∂halfOpenLebesgue)
              ≤ 4 * (2 * δ) := integral_one_sub_cutoff1D_le h2δ_pos h2δ4
            _ = 8 * δ := by ring
      _ = 8 * (L : ℝ) * δ := by simp [nsmul_eq_mul]; ring
  -- Bound integral error `|∫ F ∂μPi - ∫ H ∂volume| ≤ (2 * M_F) * (8 * L * δ) ≤ ε / 6`
  have hint_FH_diff : |(∫ y : Fin L → HalfOpenUnitInterval, F y ∂μPi) -
      (∫ z : UnitAddTorus (Fin L), H z ∂volume)| ≤ ε / 6 := by
    rw [hint_H_eq]
    have hF_int : Integrable F μPi := F.integrable (μ := μPi)
    have hH_int : Integrable (fun y ↦ H (toTorus y)) μPi :=
      ((BoundedContinuousFunction.mkOfCompact H).compContinuous
        ⟨toTorus, hcont_toTorus⟩).integrable (μ := μPi)
    have hB_int : Integrable (fun y ↦ B_torus (toTorus y)) μPi :=
      ((BoundedContinuousFunction.mkOfCompact B_torus).compContinuous
        ⟨toTorus, hcont_toTorus⟩).integrable (μ := μPi)
    rw [← integral_sub hF_int hH_int]
    calc |∫ y : Fin L → HalfOpenUnitInterval, (F y - H (toTorus y)) ∂μPi|
        ≤ ∫ y : Fin L → HalfOpenUnitInterval, |F y - H (toTorus y)| ∂μPi :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : Fin L → HalfOpenUnitInterval, ((2 * M_F) * B_torus (toTorus y)) ∂μPi :=
          integral_mono (hF_int.sub hH_int).abs (hB_int.const_mul _) hpointwise_err
      _ = (2 * M_F) * ∫ z : UnitAddTorus (Fin L), B_torus z ∂volume := by
          rw [integral_const_mul, integral_comp_continuous_real hmp_toTorus B_torus.continuous]
      _ ≤ (2 * M_F) * (8 * (L : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hint_B_le (by positivity)
      _ = 16 * (L : ℝ) * M_F * δ := by ring
      _ ≤ ε / 6 := hδ_small
  -- Apply `tendsto_torus_average_real` to `H` and `B_torus`!
  have hH_tend := (Metric.tendsto_nhds.mp (tendsto_torus_average_real hweyl L H))
    (ε / 3) (by positivity)
  have hB_tend := (Metric.tendsto_nhds.mp (tendsto_torus_average_real hweyl L B_torus))
    (ε / (12 * M_F)) (by positivity)
  filter_upwards [hH_tend, hB_tend] with m hmH hmB
  rw [Real.dist_eq] at hmH hmB ⊢
  -- Observe `toTorus (fun j ↦ primeOrbitSeq α (n + j.val)) = primeTorusPt α L n`!
  have hpt_eq : ∀ n : ℕ, toTorus (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)) =
      primeTorusPt α L n := fun _ ↦ rfl
  -- Bound empirical average of `B_torus`
  have hB_avg_le : (2 * M_F) *
      ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), B_torus (primeTorusPt α L n)) <
      ε / 2 := by
    have h1 : (((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), B_torus (primeTorusPt α L n) <
        (∫ z : UnitAddTorus (Fin L), B_torus z ∂volume) + ε / (12 * M_F) :=
      (sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_abs_self _) hmB))
    calc (2 * M_F) *
          ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), B_torus (primeTorusPt α L n))
        < (2 * M_F) * ((∫ z : UnitAddTorus (Fin L), B_torus z ∂volume) + ε / (12 * M_F)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ ≤ (2 * M_F) * (8 * (L : ℝ) * δ + ε / (12 * M_F)) := by
          have : (∫ z : UnitAddTorus (Fin L), B_torus z ∂volume) + ε / (12 * M_F) ≤
              8 * (L : ℝ) * δ + ε / (12 * M_F) := add_le_add hint_B_le le_rfl
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = 16 * (L : ℝ) * M_F * δ + ε / 6 := by
          rw [mul_add]
          congr 1
          · ring
          · rw [div_eq_mul_inv, show (12 * M_F : ℝ)⁻¹ = (12 : ℝ)⁻¹ * M_F⁻¹ from mul_inv 12 M_F,
              show ((12 : ℝ)⁻¹) = 1 / 12 by norm_num]
            calc (2 * M_F) * (ε * ((1 / 12 : ℝ) * M_F⁻¹))
                = (ε / 6) * (M_F * M_F⁻¹) := by ring
              _ = ε / 6 := by rw [mul_inv_cancel₀ hMF_pos.ne', mul_one]
      _ ≤ ε / 6 + ε / 6 := add_le_add hδ_small le_rfl
      _ < ε / 2 := by linarith
  have hFH_avg_le :
      |((((φ m + 1 : ℕ) : ℝ)⁻¹) *
          ∑ n ∈ range (φ m + 1), F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val))) -
        ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), H (primeTorusPt α L n))| ≤
      (2 * M_F) *
        ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), B_torus (primeTorusPt α L n)) := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (((φ m + 1 : ℕ) : ℝ)⁻¹) *
          |∑ n ∈ range (φ m + 1),
            (F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)) - H (primeTorusPt α L n))|
        ≤ (((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1),
              |F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)) - H (primeTorusPt α L n)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1), ((2 * M_F) * B_torus (primeTorusPt α L n)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ ↦ ?_) (by positivity)
          simpa only [hpt_eq n] using hpointwise_err (fun j ↦ primeOrbitSeq α (n + j.val))
      _ = (2 * M_F) *
            ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), B_torus (primeTorusPt α L n)) := by
          rw [← mul_sum]; ring
  calc |((((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1), F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val))) -
          (∫ y : Fin L → HalfOpenUnitInterval, F y ∂μPi)|
      ≤ |((((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1), F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val))) -
          ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), H (primeTorusPt α L n))| +
        |((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), H (primeTorusPt α L n)) -
          (∫ z : UnitAddTorus (Fin L), H z ∂volume)| +
        |(∫ z : UnitAddTorus (Fin L), H z ∂volume) -
          (∫ y : Fin L → HalfOpenUnitInterval, F y ∂μPi)| := by
        have h1 := abs_sub_le
          ((((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1), F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)))
          (∫ z : UnitAddTorus (Fin L), H z ∂volume)
          (∫ y : Fin L → HalfOpenUnitInterval, F y ∂μPi)
        have h2 := abs_sub_le
          ((((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1), F (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)))
          ((((φ m + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ range (φ m + 1), H (primeTorusPt α L n))
          (∫ z : UnitAddTorus (Fin L), H z ∂volume)
        linarith
    _ < ε / 2 + ε / 3 + ε / 6 := by
        rw [abs_sub_comm (∫ z : UnitAddTorus (Fin L), H z ∂volume)]
        linarith
    _ = ε := by ring

/-! ### Part 5: Compact-Box Tightness & Weak-* Convergence on `ℕ → HalfOpenUnitInterval` -/

lemma shift_iterate_apply {X : Type*} (ω : ℕ → X) (n i : ℕ) :
    (shift^[n] ω) i = ω (n + i) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (shift ω), shift]
    congr 1; omega

/-- Finite-coordinate truncation on `ℕ → HalfOpenUnitInterval`: keeps coordinates `< L` and
pads coordinates `≥ L` with `0 ∈ [0, 1)`. -/
def truncSeq (L : ℕ) (ω : ℕ → HalfOpenUnitInterval) : ℕ → HalfOpenUnitInterval :=
  fun i ↦ if i < L then ω i else ⟨0, by norm_num⟩

lemma continuous_truncSeq (L : ℕ) : Continuous (truncSeq L) := by
  unfold truncSeq
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i < L
  · simp only [hi, ↓reduceIte]; exact continuous_apply i
  · simp only [hi, ↓reduceIte]; exact continuous_const

lemma tendsto_truncSeq (ω : ℕ → HalfOpenUnitInterval) :
    Tendsto (fun L : ℕ ↦ truncSeq L ω) atTop (𝓝 ω) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with L hL
  simp [truncSeq, hL]

/-- Uniform approximation of any continuous `g : (ℕ → HalfOpenUnitInterval) → ℝ` on a compact
subset `K ⊆ (ℕ → HalfOpenUnitInterval)` by finite-coordinate truncations `g ∘ truncSeq L`. -/
lemma exists_truncSeq_approx_on_compact {K : Set (ℕ → HalfOpenUnitInterval)} (hK : IsCompact K)
    {g : (ℕ → HalfOpenUnitInterval) → ℝ} (hg : Continuous g) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ ω ∈ K, |g (truncSeq L ω) - g ω| < η := by
  -- For each `ω ∈ K`, find a finite open cylinder `O(ω)` on which `g` varies by `< η / 2` from `g ω`
  have hcyl : ∀ ω : ℕ → HalfOpenUnitInterval,
      ∃ (I : Finset ℕ) (U : ℕ → Set HalfOpenUnitInterval),
        (∀ i, IsOpen (U i) ∧ ω i ∈ U i) ∧
        ∀ y ∈ (I : Set ℕ).pi U, |g y - g ω| < η / 2 := by
    intro ω
    have hnhds : { y | |g y - g ω| < η / 2 } ∈ 𝓝 ω := by
      simpa [Metric.ball, Real.dist_eq] using
        hg.continuousAt (Metric.ball_mem_nhds (g ω) (half_pos hη))
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, hsub⟩ := hnhds
    have hopen : ∀ i : ℕ, ∃ u : Set HalfOpenUnitInterval, u ⊆ t i ∧ IsOpen u ∧ ω i ∈ u :=
      fun i ↦ mem_nhds_iff.mp (ht i)
    choose U hUt hUopen hUmem using hopen
    refine ⟨I, U, fun i ↦ ⟨hUopen i, hUmem i⟩, fun y hy ↦ hsub fun i hi ↦ hUt i (hy i hi)⟩
  choose I_of U_of hU_prop hU_osc using hcyl
  let O_of : (ℕ → HalfOpenUnitInterval) → Set (ℕ → HalfOpenUnitInterval) :=
    fun ω ↦ ((I_of ω : Set ℕ)).pi (U_of ω)
  have hO_open : ∀ ω, IsOpen (O_of ω) := fun ω ↦
    isOpen_set_pi (I_of ω).finite_toSet fun i _ ↦ (hU_prop ω i).1
  have hO_mem : ∀ ω, ω ∈ O_of ω := fun ω i _ ↦ (hU_prop ω i).2
  obtain ⟨F, hF_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ O_of x.val)
    (fun x ↦ hO_open x.val) (fun ω hω ↦ Set.mem_iUnion.mpr ⟨⟨ω, hω⟩, hO_mem ω⟩)
  let L₀ : ℕ := F.sup (fun x : K ↦ (I_of x.val).sup id + 1)
  refine ⟨L₀, fun L hL ω hω ↦ ?_⟩
  have hmem := hF_cover hω
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨x, hxF, hωO⟩ := hmem
  have hL_x : (I_of x.val).sup id + 1 ≤ L :=
    (Finset.le_sup (f := fun z : K ↦ (I_of z.val).sup id + 1) hxF).trans hL
  -- Show `truncSeq L ω ∈ O_of x.val`
  have htruncO : truncSeq L ω ∈ O_of x.val := by
    intro i hi
    have hi_le : i ≤ (I_of x.val).sup id := Finset.le_sup (f := id) hi
    have hi_lt : i < L := by omega
    simp only [truncSeq, hi_lt, ↓reduceIte]
    exact hωO i hi
  have h1 := hU_osc x.val ω hωO
  have h2 := hU_osc x.val (truncSeq L ω) htruncO
  have htri := abs_sub_le (g (truncSeq L ω)) (g x.val) (g ω)
  rw [abs_sub_comm (g x.val) (g ω)] at htri
  linarith

/-- Uniform-in-`m` upper tail control on every coordinate `i : ℕ`: for any `η > 0`, there exists
`0 < δ < 1` such that for ALL `m : ℕ` simultaneously, the fraction of `n ∈ range (φ m + 1)`
with `1 - δ < (primeOrbitSeq α (n + i)).val` is at most `16 * η`. -/
lemma exists_uniform_tail_threshold {φ : ℕ → ℕ} {α : ℝ}
    (hweyl : ∀ (L : ℕ) (k : Fin L → ℤ), k ≠ 0 →
      Tendsto (fun m : ℕ ↦ primeWeylSum k (φ m) (α : UnitAddCircle)) atTop (𝓝 0))
    (i : ℕ) {η : ℝ} (hη : 0 < η) (hη16 : η ≤ 1 / 16) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ m : ℕ,
      (((range (φ m + 1)).filter (fun n ↦ 1 - δ < (primeOrbitSeq α (n + i)).val)).card : ℝ) ≤
        (16 * η) * ((φ m + 1 : ℕ) : ℝ) := by
  have h2η_pos : 0 < 2 * η := by linarith
  have h2η4 : 2 * η < 1 / 4 := by linarith
  -- Use `L = i + 1` and the continuous periodic test function `z ↦ 1 - cutoffCircle (2 * η) (z ⟨i, ...⟩)`
  let idx : Fin (i + 1) := ⟨i, Nat.lt_add_one i⟩
  let B_i : C(UnitAddTorus (Fin (i + 1)), ℝ) :=
    ⟨fun z ↦ 1 - cutoffCircle (2 * η) (z idx),
      continuous_const.sub ((continuous_cutoffCircle h2η_pos).comp (continuous_apply idx))⟩
  -- Bound `∫ z, B_i z ∂volume ≤ 8 * η`
  have hint_le : (∫ z : UnitAddTorus (Fin (i + 1)), B_i z ∂volume) ≤ 8 * η := by
    let μPi := Measure.pi (fun _ : Fin (i + 1) ↦ halfOpenLebesgue)
    let toTorus : (Fin (i + 1) → HalfOpenUnitInterval) → UnitAddTorus (Fin (i + 1)) :=
      fun y j ↦ ((y j).val : UnitAddCircle)
    have hmp : MeasurePreserving toTorus μPi (volume : Measure (UnitAddTorus (Fin (i + 1)))) :=
      measurePreserving_pi _ _ (fun _ ↦ measurePreserving_coe_halfOpenUnitInterval)
    rw [← integral_comp_continuous_real hmp B_i.continuous]
    dsimp [B_i, toTorus]
    simp_rw [cutoffCircle_coe_halfOpen]
    have hmp_eval : MeasurePreserving (Function.eval idx) μPi halfOpenLebesgue :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin (i + 1) ↦ halfOpenLebesgue) idx
    have heval_eq : (∫ y : Fin (i + 1) → HalfOpenUnitInterval,
          (1 - cutoff1D (2 * η) (y idx).val) ∂μPi) =
        ∫ x : HalfOpenUnitInterval, (1 - cutoff1D (2 * η) x.val) ∂halfOpenLebesgue :=
      integral_comp_continuous_real hmp_eval
        (g := fun x : HalfOpenUnitInterval ↦ 1 - cutoff1D (2 * η) x.val)
        (continuous_const.sub ((continuous_cutoff1D (2 * η)).comp continuous_subtypeVal))
    rw [heval_eq]
    calc (∫ x : HalfOpenUnitInterval, (1 - cutoff1D (2 * η) x.val) ∂halfOpenLebesgue)
        ≤ 4 * (2 * η) := integral_one_sub_cutoff1D_le h2η_pos h2η4
      _ = 8 * η := by ring
  -- By `tendsto_torus_average_real`, eventually for `m ≥ m₀`, empirical average of `B_i` is `< 16 * η`
  have htend := (Metric.tendsto_nhds.mp (tendsto_torus_average_real hweyl (i + 1) B_i))
    (8 * η) (by positivity)
  rw [Filter.eventually_atTop] at htend
  obtain ⟨m₀, hm₀⟩ := htend
  -- For `m < m₀`, collect all finitely many values `(primeOrbitSeq α (n + i)).val < 1`
  let S_init : Finset ℝ :=
    (range m₀).biUnion fun m ↦ (range (φ m + 1)).image fun n ↦ (primeOrbitSeq α (n + i)).val
  have hS_lt1 : ∀ t ∈ S_init, t < 1 := by
    intro t ht
    rcases mem_biUnion.mp ht with ⟨m, _, htm⟩
    rcases mem_image.mp htm with ⟨n, _, rfl⟩
    exact (primeOrbitSeq α (n + i)).property.2
  let gap_init : ℝ :=
    if hne : S_init.Nonempty then (1 - S_init.max' hne) / 2 else 1 / 2
  have hgap_pos : 0 < gap_init := by
    dsimp [gap_init]
    split_ifs with hne
    · have hmax_lt : S_init.max' hne < 1 := hS_lt1 _ (max'_mem S_init hne)
      linarith
    · norm_num
  let δ : ℝ := min (2 * η) gap_init
  have hδ_pos : 0 < δ := lt_min h2η_pos hgap_pos
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨δ, hδ_pos, hδ_lt1, fun m ↦ ?_⟩
  by_cases hm : m < m₀
  · -- When `m < m₀`, no `n ∈ range (φ m + 1)` has `1 - δ < (primeOrbitSeq α (n + i)).val`!
    have hempty : ((range (φ m + 1)).filter (fun n ↦ 1 - δ < (primeOrbitSeq α (n + i)).val)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro n hn
      have hmem : (primeOrbitSeq α (n + i)).val ∈ S_init :=
        mem_biUnion.mpr ⟨m, mem_range.mpr hm, mem_image_of_mem _ hn⟩
      have hne : S_init.Nonempty := ⟨_, hmem⟩
      have hle_max : (primeOrbitSeq α (n + i)).val ≤ S_init.max' hne := le_max' S_init _ hmem
      have hδ_le_gap : δ ≤ (1 - S_init.max' hne) / 2 := by
        have : gap_init = (1 - S_init.max' hne) / 2 := by simp [gap_init, hne]
        rw [← this]; exact min_le_right _ _
      have hmax_lt : S_init.max' hne < 1 := hS_lt1 _ (max'_mem S_init hne)
      linarith
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  · -- When `m ≥ m₀`, `1 - 2 * η ≤ 1 - δ`, and `B_i` dominates the indicator of `{1 - 2 * η < ·}`
    have hm_ge : m₀ ≤ m := not_lt.mp hm
    have hclose := hm₀ m hm_ge
    rw [Real.dist_eq] at hclose
    have havg_lt : (((φ m + 1 : ℕ) : ℝ)⁻¹) *
        ∑ n ∈ range (φ m + 1), B_i (primeTorusPt α (i + 1) n) < 16 * η := by
      have h1 := sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_abs_self _) hclose)
      linarith
    have hpos_m : (0 : ℝ) < ((φ m + 1 : ℕ) : ℝ) := by positivity
    rw [← div_le_iff₀ hpos_m, div_eq_inv_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans havg_lt.le
    rw [card_filter]
    push_cast
    refine sum_le_sum fun n _ ↦ ?_
    dsimp [B_i, primeTorusPt, idx]
    rw [cutoffCircle_coe_halfOpen]
    split_ifs with hgt
    · have hδ_le : δ ≤ 2 * η := min_le_left _ _
      have hge : 1 - 2 * η ≤ (primeOrbitSeq α (n + i)).val := by linarith
      rw [cutoff1D_eq_zero_of_ge h2η_pos hge, sub_zero]
    · linarith [cutoff1D_le_one (2 * η) (primeOrbitSeq α (n + i)).val]

/-- **Full Weak-* Convergence of Prime Orbit Empirical Measures along `φ`**:
`empiricalProbMeasure (primeOrbitSeq α) (φ m) → iidUniformProbMeasure` as `m → ∞`. -/
theorem tendsto_empiricalProbMeasure_primeOrbitSeq {φ : ℕ → ℕ} {α : ℝ}
    (hweyl : ∀ (L : ℕ) (k : Fin L → ℤ), k ≠ 0 →
      Tendsto (fun m : ℕ ↦ primeWeylSum k (φ m) (α : UnitAddCircle)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ empiricalProbMeasure (primeOrbitSeq α) (φ m))
      atTop (𝓝 iidUniformProbMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M_g : ℝ := ‖g‖ + 1
  have hMg_pos : 0 < M_g := by dsimp [M_g]; linarith [norm_nonneg g]
  -- 1) Dominated convergence under `iidUniformMeasure`: `∫ g (truncSeq L ω) → ∫ g ω` as `L → ∞`
  have hdct : Tendsto (fun L : ℕ ↦ ∫ ω, g (truncSeq L ω) ∂iidUniformMeasure)
      atTop (𝓝 (∫ ω, g ω ∂iidUniformMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) ?_ (integrable_const ‖g‖) ?_ ?_
    · intro L
      exact (g.continuous.comp (continuous_truncSeq L)).aestronglyMeasurable
    · intro L
      exact ae_of_all _ fun ω ↦ g.norm_coe_le_norm (truncSeq L ω)
    · exact ae_of_all _ fun ω ↦ (g.continuous.tendsto ω).comp (tendsto_truncSeq ω)
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hdct) (ε / 4) (by positivity))
  -- 2) Uniform compact-box tightness across all `m : ℕ`
  let η : ℕ → ℝ := fun i ↦ min (1 / 16) ((ε / (128 * M_g)) * ((1 / 2 : ℝ) ^ (i + 1)))
  have hη_pos : ∀ i, 0 < η i := fun i ↦ lt_min (by norm_num) (by positivity)
  have hη16 : ∀ i, η i ≤ 1 / 16 := fun i ↦ min_le_left _ _
  choose δ hδ_pos hδ_lt1 hδ_tail using fun i ↦
    exists_uniform_tail_threshold hweyl i (hη_pos i) (hη16 i)
  let K : Set (ℕ → HalfOpenUnitInterval) :=
    Set.univ.pi (fun i : ℕ ↦ { x : HalfOpenUnitInterval | x.val ≤ 1 - δ i })
  have hK_compact : IsCompact K := by
    refine isCompact_univ_pi fun i ↦ ?_
    -- `{ x : HalfOpenUnitInterval | x.val ≤ 1 - δ i }` is the image of compact `Icc 0 (1 - δ i)`
    have himg : ({ x : HalfOpenUnitInterval | x.val ≤ 1 - δ i } : Set HalfOpenUnitInterval) =
        Subtype.val ⁻¹' Set.Icc (0 : ℝ) (1 - δ i) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨x.property.1, h⟩, fun h ↦ h.2⟩
    have hsub_Ico : Set.Icc (0 : ℝ) (1 - δ i) ⊆ Set.Ico (0 : ℝ) 1 := by
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith [hδ_pos i])⟩
    have heq_img : Subtype.val '' ({ x : HalfOpenUnitInterval | x.val ≤ 1 - δ i }) =
        Set.Icc (0 : ℝ) (1 - δ i) := by
      rw [himg, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub_Ico]
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq_img ▸ isCompact_Icc)
  obtain ⟨L₂, hL₂⟩ := exists_truncSeq_approx_on_compact hK_compact g.continuous
    (show 0 < ε / 8 by positivity)
  let L : ℕ := max L₁ L₂
  have hLL₁ : L₁ ≤ L := le_max_left _ _
  have hLL₂ : L₂ ≤ L := le_max_right _ _
  -- 3) Factor `g ∘ truncSeq L` through `F_L : (Fin L → HalfOpenUnitInterval) →ᵇ ℝ`
  let padFin : (Fin L → HalfOpenUnitInterval) → (ℕ → HalfOpenUnitInterval) :=
    fun y i ↦ if h : i < L then y ⟨i, h⟩ else ⟨0, by norm_num⟩
  have hcont_pad : Continuous padFin := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i < L
    · simp only [padFin, hi, ↓reduceDIte]
      exact continuous_apply (⟨i, hi⟩ : Fin L)
    · simp only [padFin, hi, ↓reduceDIte]; exact continuous_const
  let F_L : (Fin L → HalfOpenUnitInterval) →ᵇ ℝ :=
    g.compContinuous ⟨padFin, hcont_pad⟩
  have htrunc_eq_FL : ∀ ω : ℕ → HalfOpenUnitInterval,
      g (truncSeq L ω) = F_L (fun j : Fin L ↦ ω j.val) := by
    intro ω
    dsimp [F_L, padFin, truncSeq]
    congr 1
  -- Integral of `g ∘ truncSeq L` under `iidUniformMeasure` equals integral of `F_L` under `Measure.pi`
  have hint_FL_eq : (∫ ω, g (truncSeq L ω) ∂iidUniformMeasure) =
      ∫ y : Fin L → HalfOpenUnitInterval, F_L y
        ∂Measure.pi (fun _ : Fin L ↦ halfOpenLebesgue) := by
    simp_rw [htrunc_eq_FL]
    exact integral_comp_continuous_real (measurePreserving_projFin_iidUniformMeasure L)
      F_L.continuous
  -- Apply `tendsto_marginal_halfOpen_average` to `F_L`
  have hFL_tend := (Metric.tendsto_nhds.mp (tendsto_marginal_halfOpen_average hweyl L F_L))
    (ε / 4) (by positivity)
  filter_upwards [hFL_tend] with m hmFL
  rw [Real.dist_eq] at hmFL ⊢
  -- Express empirical measure integral via Birkhoff average
  have hemp_eq : ∀ f : (ℕ → HalfOpenUnitInterval) → ℝ,
      (∫ ω, f ω ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
        Measure (ℕ → HalfOpenUnitInterval))) =
      (((φ m + 1 : ℕ) : ℝ)⁻¹) *
        ∑ n ∈ range (φ m + 1), f (shift^[n] (primeOrbitSeq α)) := by
    intro f
    dsimp [empiricalProbMeasure]
    rw [integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ),
      birkhoffAverage, birkhoffSum, smul_eq_mul]
  -- Note `F_L (fun j ↦ (shift^[n] (primeOrbitSeq α)) j.val) = F_L (fun j ↦ primeOrbitSeq α (n + j.val))`
  have hemp_trunc_eq :
      (∫ ω, g (truncSeq L ω) ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
        Measure (ℕ → HalfOpenUnitInterval))) =
      (((φ m + 1 : ℕ) : ℝ)⁻¹) *
        ∑ n ∈ range (φ m + 1), F_L (fun j : Fin L ↦ primeOrbitSeq α (n + j.val)) := by
    rw [hemp_eq]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    rw [htrunc_eq_FL]
    congr 1
    funext j
    exact shift_iterate_apply (primeOrbitSeq α) n j.val
  -- Bound empirical truncation error `|∫ g ∂emp - ∫ (g ∘ truncSeq L) ∂emp| ≤ 3 * ε / 8`
  -- using our finite-witness union bound!
  have hemp_diff :
      |(∫ ω, g ω ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
          Measure (ℕ → HalfOpenUnitInterval))) -
        (∫ ω, g (truncSeq L ω) ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
          Measure (ℕ → HalfOpenUnitInterval)))| ≤ 3 * ε / 8 := by
    rw [hemp_eq g, hemp_eq (fun ω ↦ g (truncSeq L ω)), ← mul_sub, ← sum_sub_distrib,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    -- For each `n`, if `shift^[n] (primeOrbitSeq α) ∉ K`, pick a witness coordinate `i_wit n`
    let bad_n : ℕ → Prop := fun n ↦ shift^[n] (primeOrbitSeq α) ∉ K
    have hwit_exists : ∀ n : ℕ, bad_n n →
        ∃ i : ℕ, 1 - δ i < (primeOrbitSeq α (n + i)).val := by
      intro n hbad
      by_contra hno
      apply hbad
      intro i _
      dsimp
      rw [shift_iterate_apply]
      exact not_lt.mp fun hlt ↦ hno ⟨i, hlt⟩
    let i_wit : ℕ → ℕ := fun n ↦
      @dite _ (bad_n n) (Classical.propDecidable (bad_n n))
        (fun h ↦ Classical.choose (hwit_exists n h)) (fun _ ↦ 0)
    let R : ℕ := (range (φ m + 1)).sup i_wit + 1
    -- Every `n ∈ range (φ m + 1)` either lies in `K` (error `< ε / 8`) or hits `1 - δ i < ...` for some `i ∈ range R` (error `≤ 2 * M_g`)!
    have hpt_bound : ∀ n ∈ range (φ m + 1),
        |g (shift^[n] (primeOrbitSeq α)) - g (truncSeq L (shift^[n] (primeOrbitSeq α)))| ≤
        (ε / 8) + (2 * M_g) *
          ∑ i ∈ range R, (if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0) := by
      intro n hn
      have hsum_nn : 0 ≤ ∑ i ∈ range R,
          (if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0) :=
        sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      by_cases hK_mem : shift^[n] (primeOrbitSeq α) ∈ K
      · have h1 := hL₂ L hLL₂ _ hK_mem
        rw [abs_sub_comm] at h1
        linarith [mul_nonneg (show 0 ≤ 2 * M_g by positivity) hsum_nn]
      · have hi_lt_R : i_wit n ∈ range R := by
          rw [mem_range]
          have : i_wit n ≤ (range (φ m + 1)).sup i_wit := Finset.le_sup hn
          omega
        have hi_hit : 1 - δ (i_wit n) < (primeOrbitSeq α (n + i_wit n)).val := by
          have hbad : bad_n n := hK_mem
          have hd : i_wit n = Classical.choose (hwit_exists n hbad) := by
            dsimp [i_wit]
            simp only [hbad, ↓reduceDIte]
          rw [hd]
          exact Classical.choose_spec (hwit_exists n hbad)
        have h1_le_sum : (1 : ℝ) ≤ ∑ i ∈ range R,
            (if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0) := by
          have hval : (1 : ℝ) =
              (if 1 - δ (i_wit n) < (primeOrbitSeq α (n + i_wit n)).val then (1 : ℝ) else 0) := by
            simp only [hi_hit, ↓reduceIte]
          calc (1 : ℝ)
              = (if 1 - δ (i_wit n) < (primeOrbitSeq α (n + i_wit n)).val then (1 : ℝ) else 0) :=
                hval
            _ ≤ ∑ i ∈ range R,
                  (if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0) :=
                single_le_sum
                  (f := fun i : ℕ ↦
                    if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0)
                  (fun _ _ ↦ by split_ifs <;> norm_num) hi_lt_R
        have h2M : |g (shift^[n] (primeOrbitSeq α)) -
            g (truncSeq L (shift^[n] (primeOrbitSeq α)))| ≤ 2 * M_g := by
          have hg1 := g.norm_coe_le_norm (shift^[n] (primeOrbitSeq α))
          have hg2 := g.norm_coe_le_norm (truncSeq L (shift^[n] (primeOrbitSeq α)))
          rw [Real.norm_eq_abs] at hg1 hg2
          have htri := abs_sub (g (shift^[n] (primeOrbitSeq α)))
            (g (truncSeq L (shift^[n] (primeOrbitSeq α))))
          dsimp [M_g]
          linarith
        nlinarith
    -- Sum over `n ∈ range (φ m + 1)` and swap sums!
    have hgeom_le : (∑ i ∈ range R, ((1 / 2 : ℝ) ^ (i + 1))) ≤ 1 := by
      induction R with
      | zero => simp
      | succ k ih =>
        -- Telescoping `∑_{i < k} (1/2)^{i+1} = 1 - (1/2)^k`
        clear ih
        have htele : ∀ u : ℕ, (∑ i ∈ range u, ((1 / 2 : ℝ) ^ (i + 1))) = 1 - (1 / 2 : ℝ) ^ u := by
          intro u
          induction u with
          | zero => simp
          | succ v ihv =>
            rw [sum_range_succ, ihv]
            ring
        rw [htele (k + 1)]
        have : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith
    have hpos_m : (0 : ℝ) < ((φ m + 1 : ℕ) : ℝ) := by positivity
    calc (((φ m + 1 : ℕ) : ℝ)⁻¹) *
          |∑ n ∈ range (φ m + 1),
            (g (shift^[n] (primeOrbitSeq α)) - g (truncSeq L (shift^[n] (primeOrbitSeq α))))|
        ≤ (((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1),
              |g (shift^[n] (primeOrbitSeq α)) - g (truncSeq L (shift^[n] (primeOrbitSeq α)))| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (((φ m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ n ∈ range (φ m + 1),
              ((ε / 8) + (2 * M_g) *
                ∑ i ∈ range R, (if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpt_bound) (by positivity)
      _ = (ε / 8) + (2 * M_g) * (((φ m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ range R,
              (((range (φ m + 1)).filter
                (fun n ↦ 1 - δ i < (primeOrbitSeq α (n + i)).val)).card : ℝ)) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_comm]
          have hcard : ∀ i : ℕ,
              (∑ n ∈ range (φ m + 1),
                (if 1 - δ i < (primeOrbitSeq α (n + i)).val then (1 : ℝ) else 0)) =
              (((range (φ m + 1)).filter
                (fun n ↦ 1 - δ i < (primeOrbitSeq α (n + i)).val)).card : ℝ) := by
            intro i; rw [card_filter]; push_cast; rfl
          simp_rw [hcard]
          field_simp [hpos_m.ne']
      _ ≤ (ε / 8) + (2 * M_g) * (((φ m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ range R, ((16 * η i) * ((φ m + 1 : ℕ) : ℝ))) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hδ_tail i m) (by positivity)
      _ = (ε / 8) + (2 * M_g) * ∑ i ∈ range R, (16 * η i) := by
          rw [← sum_mul]
          congr 2
          rw [mul_comm _ (((φ m + 1 : ℕ) : ℝ)), ← mul_assoc, inv_mul_cancel₀ hpos_m.ne', one_mul]
      _ ≤ (ε / 8) + (2 * M_g) * ∑ i ∈ range R, ((ε / (8 * M_g)) * ((1 / 2 : ℝ) ^ (i + 1))) := by
          refine add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity))
          have hη_le : η i ≤ (ε / (128 * M_g)) * ((1 / 2 : ℝ) ^ (i + 1)) := min_le_right _ _
          calc 16 * η i ≤ 16 * ((ε / (128 * M_g)) * ((1 / 2 : ℝ) ^ (i + 1))) :=
                mul_le_mul_of_nonneg_left hη_le (by norm_num)
            _ = (ε / (8 * M_g)) * ((1 / 2 : ℝ) ^ (i + 1)) := by
                field_simp [hMg_pos.ne']; norm_num
      _ = (ε / 8) + (ε / 4) * ∑ i ∈ range R, ((1 / 2 : ℝ) ^ (i + 1)) := by
          rw [← mul_sum, ← mul_assoc]
          congr 2
          rw [div_eq_mul_inv, show (8 * M_g : ℝ)⁻¹ = (8 : ℝ)⁻¹ * M_g⁻¹ from mul_inv 8 M_g,
            show ((8 : ℝ)⁻¹) = 1 / 8 by norm_num]
          calc (2 * M_g) * (ε * ((1 / 8 : ℝ) * M_g⁻¹))
              = (ε / 4) * (M_g * M_g⁻¹) := by ring
            _ = ε / 4 := by rw [mul_inv_cancel₀ hMg_pos.ne', mul_one]
      _ ≤ (ε / 8) + (ε / 4) * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom_le (by positivity))
      _ = 3 * ε / 8 := by ring
  -- Combine the three approximation pieces: `3 * ε / 8 + ε / 4 + ε / 4 < ε`!
  have hdct_L := hL₁ L hLL₁
  rw [Real.dist_eq] at hdct_L
  rw [← hemp_trunc_eq, ← hint_FL_eq] at hmFL
  have htri1 := abs_sub_le
    (∫ ω, g ω ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
      Measure (ℕ → HalfOpenUnitInterval)))
    (∫ ω, g (truncSeq L ω) ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
      Measure (ℕ → HalfOpenUnitInterval)))
    (∫ ω, g ω ∂iidUniformMeasure)
  have htri2 := abs_sub_le
    (∫ ω, g (truncSeq L ω) ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
      Measure (ℕ → HalfOpenUnitInterval)))
    (∫ ω, g (truncSeq L ω) ∂iidUniformMeasure)
    (∫ ω, g ω ∂iidUniformMeasure)
  change |(∫ ω, g ω ∂(empiricalProbMeasure (primeOrbitSeq α) (φ m) :
      Measure (ℕ → HalfOpenUnitInterval))) -
    (∫ ω, g ω ∂iidUniformMeasure)| < ε
  linarith

/-- **Existence of an Irrational `α` Generating `iidUniformProbMeasure`**:
There exists an irrational `α : ℝ` such that the infinite i.i.d. uniform Lebesgue measure
`iidUniformProbMeasure` belongs to `generatedInvariantMeasures (primeOrbitSeq α)`. -/
theorem exists_irrational_iidUniform_in_generatedInvariantMeasures :
    ∃ α : ℝ, Irrational α ∧
      iidUniformProbMeasure ∈ generatedInvariantMeasures (primeOrbitSeq α) := by
  obtain ⟨φ, α, hφ_mono, hα_irr, hweyl⟩ := exists_irrational_weyl_subseq
  refine ⟨α, hα_irr, measurePreserving_shift_iidUniformMeasure, ?_⟩
  have htend := tendsto_empiricalProbMeasure_primeOrbitSeq hweyl
  exact (htend.mapClusterPt).of_comp hφ_mono.tendsto_atTop

end TLMC.P00000000149
