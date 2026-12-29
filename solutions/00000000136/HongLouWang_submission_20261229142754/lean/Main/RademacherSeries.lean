import Mathlib
import Main.PrimeBounds
import Main.FourierDensity

/-!
# The Rademacher Prime Series and Its Everywhere Continuous Density

We formalize:
* `IsRademacherSeq` and `IsRademacherPrimeSeries` on arbitrary probability spaces;
* canonical infinite-product coin measures `coinProductMeasure q` (both fair `q = 1/2` and biased);
* general almost-sure convergence of independent mean-zero series bounded by `C / (n + 1)`,
  via Hoeffding's inequality and the Borel–Cantelli lemma;
* uniqueness of the distribution of the Rademacher prime series `S = ∑ ± 1 / p_n`;
* existence, uniqueness, and evenness of its everywhere continuous Lebesgue density `f : ℝ → ℝ`
  (as well as continuous densities and independence for `m`-divisible subseries).
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Complex WithLp
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace

namespace TLMC.P00000000136

/-! ## Definitions of Rademacher sequences and the Rademacher prime series -/

/-- A sequence `ε : ℕ → Ω → ℝ` of i.i.d. Rademacher random variables (`μ(ε_n = ±1) = 1/2`)
on a probability space `(Ω, μ)`. -/
structure IsRademacherSeq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ε : ℕ → Ω → ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  measurable : ∀ n, Measurable (ε n)
  indep : iIndepFun ε μ
  prob_one : ∀ n, μ {ω | ε n ω = 1} = (1 / 2 : ℝ≥0∞)
  prob_neg_one : ∀ n, μ {ω | ε n ω = -1} = (1 / 2 : ℝ≥0∞)

/-- `S : Ω → ℝ` is a Rademacher prime series `∑ ± 1 / p_n` on `(Ω, μ)` with Rademacher signs `ε`
if `ε` is an i.i.d. Rademacher sequence, `S` is a.e.-measurable, and the partial sums
`∑_{n < N} ε_n(ω) / p_n` converge to `S(ω)` for `μ`-almost every `ω`. -/
structure IsRademacherPrimeSeries {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ε : ℕ → Ω → ℝ) (S : Ω → ℝ) : Prop where
  rademacher : IsRademacherSeq μ ε
  aemeasurable : AEMeasurable S μ
  ae_tendsto : ∀ᵐ ω ∂μ,
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ε n ω / (nthPrime n : ℝ)) atTop (𝓝 (S ω))

/-! ## Two-valued ±1 laws and expectations -/

/-- A single biased coin law on `ℝ` supported on `{1, -1}` with weights `q` and `1 - q`. -/
noncomputable def signLaw (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal q • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - q) • Measure.dirac (-1 : ℝ)

lemma map_eq_signLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp1 : μ {ω | Z ω = 1} = ENNReal.ofReal q)
    (hpm1 : μ {ω | Z ω = -1} = ENNReal.ofReal (1 - q)) :
    μ.map Z = signLaw q := by
  have hdisj : Disjoint {ω | Z ω = (1 : ℝ)} {ω | Z ω = (-1 : ℝ)} := by
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    change Z ω = 1 at h1
    change Z ω = -1 at h2
    linarith
  have hm1 : MeasurableSet {ω | Z ω = (1 : ℝ)} := hZ (measurableSet_singleton 1)
  have hmm1 : MeasurableSet {ω | Z ω = (-1 : ℝ)} := hZ (measurableSet_singleton (-1))
  have hunion : μ ({ω | Z ω = (1 : ℝ)} ∪ {ω | Z ω = (-1 : ℝ)}) = 1 := by
    rw [measure_union hdisj hmm1, hp1, hpm1, ← ENNReal.ofReal_add hq0 (sub_nonneg.2 hq1)]
    ring_nf
    exact ENNReal.ofReal_one
  have hae : ∀ᵐ ω ∂μ, Z ω = 1 ∨ Z ω = -1 := by
    rw [ae_iff]
    have hcompl : {ω | ¬(Z ω = (1 : ℝ) ∨ Z ω = -1)} =
        ({ω | Z ω = (1 : ℝ)} ∪ {ω | Z ω = (-1 : ℝ)})ᶜ := by
      ext ω; simp [not_or]
    rw [hcompl, measure_compl (hm1.union hmm1) (measure_ne_top μ _), hunion, measure_univ,
      tsub_self]
  have hmap := (Measure.ae_eq_or_eq_iff_map_eq_dirac_add_dirac hZ.aemeasurable
    (by norm_num : (1 : ℝ) ≠ -1)).1 hae
  simpa [signLaw, Set.preimage, hp1, hpm1] using hmap

private lemma ennreal_ofReal_one_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

lemma integral_comp_of_map_eq_signLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z : Ω → ℝ} (hZ : Measurable Z) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmap : μ.map Z = signLaw q) {g : ℝ → E} (hg : Continuous g) :
    ∫ ω, g (Z ω) ∂μ = q • g 1 + (1 - q) • g (-1) := by
  have hint_d1 : Integrable g (ENNReal.ofReal q • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_dm1 : Integrable g (ENNReal.ofReal (1 - q) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_sum : Integrable g (signLaw q) := hint_d1.add_measure hint_dm1
  have haes : AEStronglyMeasurable g (μ.map Z) := hg.aestronglyMeasurable
  rw [← integral_map hZ.aemeasurable haes, hmap, signLaw,
    integral_add_measure hint_d1 hint_dm1,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]

lemma IsRademacherSeq.map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (n : ℕ) :
    μ.map (ε n) = signLaw (1 / 2) := by
  have := h.isProb
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := ennreal_ofReal_one_half.symm
  have hhalf' : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 - (1 / 2 : ℝ)) := by
    norm_num [ennreal_ofReal_one_half]
  exact map_eq_signLaw (h.measurable n) (by norm_num) (by norm_num)
    ((h.prob_one n).trans hhalf) ((h.prob_neg_one n).trans hhalf')

lemma IsRademacherSeq.ae_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (n : ℕ) :
    ∀ᵐ ω ∂μ, ε n ω = 1 ∨ ε n ω = -1 := by
  have := h.isProb
  refine (Measure.ae_eq_or_eq_iff_map_eq_dirac_add_dirac (h.measurable n).aemeasurable
    (by norm_num : (1 : ℝ) ≠ -1)).2 ?_
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := ennreal_ofReal_one_half.symm
  have h1m : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ≥0∞) := by
    norm_num [ennreal_ofReal_one_half]
  rw [h.map_eq n, signLaw, h1m, ← hhalf]
  simp [Set.preimage, h.prob_one n, h.prob_neg_one n]

lemma IsRademacherSeq.ae_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (n : ℕ) :
    ∀ᵐ ω ∂μ, |ε n ω| ≤ 1 := by
  filter_upwards [h.ae_eq_one_or_neg_one n] with ω hω
  rcases hω with h1 | h2 <;> simp [*]

lemma IsRademacherSeq.integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (n : ℕ) (a : ℝ) :
    ∫ ω, a * ε n ω ∂μ = 0 := by
  have := h.isProb
  have := integral_comp_of_map_eq_signLaw (h.measurable n) (q := 1 / 2)
    (by norm_num) (by norm_num) (h.map_eq n) (g := fun x : ℝ => a * x) (by fun_prop)
  simpa [smul_eq_mul] using this.trans (by ring)

lemma IsRademacherSeq.charFun_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (n : ℕ) (a t : ℝ) :
    charFun (μ.map (fun ω => a * ε n ω)) t = ((Real.cos (a * t) : ℝ) : ℂ) := by
  have := h.isProb
  have hexp_cont : Continuous (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
  rw [charFun_apply_real, integral_map ((h.measurable n).const_mul a).aemeasurable
    hexp_cont.aestronglyMeasurable]
  have hval := integral_comp_of_map_eq_signLaw (h.measurable n) (q := 1 / 2)
    (by norm_num) (by norm_num) (h.map_eq n)
    (g := fun x : ℝ => cexp ((t : ℂ) * ((a * x : ℝ) : ℂ) * I)) (by fun_prop)
  have h12 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hval, h12, Complex.real_smul, Complex.real_smul, Complex.ofReal_cos, Complex.cos]
  have h1 : (t : ℂ) * ((a * 1 : ℝ) : ℂ) * I = ((a * t : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : (t : ℂ) * ((a * -1 : ℝ) : ℂ) * I = -((a * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, h2]
  have hhalf_cast : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; ring
  rw [hhalf_cast]
  ring

/-! ## Canonical infinite product of (fair or biased) coins -/

/-- Probability measure on `Bool` assigning probability `q` to `true` and `1 - q` to `false`. -/
noncomputable def coinMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

lemma isProbabilityMeasure_coinMeasure {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coinMeasure q) := by
  constructor
  simp only [coinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.2 hq.2)]
  ring_nf
  exact ENNReal.ofReal_one

/-- Infinite product measure on `ℕ → Bool` with independent coordinates of bias `q n`. -/
noncomputable def coinProductMeasure (q : ℕ → ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun n => coinMeasure (q n))

lemma isProbabilityMeasure_coinProductMeasure {q : ℕ → ℝ}
    (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coinProductMeasure q) := by
  have : ∀ n, IsProbabilityMeasure (coinMeasure (q n)) :=
    fun n => isProbabilityMeasure_coinMeasure (hq n)
  unfold coinProductMeasure
  infer_instance

/-- The `n`-th ±1 coordinate sign on `ℕ → Bool`. -/
def coinSign (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω n then 1 else -1

lemma measurable_coinSign (n : ℕ) : Measurable (coinSign n) := by
  have : coinSign n = (fun b : Bool => if b then (1 : ℝ) else -1) ∘ Function.eval n := rfl
  rw [this]
  exact (measurable_of_finite _).comp (measurable_pi_apply n)

lemma iIndepFun_coinSign {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1) :
    iIndepFun coinSign (coinProductMeasure q) := by
  have : ∀ n, IsProbabilityMeasure (coinMeasure (q n)) :=
    fun n => isProbabilityMeasure_coinMeasure (hq n)
  exact iIndepFun_infinitePi (P := fun n => coinMeasure (q n))
    (X := fun _ (b : Bool) => if b then (1 : ℝ) else -1)
    (fun _ => measurable_of_finite _)

lemma coinProductMeasure_coinSign_one {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coinProductMeasure q {ω | coinSign n ω = 1} = ENNReal.ofReal (q n) := by
  have : ∀ k, IsProbabilityMeasure (coinMeasure (q k)) :=
    fun k => isProbabilityMeasure_coinMeasure (hq k)
  have hset : {ω : ℕ → Bool | coinSign n ω = 1} = (fun ω : ℕ → Bool => ω n) ⁻¹' {true} := by
    ext ω
    cases hω : ω n <;> norm_num [coinSign, hω]
  rw [hset, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
    coinProductMeasure, Measure.infinitePi_map_eval]
  simp [coinMeasure]

lemma coinProductMeasure_coinSign_neg_one {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    coinProductMeasure q {ω | coinSign n ω = -1} = ENNReal.ofReal (1 - q n) := by
  have : ∀ k, IsProbabilityMeasure (coinMeasure (q k)) :=
    fun k => isProbabilityMeasure_coinMeasure (hq k)
  have hset : {ω : ℕ → Bool | coinSign n ω = -1} = (fun ω : ℕ → Bool => ω n) ⁻¹' {false} := by
    ext ω
    cases hω : ω n <;> norm_num [coinSign, hω]
  rw [hset, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton false),
    coinProductMeasure, Measure.infinitePi_map_eval]
  simp [coinMeasure]

/-- Canonical fair Rademacher product measure (`q_n = 1 / 2`). -/
noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  coinProductMeasure (fun _ => (1 / 2 : ℝ))

instance : IsProbabilityMeasure rademacherMeasure :=
  isProbabilityMeasure_coinProductMeasure (fun _ => ⟨by norm_num, by norm_num⟩)

lemma isRademacherSeq_coinSign : IsRademacherSeq rademacherMeasure coinSign where
  isProb := inferInstance
  measurable := measurable_coinSign
  indep := iIndepFun_coinSign (fun _ => ⟨by norm_num, by norm_num⟩)
  prob_one n := by
    rw [rademacherMeasure, coinProductMeasure_coinSign_one (fun _ => ⟨by norm_num, by norm_num⟩)]
    exact ennreal_ofReal_one_half
  prob_neg_one n := by
    rw [rademacherMeasure, coinProductMeasure_coinSign_neg_one (fun _ => ⟨by norm_num, by norm_num⟩)]
    norm_num [ennreal_ofReal_one_half]

/-! ## Almost-sure convergence of independent bounded mean-zero series -/

/-- Pointwise limit selector for partial sums `∑_{n < N} X_n(ω)`. -/
noncomputable def seriesLimit {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  if h : ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 L) then
    Classical.choose h
  else
    0

lemma seriesLimit_tendsto_of_exists {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (h : ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 (seriesLimit X ω)) := by
  dsimp only [seriesLimit]
  split_ifs
  exact Classical.choose_spec h

/-- Summability of the dyadic Hoeffding tail bound `2^(m+2) * exp(-c * (9/8)^m)` for `c > 0`. -/
private lemma summable_dyadic_hoeffding {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => (2 : ℝ) ^ (m + 2) * Real.exp (-c * (9 / 8 : ℝ) ^ m)) := by
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) ^ 1) / (9 / 8 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 9 / 8)
  have hsmall : ∀ᶠ m : ℕ in atTop, (m : ℝ) / (9 / 8 : ℝ) ^ m ≤ c / (2 * Real.log 4) := by
    have hpos : 0 < c / (2 * Real.log 4) :=
      div_pos hc (mul_pos zero_lt_two (Real.log_pos (by norm_num)))
    simpa using hlim.eventually (ge_mem_nhds hpos)
  have hpow : ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (m + 2) * Real.exp (-c * (9 / 8 : ℝ) ^ m) ≤ 4 * (1 / 2 : ℝ) ^ m := by
    filter_upwards [hsmall] with m hm
    have h98_pos : (0 : ℝ) < (9 / 8 : ℝ) ^ m := by positivity
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hmul : (m : ℝ) * (2 * Real.log 4) ≤ c * (9 / 8 : ℝ) ^ m := by
      have h1 : (m : ℝ) ≤ (c / (2 * Real.log 4)) * (9 / 8 : ℝ) ^ m :=
        (div_le_iff₀ h98_pos).1 hm
      calc
        (m : ℝ) * (2 * Real.log 4)
          ≤ ((c / (2 * Real.log 4)) * (9 / 8 : ℝ) ^ m) * (2 * Real.log 4) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c * (9 / 8 : ℝ) ^ m := by field_simp [hlog4_pos.ne']
    have hexp_bound : Real.exp (-c * (9 / 8 : ℝ) ^ m) ≤ (1 / 4 : ℝ) ^ m := by
      have h4 : (1 / 4 : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log 4) := by
        rw [show -(m : ℝ) * Real.log 4 = -((m : ℝ) * Real.log 4) by ring,
          Real.exp_neg, ← Real.log_pow,
          Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 4) m),
          one_div, inv_pow]
      rw [h4, Real.exp_le_exp]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [mul_nonneg hm_nonneg hlog4_pos.le]
    calc
      (2 : ℝ) ^ (m + 2) * Real.exp (-c * (9 / 8 : ℝ) ^ m)
        ≤ (2 : ℝ) ^ (m + 2) * (1 / 4 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = 4 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ m := by
          rw [pow_add, mul_comm ((2 : ℝ) ^ m), mul_assoc, ← mul_pow]
          norm_num
      _ = 4 * (1 / 2 : ℝ) ^ m := by norm_num
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hpow
  have hgeom : Summable (fun m : ℕ => 4 * (1 / 2 : ℝ) ^ (m + M)) :=
    (summable_nat_add_iff M).2
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4)
  rw [← summable_nat_add_iff M]
  exact Summable.of_nonneg_of_le (fun m => by positivity)
    (fun m => hM (m + M) (Nat.le_add_left M m)) hgeom

/-- Deterministic Cauchy lemma: if dyadic excursions `|S_k - S_{2^m}| < (3/4)^m` hold for all
large `m` and all `k ∈ [2^m, 2^(m+1)]`, then `(S_N)_{N ≥ 0}` converges. -/
private lemma exists_tendsto_of_dyadic_excursions {s : ℕ → ℝ} {M₀ : ℕ}
    (h : ∀ m ≥ M₀, ∀ k ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
      |∑ n ∈ Finset.Ico (2 ^ m) k, s n| < (3 / 4 : ℝ) ^ m) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, s n) atTop (𝓝 L) := by
  let S : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, s n
  have hsub : ∀ a b : ℕ, a ≤ b → ∑ n ∈ Finset.Ico a b, s n = S b - S a := by
    intro a b hab
    dsimp [S]
    exact Finset.sum_Ico_eq_sub _ hab
  have hstep : ∀ m ≥ M₀, |S (2 ^ (m + 1)) - S (2 ^ m)| ≤ (3 / 4 : ℝ) ^ m := by
    intro m hm
    have hmem : 2 ^ (m + 1) ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)) :=
      Finset.mem_Icc.2 ⟨Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m), le_rfl⟩
    rw [← hsub _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))]
    exact (h m hm _ hmem).le
  have hchain : ∀ m₁ ≥ M₀, ∀ d : ℕ,
      |S (2 ^ (m₁ + d)) - S (2 ^ m₁)| ≤ 4 * (3 / 4 : ℝ) ^ m₁ - 4 * (3 / 4 : ℝ) ^ (m₁ + d) := by
    intro m₁ hm₁ d
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : |S (2 ^ (m₁ + d + 1)) - S (2 ^ m₁)| ≤
          |S (2 ^ (m₁ + d)) - S (2 ^ m₁)| + |S (2 ^ (m₁ + d + 1)) - S (2 ^ (m₁ + d))| := by
        have : S (2 ^ (m₁ + d + 1)) - S (2 ^ m₁) =
            (S (2 ^ (m₁ + d)) - S (2 ^ m₁)) + (S (2 ^ (m₁ + d + 1)) - S (2 ^ (m₁ + d))) := by ring
        rw [this]
        exact abs_add_le _ _
      have hs1 := hstep (m₁ + d) (by omega)
      calc
        |S (2 ^ (m₁ + (d + 1))) - S (2 ^ m₁)|
          = |S (2 ^ (m₁ + d + 1)) - S (2 ^ m₁)| := by ring_nf
        _ ≤ |S (2 ^ (m₁ + d)) - S (2 ^ m₁)| + |S (2 ^ (m₁ + d + 1)) - S (2 ^ (m₁ + d))| := htri
        _ ≤ (4 * (3 / 4 : ℝ) ^ m₁ - 4 * (3 / 4 : ℝ) ^ (m₁ + d)) + (3 / 4 : ℝ) ^ (m₁ + d) :=
            add_le_add ih hs1
        _ = 4 * (3 / 4 : ℝ) ^ m₁ - 4 * (3 / 4 : ℝ) ^ (m₁ + (d + 1)) := by
            rw [show m₁ + (d + 1) = (m₁ + d) + 1 by omega, pow_succ]
            ring
  have htail : ∀ M₁ ≥ M₀, ∀ N ≥ 2 ^ M₁, |S N - S (2 ^ M₁)| ≤ 5 * (3 / 4 : ℝ) ^ M₁ := by
    intro M₁ hM₁ N hN
    have hN_ne : N ≠ 0 := by
      have : 1 ≤ 2 ^ M₁ := Nat.one_le_two_pow
      omega
    set m := Nat.log 2 N
    have hm_lo : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_ne
    have hm_hi : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have hM₁_le_m : M₁ ≤ m := by
      have : 2 ^ M₁ < 2 ^ (m + 1) := lt_of_le_of_lt hN hm_hi
      have hlt : M₁ < m + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).1 this
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hM₁_le_m
    rw [hd] at hm_lo hm_hi
    have hmem : N ∈ Finset.Icc (2 ^ (M₁ + d)) (2 ^ (M₁ + d + 1)) :=
      Finset.mem_Icc.2 ⟨hm_lo, hm_hi.le⟩
    have hex : |S N - S (2 ^ (M₁ + d))| ≤ (3 / 4 : ℝ) ^ (M₁ + d) := by
      rw [← hsub _ _ hm_lo]
      exact (h (M₁ + d) (by omega) N hmem).le
    have hch := hchain M₁ hM₁ d
    have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (M₁ + d) := by positivity
    calc
      |S N - S (2 ^ M₁)|
        = |(S N - S (2 ^ (M₁ + d))) + (S (2 ^ (M₁ + d)) - S (2 ^ M₁))| := by ring_nf
      _ ≤ |S N - S (2 ^ (M₁ + d))| + |S (2 ^ (M₁ + d)) - S (2 ^ M₁)| := abs_add_le _ _
      _ ≤ (3 / 4 : ℝ) ^ (M₁ + d) + (4 * (3 / 4 : ℝ) ^ M₁ - 4 * (3 / 4 : ℝ) ^ (M₁ + d)) :=
          add_le_add hex hch
      _ ≤ 5 * (3 / 4 : ℝ) ^ M₁ := by
          have hpow_le : (3 / 4 : ℝ) ^ (M₁ + d) ≤ (3 / 4 : ℝ) ^ M₁ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right M₁ d)
          linarith
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  have hpow0 : Tendsto (fun m : ℕ => 10 * (3 / 4 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)).const_mul 10
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 (hpow0.eventually (gt_mem_nhds hε))
  set M₁ := max M₀ M₂
  refine ⟨2 ^ M₁, fun N₁ hN₁ N₂ hN₂ => ?_⟩
  have h1 := htail M₁ (le_max_left _ _) N₁ hN₁
  have h2 := htail M₁ (le_max_left _ _) N₂ hN₂
  have h3 : 10 * (3 / 4 : ℝ) ^ M₁ < ε := hM₂ M₁ (le_max_right _ _)
  rw [Real.dist_eq]
  calc
    |S N₁ - S N₂| = |(S N₁ - S (2 ^ M₁)) - (S N₂ - S (2 ^ M₁))| := by ring_nf
    _ ≤ |S N₁ - S (2 ^ M₁)| + |S N₂ - S (2 ^ M₁)| := abs_sub _ _
    _ ≤ 5 * (3 / 4 : ℝ) ^ M₁ + 5 * (3 / 4 : ℝ) ^ M₁ := add_le_add h1 h2
    _ = 10 * (3 / 4 : ℝ) ^ M₁ := by ring
    _ < ε := h3

/-- **Khintchine–Kolmogorov Convergence Lemma (Sub-Gaussian / Bounded Case)**:
If `Y : ℕ → Ω → ℝ` are mutually independent mean-zero random variables on a probability space
`(Ω, μ)` satisfying `|Y_n| ≤ C / (n + 1)` almost surely (`C > 0`), then the partial sums
`∑_{n < N} Y_n(ω)` converge almost surely to `seriesLimit Y ω`. -/
theorem ae_tendsto_seriesLimit_of_indep_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hC : 0 < C) (hmeas : ∀ n, Measurable (Y n)) (hindep : iIndepFun Y μ)
    (hmean : ∀ n, ∫ ω, Y n ω ∂μ = 0)
    (hbdd : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ C / ((n : ℝ) + 1)) :
    (∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Y n ω) atTop
      (𝓝 (seriesLimit Y ω))) ∧
    AEMeasurable (seriesLimit Y) μ := by
  let c : ℕ → ℝ≥0 := fun n => ⟨(C / ((n : ℝ) + 1)) ^ 2, sq_nonneg _⟩
  have hsubG : ∀ n, HasSubgaussianMGF (Y n) (c n) μ := by
    intro n
    set b : ℝ := C / ((n : ℝ) + 1)
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hIcc : ∀ᵐ ω ∂μ, Y n ω ∈ Set.Icc (-b) b := by
      filter_upwards [hbdd n] with ω hω
      exact abs_le.1 hω
    have hparam : (‖b - -b‖₊ / 2) ^ 2 = c n := by
      ext
      push_cast
      rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul,
        abs_of_pos (mul_pos zero_lt_two hb_pos)]
      change (2 * b / 2) ^ 2 = (C / ((n : ℝ) + 1)) ^ 2
      dsimp [b]
      ring
    rw [← hparam]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas n).aemeasurable hIcc (hmean n)
  let E : ℕ → Set Ω := fun m =>
    ⋃ k ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
      {ω | (3 / 4 : ℝ) ^ m ≤ |∑ n ∈ Finset.Ico (2 ^ m) k, Y n ω|}
  have hE_prob : ∀ m : ℕ,
      μ (E m) ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 2) *
        Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
    intro m
    set εm : ℝ := (3 / 4 : ℝ) ^ m
    have hεm_pos : 0 < εm := by dsimp [εm]; positivity
    have hk_bound : ∀ k ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
        μ {ω | εm ≤ |∑ n ∈ Finset.Ico (2 ^ m) k, Y n ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.1 with rfl | hlt
      · have hempty : {ω : Ω | εm ≤ |∑ n ∈ Finset.Ico (2 ^ m) (2 ^ m), Y n ω|} = ∅ := by
          ext ω
          simp [not_le_of_gt hεm_pos]
        rw [hempty, measure_empty]
        simp
      · let s := Finset.Ico (2 ^ m) k
        have hsumG : HasSubgaussianMGF (fun ω => ∑ n ∈ s, Y n ω) (∑ n ∈ s, c n) μ :=
          HasSubgaussianMGF.sum_of_iIndepFun hindep (fun n _ => hsubG n)
        have hpos_tail : μ.real {ω | εm ≤ ∑ n ∈ s, Y n ω} ≤
            Real.exp (-εm ^ 2 / (2 * ↑(∑ n ∈ s, c n))) :=
          hsumG.measure_ge_le hεm_pos.le
        have hneg_tail : μ.real {ω | εm ≤ -∑ n ∈ s, Y n ω} ≤
            Real.exp (-εm ^ 2 / (2 * ↑(∑ n ∈ s, c n))) :=
          hsumG.neg.measure_ge_le hεm_pos.le
        have hcs_pos : 0 < (↑(∑ n ∈ s, c n) : ℝ) := by
          push_cast
          have hmem : 2 ^ m ∈ s := Finset.mem_Ico.2 ⟨le_rfl, hlt⟩
          have hc_pos : 0 < ((c (2 ^ m) : ℝ≥0) : ℝ) := by
            change 0 < (C / (((2 ^ m : ℕ) : ℝ) + 1)) ^ 2
            positivity
          exact lt_of_lt_of_le hc_pos
            (Finset.single_le_sum (fun n _ => (c n).coe_nonneg) hmem)
        have hvar_le : (↑(∑ n ∈ s, c n) : ℝ) ≤ C ^ 2 * (1 / 2 : ℝ) ^ m := by
          push_cast
          have hterm : ∀ n ∈ s, ((c n : ℝ≥0) : ℝ) ≤ C ^ 2 * (1 / 4 : ℝ) ^ m := by
            intro n hn
            have hn_ge : (2 : ℝ) ^ m ≤ (n : ℝ) + 1 := by
              have : 2 ^ m ≤ n := (Finset.mem_Ico.1 hn).1
              have hcast : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
              rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
              linarith
            change (C / ((n : ℝ) + 1)) ^ 2 ≤ C ^ 2 * (1 / 4 : ℝ) ^ m
            rw [div_pow, div_eq_mul_inv]
            have hpow4 : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have hinv : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ ((4 : ℝ) ^ m)⁻¹ := by
              rw [← hpow4]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hn_ge 2)
            calc
              C ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ ≤ C ^ 2 * ((4 : ℝ) ^ m)⁻¹ :=
                mul_le_mul_of_nonneg_left hinv (sq_nonneg C)
              _ = C ^ 2 * (1 / 4 : ℝ) ^ m := by rw [one_div, inv_pow]
          calc
            ∑ n ∈ s, ((c n : ℝ≥0) : ℝ)
              ≤ ∑ _n ∈ s, C ^ 2 * (1 / 4 : ℝ) ^ m := Finset.sum_le_sum hterm
            _ = (s.card : ℝ) * (C ^ 2 * (1 / 4 : ℝ) ^ m) := by simp
            _ ≤ (2 : ℝ) ^ m * (C ^ 2 * (1 / 4 : ℝ) ^ m) := by
                gcongr
                have hcard : s.card ≤ 2 ^ m := by
                  dsimp [s]
                  rw [Nat.card_Ico]
                  have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
                  omega
                exact_mod_cast hcard
            _ = C ^ 2 * (1 / 2 : ℝ) ^ m := by
                rw [← mul_assoc, mul_comm ((2 : ℝ) ^ m), mul_assoc, ← mul_pow]
                norm_num
        have hexp_le : Real.exp (-εm ^ 2 / (2 * ↑(∑ n ∈ s, c n))) ≤
            Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m) := by
          rw [Real.exp_le_exp]
          have h1 : εm ^ 2 / (2 * (C ^ 2 * (1 / 2 : ℝ) ^ m)) ≤
              εm ^ 2 / (2 * ↑(∑ n ∈ s, c n)) :=
            div_le_div_of_nonneg_left (sq_nonneg εm) (mul_pos zero_lt_two hcs_pos)
              (mul_le_mul_of_nonneg_left hvar_le zero_le_two)
          have h2 : εm ^ 2 / (2 * (C ^ 2 * (1 / 2 : ℝ) ^ m)) =
              (1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m := by
            dsimp [εm]
            rw [← pow_mul, mul_comm m 2, pow_mul]
            have h34 : ((3 / 4 : ℝ) ^ 2) = 9 / 16 := by norm_num
            rw [h34]
            have h98 : (9 / 16 : ℝ) ^ m / (1 / 2 : ℝ) ^ m = (9 / 8 : ℝ) ^ m := by
              rw [← div_pow]; norm_num
            calc
              (9 / 16 : ℝ) ^ m / (2 * (C ^ 2 * (1 / 2 : ℝ) ^ m))
                = (1 / (2 * C ^ 2)) * ((9 / 16 : ℝ) ^ m / (1 / 2 : ℝ) ^ m) := by ring
              _ = (1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m := by rw [h98]
          rw [neg_div, neg_mul]
          linarith
        have hset_sub : {ω | εm ≤ |∑ n ∈ s, Y n ω|} ⊆
            {ω | εm ≤ ∑ n ∈ s, Y n ω} ∪ {ω | εm ≤ -∑ n ∈ s, Y n ω} := by
          intro ω hω
          change εm ≤ |∑ n ∈ s, Y n ω| at hω
          exact le_abs.1 hω
        calc
          μ {ω | εm ≤ |∑ n ∈ s, Y n ω|}
            ≤ μ ({ω | εm ≤ ∑ n ∈ s, Y n ω} ∪ {ω | εm ≤ -∑ n ∈ s, Y n ω}) :=
              measure_mono hset_sub
          _ ≤ μ {ω | εm ≤ ∑ n ∈ s, Y n ω} + μ {ω | εm ≤ -∑ n ∈ s, Y n ω} :=
              measure_union_le _ _
          _ = ENNReal.ofReal (μ.real {ω | εm ≤ ∑ n ∈ s, Y n ω}) +
              ENNReal.ofReal (μ.real {ω | εm ≤ -∑ n ∈ s, Y n ω}) := by
              rw [ofReal_measureReal, ofReal_measureReal]
          _ ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) +
              ENNReal.ofReal (Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
              gcongr
              · exact hpos_tail.trans hexp_le
              · exact hneg_tail.trans hexp_le
          _ = ENNReal.ofReal (2 * Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
    calc
      μ (E m) ≤ ∑ k ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
          μ {ω | εm ≤ |∑ n ∈ Finset.Ico (2 ^ m) k, Y n ω|} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
          ENNReal.ofReal (2 * Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) :=
          Finset.sum_le_sum hk_bound
      _ = ((Finset.Icc (2 ^ m) (2 ^ (m + 1))).card : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
          ENNReal.ofReal (2 * Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
          gcongr
          have hcard : (Finset.Icc (2 ^ m) (2 ^ (m + 1))).card ≤ 2 ^ (m + 1) := by
            rw [Nat.card_Icc]
            have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
            omega
          calc
            ((Finset.Icc (2 ^ m) (2 ^ (m + 1))).card : ℝ≥0∞)
              ≤ ((2 ^ (m + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
            _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) := by
                rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 2) *
          Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
          ring
  have hsumm_real : Summable (fun m : ℕ =>
      (2 : ℝ) ^ (m + 2) * Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) :=
    summable_dyadic_hoeffding (by positivity : 0 < 1 / (2 * C ^ 2))
  have htsum_lt : (∑' m : ℕ, μ (E m)) < ⊤ := by
    calc
      (∑' m : ℕ, μ (E m))
        ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (m + 2) *
            Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) :=
          tsum_le_tsum hE_prob
      _ = ENNReal.ofReal (∑' m : ℕ, (2 : ℝ) ^ (m + 2) *
            Real.exp (-(1 / (2 * C ^ 2)) * (9 / 8 : ℝ) ^ m)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm_real]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_conv : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Y n ω) atTop (𝓝 (seriesLimit Y ω)) := by
    filter_upwards [ae_eventually_notMem htsum_lt.ne] with ω hω
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hω
    refine seriesLimit_tendsto_of_exists (exists_tendsto_of_dyadic_excursions (M₀ := M₀) ?_)
    intro m hm k hk
    have hnot : ω ∉ E m := hM₀ m hm
    dsimp [E] at hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    exact not_le.1 (hnot k hk)
  have haemeas : AEMeasurable (seriesLimit Y) μ :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun N => (Finset.measurable_fun_sum (Finset.range N) fun n _ => hmeas n).aemeasurable)
      hae_conv
  exact ⟨hae_conv, haemeas⟩

/-! ## Subseries of the Rademacher prime series, independence, and continuous densities -/

/-- Filtered `n`-th term of a Rademacher prime subseries for a predicate `P : ℕ → Prop`. -/
noncomputable def subseriesTerm {Ω : Type*} (ε : ℕ → Ω → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (n : ℕ) (ω : Ω) : ℝ :=
  if P n then ε n ω / (nthPrime n : ℝ) else 0

/-- Almost-sure limit of a Rademacher prime subseries `∑_{n : P n} ε_n / p_n`. -/
noncomputable def subseriesSum {Ω : Type*} (ε : ℕ → Ω → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    Ω → ℝ :=
  seriesLimit (subseriesTerm ε P)

lemma IsRademacherSeq.subseries_converges {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (P : ℕ → Prop) [DecidablePred P] :
    (∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, subseriesTerm ε P n ω) atTop
      (𝓝 (subseriesSum ε P ω))) ∧
    AEMeasurable (subseriesSum ε P) μ := by
  have := h.isProb
  let g : ℕ → ℝ → ℝ := fun n x => if P n then x / (nthPrime n : ℝ) else 0
  have hterm_eq : subseriesTerm ε P = fun n => g n ∘ ε n := by
    ext n ω; rfl
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n; dsimp [g]; split_ifs <;> fun_prop
  have hY_meas : ∀ n, Measurable (subseriesTerm ε P n) := by
    intro n; rw [hterm_eq]; exact (hg_meas n).comp (h.measurable n)
  have hY_indep : iIndepFun (subseriesTerm ε P) μ := by
    rw [hterm_eq]; exact h.indep.comp g hg_meas
  have hY_mean : ∀ n, ∫ ω, subseriesTerm ε P n ω ∂μ = 0 := by
    intro n
    dsimp [subseriesTerm]
    split_ifs with hP
    · simpa [div_eq_inv_mul] using h.integral_mul_eq_zero n ((nthPrime n : ℝ)⁻¹)
    · simp
  have hY_bdd : ∀ n, ∀ᵐ ω ∂μ, |subseriesTerm ε P n ω| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    filter_upwards [h.ae_abs_le_one n] with ω hω
    dsimp [subseriesTerm]
    split_ifs with hP
    · rw [abs_div, abs_of_pos (nthPrime_pos n)]
      have hpn : (n : ℝ) + 1 ≤ (nthPrime n : ℝ) := by
        have : n + 1 ≤ nthPrime n := le_trans (by omega) (add_two_le_nthPrime n)
        exact_mod_cast this
      exact div_le_div₀ zero_le_one hω (by positivity) hpn
    · rw [abs_zero]
      positivity
  exact ae_tendsto_seriesLimit_of_indep_bounded zero_lt_one hY_meas hY_indep hY_mean hY_bdd

/-- **Existence of the Rademacher prime series**: on `(ℕ → Bool, rademacherMeasure)`, the partial
sums `∑_{n < N} coinSign n ω / p_n` converge almost surely. -/
theorem isRademacherPrimeSeries_canonical :
    IsRademacherPrimeSeries rademacherMeasure coinSign
      (subseriesSum coinSign (fun _ => True)) := by
  obtain ⟨hae, hmeas⟩ := isRademacherSeq_coinSign.subseries_converges (fun _ => True)
  refine ⟨isRademacherSeq_coinSign, hmeas, ?_⟩
  filter_upwards [hae] with ω hω
  simpa [subseriesTerm] using hω

theorem exists_rademacherPrimeSeries :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ε : ℕ → Ω → ℝ) (S : Ω → ℝ),
      IsRademacherPrimeSeries μ ε S :=
  ⟨ℕ → Bool, inferInstance, rademacherMeasure, coinSign,
    subseriesSum coinSign (fun _ => True), isRademacherPrimeSeries_canonical⟩

lemma IsRademacherPrimeSeries.ae_eq_subseriesSum_true {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {S : Ω → ℝ} (hS : IsRademacherPrimeSeries μ ε S) :
    S =ᵐ[μ] subseriesSum ε (fun _ => True) := by
  obtain ⟨hae, _⟩ := hS.rademacher.subseries_converges (fun _ => True)
  filter_upwards [hS.ae_tendsto, hae] with ω h1 h2
  have h2' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ε n ω / (nthPrime n : ℝ)) atTop
      (𝓝 (subseriesSum ε (fun _ => True) ω)) := by
    simpa [subseriesTerm] using h2
  exact tendsto_nhds_unique h1 h2'

lemma IsRademacherPrimeSeries.ae_eq_add_subseries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {S : Ω → ℝ} (hS : IsRademacherPrimeSeries μ ε S)
    (P : ℕ → Prop) [DecidablePred P] :
    S =ᵐ[μ] fun ω => subseriesSum ε P ω + subseriesSum ε (fun n => ¬ P n) ω := by
  obtain ⟨haeP, _⟩ := hS.rademacher.subseries_converges P
  obtain ⟨haenP, _⟩ := hS.rademacher.subseries_converges (fun n => ¬ P n)
  filter_upwards [hS.ae_tendsto, haeP, haenP] with ω h1 h2 h3
  have hsum := h2.add h3
  have heq : (fun N : ℕ => (∑ n ∈ Finset.range N, subseriesTerm ε P n ω) +
      (∑ n ∈ Finset.range N, subseriesTerm ε (fun n => ¬ P n) n ω)) =
      fun N : ℕ => ∑ n ∈ Finset.range N, ε n ω / (nthPrime n : ℝ) := by
    ext N
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [subseriesTerm]
    by_cases hPn : P n <;> simp [hPn]
  rw [heq] at hsum
  exact tendsto_nhds_unique h1 hsum

/-- Characteristic function convergence for any Rademacher prime subseries `subseriesSum ε P`. -/
lemma IsRademacherSeq.tendsto_charFun_subseries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (P : ℕ → Prop) [DecidablePred P] (t : ℝ) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N,
        (if P n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1))
      atTop (𝓝 (charFun (μ.map (subseriesSum ε P)) t)) := by
  have := h.isProb
  obtain ⟨hae, hmeasS⟩ := h.subseries_converges P
  let g : ℕ → ℝ → ℝ := fun n x => if P n then x / (nthPrime n : ℝ) else 0
  have hg_meas : ∀ n, Measurable (g n) := by intro n; dsimp [g]; split_ifs <;> fun_prop
  have hY_meas : ∀ n, Measurable (subseriesTerm ε P n) :=
    fun n => (hg_meas n).comp (h.measurable n)
  have hY_indep : iIndepFun (subseriesTerm ε P) μ := h.indep.comp g hg_meas
  have hcharN : ∀ N : ℕ,
      charFun (μ.map (fun ω => ∑ n ∈ Finset.range N, subseriesTerm ε P n ω)) t =
      ∏ n ∈ Finset.range N,
        (if P n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1) := by
    intro N
    have hprod := congr_fun ((hY_indep.restrict (Finset.range N)).charFun_map_fun_finsetSum_eq_prod
      (fun n _ => (hY_meas n).aemeasurable)) t
    rw [hprod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun n _ => ?_
    by_cases hPn : P n
    · have hterm_eq : subseriesTerm ε P n = fun ω => (nthPrime n : ℝ)⁻¹ * ε n ω := by
        ext ω; simp [subseriesTerm, hPn, div_eq_inv_mul]
      simp only [hterm_eq, hPn, ↓reduceIte]
      rw [h.charFun_mul n (nthPrime n : ℝ)⁻¹ t, div_eq_inv_mul]
    · have hterm_eq : subseriesTerm ε P n = fun _ : Ω => (0 : ℝ) := by
        ext ω; simp [subseriesTerm, hPn]
      simp only [hterm_eq, hPn, ↓reduceIte]
      have hdir : μ.map (fun _ : Ω => (0 : ℝ)) = Measure.dirac 0 := by simp
      rw [hdir, charFun_dirac]
      simp
  simp_rw [← hcharN]
  have hcont : Continuous (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
  rw [charFun_apply_real, integral_map hmeasS hcont.aestronglyMeasurable]
  have hintN : ∀ N : ℕ,
      charFun (μ.map (fun ω => ∑ n ∈ Finset.range N, subseriesTerm ε P n ω)) t =
      ∫ ω, cexp ((t : ℂ) * ((∑ n ∈ Finset.range N, subseriesTerm ε P n ω : ℝ) : ℂ) * I) ∂μ := by
    intro N
    rw [charFun_apply_real, integral_map
      ((Finset.measurable_fun_sum _ fun n _ => hY_meas n).aemeasurable)
      hcont.aestronglyMeasurable]
  simp_rw [hintN]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro N
    have hsm : Measurable (fun ω => ∑ n ∈ Finset.range N, subseriesTerm ε P n ω) :=
      Finset.measurable_fun_sum _ fun n _ => hY_meas n
    exact (hcont.measurable.comp hsm).aestronglyMeasurable
  · intro N
    refine Eventually.of_forall fun ω => ?_
    have : (t : ℂ) * ((∑ n ∈ Finset.range N, subseriesTerm ε P n ω : ℝ) : ℂ) * I =
        ((t * ∑ n ∈ Finset.range N, subseriesTerm ε P n ω : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [hae] with ω hω
    exact (hcont.tendsto _).comp hω

/-- Independence of any two disjoint Rademacher prime subseries `subseriesSum ε P` and
`subseriesSum ε Q` (`∀ n, ¬(P n ∧ Q n)`), proved via joint characteristic functions in
`WithLp 2 (ℝ × ℝ)`. -/
lemma IsRademacherSeq.subseries_indepFun_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (hdisj : ∀ n, ¬(P n ∧ Q n)) :
    subseriesSum ε P ⟂ᵢ[μ] subseriesSum ε Q := by
  have := h.isProb
  obtain ⟨haeP, hmeasP⟩ := h.subseries_converges P
  obtain ⟨haeQ, hmeasQ⟩ := h.subseries_converges Q
  rw [indepFun_iff_charFun_prod hmeasP hmeasQ]
  intro t
  let Z : ℕ → Ω → WithLp 2 (ℝ × ℝ) := fun n ω =>
    toLp 2 (subseriesTerm ε P n ω, subseriesTerm ε Q n ω)
  let Φ : ℕ → ℝ → WithLp 2 (ℝ × ℝ) := fun n x =>
    toLp 2 (if P n then x / (nthPrime n : ℝ) else 0,
      if Q n then x / (nthPrime n : ℝ) else 0)
  have hZ_eq : Z = fun n => Φ n ∘ ε n := by ext n ω; rfl
  have hΦ_meas : ∀ n, Measurable (Φ n) := by
    intro n
    have h1 : Measurable (fun x : ℝ => if P n then x / (nthPrime n : ℝ) else 0) := by
      split_ifs <;> fun_prop
    have h2 : Measurable (fun x : ℝ => if Q n then x / (nthPrime n : ℝ) else 0) := by
      split_ifs <;> fun_prop
    exact (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp (h1.prodMk h2)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n => (hΦ_meas n).comp (h.measurable n)
  have hZ_indep : iIndepFun Z μ := by rw [hZ_eq]; exact h.indep.comp Φ hΦ_meas
  have hcont_exp : Continuous (fun v : WithLp 2 (ℝ × ℝ) => cexp ((⟪v, t⟫ : ℂ) * I)) := by
    fun_prop
  have hZ_char : ∀ n : ℕ, charFun (μ.map (Z n)) t =
      (if P n then ((Real.cos (t.ofLp.1 / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1) *
      (if Q n then ((Real.cos (t.ofLp.2 / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1) := by
    intro n
    rw [charFun_apply, integral_map (hZ_meas n).aemeasurable hcont_exp.aestronglyMeasurable]
    by_cases hPn : P n
    · have hQn : ¬ Q n := fun hq => hdisj n ⟨hPn, hq⟩
      simp only [hPn, hQn, ↓reduceIte, mul_one]
      have hinner : ∀ ω, ⟪Z n ω, t⟫ = ((nthPrime n : ℝ)⁻¹ * ε n ω) * t.ofLp.1 := by
        intro ω
        simp [Z, subseriesTerm, hPn, hQn]
        ring
      have hcont1 : Continuous (fun x : ℝ => cexp ((t.ofLp.1 : ℂ) * (x : ℂ) * I)) := by fun_prop
      have hrew : (∫ ω, cexp ((⟪Z n ω, t⟫ : ℂ) * I) ∂μ) =
          charFun (μ.map (fun ω => (nthPrime n : ℝ)⁻¹ * ε n ω)) t.ofLp.1 := by
        rw [charFun_apply_real, integral_map
          (((h.measurable n).const_mul (nthPrime n : ℝ)⁻¹).aemeasurable)
          hcont1.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [hinner ω]
        congr 1
        push_cast
        ring
      rw [hrew, h.charFun_mul n (nthPrime n : ℝ)⁻¹ t.ofLp.1, div_eq_inv_mul]
    · by_cases hQn : Q n
      · simp only [hPn, hQn, ↓reduceIte, one_mul]
        have hinner : ∀ ω, ⟪Z n ω, t⟫ = ((nthPrime n : ℝ)⁻¹ * ε n ω) * t.ofLp.2 := by
          intro ω
          simp [Z, subseriesTerm, hPn, hQn]
          ring
        have hcont2 : Continuous (fun x : ℝ => cexp ((t.ofLp.2 : ℂ) * (x : ℂ) * I)) := by fun_prop
        have hrew : (∫ ω, cexp ((⟪Z n ω, t⟫ : ℂ) * I) ∂μ) =
            charFun (μ.map (fun ω => (nthPrime n : ℝ)⁻¹ * ε n ω)) t.ofLp.2 := by
          rw [charFun_apply_real, integral_map
            (((h.measurable n).const_mul (nthPrime n : ℝ)⁻¹).aemeasurable)
            hcont2.aestronglyMeasurable]
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          dsimp only
          rw [hinner ω]
          congr 1
          push_cast
          ring
        rw [hrew, h.charFun_mul n (nthPrime n : ℝ)⁻¹ t.ofLp.2, div_eq_inv_mul]
      · simp only [hPn, hQn, ↓reduceIte, mul_one]
        have hinner : ∀ ω, ⟪Z n ω, t⟫ = 0 := by
          intro ω
          simp [Z, subseriesTerm, hPn, hQn]
        simp [hinner]
  have hcharZ_N : ∀ N : ℕ,
      charFun (μ.map (fun ω => ∑ n ∈ Finset.range N, Z n ω)) t =
      (∏ n ∈ Finset.range N,
        (if P n then ((Real.cos (t.ofLp.1 / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1)) *
      (∏ n ∈ Finset.range N,
        (if Q n then ((Real.cos (t.ofLp.2 / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1)) := by
    intro N
    have hprod := congr_fun ((hZ_indep.restrict (Finset.range N)).charFun_map_fun_finsetSum_eq_prod
      (fun n _ => (hZ_meas n).aemeasurable)) t
    rw [hprod, Finset.prod_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => hZ_char n
  -- RHS convergence as `N → ∞`
  have hrhs_lim : Tendsto (fun N : ℕ =>
      charFun (μ.map (fun ω => ∑ n ∈ Finset.range N, Z n ω)) t) atTop
      (𝓝 (charFun (μ.map (subseriesSum ε P)) t.ofLp.1 *
          charFun (μ.map (subseriesSum ε Q)) t.ofLp.2)) := by
    simp_rw [hcharZ_N]
    exact (h.tendsto_charFun_subseries P t.ofLp.1).mul
      (h.tendsto_charFun_subseries Q t.ofLp.2)
  -- LHS convergence as `N → ∞`
  have hsumZ_eq : ∀ N ω,
      ∑ n ∈ Finset.range N, Z n ω =
      toLp 2 (∑ n ∈ Finset.range N, subseriesTerm ε P n ω,
        ∑ n ∈ Finset.range N, subseriesTerm ε Q n ω) := by
    intro N ω
    induction N with
    | zero =>
        apply (WithLp.equiv 2 (ℝ × ℝ)).injective
        ext <;> simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
        rfl
  have hlhs_lim : Tendsto (fun N : ℕ =>
      charFun (μ.map (fun ω => ∑ n ∈ Finset.range N, Z n ω)) t) atTop
      (𝓝 (charFun (μ.map (fun ω =>
        toLp 2 (subseriesSum ε P ω, subseriesSum ε Q ω))) t)) := by
    have hm_lim : AEMeasurable (fun ω =>
        toLp 2 (subseriesSum ε P ω, subseriesSum ε Q ω)) μ :=
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp_aemeasurable (hmeasP.prodMk hmeasQ)
    rw [charFun_apply, integral_map hm_lim hcont_exp.aestronglyMeasurable]
    have hintN : ∀ N : ℕ,
        charFun (μ.map (fun ω => ∑ n ∈ Finset.range N, Z n ω)) t =
        ∫ ω, cexp ((⟪∑ n ∈ Finset.range N, Z n ω, t⟫ : ℂ) * I) ∂μ := by
      intro N
      rw [charFun_apply, integral_map
        ((Finset.measurable_fun_sum _ fun n _ => hZ_meas n).aemeasurable)
        hcont_exp.aestronglyMeasurable]
    simp_rw [hintN]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const 1) ?_ ?_
    · intro N
      have hsm : Measurable (fun ω => ∑ n ∈ Finset.range N, Z n ω) :=
        Finset.measurable_fun_sum _ fun n _ => hZ_meas n
      exact (hcont_exp.measurable.comp hsm).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun ω => ?_
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [haeP, haeQ] with ω h1 h2
      have hcont_toLp : Continuous (toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
        WithLp.prod_continuous_toLp 2 ℝ ℝ
      have hZω : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Z n ω) atTop
          (𝓝 (toLp 2 (subseriesSum ε P ω, subseriesSum ε Q ω))) := by
        simp_rw [hsumZ_eq]
        exact (hcont_toLp.tendsto _).comp (h1.prodMk_nhds h2)
      exact (hcont_exp.tendsto _).comp hZω
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- Independence of complementary Rademacher prime subseries `subseriesSum ε P` and
`subseriesSum ε (fun n => ¬ P n)`. -/
lemma IsRademacherSeq.subseries_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) (P : ℕ → Prop) [DecidablePred P] :
    subseriesSum ε P ⟂ᵢ[μ] subseriesSum ε (fun n => ¬ P n) :=
  h.subseries_indepFun_of_disjoint P (fun n => ¬ P n) (fun _ ⟨h1, h2⟩ => h2 h1)

/-- Cosine bound on `[1 / 3, 1]`: for `u : ℝ` with `1 / 3 ≤ |u| ∧ |u| ≤ 1`,
`|Real.cos u| ≤ Real.cos (1 / 3) < 1` and `0 < Real.cos (1 / 3)`. -/
lemma abs_cos_le_cos_one_third {u : ℝ} (hu1 : (1 / 3 : ℝ) ≤ |u|) (hu2 : |u| ≤ 1) :
    |Real.cos u| ≤ Real.cos (1 / 3) ∧ 0 < Real.cos (1 / 3) ∧ Real.cos (1 / 3) < 1 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h13_pos : 0 < Real.cos (1 / 3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h13_lt : Real.cos (1 / 3) < 1 := by
    calc Real.cos (1 / 3) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
    _ = 1 := Real.cos_zero
  have hu_pos : 0 ≤ Real.cos |u| :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hcos_abs : Real.cos |u| = Real.cos u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hle : Real.cos |u| ≤ Real.cos (1 / 3) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ hu1
  rw [← hcos_abs, abs_of_nonneg hu_pos]
  exact ⟨hle, h13_pos, h13_lt⟩

/-- Super-polynomial (and hence `L^1`) decay of the characteristic function of any `m`-divisible
Rademacher prime subseries `subseriesSum ε (fun n => m ∣ n)` (`m ≥ 1`). -/
theorem IsRademacherSeq.integrable_charFun_subseries_dvd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (charFun (μ.map (subseriesSum ε (fun n => m ∣ n)))) volume := by
  have := h.isProb
  obtain ⟨_, hmeasS⟩ := h.subseries_converges (fun n => m ∣ n)
  have : IsProbabilityMeasure (μ.map (subseriesSum ε (fun n => m ∣ n))) :=
    (Measure.isProbabilityMeasure_map_iff hmeasS).2 h.isProb
  obtain ⟨X₀, hX₀4, hprimes⟩ := eventually_primeCounting_three_mul_sub
  set γ : ℝ := Real.cos (1 / 3)
  obtain ⟨_, hγ_pos, hγ_lt1⟩ := abs_cos_le_cos_one_third (u := 1 / 3)
    (by rw [abs_of_pos (by norm_num)]) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt1
  set c_m : ℝ := (-Real.log γ) / (2 * (m : ℝ))
  have hcm_pos : 0 < c_m := by
    dsimp [c_m]
    exact div_pos (neg_pos.2 hlogγ_neg) (by exact_mod_cast (by omega : 0 < 2 * m))
  -- For sufficiently large `u`, `(log u)^2 / u ≤ c_m / 3`, so `c_m * u / log u ≥ 3 * log u`
  have hlim_log : Tendsto (fun u : ℝ => Real.log u ^ 2 / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1
    (hlim_log.eventually (ge_mem_nhds (by positivity : 0 < c_m / 3)))
  set T := max (max X₀ T₁) 4
  have hT4 : (4 : ℝ) ≤ T := le_max_right _ _
  -- Pointwise bound: `‖charFun μ t‖ ≤ C_dom * (1 + t^2)⁻¹` for all `t : ℝ`
  set C_dom : ℝ := max (1 + T ^ 2) (2 / γ)
  have hCdom_pos : 0 < C_dom := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine (integrable_inv_one_add_sq.const_mul C_dom).mono'
    (continuous_charFun_real _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases htT : |t| ≤ T
  · have hnorm1 : ‖charFun (μ.map (subseriesSum ε (fun n => m ∣ n))) t‖ ≤ 1 :=
      norm_charFun_le_one t
    have htsq : 1 + t ^ 2 ≤ 1 + T ^ 2 := by
      rw [← sq_abs t]
      gcongr
    have h1 : (1 : ℝ) ≤ (1 + T ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      linarith
    calc
      ‖charFun (μ.map (subseriesSum ε (fun n => m ∣ n))) t‖ ≤ 1 := hnorm1
      _ ≤ (1 + T ^ 2) * (1 + t ^ 2)⁻¹ := h1
      _ ≤ C_dom * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have ht_gt : T < |t| := not_le.1 htT
    have ht_pos : 0 < |t| := lt_of_lt_of_le (by positivity) ht_gt.le
    have hlogt_pos : 0 < Real.log |t| :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) (hT4.trans ht_gt.le))
    obtain ⟨hcount_diff, hcount_mono⟩ :=
      hprimes |t| (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_gt.le)
    let I := (Finset.Ico (Nat.primeCounting ⌊|t|⌋₊) (Nat.primeCounting ⌊3 * |t|⌋₊)).filter
      (fun n => m ∣ n)
    have hI_card : ((Nat.primeCounting ⌊3 * |t|⌋₊ : ℝ) - (Nat.primeCounting ⌊|t|⌋₊ : ℝ)) /
        (m : ℝ) - 1 ≤ (I.card : ℝ) :=
      card_filter_dvd_Ico_ge _ _ m (by omega) hcount_mono
    have hI_card' : ((1 / 2 : ℝ) * |t| / Real.log |t|) / (m : ℝ) - 1 ≤ (I.card : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact le_trans (sub_le_sub_right (div_le_div_of_nonneg_right hcount_diff hm_pos.le) 1)
        hI_card
    -- Bound finite product norms for `N ≥ π ⌊3 * |t|⌋₊`
    have hprod_le : ∀ N ≥ Nat.primeCounting ⌊3 * |t|⌋₊,
        ‖∏ n ∈ Finset.range N,
          (if m ∣ n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1)‖ ≤
        γ ^ I.card := by
      intro N hN
      rw [Complex.norm_prod]
      have hsub : I ⊆ Finset.range N := by
        intro n hn
        have hn_lt : n < Nat.primeCounting ⌊3 * |t|⌋₊ :=
          (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).2
        exact Finset.mem_range.2 (lt_of_lt_of_le hn_lt hN)
      have hfac_nonneg : ∀ n, 0 ≤ ‖if m ∣ n then
          ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖ := fun _ => norm_nonneg _
      have hfac_le1 : ∀ n ∈ Finset.range N \ I,
          ‖if m ∣ n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖ ≤ 1 := by
        intro n _
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        · simp
      have hfac_I : ∀ n ∈ I,
          ‖if m ∣ n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖ ≤ γ := by
        intro n hn
        obtain ⟨hn_Ico, hn_dvd⟩ := Finset.mem_filter.1 hn
        simp only [hn_dvd, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨hp_lo, hp_hi⟩ := nthPrime_mem_Ioc_of_mem_Ico ht_pos.le hn_Ico
        have hp_pos := nthPrime_pos n
        have habs_arg : |t / (nthPrime n : ℝ)| = |t| / (nthPrime n : ℝ) := by
          rw [abs_div, abs_of_pos hp_pos]
        have harg_lo : (1 / 3 : ℝ) ≤ |t / (nthPrime n : ℝ)| := by
          rw [habs_arg, le_div_iff₀ hp_pos]
          linarith
        have harg_hi : |t / (nthPrime n : ℝ)| ≤ 1 := by
          rw [habs_arg, div_le_one hp_pos]
          exact hp_lo.le
        exact (abs_cos_le_cos_one_third harg_lo harg_hi).1
      rw [← Finset.prod_sdiff hsub]
      calc
        (∏ n ∈ Finset.range N \ I,
            ‖if m ∣ n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖) *
          (∏ n ∈ I,
            ‖if m ∣ n then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖)
          ≤ 1 * (∏ _n ∈ I, γ) := by
            refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun n _ => hfac_nonneg n) hfac_I)
              (Finset.prod_nonneg fun n _ => hfac_nonneg n) zero_le_one
            exact Finset.prod_le_one₀ (fun n _ => hfac_nonneg n) hfac_le1
        _ = γ ^ I.card := by simp
    -- Pass to the limit `N → ∞`
    have hnorm_lim := (h.tendsto_charFun_subseries (fun n => m ∣ n) t).norm
    have hchar_le_γ : ‖charFun (μ.map (subseriesSum ε (fun n => m ∣ n))) t‖ ≤ γ ^ I.card :=
      le_of_tendsto hnorm_lim (Filter.eventually_atTop.2 ⟨_, hprod_le⟩)
    -- Convert `γ ^ I.card` into `(2 / γ) * (1 + t^2)⁻¹`
    have hlog_sq : Real.log |t| ^ 2 / |t| ≤ c_m / 3 :=
      hT₁ |t| (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_gt.le)
    have h3log : 3 * Real.log |t| ≤ c_m * |t| / Real.log |t| := by
      have h1 : 3 * Real.log |t| ^ 2 ≤ c_m * |t| := by
        have := (div_le_iff₀ ht_pos).1 hlog_sq
        linarith
      rw [le_div_iff₀ hlogt_pos]
      nlinarith [sq (Real.log |t|)]
    have hγ_pow : γ ^ I.card ≤ (1 / γ) * |t| ^ (-3 : ℤ) := by
      have h1 : γ ^ I.card = Real.exp ((I.card : ℝ) * Real.log γ) := by
        rw [← Real.exp_log (pow_pos hγ_pos I.card), Real.log_pow]
      have h2 : (1 / γ) * |t| ^ (-3 : ℤ) = Real.exp (-Real.log γ - 3 * Real.log |t|) := by
        rw [one_div, zpow_neg, zpow_ofNat, ← Real.exp_log (inv_pos.2 hγ_pos),
          ← Real.exp_log (inv_pos.2 (pow_pos ht_pos 3)), ← Real.exp_add,
          Real.log_inv, Real.log_inv, Real.log_pow]
        congr 1
      rw [h1, h2, Real.exp_le_exp]
      have hmul_neg : (I.card : ℝ) * Real.log γ ≤
          (((1 / 2 : ℝ) * |t| / Real.log |t|) / (m : ℝ) - 1) * Real.log γ :=
        mul_le_mul_of_nonpos_right hI_card' hlogγ_neg.le
      have halg : (((1 / 2 : ℝ) * |t| / Real.log |t|) / (m : ℝ) - 1) * Real.log γ =
          -Real.log γ - c_m * |t| / Real.log |t| := by
        dsimp [c_m]
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        field_simp [hm_ne, hlogt_pos.ne']
        ring
      linarith
    have ht3_le : |t| ^ (-3 : ℤ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
      have h1 : 1 + t ^ 2 ≤ 2 * |t| ^ 3 := by
        have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [hsq]
        have ht4 : (4 : ℝ) ≤ |t| := le_trans hT4 ht_gt.le
        nlinarith
      calc
        (|t| ^ 3)⁻¹ ≤ (2⁻¹ * (1 + t ^ 2))⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          linarith
        _ = 2 * (1 + t ^ 2)⁻¹ := by
          rw [mul_inv, inv_inv]
    calc
      ‖charFun (μ.map (subseriesSum ε (fun n => m ∣ n))) t‖
        ≤ γ ^ I.card := hchar_le_γ
      _ ≤ (1 / γ) * |t| ^ (-3 : ℤ) := hγ_pow
      _ ≤ (1 / γ) * (2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left ht3_le (by positivity)
      _ = (2 / γ) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ C_dom * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Canonical Law, Everywhere Continuous Density, Uniqueness, and Symmetry -/

/-- The canonical distribution on `ℝ` of the Rademacher prime series `∑ ± 1 / p_n`. -/
noncomputable def rademacherPrimeLaw : Measure ℝ :=
  rademacherMeasure.map (subseriesSum coinSign (fun _ => True))

instance : IsProbabilityMeasure rademacherPrimeLaw := by
  obtain ⟨_, hmeas⟩ := isRademacherSeq_coinSign.subseries_converges (fun _ => True)
  exact (Measure.isProbabilityMeasure_map_iff hmeas).2 inferInstance

/-- The canonical everywhere continuous probability density of the Rademacher prime series. -/
noncomputable def rademacherPrimeDensity : ℝ → ℝ :=
  invFourierDensity rademacherPrimeLaw

/-- Every realization `(Ω, μ, ε, S)` of `IsRademacherPrimeSeries` has the exact same distribution
`rademacherPrimeLaw`. -/
theorem IsRademacherPrimeSeries.map_eq_rademacherPrimeLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {S : Ω → ℝ} (hS : IsRademacherPrimeSeries μ ε S) :
    μ.map S = rademacherPrimeLaw := by
  have := hS.rademacher.isProb
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 hS.rademacher.isProb
  have hcongr : μ.map S = μ.map (subseriesSum ε (fun _ => True)) :=
    Measure.map_congr hS.ae_eq_subseriesSum_true
  rw [hcongr]
  obtain ⟨_, hmeas1⟩ := hS.rademacher.subseries_converges (fun _ => True)
  have : IsProbabilityMeasure (μ.map (subseriesSum ε (fun _ => True))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas1).2 hS.rademacher.isProb
  refine Measure.ext_of_charFun (funext fun t => ?_)
  exact tendsto_nhds_unique
    (hS.rademacher.tendsto_charFun_subseries (fun _ => True) t)
    (isRademacherSeq_coinSign.tendsto_charFun_subseries (fun _ => True) t)

lemma integrable_charFun_rademacherPrimeLaw :
    Integrable (charFun rademacherPrimeLaw) volume := by
  have h1 : subseriesSum coinSign (fun _ => True) =
      subseriesSum coinSign (fun n => 1 ∣ n) := by
    unfold subseriesSum subseriesTerm
    simp
  rw [rademacherPrimeLaw, h1]
  exact isRademacherSeq_coinSign.integrable_charFun_subseries_dvd le_rfl

/-- **First Half of Conjecture 00000000136 (Proved)**:
The distribution of the Rademacher prime series `S = ∑ ± 1 / p_n` is absolutely continuous with
respect to Lebesgue measure and admits an everywhere continuous probability density
`rademacherPrimeDensity : ℝ → ℝ`. -/
theorem hasContinuousDensity_rademacherPrimeLaw :
    HasContinuousDensity rademacherPrimeLaw rademacherPrimeDensity :=
  hasContinuousDensity_of_integrable_charFun integrable_charFun_rademacherPrimeLaw

theorem IsRademacherPrimeSeries.hasContinuousDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {S : Ω → ℝ} (hS : IsRademacherPrimeSeries μ ε S) :
    HasContinuousDensity (μ.map S) rademacherPrimeDensity := by
  rw [hS.map_eq_rademacherPrimeLaw]
  exact hasContinuousDensity_rademacherPrimeLaw

/-- Every `m`-divisible Rademacher prime subseries (`m ≥ 1`) also admits an everywhere continuous
probability density. -/
theorem IsRademacherSeq.hasContinuousDensity_subseries_dvd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℕ → Ω → ℝ} (h : IsRademacherSeq μ ε) {m : ℕ} (hm : 1 ≤ m) :
    HasContinuousDensity (μ.map (subseriesSum ε (fun n => m ∣ n)))
      (invFourierDensity (μ.map (subseriesSum ε (fun n => m ∣ n)))) := by
  have := h.isProb
  obtain ⟨_, hmeas⟩ := h.subseries_converges (fun n => m ∣ n)
  have : IsProbabilityMeasure (μ.map (subseriesSum ε (fun n => m ∣ n))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).2 h.isProb
  exact hasContinuousDensity_of_integrable_charFun (h.integrable_charFun_subseries_dvd hm)

/-- Symmetry of the Rademacher prime series law (`-S` has the same law as `S`) and evenness
`rademacherPrimeDensity (-x) = rademacherPrimeDensity x` for all `x : ℝ`. -/
lemma rademacherPrimeDensity_even (x : ℝ) :
    rademacherPrimeDensity (-x) = rademacherPrimeDensity x := by
  -- Negating every Rademacher sign gives another `IsRademacherPrimeSeries` equal a.e. to `-S`
  let ε_neg : ℕ → (ℕ → Bool) → ℝ := fun n ω => -coinSign n ω
  have hrad_neg : IsRademacherSeq rademacherMeasure ε_neg := by
    refine
      { isProb := inferInstance
        measurable := fun n => (measurable_coinSign n).neg
        indep := isRademacherSeq_coinSign.indep.comp (fun _ u => -u) (fun _ => measurable_neg)
        prob_one := fun n => ?_
        prob_neg_one := fun n => ?_ }
    · have : {ω : ℕ → Bool | -coinSign n ω = 1} = {ω | coinSign n ω = -1} := by
        ext ω; simp [neg_eq_iff_eq_neg]
      rw [this]; exact isRademacherSeq_coinSign.prob_neg_one n
    · have : {ω : ℕ → Bool | -coinSign n ω = -1} = {ω | coinSign n ω = 1} := by
        ext ω; simp
      rw [this]; exact isRademacherSeq_coinSign.prob_one n
  let S₀ := subseriesSum coinSign (fun _ => True)
  have hseries_neg : IsRademacherPrimeSeries rademacherMeasure ε_neg (fun ω => -S₀ ω) := by
    refine ⟨hrad_neg, isRademacherPrimeSeries_canonical.aemeasurable.neg, ?_⟩
    filter_upwards [isRademacherPrimeSeries_canonical.ae_tendsto] with ω hω
    have hneg := hω.neg
    convert hneg using 1
    ext N
    dsimp [ε_neg]
    simp_rw [neg_div, Finset.sum_neg_distrib]
  have hmap_neg : rademacherMeasure.map (fun ω => -S₀ ω) = rademacherPrimeLaw :=
    hseries_neg.map_eq_rademacherPrimeLaw
  have hmap_neg2 : rademacherPrimeLaw.map (fun u : ℝ => -u) = rademacherPrimeLaw := by
    rw [rademacherPrimeLaw,
      AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        isRademacherPrimeSeries_canonical.aemeasurable]
    exact hmap_neg
  -- Verify `HasContinuousDensity rademacherPrimeLaw (fun y => rademacherPrimeDensity (-y))`
  have hdens_neg : HasContinuousDensity rademacherPrimeLaw
      (fun y => rademacherPrimeDensity (-y)) := by
    have hd := hasContinuousDensity_rademacherPrimeLaw
    refine ⟨hd.continuous.comp continuous_neg, fun y => hd.nonneg (-y), ?_⟩
    ext s hs
    rw [← hmap_neg2, Measure.map_apply measurable_neg hs, hd.map_eq,
      withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
    have hpres : MeasurePreserving (fun y : ℝ => -y) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun y : ℝ => -y) ⁻¹' s = (Homeomorph.neg ℝ) ⁻¹' s := rfl
    rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
    have hind_eq :
        Set.indicator ((fun y : ℝ => -y) ⁻¹' s)
          (fun y => ENNReal.ofReal (rademacherPrimeDensity y)) =
        (Set.indicator s (fun y => ENNReal.ofReal (rademacherPrimeDensity (-y)))) ∘
          (fun y : ℝ => -y) := by
      ext y
      by_cases hy : -y ∈ s <;> simp [Set.indicator, hy]
    -- Use `hpres.lintegral_comp` directly on the flip
    have hcomp := hpres.lintegral_comp
      ((hd.continuous.comp continuous_neg).measurable.ennreal_ofReal.indicator hs)
    have hflip :
        (∫⁻ y, Set.indicator ((fun u : ℝ => -u) ⁻¹' s)
          (fun u => ENNReal.ofReal (rademacherPrimeDensity u)) y ∂volume) =
        ∫⁻ y, Set.indicator s
          (fun u => ENNReal.ofReal (rademacherPrimeDensity (-u))) (-y) ∂volume := by
      refine lintegral_congr fun y => ?_
      by_cases hy : -y ∈ s <;> simp [Set.indicator, hy]
    rw [hflip]
    exact hcomp
  exact congr_fun (hdens_neg.unique hasContinuousDensity_rademacherPrimeLaw) x

end TLMC.P00000000136
