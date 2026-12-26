module

public import Mathlib
public import TLMC.P00000000065.Threshold
public import TLMC.P00000000065.Liouville
public import TLMC.P00000000065.SumBound

/-!
# Conjecture 00000000065 and its refutation

**Conjecture.** "A central limit theorem for prime rotations: for every irrational `α` and every
smooth `f` with `∫ f = 0`, the sum `S (x) = ∑_{p ≤ x} f ({α p})` satisfies
`S (x) / √ (x / log x) ⇒ N (0, σ² (f))` with `σ² (f)` explicit."

The conjecture is **false**. We take `f (t) = cos (2 π t)` and the Liouville-type irrational
`α = sSup (Set.range r)` of `Liouville.lean`. For `k ≥ 2` and `x ∈ [lo k (Q k), hi k (Q k)]` the
normalized sum is at most `- k / 2` (`normalized_blowup_neg`). The empirical distribution
functions of `x ↦ N (x)` (for `x` uniform in `[X, 2 X]` and for `x` uniform in `[1, X]`) converge
to `1` at `- 1` along `X = lo k (Q k)` resp. `X = hi k (Q k)`, whereas the distribution function
of every centered Gaussian is `< 1` at `- 1`.
-/

@[expose] public section

namespace TLMC.P00000000065

open MeasureTheory Set Filter Topology ProbabilityTheory Nat
open scoped ENNReal NNReal

/-! ## The statement of the conjecture -/

/-- `S (x) = ∑_{p ≤ x} f ({α p})`. -/
noncomputable def S (g : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (⌊x⌋₊).primesLE, g (Int.fract (a * (p : ℝ)))

/-- The normalized sum `S (x) / √ (x / log x)`. -/
noncomputable def N (g : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  S g a x / Real.sqrt (x / Real.log x)

/-- Empirical distribution function of `x ↦ N g a x` when `x` is uniform in `[X, 2 X]`. -/
noncomputable def F1 (g : ℝ → ℝ) (a : ℝ) (X : ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume {x ∈ Ico X (2 * X) | N g a x ≤ t} / volume (Ico X (2 * X))

/-- Empirical distribution function of `x ↦ N g a x` when `x` is uniform in `[1, X]`. -/
noncomputable def F2 (g : ℝ → ℝ) (a : ℝ) (X : ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume {x ∈ Ico 1 X | N g a x ≤ t} / volume (Ico 1 X)

/-- Without sampling, a deterministic value has a point mass as its law. -/
noncomputable def F0 (g : ℝ → ℝ) (a X t : ℝ) : ℝ≥0∞ :=
  Measure.dirac (N g a X) (Iic t)

/-- The CDF criterion for weak convergence: test exactly the non-atoms of the limit. -/
def GaussianLimit (F : ℝ → ℝ → ℝ≥0∞) (v : ℝ≥0) : Prop :=
  ∀ t : ℝ, gaussianReal 0 v {t} = 0 →
    Tendsto (fun X ↦ F X t) atTop (𝓝 (gaussianReal 0 v (Iic t)))

/-- Allow any one of the three readings, so refutation rules out each separately. -/
def ConvergesToGaussian (g : ℝ → ℝ) (a : ℝ) (v : ℝ≥0) : Prop :=
  GaussianLimit (F0 g a) v ∨ GaussianLimit (F1 g a) v ∨ GaussianLimit (F2 g a) v

/-- Even allowing arbitrary variance for each pair and restricting to smooth circle functions. -/
def Conjecture : Prop :=
  ∀ a : ℝ, Irrational a → ∀ g : ℝ → ℝ, ContDiff ℝ ⊤ g → Function.Periodic g 1 →
    (∫ x in Icc 0 1, g x) = 0 → ∃ v : ℝ≥0, ConvergesToGaussian g a v

/-! ## Distribution function of a centered Gaussian -/

theorem gaussian_Ioi_pos {v : ℝ≥0} (hv : v ≠ 0) : 0 < gaussianReal 0 v (Ioi (-1)) := by
  have h : MeasureTheory.Measure.IsOpenPosMeasure (gaussianReal 0 v) :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  exact isOpen_Ioi.measure_pos _ ⟨0, by simp⟩

/-- The distribution function of every centered Gaussian is `< 1` at `-1`. -/
theorem gaussian_Iic_neg_one_lt_one (v : ℝ≥0) : gaussianReal 0 v (Iic (-1)) < 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, MeasureTheory.Measure.dirac_apply]
    simp
  · have hpos : 0 < gaussianReal 0 v (Ioi (-1)) := gaussian_Ioi_pos hv
    have hmeas : MeasurableSet (Iic (-1 : ℝ)) := measurableSet_Iic
    have hfin : gaussianReal 0 v (Iic (-1)) ≠ ⊤ := measure_ne_top _ _
    have h := measure_compl (μ := gaussianReal 0 v) hmeas hfin
    rw [compl_Iic, measure_univ] at h
    have hle : gaussianReal 0 v (Iic (-1)) ≤ 1 := by
      have h2 := measure_mono (μ := gaussianReal 0 v) (s := Iic (-1 : ℝ)) (subset_univ _)
      rw [measure_univ] at h2
      exact h2
    by_contra hcon
    push Not at hcon
    have heq : gaussianReal 0 v (Iic (-1)) = 1 := le_antisymm hle hcon
    rw [heq] at h
    rw [h, tsub_self] at hpos
    exact lt_irrefl _ hpos

/-! ## The test function `f (t) = cos (2 π t)` -/

theorem kcos_contDiff : ContDiff ℝ ⊤ kcos := by
  unfold kcos
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem integral_kcos : ∫ x in Icc 0 1, kcos x = 0 := by
  have hderiv : ∀ x ∈ uIcc 0 1,
      HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y) / (2 * Real.pi)) (kcos x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x ((hasDerivAt_id x).const_mul (2 * Real.pi))
    have h2 := h1.div_const (2 * Real.pi)
    have h3 : Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1) / (2 * Real.pi) = kcos x := by
      unfold kcos
      rw [mul_one, mul_div_assoc, div_self (by linarith [Real.pi_pos]), mul_one]
    rw [h3] at h2
    exact h2
  have hint : IntervalIntegrable kcos volume 0 1 :=
    (kcos_contDiff.continuous).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h]
  simp [Real.sin_two_pi]

/-! ## The empirical distribution functions along the good intervals -/

theorem S_kcos (x : ℝ) : S kcos α x = ∑ p ∈ (⌊x⌋₊).primesLE, kcos (α * (p : ℝ)) := by
  unfold S
  exact Finset.sum_congr rfl fun p _ => by rw [kcos_fract]

/-- On the good interval the normalized sum is at most `- k / 2`. -/
theorem N_kcos_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx1 : ((lo k (Q k) : ℕ) : ℝ) ≤ x)
    (hx2 : x ≤ ((hi k (Q k) : ℕ) : ℝ)) : N kcos α x ≤ -(k : ℝ) / 2 := by
  have h := normalized_blowup_neg hk hx1 hx2
  unfold N
  rw [S_kcos]
  exact h

theorem four_le_lo {k : ℕ} (hk : 1 ≤ k) : 4 ≤ lo k (Q k) := by
  have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have hq4 : 1 ≤ (Q k) ^ 4 := Nat.one_le_pow _ _ (Q_pos k)
  have h : 4 * 1 * 1 ≤ 4 * k ^ 4 * (Q k) ^ 4 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hk4) hq4
  have h2 : (4 : ℕ) ≤ 4 * k ^ 4 * (Q k) ^ 4 := by simpa using h
  exact le_trans h2 (le_max_right _ _)

theorem lo_cast_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((lo k (Q k) : ℕ) : ℝ) := by
  have h1 : 4 ≤ lo k (Q k) := four_le_lo hk
  have hpos : 0 < lo k (Q k) := by omega
  exact_mod_cast hpos

theorem lo_le_hi (k : ℕ) : ((lo k (Q k) : ℕ) : ℝ) ≤ ((hi k (Q k) : ℕ) : ℝ) := by
  have h : lo k (Q k) ≤ hi k (Q k) := by
    unfold hi
    calc lo k (Q k) = 1 * lo k (Q k) := (one_mul _).symm
      _ ≤ 2 ^ k * lo k (Q k) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
  exact_mod_cast h

theorem two_lo_le_hi {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) * ((lo k (Q k) : ℕ) : ℝ) ≤ ((hi k (Q k) : ℕ) : ℝ) := by
  have h1 : 2 * lo k (Q k) ≤ hi k (Q k) := by
    unfold hi
    calc 2 * lo k (Q k) = 2 ^ 1 * lo k (Q k) := by rw [pow_one]
      _ ≤ 2 ^ k * lo k (Q k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
  exact_mod_cast h1

theorem hi_eq (k : ℕ) :
    ((hi k (Q k) : ℕ) : ℝ) = ((lo k (Q k) : ℕ) : ℝ) * (2 : ℝ) ^ k := by
  unfold hi
  push_cast
  ring

theorem one_lt_hi {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) < ((hi k (Q k) : ℕ) : ℝ) := by
  have h : 4 ≤ hi k (Q k) := le_trans (four_le_lo hk) (by
    unfold hi
    calc lo k (Q k) = 1 * lo k (Q k) := (one_mul _).symm
      _ ≤ 2 ^ k * lo k (Q k) := Nat.mul_le_mul_right _ Nat.one_le_two_pow)
  exact_mod_cast (by omega : (1 : ℕ) < hi k (Q k))

/-- `lo k (Q k) → ∞`. -/
theorem lo_tendsto_atTop :
    Tendsto (fun k : ℕ => ((lo k (Q k) : ℕ) : ℝ)) atTop (atTop : Filter ℝ) := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 (⌈b⌉₊ + 1), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk4 : k ≤ k ^ 4 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 4 := Nat.pow_le_pow_right hk1 (by norm_num : (1 : ℕ) ≤ 4)
  have hq4 : 1 ≤ (Q k) ^ 4 := Nat.one_le_pow _ _ (Q_pos k)
  have h3 : k ≤ 4 * k ^ 4 * (Q k) ^ 4 := by
    calc k ≤ k ^ 4 := hk4
      _ = 1 * k ^ 4 := (one_mul _).symm
      _ ≤ 4 * k ^ 4 := Nat.mul_le_mul_right _ (by norm_num : (1 : ℕ) ≤ 4)
      _ ≤ 4 * k ^ 4 * (Q k) ^ 4 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Q_pos k))
  have h4 : ((k : ℕ) : ℝ) ≤ ((lo k (Q k) : ℕ) : ℝ) := by
    exact_mod_cast h3.trans (le_max_right _ _)
  have h5 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) :=
    by exact_mod_cast le_trans (le_max_right _ _) hk
  have h6 : b < ((⌈b⌉₊ + 1 : ℕ) : ℝ) := lt_of_ceil_lt (Nat.lt_succ_self _)
  linarith

/-- `hi k (Q k) → ∞`. -/
theorem hi_tendsto_atTop :
    Tendsto (fun k : ℕ => ((hi k (Q k) : ℕ) : ℝ)) atTop (atTop : Filter ℝ) := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 lo_tendsto_atTop) b
  refine ⟨N, fun k hk => ?_⟩
  exact le_trans (hN k hk) (lo_le_hi k)

/-- The first empirical distribution function equals `1` at `-1` for `X = lo k (Q k)`, `k ≥ 2`. -/
theorem F1_lo {k : ℕ} (hk : 2 ≤ k) : F1 kcos α ((lo k (Q k) : ℕ) : ℝ) (-1) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : (0 : ℝ) < ((lo k (Q k) : ℕ) : ℝ) := lo_cast_pos hk1
  have hhi : (2 : ℝ) * ((lo k (Q k) : ℕ) : ℝ) ≤ ((hi k (Q k) : ℕ) : ℝ) := two_lo_le_hi hk1
  have hset : {x ∈ Ico ((lo k (Q k) : ℕ) : ℝ) (2 * ((lo k (Q k) : ℕ) : ℝ)) | N kcos α x ≤ -1}
      = Ico ((lo k (Q k) : ℕ) : ℝ) (2 * ((lo k (Q k) : ℕ) : ℝ)) := by
    rw [Set.sep_eq_self_iff_mem_true]
    intro x hx
    have hx1 : ((lo k (Q k) : ℕ) : ℝ) ≤ x := (mem_Ico.mp hx).1
    have hx2 : x ≤ ((hi k (Q k) : ℕ) : ℝ) := (mem_Ico.mp hx).2.le.trans hhi
    have h := N_kcos_le hk hx1 hx2
    linarith
  unfold F1
  rw [hset, Real.volume_Ico]
  have hsub : (2 : ℝ) * ((lo k (Q k) : ℕ) : ℝ) - ((lo k (Q k) : ℕ) : ℝ)
      = ((lo k (Q k) : ℕ) : ℝ) := by ring
  rw [hsub]
  exact ENNReal.div_self (ENNReal.ofReal_pos.2 hL).ne' (by simp)

theorem F1_le_one (X : ℝ) (t : ℝ) : F1 kcos α X t ≤ 1 := by
  have hsub : {x ∈ Ico X (2 * X) | N kcos α x ≤ t} ⊆ Ico X (2 * X) :=
    fun x hx => (Set.mem_ofPred.mp hx).1
  have hmono : volume {x ∈ Ico X (2 * X) | N kcos α x ≤ t} ≤ volume (Ico X (2 * X)) :=
    measure_mono hsub
  unfold F1
  by_cases h : volume (Ico X (2 * X)) = 0
  · rw [measure_mono_null hsub h, h]
    simp
  · exact (ENNReal.div_le_iff h (by simp)).2 (by simpa using hmono)

theorem F2_le_one (X : ℝ) (t : ℝ) : F2 kcos α X t ≤ 1 := by
  have hsub : {x ∈ Ico 1 X | N kcos α x ≤ t} ⊆ Ico 1 X :=
    fun x hx => (Set.mem_ofPred.mp hx).1
  have hmono : volume {x ∈ Ico 1 X | N kcos α x ≤ t} ≤ volume (Ico 1 X) :=
    measure_mono hsub
  unfold F2
  by_cases h : volume (Ico 1 X) = 0
  · rw [measure_mono_null hsub h, h]
    simp
  · exact (ENNReal.div_le_iff h (by simp)).2 (by simpa using hmono)

/-- A lower bound for the second empirical distribution function in terms of a subinterval on
which the normalized sum is `≤ -1`. -/
theorem F2_lower_of_bounds {L X : ℝ} (hL1 : 1 ≤ L) (hN : ∀ x ∈ Ico L X, N kcos α x ≤ -1) :
    ENNReal.ofReal (X - L) / ENNReal.ofReal (X - 1) ≤ F2 kcos α X (-1) := by
  have hsub : Ico L X ⊆ {x ∈ Ico 1 X | N kcos α x ≤ -1} := by
    intro x hx
    have hx1 : L ≤ x := (mem_Ico.mp hx).1
    have hx2 : x < X := (mem_Ico.mp hx).2
    exact ⟨⟨hL1.trans hx1, hx2⟩, hN x hx⟩
  have hmono : volume (Ico L X) ≤ volume {x ∈ Ico 1 X | N kcos α x ≤ -1} :=
    measure_mono hsub
  rw [Real.volume_Ico] at hmono
  unfold F2
  rw [Real.volume_Ico]
  gcongr

/-- An arithmetic bound: if `X = L r` with `L, r ≥ 4` and `q r = 1`, `q ≤ 1`, then
`1 - q ≤ (X - L) / (X - 1)`. -/
theorem div_bound {L X r q : ℝ} (hL : 4 ≤ L) (hr : 4 ≤ r) (hq : q ≤ 1) (hXr : L * r = X)
    (hqr : q * r = 1) : 1 - q ≤ (X - L) / (X - 1) := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hX1 : (0 : ℝ) < X - 1 := by
    have h1 : (0 : ℝ) ≤ (L - 4) * (r - 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hqX : q * X = L := by
    calc q * X = q * (L * r) := by rw [hXr]
      _ = L * (q * r) := by ring
      _ = L := by rw [hqr]; ring
  rw [le_div_iff₀ hX1]
  nlinarith [hqX, hXr, hqr]

/-- The second empirical distribution function is at least `1 - 2⁻ᵏ` at `-1` for `X = hi k (Q k)`. -/
theorem F2_hi_lower {k : ℕ} (hk : 2 ≤ k) :
    ENNReal.ofReal (1 - ((1 : ℝ) / 2) ^ k) ≤ F2 kcos α ((hi k (Q k) : ℕ) : ℝ) (-1) := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : (0 : ℝ) < ((lo k (Q k) : ℕ) : ℝ) := lo_cast_pos hk1
  have hL4 : (4 : ℝ) ≤ ((lo k (Q k) : ℕ) : ℝ) := by exact_mod_cast (four_le_lo hk1)
  have hr : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h : (4 : ℕ) ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h
  have hX : ((lo k (Q k) : ℕ) : ℝ) * (2 : ℝ) ^ k = ((hi k (Q k) : ℕ) : ℝ) := (hi_eq k).symm
  have hq : ((1 : ℝ) / 2) ^ k ≤ 1 := by
    calc ((1 : ℝ) / 2) ^ k ≤ (1 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = 1 := one_pow _
  have hqr : ((1 : ℝ) / 2) ^ k * (2 : ℝ) ^ k = 1 := by
    rw [one_div_pow]
    exact div_mul_cancel₀ _ (by positivity)
  have hN : ∀ x ∈ Ico ((lo k (Q k) : ℕ) : ℝ) ((hi k (Q k) : ℕ) : ℝ), N kcos α x ≤ -1 := by
    intro x hx
    have h := N_kcos_le hk (mem_Ico.mp hx).1 (mem_Ico.mp hx).2.le
    linarith
  have hLX : ((lo k (Q k) : ℕ) : ℝ) < ((hi k (Q k) : ℕ) : ℝ) := by
    have h1 : ((lo k (Q k) : ℕ) : ℝ) < ((lo k (Q k) : ℕ) : ℝ) * (2 : ℝ) ^ k :=
      lt_mul_of_one_lt_right hL (by linarith)
    rw [hi_eq k]
    exact h1
  have h1 := F2_lower_of_bounds (by linarith) hN
  have hfin := div_bound hL4 hr hq hX hqr
  have hX1 : (0 : ℝ) < ((hi k (Q k) : ℕ) : ℝ) - 1 := by
    have h := one_lt_hi hk1
    linarith
  rw [← ENNReal.ofReal_div_of_pos hX1] at h1
  exact (ENNReal.ofReal_le_ofReal hfin).trans h1

/-- The second empirical distribution function tends to `1` at `-1` along `X = hi k (Q k)`. -/
theorem F2_hi_tendsto :
    Tendsto (fun k : ℕ => F2 kcos α ((hi k (Q k) : ℕ) : ℝ) (-1)) atTop (𝓝 1) := by
  have hc : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 : ℝ) - ((1 : ℝ) / 2) ^ k)) atTop
      (𝓝 (ENNReal.ofReal 1)) := by
    have h := ENNReal.tendsto_ofReal (f := atTop) (m := fun k => (1 : ℝ) - ((1 : ℝ) / 2) ^ k)
      (a := 1 - 0) (tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    simpa [sub_zero] using h
  rw [ENNReal.ofReal_one] at hc
  have hlb : (fun k : ℕ => ENNReal.ofReal ((1 : ℝ) - ((1 : ℝ) / 2) ^ k)) ≤ᶠ[atTop]
      (fun k : ℕ => F2 kcos α ((hi k (Q k) : ℕ) : ℝ) (-1)) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact F2_hi_lower (by omega)
  have hub : (fun k : ℕ => F2 kcos α ((hi k (Q k) : ℕ) : ℝ) (-1)) ≤ᶠ[atTop] (fun _ : ℕ => 1) := by
    filter_upwards [] with k
    exact F2_le_one _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds hlb hub

/-! ## The refutation -/

theorem gaussian_no_atom_neg_one (v : ℝ≥0) : gaussianReal 0 v {(-1 : ℝ)} = 0 :=
  if hv : v = 0 then hv.symm ▸ (show gaussianReal 0 0 {(-1 : ℝ)} = 0 by
    simp [gaussianReal_zero_var])
  else gaussianReal_absolutelyContinuous 0 hv Real.volume_singleton

theorem kcos_periodic : Function.Periodic kcos 1 :=
  fun t ↦ by simpa using kcos_add_int t 1

theorem F0_lo {k : ℕ} (hk : 2 ≤ k) : F0 kcos α (lo k (Q k)) (-1) = 1 :=
  Measure.dirac_apply_of_mem (mem_Iic.mpr ((N_kcos_le hk le_rfl (lo_le_hi k)).trans
    (show -(k : ℝ) / 2 ≤ -1 by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])))

/-- The same continuity point witnesses failure for all three laws. -/
theorem no_limit {F : ℝ → ℝ → ℝ≥0∞} {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    (h : Tendsto (fun k ↦ F (X k) (-1)) atTop (𝓝 1)) (v : ℝ≥0) : ¬ GaussianLimit F v :=
  fun hv ↦ (gaussian_Iic_neg_one_lt_one v).ne
    (tendsto_nhds_unique ((hv (-1) (gaussian_no_atom_neg_one v)).comp hX) h)

theorem not_F0 (v : ℝ≥0) : ¬ GaussianLimit (F0 kcos α) v :=
  no_limit lo_tendsto_atTop (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 2).mono fun _ hk ↦ (F0_lo hk).symm)) v

theorem not_F1 (v : ℝ≥0) : ¬ GaussianLimit (F1 kcos α) v :=
  no_limit lo_tendsto_atTop (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 2).mono fun _ hk ↦ (F1_lo hk).symm)) v

theorem not_F2 (v : ℝ≥0) : ¬ GaussianLimit (F2 kcos α) v :=
  no_limit hi_tendsto_atTop F2_hi_tendsto v

/-- The same irrational number and smooth mean-zero cosine work for every variance. -/
theorem counterexample : Irrational α ∧ ContDiff ℝ ⊤ kcos ∧ Function.Periodic kcos 1 ∧
    (∫ x in Icc 0 1, kcos x) = 0 ∧ ¬ ∃ v : ℝ≥0, ConvergesToGaussian kcos α v :=
  ⟨alpha_irrational, kcos_contDiff, kcos_periodic, integral_kcos,
    fun ⟨v, hv⟩ ↦ hv.elim (not_F0 v) (fun h ↦ h.elim (not_F1 v) (not_F2 v))⟩

/-- Conjecture 00000000065 is false. -/
theorem main : ¬ Conjecture :=
  fun h ↦ counterexample.2.2.2.2
    (h α alpha_irrational kcos kcos_contDiff kcos_periodic integral_kcos)

end TLMC.P00000000065
