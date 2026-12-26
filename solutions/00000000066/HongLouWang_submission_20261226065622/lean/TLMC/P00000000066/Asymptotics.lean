/-
# Precise asymptotics of the `L^p` norm of the Dirichlet kernel

Main result (`TLMC.P00000000066.main`): for every real `1 < p`,
`‖D_N‖_p / (c_p * N^(1 - 1/p)) → 1` as `N → ∞`, where `‖·‖_p` is the `L^p` norm for Lebesgue
measure on one period and

  `c_p = 2^(1 - 1/p) * ((2/π) ∫_0^∞ |sinc t|^p)^(1/p)`,  `sinc t = sin t / t` (`= 1` at `0`).

Proof outline.

1. Closed form: `sin (π x) * D_N x = sin ((2N+1) π x)` (file `Kernel`), hence
   `‖D_N (t / (M π))‖ = M * |sinc t / sinc (t / M)|` for `M = 2N + 1` and `|t| ≤ M π / 2`.
2. Change of variables `t = M π x` after moving to the symmetric period (`integral_Ioc_eq`):
   `∫ ‖D_N‖^p = M^p / (M π) * ∫ F_N`, with `F_N = |sinc t / sinc (t/M)|^p` on `-M π / 2 < t ≤ M π / 2`.
   The periods in the definitions are `(0, 1]` and `(-M π / 2, M π / 2]`; changing endpoints
   has no effect on Lebesgue integrals.
3. Jordan's inequality gives the uniform bound `|F_N| ≤ B` with `B` integrable exactly because
   `p > 1`, and `F_N → |sinc|^p` pointwise; dominated convergence (`tendsto_integral_F`).
4. Algebra: `M^p / (M π N^(p-1)) = (M/N)^(p-1) / π → 2^(p-1) / π` and `∫ |sinc|^p = 2 ∫_0^∞ |sinc|^p`.
-/
import Mathlib
import TLMC.P00000000066.Kernel

namespace TLMC.P00000000066

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

/-! ### Basic helper lemmas -/

/-- `|sin t| = |t| · |sinc t|`. -/
lemma abs_sin_eq (t : ℝ) : |Real.sin t| = |t| * |Real.sinc t| := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero ht, abs_div, mul_div_cancel₀ _ (abs_ne_zero.2 ht)]

/-- Jordan's inequality for `sinc`: `sinc u ≥ 2/π` on `[-π/2, π/2]`. -/
lemma sinc_lower {u : ℝ} (hu : |u| ≤ π / 2) : 2 / π ≤ Real.sinc u := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ π / 2 → 2 / π ≤ Real.sinc v := by
    intro v hv hv'
    by_cases h0 : v = 0
    · rw [h0, Real.sinc_zero]
      rw [div_le_one Real.pi_pos]
      exact Real.two_le_pi
    · rw [Real.sinc_of_ne_zero h0]
      apply (le_div_iff₀ (lt_of_le_of_ne hv (Ne.symm h0))).2
      exact Real.mul_le_sin hv hv'
  rcases le_or_gt 0 u with h | h
  · exact key u h (abs_le.1 hu).2
  · rw [← Real.sinc_neg u]
    have hu' : -u ≤ π / 2 := by
      rw [← abs_of_neg h]
      exact hu
    exact key (-u) (neg_nonneg.2 h.le) hu'

lemma norm_ofReal_complex (r : ℝ) : ‖(r : ℂ)‖ = |r| := by simp

lemma abs_sin_mul_norm (N : ℕ) (x : ℝ) :
    |Real.sin (π * x)| * ‖dirichletKernel N x‖
      = |Real.sin ((2 * N + 1 : ℕ) * π * x)| := by
  have h := sin_mul_dirichletKernel N x
  rw [← Complex.ofReal_sin, ← Complex.ofReal_sin] at h
  calc |Real.sin (π * x)| * ‖dirichletKernel N x‖
      = ‖((Real.sin (π * x) : ℝ) : ℂ)‖ * ‖dirichletKernel N x‖ := by rw [norm_ofReal_complex]
    _ = ‖((Real.sin (π * x) : ℝ) : ℂ) * dirichletKernel N x‖ := (norm_mul _ _).symm
    _ = ‖((Real.sin ((2 * N + 1 : ℕ) * π * x) : ℝ) : ℂ)‖ := by rw [h]
    _ = |Real.sin ((2 * N + 1 : ℕ) * π * x)| := norm_ofReal_complex _

lemma card_Icc_dirichlet (N : ℕ) : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega

lemma dirichletKernel_apply_zero (N : ℕ) : dirichletKernel N 0 = ((2 * N + 1 : ℕ) : ℂ) := by
  unfold dirichletKernel
  have h1 : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (2 * π * Complex.I * (k : ℂ) * (0 : ℝ)) = 1 := by
    intro k _
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.smul_one_eq_cast, card_Icc_dirichlet]

/-- The rescaled kernel: for `M > 0` and a function with the Dirichlet kernel's
absolute-value identity, `‖D (t / (M π))‖ = M · |sinc t / sinc (t / M)|` on `|t| ≤ M π / 2`. -/
lemma abs_div_eq' {M : ℝ} (hMpos : 0 < M) {D : ℝ → ℂ}
    (hD : ∀ x, |Real.sin (π * x)| * ‖D x‖ = |Real.sin (M * π * x)|)
    (hD0 : ‖D 0‖ = M) {t : ℝ} (ht : |t| ≤ M * π / 2) :
    ‖D (t / (M * π))‖ = M * |Real.sinc t / Real.sinc (t / M)| := by
  have htpi : |t / M| ≤ π / 2 := by
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    have hpi : (0 : ℝ) < π := Real.pi_pos
    nlinarith
  have hsM : 0 < Real.sinc (t / M) := lt_of_lt_of_le (by positivity) (sinc_lower htpi)
  have h := hD (t / (M * π))
  have hA : π * (t / (M * π)) = t / M := by field_simp
  have hB : M * π * (t / (M * π)) = t := by field_simp
  rw [hA, hB, abs_sin_eq, abs_sin_eq, abs_div, abs_of_pos hMpos, abs_of_pos hsM] at h
  by_cases ht0 : t = 0
  · subst ht0
    simp [hD0]
  · rw [abs_div, abs_of_pos hsM]
    calc ‖D (t / (M * π))‖
        = ‖D (t / (M * π))‖ * (|t| / M * Real.sinc (t / M)) / (|t| / M * Real.sinc (t / M)) := by
          field_simp
      _ = |t| * |Real.sinc t| / (|t| / M * Real.sinc (t / M)) := by rw [← h]; ring
      _ = M * (|Real.sinc t| / Real.sinc (t / M)) := by
          field_simp

/-- The rescaled Dirichlet kernel: on `|t| ≤ (2N+1) π/2`,
`‖D_N (t / ((2N+1) π))‖ = (2N+1) · |sinc t / sinc (t / (2N+1))|`. -/
lemma abs_div_eq (N : ℕ) {t : ℝ} (ht : |t| ≤ ((2 * N + 1 : ℕ) : ℝ) * π / 2) :
    ‖dirichletKernel N (t / (((2 * N + 1 : ℕ) : ℝ) * π))‖
      = ((2 * N + 1 : ℕ) : ℝ) * |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| :=
  abs_div_eq' (by positivity) (fun x => abs_sin_mul_norm N x)
    (by rw [dirichletKernel_apply_zero]
        show ‖(((2 * N + 1 : ℕ) : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        positivity) ht

/-! ### The integral identity -/

/-- The rescaled integrand: `|sinc t / sinc (t / (2N+1))|^p` on `|t| < (2N+1)π/2`, extended by `0`. -/
noncomputable def F (p : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (Ioc (-(((2 * N + 1 : ℕ) : ℝ) * π / 2)) (((2 * N + 1 : ℕ) : ℝ) * π / 2)).indicator
    (fun t => |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| ^ p) t

/-- Change of variables `t = M π x` in the `p`-th power of the norm of a 1-periodic function. -/
lemma integral_Ioc_eq_gen (M : ℝ) (hMpos : 0 < M) (D : ℝ → ℂ) (hper : ∀ x, ‖D (x + 1)‖ = ‖D x‖)
    (hC : Continuous D) (G : ℝ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hres : ∀ t, |t| ≤ M * π / 2 → ‖D (t / (M * π))‖ ^ p = M ^ p * |G t| ^ p) :
    (∫ x in Ioc (0:ℝ) 1, ‖D x‖ ^ p)
      = M ^ p / (M * π) * ∫ t, (Ioc (-(M * π / 2)) (M * π / 2)).indicator (fun t => |G t| ^ p) t := by
  have hfC : Continuous (fun x => ‖D x‖ ^ p) := hC.norm.rpow_const (fun x => Or.inr hp)
  have hfint : ∀ a b, IntervalIntegrable (fun x => ‖D x‖ ^ p) volume a b :=
    fun a b => hfC.intervalIntegrable a b
  have hper' : ∀ x, (‖D (x + 1)‖ ^ p) = (‖D x‖ ^ p) := fun x => by rw [hper x]
  -- move to the symmetric period [-1/2, 1/2]
  have h1 : (∫ x in Ioc (0:ℝ) 1, ‖D x‖ ^ p) = ∫ x in (0:ℝ)..1, ‖D x‖ ^ p :=
    (intervalIntegral.integral_of_le (a := (0:ℝ)) (b := (1:ℝ)) zero_le_one).symm
  have h2 : (∫ x in (0:ℝ)..1, ‖D x‖ ^ p)
      = (∫ x in (0:ℝ)..(1/2:ℝ), ‖D x‖ ^ p) + (∫ x in (1/2:ℝ)..(1:ℝ), ‖D x‖ ^ p) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfint 0 (1/2 : ℝ)) (hfint (1/2 : ℝ) 1)).symm
  have h3 : (∫ x in (1/2:ℝ)..(1:ℝ), ‖D x‖ ^ p) = ∫ x in (-(1/2:ℝ))..(0:ℝ), ‖D x‖ ^ p := by
    have h := intervalIntegral.integral_comp_add_right (fun x => ‖D x‖ ^ p)
      (a := -(1/2 : ℝ)) (b := (0 : ℝ)) 1
    rw [show (-(1/2 : ℝ)) + 1 = (1/2 : ℝ) by ring, show (0 : ℝ) + 1 = (1 : ℝ) by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun x _ => hper' x)
  have h4 : (∫ x in (-(1/2:ℝ))..(1/2:ℝ), ‖D x‖ ^ p)
      = (∫ x in (-(1/2:ℝ))..(0:ℝ), ‖D x‖ ^ p) + (∫ x in (0:ℝ)..(1/2:ℝ), ‖D x‖ ^ p) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfint (-(1/2 : ℝ)) 0) (hfint 0 (1/2 : ℝ))).symm
  have h5 : (∫ x in Ioc (0:ℝ) 1, ‖D x‖ ^ p) = ∫ x in (-(1/2:ℝ))..(1/2:ℝ), ‖D x‖ ^ p := by
    rw [h1, h2, h3, h4]
    ring
  rw [h5]
  rw [intervalIntegral.integral_of_le (a := -(1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num)]
  -- scaling t = M π x
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun t => ‖D (t / (M * π))‖ ^ p)
    (Ioc (-(1/2 : ℝ)) (1/2 : ℝ)) (mul_pos hMpos Real.pi_pos)
  rw [LinearOrderedField.smul_Ioc (mul_pos hMpos Real.pi_pos), Module.finrank_self, pow_one] at h
  have hL : ∀ x : ℝ, (fun t => ‖D (t / (M * π))‖ ^ p) ((M * π) • x) = ‖D x‖ ^ p := by
    intro x
    show ‖D ((M * π) • x / (M * π))‖ ^ p = ‖D x‖ ^ p
    rw [smul_eq_mul, mul_div_cancel_left₀ _ (mul_pos hMpos Real.pi_pos).ne']
  rw [setIntegral_congr_fun measurableSet_Ioc (fun x _ => hL x)] at h
  have hbounds : Ioc ((M * π) * (-(1/2 : ℝ))) ((M * π) * (1/2 : ℝ))
      = Ioc (-(M * π / 2)) (M * π / 2) := by
    congr 1 <;> ring
  have hint : (∫ x in Ioc (-(M * π / 2)) (M * π / 2), ‖D (x / (M * π))‖ ^ p)
      = M ^ p * (∫ t, (Ioc (-(M * π / 2)) (M * π / 2)).indicator (fun t => |G t| ^ p) t) := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [← integral_const_mul (L := ℝ) (r := M ^ p)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht' : |t| ≤ M * π / 2 := by
      rw [mem_Ioc] at ht
      rw [abs_le]
      constructor <;> nlinarith [Real.pi_pos]
    exact hres t ht'
  rw [h, hbounds, hint, smul_eq_mul, div_eq_inv_mul]
  ring

/-- **Integral identity.** The `p`-th power of the `L^p` norm of `D_N` over one period,
after the change of variables `t = (2N+1) π x`. -/
lemma integral_Ioc_eq (N : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    (∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p)
      = ((2 * N + 1 : ℕ) : ℝ) ^ p / (((2 * N + 1 : ℕ) : ℝ) * π) * ∫ t, F p N t := by
  refine integral_Ioc_eq_gen _ (by positivity) _ (fun x => by rw [← periodic_dirichletKernel N x])
    (continuous_dirichletKernel N) (fun t => Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ)))
    p hp ?_
  intro t ht
  rw [abs_div_eq N ht, ← Real.mul_rpow (by positivity) (abs_nonneg _)]

/-! ### The dominating function -/

/-- Transport of integrability from `Ioi c` to `Iio (-c)` under the reflection `t ↦ -t`. -/
lemma IntegrableOn.comp_neg_Iio {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c : ℝ} (h : IntegrableOn f (Ioi c) volume) :
    IntegrableOn (fun t => f (-t)) (Iio (-c)) volume := by
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Iio]
  have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hcomp := hpres.integrable_comp_emb hemb (g := (Ioi c).indicator f)
  have hi : Integrable ((Ioi c).indicator f) volume :=
    MeasureTheory.integrable_indicator_iff measurableSet_Ioi |>.mpr h
  refine hcomp.mpr hi |>.congr ?_
  filter_upwards [] with t
  simp only [Function.comp, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
  congr 1
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

lemma integrableOn_compl_abs_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t => (π / 2) ^ p * |t| ^ (-(p))) (Icc (-1) 1)ᶜ volume := by
  have hsub : (Icc (-1 : ℝ) 1)ᶜ ⊆ Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
    intro t ht
    rw [Set.mem_compl_iff, Set.mem_Icc] at ht
    rw [Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    by_cases h1 : -1 ≤ t
    · right
      have := not_and.mp ht h1
      linarith
    · left
      linarith
  refine (MeasureTheory.IntegrableOn.union ?_ ?_).mono_set hsub
  · have h1 : IntegrableOn (fun t => (π / 2) ^ p * t ^ (-(p))) (Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _)
    have h2 : IntegrableOn (fun t => (π / 2) ^ p * (-t) ^ (-(p))) (Iio (-1)) volume :=
      h1.comp_neg_Iio (f := fun u => (π / 2) ^ p * u ^ (-(p)))
    exact h2.congr_fun (fun t ht => by
      dsimp
      have ht' : t < -1 := ht
      rw [abs_of_neg (by linarith)]) measurableSet_Iio
  · have h1 : IntegrableOn (fun t => (π / 2) ^ p * t ^ (-(p))) (Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _)
    exact h1.congr_fun (fun t ht => by
      dsimp
      have ht' : 1 < t := ht
      rw [abs_of_pos (by linarith)]) measurableSet_Ioi

/-- The dominating function (independent of `N`): `(π/2)^p` on `[-1, 1]` and
`(π/2)^p |t|^(-p)` on `|t| > 1`. -/
noncomputable def B (p : ℝ) (t : ℝ) : ℝ :=
  (Icc (-1) 1).indicator (fun _ => (π / 2) ^ p) t
    + (Icc (-1) 1)ᶜ.indicator (fun t => (π / 2) ^ p * |t| ^ (-(p))) t

lemma integrable_B {p : ℝ} (hp : 1 < p) : Integrable (B p) volume := by
  unfold B
  refine Integrable.add ?_ ?_
  · exact MeasureTheory.integrable_indicator_iff measurableSet_Icc |>.mpr integrableOn_const
  · exact MeasureTheory.integrable_indicator_iff measurableSet_Icc.compl |>.mpr
      (integrableOn_compl_abs_rpow hp)

lemma B_nonneg (p : ℝ) (t : ℝ) : 0 ≤ B p t := by
  unfold B
  have h1 := Set.indicator_nonneg (s := Icc (-1) 1) (f := fun _ => (π / 2) ^ p)
    (fun i _ => Real.rpow_nonneg (by positivity) p) t
  have h2 := Set.indicator_nonneg (s := (Icc (-1) 1)ᶜ)
    (f := fun t => (π / 2) ^ p * |t| ^ (-(p)))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (by positivity) p) (Real.rpow_nonneg (abs_nonneg _) _)) t
  linarith

lemma one_le_half_pi_pow {p : ℝ} (hp : 0 ≤ p) : 1 ≤ (π / 2) ^ p := by
  refine Real.one_le_rpow ?_ hp
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
  exact Real.two_le_pi

/-- Any number bounded by `(π/2)^p` on `[-1,1]` and by `(π/2)^p |t|^(-p)` outside is
dominated by `B p`. -/
lemma le_B {p : ℝ} {y : ℝ} {t : ℝ} (hy1 : y ≤ (π / 2) ^ p)
    (hy2 : 1 ≤ |t| → y ≤ (π / 2) ^ p * |t| ^ (-(p))) : y ≤ B p t := by
  unfold B
  by_cases ht : t ∈ Icc (-1) 1
  · simp only [Set.indicator_apply, Set.mem_compl_iff, ht, not_true, ite_false, ite_true,
      add_zero]
    exact hy1
  · simp only [Set.indicator_apply, Set.mem_compl_iff, ht, ite_false, zero_add]
    rw [Set.mem_Icc] at ht
    have h1 : 1 ≤ |t| := le_of_lt (not_le.1 fun hc => ht (abs_le.1 hc))
    exact hy2 h1

/-- Sharper Jordan-type bound: `|sinc t / sinc (t / M)| ≤ (π/2) |sinc t|`. -/
lemma abs_g_le' {M : ℝ} (hMpos : 0 < M) {t : ℝ} (ht : |t| ≤ M * π / 2) :
    |Real.sinc t / Real.sinc (t / M)| ≤ π / 2 * |Real.sinc t| := by
  have htpi : |t / M| ≤ π / 2 := by
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    nlinarith [Real.pi_pos]
  have hsM : 0 < Real.sinc (t / M) := lt_of_lt_of_le (by positivity) (sinc_lower htpi)
  rw [abs_div, abs_of_pos hsM]
  calc |Real.sinc t| / Real.sinc (t / M) ≤ |Real.sinc t| / (2 / π) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (sinc_lower htpi)
    _ = π / 2 * |Real.sinc t| := by
        field_simp

/-- `|sinc t| ≤ |t|⁻¹` for `1 ≤ |t|`. -/
lemma abs_sinc_le_inv {t : ℝ} (ht : 1 ≤ |t|) : |Real.sinc t| ≤ |t|⁻¹ := by
  have ht0 : t ≠ 0 := by
    intro h
    subst h
    rw [abs_zero] at ht
    linarith
  rw [Real.sinc_of_ne_zero ht0, abs_div, ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg t)

/-- `|sinc t|^p ≤ |t|^(-p)` for `1 ≤ |t|`. -/
lemma abs_sinc_pow_le {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 1 ≤ |t|) :
    |Real.sinc t| ^ p ≤ |t| ^ (-(p)) := by
  calc |Real.sinc t| ^ p ≤ (|t|⁻¹) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_sinc_le_inv ht) hp.le
    _ = |t| ^ (-(p)) := by rw [Real.inv_rpow (abs_nonneg t), Real.rpow_neg (abs_nonneg t)]

/-- `|sinc t|^p ≤ B p t`. -/
lemma abs_sinc_pow_le_B {p : ℝ} (hp : 0 < p) (t : ℝ) : |Real.sinc t| ^ p ≤ B p t := by
  refine le_B ?_ ?_
  · calc |Real.sinc t| ^ p ≤ 1 ^ p := Real.rpow_le_rpow (abs_nonneg _) (Real.abs_sinc_le_one t) hp.le
      _ = 1 := Real.one_rpow p
      _ ≤ (π / 2) ^ p := one_le_half_pi_pow hp.le
  · intro ht
    calc |Real.sinc t| ^ p ≤ |t| ^ (-(p)) := abs_sinc_pow_le hp ht
      _ = 1 * |t| ^ (-(p)) := (one_mul _).symm
      _ ≤ (π / 2) ^ p * |t| ^ (-(p)) :=
          mul_le_mul_of_nonneg_right (one_le_half_pi_pow hp.le) (Real.rpow_nonneg (abs_nonneg t) _)

/-- The rescaled integrand is dominated by `B p`. -/
lemma abs_F_le_B {p : ℝ} (hp : 0 < p) (N : ℕ) (t : ℝ) : |F p N t| ≤ B p t := by
  unfold F
  by_cases ht : t ∈ Ioc (-(((2 * N + 1 : ℕ) : ℝ) * π / 2)) (((2 * N + 1 : ℕ) : ℝ) * π / 2)
  · simp only [Set.indicator_apply, ht, ite_true]
    have ht' : |t| ≤ ((2 * N + 1 : ℕ) : ℝ) * π / 2 := by
      rw [Set.mem_Ioc] at ht
      rw [abs_le]
      constructor <;> nlinarith [Real.pi_pos]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hg : |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| ^ p
        ≤ (π / 2) ^ p * |Real.sinc t| ^ p := by
      calc |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| ^ p
          ≤ (π / 2 * |Real.sinc t|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_g_le' (by positivity) ht') hp.le
        _ = (π / 2) ^ p * |Real.sinc t| ^ p := Real.mul_rpow (by positivity) (abs_nonneg _)
    refine le_B ?_ ?_
    · calc |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| ^ p
          ≤ (π / 2) ^ p * |Real.sinc t| ^ p := hg
        _ ≤ (π / 2) ^ p * 1 :=
            mul_le_mul_of_nonneg_left
              (le_trans (Real.rpow_le_rpow (abs_nonneg _) (Real.abs_sinc_le_one t) hp.le)
                (by rw [Real.one_rpow])) (by positivity)
        _ = (π / 2) ^ p := mul_one _
    · intro h1
      calc |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| ^ p
          ≤ (π / 2) ^ p * |Real.sinc t| ^ p := hg
        _ ≤ (π / 2) ^ p * |t| ^ (-(p)) :=
            mul_le_mul_of_nonneg_left (abs_sinc_pow_le hp h1) (by positivity)
  · simp only [Set.indicator_apply, ht, ite_false, abs_zero]
    exact B_nonneg p t

/-! ### Dominated convergence -/

/-- `2N + 1 → ∞`. -/
lemma order_tendsto_atTop : Tendsto (fun N : ℕ => ((2 * N + 1 : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [Ici_mem_atTop (max 0 ⌈b⌉₊)] with N hN
  have h1 : ((⌈b⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have h2 : b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.le_ceil b
  push_cast
  linarith

/-- Eventually, a fixed `t` lies in the rescaled interval `(-(2N+1)π/2, (2N+1)π/2)`. -/
lemma eventually_mem {t : ℝ} : ∀ᶠ N in atTop,
    t ∈ Ioc (-(((2 * N + 1 : ℕ) : ℝ) * π / 2)) (((2 * N + 1 : ℕ) : ℝ) * π / 2) := by
  filter_upwards [tendsto_atTop.1 order_tendsto_atTop (2 * (max t (-t) + 1))] with N hN
  rw [Set.mem_Ioc]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi2 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
  have hL : t ≤ max t (-t) := le_max_left _ _
  have hR : -t ≤ max t (-t) := le_max_right _ _
  constructor <;> nlinarith

/-- Measurability of the rescaled integrand. -/
lemma measurable_F {p : ℝ} (hp : 0 ≤ p) (N : ℕ) : Measurable (F p N) := by
  unfold F
  refine Measurable.indicator ?_ measurableSet_Ioc
  exact (Real.continuous_rpow_const (q := p) hp).measurable.comp
    ((Real.continuous_sinc.measurable).div
      (Real.continuous_sinc.measurable.comp (measurable_id.div_const _))).abs

/-- Pointwise convergence of the rescaled integrands to `|sinc t|^p`. -/
lemma tendsto_F {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    Tendsto (fun N : ℕ => F p N t) atTop (𝓝 (|Real.sinc t| ^ p)) := by
  have h1 : Tendsto (fun N : ℕ => t / ((2 * N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    order_tendsto_atTop.const_div_atTop t
  have h2 := Real.continuous_sinc.continuousAt.tendsto.comp h1
  have h3 : Tendsto (fun N : ℕ => Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))) atTop
      (𝓝 (Real.sinc t / Real.sinc 0)) := tendsto_const_nhds.div h2 (by simp)
  have h4 : Tendsto (fun N : ℕ => |Real.sinc t / Real.sinc (t / ((2 * N + 1 : ℕ) : ℝ))| ^ p) atTop
      (𝓝 (|Real.sinc t| ^ p)) := by
    convert (Real.continuous_rpow_const (q := p) hp).continuousAt.tendsto.comp h3.abs using 1 <;>
      simp [Function.comp_def]
  refine Tendsto.congr' ?_ h4
  filter_upwards [eventually_mem (t := t)] with N hN
  simp only [F, Set.indicator_apply, hN, ite_true]

/-- **Dominated convergence.** `∫ F_N → ∫ |sinc|^p`. -/
lemma tendsto_integral_F {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ => ∫ t, F p N t) atTop (𝓝 (∫ t, |Real.sinc t| ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  refine tendsto_integral_of_dominated_convergence (B p) ?_ (integrable_B hp) ?_ ?_
  · exact fun N => (measurable_F hp0 N).aestronglyMeasurable
  · refine fun N => Filter.Eventually.of_forall (fun t => ?_)
    simpa [Real.norm_eq_abs] using abs_F_le_B (lt_trans zero_lt_one hp) N t
  · exact Filter.Eventually.of_forall (tendsto_F hp0)

/-- The integral of the even function `|sinc|^p`. -/
lemma integral_sinc_pow_even (p : ℝ) :
    (∫ t, |Real.sinc t| ^ p) = 2 * (∫ t in Ioi 0, |Real.sinc t| ^ p) := by
  rw [← integral_comp_abs (f := fun t => |Real.sinc t| ^ p)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [] with x
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), Real.sinc_neg]

/-- `|sinc|^p` is integrable on `(0, ∞)`. -/
lemma integrableOn_Ioi_sinc_pow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t => |Real.sinc t| ^ p) (Ioi 0) volume := by
  have h := (integrable_B hp).mono (f := fun t => |Real.sinc t| ^ p) ?_ ?_
  exact h.integrableOn
  · exact ((Real.continuous_rpow_const (q := p) (show 0 ≤ p by linarith)).measurable.comp
      Real.continuous_sinc.measurable.abs).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (B_nonneg p t)] using abs_sinc_pow_le_B (lt_trans zero_lt_one hp) t

/-- Positivity of `∫₀^∞ |sinc|^p`. -/
lemma integral_sinc_pow_pos {p : ℝ} (hp : 1 < p) : 0 < ∫ t in Ioi 0, |Real.sinc t| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hcont : ContinuousOn (fun t => |Real.sinc t| ^ p) (Icc 1 2) :=
    (Real.continuous_sinc.continuousOn).abs.rpow_const (fun x _ => Or.inr hp0)
  have hs1 : Real.sinc 1 ≠ 0 := by
    rw [Real.sinc_of_ne_zero one_ne_zero]
    have hpi : (1 : ℝ) < π := lt_of_lt_of_le one_lt_two Real.two_le_pi
    have : 0 < Real.sin 1 := Real.sin_pos_of_mem_Ioo (mem_Ioo.2 ⟨one_pos, hpi⟩)
    positivity
  have hpos : 0 < ∫ t in (1:ℝ)..2, |Real.sinc t| ^ p :=
    intervalIntegral.integral_pos one_lt_two hcont (fun t _ => Real.rpow_nonneg (abs_nonneg _) _)
      ⟨1, mem_Icc.2 ⟨le_rfl, by norm_num⟩,
        Real.rpow_pos_of_pos (abs_pos.2 hs1) p⟩
  have hle : (∫ t in Ioc (1:ℝ) 2, |Real.sinc t| ^ p) ≤ ∫ t in Ioi 0, |Real.sinc t| ^ p := by
    refine setIntegral_mono_set (integrableOn_Ioi_sinc_pow hp)
      (Filter.Eventually.of_forall (fun t => Real.rpow_nonneg (abs_nonneg _) _)) ?_
    exact Filter.Eventually.of_forall (fun t ht =>
      mem_Ioi.2 (lt_trans zero_lt_one (mem_Ioc.1 ht).1))
  rw [← intervalIntegral.integral_of_le (a := (1:ℝ)) (b := (2:ℝ)) one_lt_two.le] at hle
  linarith

/-- The constant `c_p = 2^(1-1/p) ((2/π) ∫₀^∞ |sinc t|^p dt)^(1/p)`. -/
noncomputable def cP (p : ℝ) : ℝ :=
  2 ^ (1 - 1 / p) * ((2 / π) * ∫ t in Ioi 0, |Real.sinc t| ^ p) ^ (1 / p)

lemma integral_sinc_pow_nonneg (p : ℝ) : 0 ≤ ∫ t in Ioi 0, |Real.sinc t| ^ p :=
  integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

lemma cP_pos {p : ℝ} (hp : 1 < p) : 0 < cP p := by
  unfold cP
  exact mul_pos (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) _)
    (Real.rpow_pos_of_pos
      (mul_pos (show 0 < 2 / π by positivity) (integral_sinc_pow_pos hp)) _)

lemma cP_pow {p : ℝ} (hp : 0 < p) :
    cP p ^ p = 2 ^ (p - 1) * ((2 / π) * ∫ t in Ioi 0, |Real.sinc t| ^ p) := by
  have hA : 0 ≤ (2 / π) * ∫ t in Ioi 0, |Real.sinc t| ^ p :=
    mul_nonneg (by positivity) (integral_sinc_pow_nonneg p)
  unfold cP
  have h1 : (1 - 1 / p) * p = p - 1 := by
    field_simp
  have h2 : (1 / p) * p = 1 := one_div_mul_cancel hp.ne'
  rw [Real.mul_rpow (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _)
      (Real.rpow_nonneg hA _), ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ← Real.rpow_mul hA, h1, h2, Real.rpow_one]

/-! ### The main theorem -/

/-- **Asymptotics of the `p`-th power of the norm.** -/
theorem tendsto_norm_pow_div {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ => (∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) / (N : ℝ) ^ (p - 1))
      atTop (𝓝 (cP p ^ p)) := by
  have key := tendsto_integral_F hp
  have hEq : ∀ N : ℕ, 1 ≤ N →
      (∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) / (N : ℝ) ^ (p - 1)
        = (((2 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (p - 1) * ((∫ t, F p N t) / π) := by
    intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hM : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    have hN1 : 0 ≤ ((N : ℝ) : ℝ) := by positivity
    rw [integral_Ioc_eq N p (le_trans zero_le_one hp.le), Real.div_rpow (le_of_lt hM) hN1,
      Real.rpow_sub hM,
      Real.rpow_one]
    simp only [div_eq_inv_mul, mul_inv_rev]
    ring
  have h2' : Tendsto (fun N : ℕ => (2 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (2 + 0)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ => ((2 * N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 2) := by
    refine Tendsto.congr' ?_ (by simpa using h2')
    filter_upwards [Ici_mem_atTop 1] with N hN
    have hN1 : 1 ≤ N := hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  have h3 : Tendsto (fun N : ℕ => (((2 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (p - 1)
      * ((∫ t, F p N t) / π)) atTop (𝓝 (2 ^ (p - 1) * ((∫ t, |Real.sinc t| ^ p) / π))) :=
    ((Real.continuous_rpow_const (q := p - 1) (show 0 ≤ p - 1 by linarith)).continuousAt.tendsto.comp
      h2).mul (key.div_const π)
  have hval : 2 ^ (p - 1) * ((∫ t, |Real.sinc t| ^ p) / π) = cP p ^ p := by
    rw [integral_sinc_pow_even, cP_pow (lt_trans zero_lt_one hp)]
    congr 1
    simp only [div_eq_inv_mul]
    ring
  have hfinal : Tendsto (fun N : ℕ => (((2 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (p - 1)
      * ((∫ t, F p N t) / π)) atTop (𝓝 (cP p ^ p)) := by
    rw [← hval]
    exact h3
  refine Tendsto.congr' ?_ hfinal
  filter_upwards [Ici_mem_atTop 1] with N hN
  exact (hEq N hN).symm

/-- Lebesgue measure on one period `[0, 1)` of the torus `ℝ / ℤ`. -/
noncomputable def torusMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

lemma lpNorm_dirichletKernel {p : ℝ} (hp : 0 < p) (N : ℕ) :
    lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure
      = (∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) ^ (1 / p) := by
  unfold torusMeasure
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
    (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith) (by simp)
    ((continuous_dirichletKernel N).aestronglyMeasurable)]
  rw [ENNReal.toReal_ofReal hp.le]
  simp only [one_div]

/-- **Precise asymptotics of the `L^p` norm of the Dirichlet kernel**:
`‖D_N‖_p = c_p · N^(1 - 1/p) · (1 + o(1))` for `1 < p < ∞`. -/
theorem main (p : ℝ) (hp : 1 < p) :
    Tendsto (fun N : ℕ =>
      lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure
        / (cP p * (N : ℝ) ^ (1 - 1 / p)))
      atTop (𝓝 1) := by
  have hc := cP_pos hp
  have key := tendsto_norm_pow_div hp
  have hlim : Tendsto (fun N : ℕ =>
      ((∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) / (N : ℝ) ^ (p - 1)) ^ (1 / p)) atTop
      (𝓝 ((cP p ^ p) ^ (1 / p))) :=
    (Real.continuous_rpow_const (q := 1 / p) (by positivity)).continuousAt.tendsto.comp key
  have hval : (cP p ^ p) ^ (1 / p) / cP p = 1 := by
    rw [← Real.rpow_mul hc.le p (1 / p), mul_one_div_cancel (lt_trans zero_lt_one hp).ne',
      Real.rpow_one, div_self hc.ne']
  have hfinal : Tendsto (fun N : ℕ =>
      ((∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) / (N : ℝ) ^ (p - 1)) ^ (1 / p) / cP p)
      atTop (𝓝 1) := by
    have h := hlim.div_const (cP p)
    rwa [hval] at h
  have hid : ∀ N : ℕ, 1 ≤ N →
      lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure / (cP p * (N : ℝ) ^ (1 - 1 / p))
        = ((∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) / (N : ℝ) ^ (p - 1)) ^ (1 / p)
          / cP p := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hI0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p :=
      integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by
      field_simp
    have hpow : ((N : ℝ) ^ (p - 1)) ^ (1 / p) = (N : ℝ) ^ (1 - 1 / p) := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ (N : ℝ)) (p - 1) (1 / p), hexp]
    rw [lpNorm_dirichletKernel (lt_trans zero_lt_one hp) N, ← hpow]
    calc (∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) ^ (1 / p)
          / (cP p * ((N : ℝ) ^ (p - 1)) ^ (1 / p))
        = ((∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) ^ (1 / p)
          / ((N : ℝ) ^ (p - 1)) ^ (1 / p)) / cP p := by
            rw [mul_comm]
            exact div_mul_eq_div_div _ _ _
      _ = ((∫ x in Ioc (0:ℝ) 1, ‖dirichletKernel N x‖ ^ p) / (N : ℝ) ^ (p - 1)) ^ (1 / p)
          / cP p := by rw [Real.div_rpow hI0 (by positivity)]
  refine Tendsto.congr' ?_ hfinal
  filter_upwards [Ici_mem_atTop 1] with N hN
  exact (hid N hN).symm

/-- Equivalent form: `‖D_N‖_p / N^(1 - 1/p) → c_p`. -/
theorem main' (p : ℝ) (hp : 1 < p) :
    Tendsto (fun N : ℕ =>
      lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure / (N : ℝ) ^ (1 - 1 / p))
      atTop (𝓝 (cP p)) := by
  have hc := cP_pos hp
  have h' : Tendsto (fun N : ℕ =>
      (lpNorm (dirichletKernel N) (ENNReal.ofReal p) torusMeasure / (N : ℝ) ^ (1 - 1 / p)) / cP p)
      atTop (𝓝 1) := by
    simpa only [mul_comm, div_mul_eq_div_div] using main p hp
  refine Tendsto.congr' ?_ (by simpa only [one_mul] using h'.mul_const (cP p))
  filter_upwards [] with N
  exact div_mul_cancel₀ _ hc.ne'

end TLMC.P00000000066
