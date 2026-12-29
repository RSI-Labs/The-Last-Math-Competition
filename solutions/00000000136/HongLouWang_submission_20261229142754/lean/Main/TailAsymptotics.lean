import Mathlib
import Main.PrimeBounds
import Main.FourierDensity
import Main.RademacherSeries

/-!
# Strict Positivity Everywhere and Sharp Triple-Exponential Tail Decay

We prove two complementary results on the everywhere continuous probability density
`rademacherPrimeDensity : ℝ → ℝ` of the Rademacher prime series `S = ∑ ± 1 / p_n`:

1. **Pointwise Triple-Exponential Upper Bound**:
   Since `t ↦ |t| * ‖charFun rademacherPrimeLaw t‖` is integrable on `ℝ`, `rademacherPrimeDensity`
   is globally `L`-Lipschitz. Combining global Lipschitz continuity with the Chernoff bound
   `ℙ(S > x) ≤ exp(-λ x + ∑' n, log cosh(λ / p_n))` and the Mertens upper bound on
   `∑_{p ≤ λ} 1 / p` yields, for every `ε > 0` and all sufficiently large `|x|`,
   `rademacherPrimeDensity x ≤ exp(-exp(exp((1 - ε) * |x|)))`.

2. **Everywhere Strict Positivity and Pointwise Triple-Exponential Lower Bound**:
   Splitting `S = S_{A_m} + S_{B_m}` into independent subseries (`B_m = {n | m ∣ n}`,
   `A_m = {n | ¬(m ∣ n)}`), `S_{B_m}` has a fixed continuous bounded density `f_{B_m} ≥ c₀ > 0`
   on `[u₀ - δ₀, u₀ + δ₀]`. Convolving with `S_{A_m}` and combining a greedy prefix sign choice
   with a sub-Gaussian tail bound gives:
   * `∀ x : ℝ, 0 < rademacherPrimeDensity x`;
   * for every `ε > 0` and all sufficiently large `|x|`,
     `exp(-exp(exp((1 + ε) * |x|))) ≤ rademacherPrimeDensity x`.

Combining both bounds yields the sharp asymptotic
`lim_{|x| → ∞} log (log (log (1 / rademacherPrimeDensity x))) / |x| = 1`.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Complex
open scoped Classical Topology ENNReal NNReal

namespace TLMC.P00000000136

private lemma ennreal_ofReal_one_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ## Section 1: Global Lipschitz continuity of `rademacherPrimeDensity` -/

/-- First-moment integrability `∫ |t| * ‖charFun rademacherPrimeLaw t‖ dt < ∞`, which makes the
inverse Fourier density globally Lipschitz. -/
lemma integrable_abs_mul_charFun_rademacherPrimeLaw :
    Integrable (fun t : ℝ => |t| * ‖charFun rademacherPrimeLaw t‖) volume := by
  obtain ⟨X₀, hX₀4, hprimes⟩ := eventually_primeCounting_three_mul_sub
  set γ : ℝ := Real.cos (1 / 3)
  obtain ⟨_, hγ_pos, hγ_lt1⟩ := abs_cos_le_cos_one_third (u := 1 / 3)
    (by rw [abs_of_pos (by norm_num)]) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt1
  set c₁ : ℝ := (-Real.log γ) / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hlim_log : Tendsto (fun u : ℝ => Real.log u ^ 2 / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1
    (hlim_log.eventually (ge_mem_nhds (by positivity : 0 < c₁ / 3)))
  set T := max (max X₀ T₁) 4
  have hT4 : (4 : ℝ) ≤ T := le_max_right _ _
  set C_dom : ℝ := max (T * (1 + T ^ 2)) 2
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => |t| * ‖charFun rademacherPrimeLaw t‖) volume :=
    (continuous_abs.mul (continuous_charFun_real rademacherPrimeLaw).norm).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul C_dom).mono' hmeas (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases htT : |t| ≤ T
  · have hnorm1 : ‖charFun rademacherPrimeLaw t‖ ≤ 1 := norm_charFun_le_one t
    have htsq : 1 + t ^ 2 ≤ 1 + T ^ 2 := by
      rw [← sq_abs t]; gcongr
    have h1 : (1 : ℝ) ≤ (1 + T ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]; linarith
    have hT_nonneg : 0 ≤ T := by linarith
    calc
      |t| * ‖charFun rademacherPrimeLaw t‖
        ≤ T * 1 := mul_le_mul htT hnorm1 (norm_nonneg _) hT_nonneg
      _ ≤ T * ((1 + T ^ 2) * (1 + t ^ 2)⁻¹) := by
          rw [mul_one]; exact le_mul_of_one_le_right hT_nonneg h1
      _ = (T * (1 + T ^ 2)) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ C_dom * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have ht_gt : T < |t| := not_le.1 htT
    have ht_pos : 0 < |t| := lt_of_lt_of_le (by linarith) ht_gt.le
    have hlogt_pos : 0 < Real.log |t| :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) (hT4.trans ht_gt.le))
    obtain ⟨hcount_diff, hcount_mono⟩ :=
      hprimes |t| (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_gt.le)
    let I := Finset.Ico (Nat.primeCounting ⌊|t|⌋₊) (Nat.primeCounting ⌊3 * |t|⌋₊)
    have hI_card : (1 / 2 : ℝ) * |t| / Real.log |t| ≤ (I.card : ℝ) := by
      have hcard : (I.card : ℝ) =
          (Nat.primeCounting ⌊3 * |t|⌋₊ : ℝ) - (Nat.primeCounting ⌊|t|⌋₊ : ℝ) := by
        dsimp [I]
        rw [Nat.card_Ico, Nat.cast_sub hcount_mono]
      linarith
    have hprod_le : ∀ N ≥ Nat.primeCounting ⌊3 * |t|⌋₊,
        ‖∏ n ∈ Finset.range N,
          (if True then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1)‖ ≤
        γ ^ I.card := by
      intro N hN
      rw [Complex.norm_prod]
      have hsub : I ⊆ Finset.range N := by
        intro n hn
        exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_Ico.1 hn).2 hN)
      have hfac_nonneg : ∀ n, 0 ≤ ‖if True then
          ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖ := fun _ => norm_nonneg _
      have hfac_le1 : ∀ n ∈ Finset.range N \ I,
          ‖if True then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖ ≤ 1 := by
        intro n _
        simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      have hfac_I : ∀ n ∈ I,
          ‖if True then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖ ≤ γ := by
        intro n hn
        simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨hp_lo, hp_hi⟩ := nthPrime_mem_Ioc_of_mem_Ico ht_pos.le hn
        have hp_pos := nthPrime_pos n
        have habs_arg : |t / (nthPrime n : ℝ)| = |t| / (nthPrime n : ℝ) := by
          rw [abs_div, abs_of_pos hp_pos]
        refine (abs_cos_le_cos_one_third ?_ ?_).1
        · rw [habs_arg, le_div_iff₀ hp_pos]; linarith
        · rw [habs_arg, div_le_one hp_pos]; exact hp_lo.le
      rw [← Finset.prod_sdiff hsub]
      calc
        (∏ n ∈ Finset.range N \ I,
            ‖if True then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖) *
          (∏ n ∈ I,
            ‖if True then ((Real.cos (t / (nthPrime n : ℝ)) : ℝ) : ℂ) else 1‖)
          ≤ 1 * (∏ _n ∈ I, γ) := by
            refine mul_le_mul (Finset.prod_le_one₀ (fun n _ => hfac_nonneg n) hfac_le1)
              (Finset.prod_le_prod₀ (fun n _ => hfac_nonneg n) hfac_I)
              (Finset.prod_nonneg fun n _ => hfac_nonneg n) zero_le_one
        _ = γ ^ I.card := by simp
    have hnorm_lim := (isRademacherSeq_coinSign.tendsto_charFun_subseries (fun _ => True) t).norm
    have hchar_le_γ : ‖charFun rademacherPrimeLaw t‖ ≤ γ ^ I.card :=
      le_of_tendsto hnorm_lim (Filter.eventually_atTop.2 ⟨_, hprod_le⟩)
    have hlog_sq : Real.log |t| ^ 2 / |t| ≤ c₁ / 3 :=
      hT₁ |t| (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_gt.le)
    have h3log : 3 * Real.log |t| ≤ c₁ * |t| / Real.log |t| := by
      have h1 : 3 * Real.log |t| ^ 2 ≤ c₁ * |t| := by
        have := (div_le_iff₀ ht_pos).1 hlog_sq
        linarith
      rw [le_div_iff₀ hlogt_pos]
      nlinarith [sq (Real.log |t|)]
    have hγ_pow : γ ^ I.card ≤ (|t| ^ 3)⁻¹ := by
      have h1 : γ ^ I.card = Real.exp ((I.card : ℝ) * Real.log γ) := by
        rw [← Real.exp_log (pow_pos hγ_pos I.card), Real.log_pow]
      have h2 : (|t| ^ 3)⁻¹ = Real.exp (-3 * Real.log |t|) := by
        rw [← Real.exp_log (inv_pos.2 (pow_pos ht_pos 3)), Real.log_inv, Real.log_pow]
        congr 1
        push_cast
        ring
      rw [h1, h2, Real.exp_le_exp]
      have hmul_neg : (I.card : ℝ) * Real.log γ ≤
          ((1 / 2 : ℝ) * |t| / Real.log |t|) * Real.log γ :=
        mul_le_mul_of_nonpos_right hI_card hlogγ_neg.le
      have halg : ((1 / 2 : ℝ) * |t| / Real.log |t|) * Real.log γ =
          -(c₁ * |t| / Real.log |t|) := by
        dsimp [c₁]; ring
      linarith
    have ht_inv_sq : |t| * (|t| ^ 3)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have hrew : |t| * (|t| ^ 3)⁻¹ = (|t| ^ 2)⁻¹ := by
        field_simp [ht_pos.ne']
      rw [hrew]
      have h1 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by
        rw [← sq_abs t]
        have ht4 : (4 : ℝ) ≤ |t| := hT4.trans ht_gt.le
        nlinarith
      calc
        (|t| ^ 2)⁻¹ ≤ (2⁻¹ * (1 + t ^ 2))⁻¹ := by
          refine inv_anti₀ (by positivity) ?_; linarith
        _ = 2 * (1 + t ^ 2)⁻¹ := by rw [mul_inv, inv_inv]
    calc
      |t| * ‖charFun rademacherPrimeLaw t‖
        ≤ |t| * γ ^ I.card := mul_le_mul_of_nonneg_left hchar_le_γ ht_pos.le
      _ ≤ |t| * (|t| ^ 3)⁻¹ := mul_le_mul_of_nonneg_left hγ_pow ht_pos.le
      _ ≤ 2 * (1 + t ^ 2)⁻¹ := ht_inv_sq
      _ ≤ C_dom * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `rademacherPrimeDensity` is globally `L`-Lipschitz on `ℝ` for some `L > 0`. -/
lemma exists_lipschitz_rademacherPrimeDensity :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ,
      |rademacherPrimeDensity y - rademacherPrimeDensity x| ≤ L * |y - x| := by
  have hint_t := integrable_abs_mul_charFun_rademacherPrimeLaw
  have hint_char := integrable_charFun_rademacherPrimeLaw
  have hint_nonneg : 0 ≤ ∫ t : ℝ, |t| * ‖charFun rademacherPrimeLaw t‖ :=
    integral_nonneg fun t => by positivity
  set L : ℝ := (2 * Real.pi)⁻¹ * (∫ t : ℝ, |t| * ‖charFun rademacherPrimeLaw t‖) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL_pos, fun x y => ?_⟩
  have hint_pt : ∀ z : ℝ,
      Integrable (fun t : ℝ => cexp (-(t * z : ℝ) * I) * charFun rademacherPrimeLaw t) volume := by
    intro z
    refine hint_char.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
    · have hc : Continuous (fun t : ℝ => cexp (-(t * z : ℝ) * I)) := by fun_prop
      exact hc.aestronglyMeasurable.mul (continuous_charFun_real _).aestronglyMeasurable
    · have : (-(t * z : ℝ) : ℂ) * I = ((-(t * z) : ℝ) : ℂ) * I := by push_cast; rfl
      rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hdiff_complex :
      invFourierComplex rademacherPrimeLaw y - invFourierComplex rademacherPrimeLaw x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (cexp (-(t * y : ℝ) * I) - cexp (-(t * x : ℝ) * I)) *
          charFun rademacherPrimeLaw t := by
    unfold invFourierComplex
    rw [← mul_sub, ← integral_sub (hint_pt y) (hint_pt x)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    ring
  have hchord : ∀ t : ℝ,
      ‖(cexp (-(t * y : ℝ) * I) - cexp (-(t * x : ℝ) * I)) * charFun rademacherPrimeLaw t‖ ≤
      |y - x| * (|t| * ‖charFun rademacherPrimeLaw t‖) := by
    intro t
    have hfactor :
        cexp (-(t * y : ℝ) * I) - cexp (-(t * x : ℝ) * I) =
        cexp ((-(t * x) : ℝ) * I) * (cexp (I * ((-(t * (y - x)) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      have h1 : (-(t * x : ℝ) : ℂ) * I = ((-(t * x) : ℝ) : ℂ) * I := by push_cast; rfl
      have h2 : (-(t * y : ℝ) : ℂ) * I =
          ((-(t * x) : ℝ) : ℂ) * I + I * ((-(t * (y - x)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2]
    rw [norm_mul, hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hle := norm_exp_I_mul_ofReal_sub_one_le (x := -(t * (y - x)))
    rw [Real.norm_eq_abs, abs_neg, abs_mul] at hle
    calc
      ‖cexp (I * ((-(t * (y - x)) : ℝ) : ℂ)) - 1‖ * ‖charFun rademacherPrimeLaw t‖
        ≤ (|t| * |y - x|) * ‖charFun rademacherPrimeLaw t‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = |y - x| * (|t| * ‖charFun rademacherPrimeLaw t‖) := by ring
  calc
    |rademacherPrimeDensity y - rademacherPrimeDensity x|
      = |(invFourierComplex rademacherPrimeLaw y - invFourierComplex rademacherPrimeLaw x).re| := by
          rfl
    _ ≤ ‖invFourierComplex rademacherPrimeLaw y - invFourierComplex rademacherPrimeLaw x‖ :=
          Complex.abs_re_le_norm _
    _ = (2 * Real.pi)⁻¹ *
          ‖∫ t : ℝ, (cexp (-(t * y : ℝ) * I) - cexp (-(t * x : ℝ) * I)) *
            charFun rademacherPrimeLaw t‖ := by
          rw [hdiff_complex, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, |y - x| * (|t| * ‖charFun rademacherPrimeLaw t‖) := by
          gcongr
          exact norm_integral_le_of_norm_le (hint_t.const_mul |y - x|)
            (Eventually.of_forall hchord)
    _ = ((2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| * ‖charFun rademacherPrimeLaw t‖) * |y - x| := by
          rw [integral_const_mul]; ring
    _ ≤ L * |y - x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp [L]; linarith

/-! ## Section 2: Chernoff CGF bound and Triple-Exponential Density Upper Bound -/

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  have hsq : 1 ≤ Real.cosh u ^ 2 := by
    rw [Real.cosh_sq']
    linarith [sq_nonneg (Real.sinh u)]
  nlinarith [Real.cosh_pos u]

private lemma log_cosh_nonneg (u : ℝ) : 0 ≤ Real.log (Real.cosh u) :=
  Real.log_nonneg (one_le_cosh u)

private lemma log_cosh_le_half_sq (u : ℝ) : Real.log (Real.cosh u) ≤ u ^ 2 / 2 :=
  (Real.log_le_iff_le_exp (Real.cosh_pos u)).2 (Real.cosh_le_exp_half_sq u)

private lemma log_cosh_le_self {u : ℝ} (hu : 0 ≤ u) : Real.log (Real.cosh u) ≤ u := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos u), Real.cosh_eq]
  have hneg : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.2 (by linarith)
  linarith

private lemma summable_log_cosh_div_nthPrime (lam : ℝ) :
    Summable (fun n : ℕ => Real.log (Real.cosh (lam / (nthPrime n : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun n => log_cosh_nonneg _) (fun n => ?_)
    (summable_one_div_nthPrime_sq.mul_left (lam ^ 2 / 2))
  calc
    Real.log (Real.cosh (lam / (nthPrime n : ℝ)))
      ≤ (lam / (nthPrime n : ℝ)) ^ 2 / 2 := log_cosh_le_half_sq _
    _ = (lam ^ 2 / 2) * (1 / (nthPrime n : ℝ) ^ 2) := by ring

/-- Upper bound on the cumulant generating function `∑' n, log (cosh (λ / p_n))` for `λ ≥ 2`:
splitting at `p_n ≤ λ` and `p_n > λ` gives `≤ λ * (∑_{p ≤ ⌊λ⌋₊} 1 / p + 1)`. -/
private lemma tsum_log_cosh_div_nthPrime_le {lam : ℝ} (hlam : 2 ≤ lam) :
    (∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))) ≤
      lam * ((∑ p ∈ Nat.primesLE ⌊lam⌋₊, (1 / (p : ℝ))) + 1) := by
  have hlam_pos : 0 < lam := by linarith
  have hsumm := summable_log_cosh_div_nthPrime lam
  have hsumm_hi : Summable (fun n : ℕ =>
      if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      summable_one_div_nthPrime_sq
    split_ifs <;> [exact le_rfl; positivity]
  refine Summable.tsum_le_of_sum_le hsumm fun s => ?_
  have hterm : ∀ n ∈ s,
      Real.log (Real.cosh (lam / (nthPrime n : ℝ))) ≤
        (if nthPrime n ≤ ⌊lam⌋₊ then lam * (1 / (nthPrime n : ℝ)) else 0) +
        (lam ^ 2 / 2) * (if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) := by
    intro n _
    by_cases hle : nthPrime n ≤ ⌊lam⌋₊
    · have hnot : ¬(lam < (nthPrime n : ℝ)) := by
        have : (nthPrime n : ℝ) ≤ lam :=
          le_trans (by exact_mod_cast hle) (Nat.floor_le hlam_pos.le)
        linarith
      simp only [hle, hnot, ↓reduceIte, mul_zero, add_zero]
      rw [← div_eq_mul_one_div]
      exact log_cosh_le_self (div_nonneg hlam_pos.le (nthPrime_pos n).le)
    · have hgt : lam < (nthPrime n : ℝ) := by
        by_contra hnot
        have hle_real : (nthPrime n : ℝ) ≤ lam := not_lt.1 hnot
        exact hle (Nat.le_floor hle_real)
      simp only [hle, hgt, ↓reduceIte, zero_add]
      calc
        Real.log (Real.cosh (lam / (nthPrime n : ℝ)))
          ≤ (lam / (nthPrime n : ℝ)) ^ 2 / 2 := log_cosh_le_half_sq _
        _ = (lam ^ 2 / 2) * (1 / (nthPrime n : ℝ) ^ 2) := by ring
  have hlo_sum :
      (∑ n ∈ s, if nthPrime n ≤ ⌊lam⌋₊ then lam * (1 / (nthPrime n : ℝ)) else 0) ≤
        lam * ∑ p ∈ Nat.primesLE ⌊lam⌋₊, (1 / (p : ℝ)) := by
    rw [← sum_range_primeCounting_nthPrime (fun k => (1 / (k : ℝ))) ⌊lam⌋₊, Finset.mul_sum]
    have hsub : s.filter (fun n => nthPrime n ≤ ⌊lam⌋₊) ⊆
        Finset.range (Nat.primeCounting ⌊lam⌋₊) := by
      intro n hn
      exact Finset.mem_range.2
        ((nthPrime_lt_iff_lt_primeCounting n ⌊lam⌋₊).1 (Finset.mem_filter.1 hn).2)
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hhi_sum :
      (∑ n ∈ s, (lam ^ 2 / 2) *
          (if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0)) ≤ lam := by
    rw [← Finset.mul_sum]
    have h1 : (∑ n ∈ s, if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) ≤
        ∑' n : ℕ, (if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) :=
      hsumm_hi.sum_le_tsum s fun _ _ => by split_ifs <;> positivity
    have h2 := h1.trans (tsum_one_div_nthPrime_sq_gt_le hlam)
    calc
      (lam ^ 2 / 2) *
          (∑ n ∈ s, if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0)
        ≤ (lam ^ 2 / 2) * (2 / lam) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = lam := by field_simp [hlam_pos.ne']
  calc
    ∑ n ∈ s, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))
      ≤ ∑ n ∈ s,
          ((if nthPrime n ≤ ⌊lam⌋₊ then lam * (1 / (nthPrime n : ℝ)) else 0) +
           (lam ^ 2 / 2) *
            (if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0)) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ s, if nthPrime n ≤ ⌊lam⌋₊ then lam * (1 / (nthPrime n : ℝ)) else 0) +
        (∑ n ∈ s, (lam ^ 2 / 2) *
          (if lam < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0)) :=
        Finset.sum_add_distrib
    _ ≤ lam * (∑ p ∈ Nat.primesLE ⌊lam⌋₊, (1 / (p : ℝ))) + lam := add_le_add hlo_sum hhi_sum
    _ = lam * ((∑ p ∈ Nat.primesLE ⌊lam⌋₊, (1 / (p : ℝ))) + 1) := by ring

/-- Tail measure bound `rademacherPrimeLaw (x, ∞) ≤ exp (-λ x + ∑' n, log cosh (λ / p_n))` for all
`x : ℝ` and `λ ≥ 0`. -/
lemma rademacherPrimeLaw_Ioi_le (x : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    rademacherPrimeLaw (Set.Ioi x) ≤
      ENNReal.ofReal (Real.exp (-lam * x +
        ∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ))))) := by
  let X : ℕ → (ℕ → Bool) → ℝ := fun n ω => coinSign n ω / (nthPrime n : ℝ)
  have hX_meas : ∀ n, Measurable (X n) :=
    fun n => (measurable_coinSign n).div_const (nthPrime n : ℝ)
  have hX_indep : iIndepFun X rademacherMeasure := by
    have : X = fun n => (fun u : ℝ => u / (nthPrime n : ℝ)) ∘ coinSign n := by ext n ω; rfl
    rw [this]
    exact isRademacherSeq_coinSign.indep.comp _ (fun n => by fun_prop)
  have hX_int : ∀ n, Integrable (fun ω => Real.exp (lam * X n ω)) rademacherMeasure := by
    intro n
    refine integrable_exp_mul_of_mem_Icc (a := (-1 : ℝ)) (b := (1 : ℝ)) (hX_meas n).aemeasurable
      (Eventually.of_forall fun ω => ?_)
    have hcs : |coinSign n ω| = 1 := by
      dsimp [coinSign]; split_ifs <;> norm_num
    have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (two_le_nthPrime n)
    have habs : |X n ω| ≤ 1 := by
      dsimp [X]
      rw [abs_div, hcs, abs_of_pos (nthPrime_pos n)]
      exact div_le_one_of_le₀ hp1 (by positivity)
    exact abs_le.1 habs
  have hX_cgf : ∀ n, cgf (X n) rademacherMeasure lam =
      Real.log (Real.cosh (lam / (nthPrime n : ℝ))) := by
    intro n
    unfold cgf mgf
    have hval := integral_comp_of_map_eq_signLaw (measurable_coinSign n) (q := 1 / 2)
      (by norm_num) (by norm_num) (isRademacherSeq_coinSign.map_eq n)
      (g := fun u : ℝ => Real.exp (lam * (u / (nthPrime n : ℝ)))) (by fun_prop)
    have h1 : lam * ((1 : ℝ) / (nthPrime n : ℝ)) = lam / (nthPrime n : ℝ) := by ring
    have h2 : lam * ((-1 : ℝ) / (nthPrime n : ℝ)) = -(lam / (nthPrime n : ℝ)) := by ring
    change Real.log (∫ ω, Real.exp (lam * (coinSign n ω / (nthPrime n : ℝ))) ∂rademacherMeasure) = _
    rw [hval, smul_eq_mul, smul_eq_mul, h1, h2, Real.cosh_eq]
    congr 1
    ring
  -- Chernoff bound on every finite partial sum `∑_{n < N} X_n`
  set B := ENNReal.ofReal (Real.exp (-lam * x +
    ∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))))
  have hN_bound : ∀ N : ℕ,
      rademacherMeasure {ω | x ≤ ∑ n ∈ Finset.range N, X n ω} ≤ B := by
    intro N
    have hsum_int : Integrable (fun ω => Real.exp (lam * (∑ n ∈ Finset.range N, X n) ω))
        rademacherMeasure :=
      hX_indep.integrable_exp_mul_sum hX_meas (fun n _ => hX_int n)
    have hcher := measure_ge_le_exp_cgf (μ := rademacherMeasure)
      (X := ∑ n ∈ Finset.range N, X n) x hlam hsum_int
    rw [hX_indep.cgf_sum hX_meas (fun n _ => hX_int n)] at hcher
    simp_rw [hX_cgf] at hcher
    have hle_tsum :
        ∑ n ∈ Finset.range N, Real.log (Real.cosh (lam / (nthPrime n : ℝ))) ≤
        ∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ))) :=
      (summable_log_cosh_div_nthPrime lam).sum_le_tsum _ fun _ _ => log_cosh_nonneg _
    have hreal_le :
        rademacherMeasure.real {ω | x ≤ ∑ n ∈ Finset.range N, X n ω} ≤
        Real.exp (-lam * x + ∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))) := by
      simpa only [Finset.sum_apply] using hcher.trans (Real.exp_le_exp.2 (by linarith))
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal_le
  -- Pass `N → ∞` via monotone union of intersections
  let S₀ := subseriesSum coinSign (fun _ => True)
  rw [rademacherPrimeLaw,
    Measure.map_apply_of_aemeasurable isRademacherPrimeSeries_canonical.aemeasurable
      measurableSet_Ioi]
  let A : ℕ → Set (ℕ → Bool) := fun M₀ =>
    ⋂ (N : ℕ) (_ : M₀ ≤ N), {ω | x ≤ ∑ n ∈ Finset.range N, X n ω}
  have hA_mono : Monotone A := by
    intro M₁ M₂ h12 ω hω
    simp only [A, Set.mem_iInter] at hω ⊢
    exact fun N hN => hω N (le_trans h12 hN)
  have hA_le : ∀ M₀ : ℕ, rademacherMeasure (A M₀) ≤ B := by
    intro M₀
    refine (measure_mono ?_).trans (hN_bound M₀)
    intro ω hω
    simp only [A, Set.mem_iInter] at hω
    exact hω M₀ le_rfl
  let E_bad : Set (ℕ → Bool) :=
    {ω | ¬ Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 (S₀ ω))}
  have hbad_zero : rademacherMeasure E_bad = 0 :=
    ae_iff.1 isRademacherPrimeSeries_canonical.ae_tendsto
  have hsub : S₀ ⁻¹' Set.Ioi x ⊆ E_bad ∪ ⋃ M₀ : ℕ, A M₀ := by
    intro ω hω
    by_cases hconv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 (S₀ ω))
    · right
      have hev : ∀ᶠ N : ℕ in atTop, x < ∑ n ∈ Finset.range N, X n ω :=
        hconv.eventually (lt_mem_nhds hω)
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
      refine Set.mem_iUnion.2 ⟨M₀, ?_⟩
      simp only [A, Set.mem_iInter]
      exact fun N hN => (hM₀ N hN).le
    · exact Or.inl hconv
  calc
    rademacherMeasure (S₀ ⁻¹' Set.Ioi x)
      ≤ rademacherMeasure (E_bad ∪ ⋃ M₀ : ℕ, A M₀) := measure_mono hsub
    _ ≤ rademacherMeasure E_bad + rademacherMeasure (⋃ M₀ : ℕ, A M₀) := measure_union_le _ _
    _ = ⨆ M₀ : ℕ, rademacherMeasure (A M₀) := by
        rw [hbad_zero, zero_add, hA_mono.measure_iUnion]
    _ ≤ B := iSup_le hA_le

/-- Pointwise exponential moment upper bound on `rademacherPrimeDensity`:
there exists `L > 0` such that for all `x : ℝ` and all `λ ≥ 0`,
`rademacherPrimeDensity x ^ 2 ≤ 4 * L * exp (-λ * |x| + ∑' n, log cosh (λ / p_n))`. -/
lemma exists_rademacherPrimeDensity_sq_le :
    ∃ L : ℝ, 0 < L ∧ ∀ (x : ℝ) {lam : ℝ}, 0 ≤ lam →
      rademacherPrimeDensity x ^ 2 ≤
        4 * L * Real.exp (-lam * |x| +
          ∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))) := by
  obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_rademacherPrimeDensity
  refine ⟨L, hL_pos, fun x {lam} hlam => ?_⟩
  -- Suffices to prove for `z := |x|` since `rademacherPrimeDensity` is even
  set z : ℝ := |x|
  have hfz_eq : rademacherPrimeDensity z = rademacherPrimeDensity x := by
    dsimp [z]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, rademacherPrimeDensity_even]
  rw [← hfz_eq]
  have hfz_nn : 0 ≤ rademacherPrimeDensity z :=
    hasContinuousDensity_rademacherPrimeLaw.nonneg z
  rcases eq_or_lt_of_le hfz_nn with hzero | hfz_pos
  · rw [← hzero]
    norm_num
    positivity
  · set δ : ℝ := rademacherPrimeDensity z / (2 * L)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hlower_on_Ioc : ∀ y ∈ Set.Ioc z (z + δ),
        rademacherPrimeDensity z / 2 ≤ rademacherPrimeDensity y := by
      intro y hy
      rw [Set.mem_Ioc] at hy
      have habs : |y - z| ≤ δ := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hdiff := hLip z y
      have h1 : rademacherPrimeDensity z - rademacherPrimeDensity y ≤ L * δ := by
        have := (abs_le.1 hdiff).1
        have hmul : L * |y - z| ≤ L * δ := mul_le_mul_of_nonneg_left habs hL_pos.le
        linarith
      have hLδ : L * δ = rademacherPrimeDensity z / 2 := by
        dsimp [δ]; field_simp [hL_pos.ne']
      linarith
    have hmeas_Ioc : MeasurableSet (Set.Ioc z (z + δ)) := measurableSet_Ioc
    have hvol_le :
        ENNReal.ofReal (rademacherPrimeDensity z ^ 2 / (4 * L)) ≤
          rademacherPrimeLaw (Set.Ioi z) := by
      have hprod : ENNReal.ofReal (rademacherPrimeDensity z ^ 2 / (4 * L)) =
          ENNReal.ofReal (rademacherPrimeDensity z / 2) * volume (Set.Ioc z (z + δ)) := by
        rw [Real.volume_Ioc, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [δ]
        ring
      rw [hprod]
      calc
        ENNReal.ofReal (rademacherPrimeDensity z / 2) * volume (Set.Ioc z (z + δ))
          = ∫⁻ _y in Set.Ioc z (z + δ),
              ENNReal.ofReal (rademacherPrimeDensity z / 2) ∂volume := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ y in Set.Ioc z (z + δ),
              ENNReal.ofReal (rademacherPrimeDensity y) ∂volume :=
              setLIntegral_mono
                hasContinuousDensity_rademacherPrimeLaw.continuous.measurable.ennreal_ofReal
                fun y hy => ENNReal.ofReal_le_ofReal (hlower_on_Ioc y hy)
        _ = rademacherPrimeLaw (Set.Ioc z (z + δ)) := by
              rw [hasContinuousDensity_rademacherPrimeLaw.map_eq,
                withDensity_apply _ hmeas_Ioc]
        _ ≤ rademacherPrimeLaw (Set.Ioi z) :=
              measure_mono Set.Ioc_subset_Ioi_self
    have htail := hvol_le.trans (rademacherPrimeLaw_Ioi_le z hlam)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htail
    have h4L : 0 < 4 * L := by positivity
    have := (div_le_iff₀ h4L).1 hreal
    linarith

/-- **Pointwise Triple-Exponential Upper Bound**:
For every `ε > 0`, for all sufficiently large `|x|`,
`rademacherPrimeDensity x ≤ exp (-exp (exp ((1 - ε) * |x|)))`. -/
theorem rademacherPrimeDensity_upper_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, Real.exp 1 < X₀ ∧ ∀ x : ℝ, X₀ ≤ |x| →
      rademacherPrimeDensity x ≤ Real.exp (-Real.exp (Real.exp ((1 - ε) * |x|))) := by
  obtain ⟨L, hL_pos, hsq⟩ := exists_rademacherPrimeDensity_sq_le
  set η : ℝ := min (ε / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_eps : 2 * η ≤ ε := by
    have : η ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨C, hC_pos, hMertens⟩ := sum_primesLE_one_div_bounds hη_pos
  -- Choose threshold `X₀` large enough that:
  -- (1) `lam(x) := exp (exp ((|x| - C - 5) / (1 + η))) ≥ max 2 (Real.log (4 * L + 1))`,
  -- (2) `((|x| - C - 5) / (1 + η)) ≥ (1 - ε) * |x|`.
  have h1η_pos : 0 < 1 + η := by linarith
  have hcoeff : 1 - ε < 1 / (1 + η) := by
    rw [lt_div_iff₀ h1η_pos]
    have h1 : (1 - ε) * (1 + η) = 1 - ε + η - ε * η := by ring
    have h2 : 0 < ε * η := mul_pos hε hη_pos
    linarith
  set gap : ℝ := 1 / (1 + η) - (1 - ε)
  have hgap_pos : 0 < gap := sub_pos.2 hcoeff
  set X₁ : ℝ := ((C + 5) / (1 + η) + 1) / gap
  set X₂ : ℝ := C + 5 + (1 + η) * (Real.log (Real.log (max 2 (4 * L + 1)) + 1) + 1)
  set X₀ : ℝ := max (max (Real.exp 1 + 1) X₁) X₂
  have hX₀_gt : Real.exp 1 < X₀ :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀_gt, fun x hx => ?_⟩
  set u : ℝ := (|x| - C - 5) / (1 + η)
  set lam : ℝ := Real.exp (Real.exp u)
  have hu_ge_log : Real.log (Real.log (max 2 (4 * L + 1)) + 1) + 1 ≤ u := by
    have hx2 : X₂ ≤ |x| := le_trans (le_max_right _ _) hx
    dsimp [u, X₂] at hx2 ⊢
    rw [le_div_iff₀ h1η_pos]
    linarith
  have hexpu_ge : Real.log (max 2 (4 * L + 1)) + 1 ≤ Real.exp u := by
    have hpos : 0 < Real.log (max 2 (4 * L + 1)) + 1 := by
      have : (1 : ℝ) ≤ max 2 (4 * L + 1) := le_trans (by norm_num) (le_max_left _ _)
      have hlog_nn : 0 ≤ Real.log (max 2 (4 * L + 1)) := Real.log_nonneg this
      linarith
    calc
      Real.log (max 2 (4 * L + 1)) + 1
        = Real.exp (Real.log (Real.log (max 2 (4 * L + 1)) + 1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp u := Real.exp_le_exp.2 (by linarith)
  have hlam_ge_max : max 2 (4 * L + 1) ≤ lam := by
    have hpos : 0 < max (2 : ℝ) (4 * L + 1) := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    calc
      max 2 (4 * L + 1) = Real.exp (Real.log (max 2 (4 * L + 1))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (Real.exp u) := Real.exp_le_exp.2 (by linarith)
  have hlam2 : 2 ≤ lam := le_trans (le_max_left _ _) hlam_ge_max
  have h4L_le_exp2lam : 4 * L ≤ Real.exp (2 * lam) := by
    have h1 : 4 * L + 1 ≤ lam := le_trans (le_max_right _ _) hlam_ge_max
    have h2 : lam < Real.exp (2 * lam) := by
      have := Real.add_one_lt_exp (x := 2 * lam) (by positivity)
      linarith
    linarith
  -- CGF estimate at `lam`: `∑' n, log cosh (lam / p_n) ≤ lam * (|x| - 4)`
  have hloglog_lam : Real.log (Real.log lam) = u := by
    dsimp [lam]
    rw [Real.log_exp, Real.log_exp]
  have hmert := (hMertens lam hlam2).2
  rw [hloglog_lam] at hmert
  have h1η_u : (1 + η) * u + C + 1 = |x| - 4 := by
    dsimp [u]
    field_simp [h1η_pos.ne']
    ring
  have hcgf_le :
      -lam * |x| + (∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))) ≤ -4 * lam := by
    have hts := tsum_log_cosh_div_nthPrime_le hlam2
    have hsum_le : (∑ p ∈ Nat.primesLE ⌊lam⌋₊, (1 / (p : ℝ))) + 1 ≤ |x| - 4 := by
      linarith
    have hmul : lam * ((∑ p ∈ Nat.primesLE ⌊lam⌋₊, (1 / (p : ℝ))) + 1) ≤ lam * (|x| - 4) :=
      mul_le_mul_of_nonneg_left hsum_le (by linarith)
    linarith
  -- Deduce `f x ^ 2 ≤ (exp (-lam)) ^ 2`, hence `f x ≤ exp (-lam)`
  have hfx_sq : rademacherPrimeDensity x ^ 2 ≤ Real.exp (-lam) ^ 2 := by
    calc
      rademacherPrimeDensity x ^ 2
        ≤ 4 * L * Real.exp (-lam * |x| +
            ∑' n : ℕ, Real.log (Real.cosh (lam / (nthPrime n : ℝ)))) :=
          hsq x (by linarith)
      _ ≤ Real.exp (2 * lam) * Real.exp (-4 * lam) :=
          mul_le_mul h4L_le_exp2lam (Real.exp_le_exp.2 hcgf_le) (by positivity) (by positivity)
      _ = Real.exp (-2 * lam) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (-lam) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
  have hfx_le_lam : rademacherPrimeDensity x ≤ Real.exp (-lam) := by
    have habs := sq_le_sq.1 hfx_sq
    rw [abs_of_nonneg (hasContinuousDensity_rademacherPrimeLaw.nonneg x),
      abs_of_pos (Real.exp_pos _)] at habs
    exact habs
  -- Finally `(1 - ε) * |x| ≤ u`, so `exp ((1 - ε) * |x|) ≤ exp u` and `exp (-lam) ≤ ...`
  have hu_ge_eps : (1 - ε) * |x| ≤ u := by
    have hx1 : X₁ ≤ |x| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hmul : gap * X₁ ≤ gap * |x| := mul_le_mul_of_nonneg_left hx1 hgap_pos.le
    have hgapX₁ : gap * X₁ = (C + 5) / (1 + η) + 1 := by
      dsimp [X₁]; field_simp [hgap_pos.ne']
    rw [hgapX₁] at hmul
    have hu_eq : u = (1 / (1 + η)) * |x| - (C + 5) / (1 + η) := by
      dsimp [u]; ring
    dsimp [gap] at hmul
    linarith
  have hlam_ge_target : Real.exp (Real.exp ((1 - ε) * |x|)) ≤ lam := by
    dsimp [lam]
    exact Real.exp_le_exp.2 (Real.exp_le_exp.2 hu_ge_eps)
  exact hfx_le_lam.trans (Real.exp_le_exp.2 (neg_le_neg hlam_ge_target))

/-! ## Section 3: Convolution Lower Bound, Strict Positivity Everywhere, & Sharp Lower Bound -/

/-- If `X ⟂ᵢ[μ] Y` on a probability space `(Ω, μ)` and `μ.map Y` admits a bounded continuous
density `f_Y`, then `μ.map (fun ω => X ω + Y ω)` admits the everywhere continuous density
`x ↦ ∫ u, f_Y (x - u) ∂(μ.map X)`. -/
lemma hasContinuousDensity_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hXY : X ⟂ᵢ[μ] Y) {fY : ℝ → ℝ} (hfY : HasContinuousDensity (μ.map Y) fY)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ z : ℝ, fY z ≤ B) :
    HasContinuousDensity (μ.map (fun ω => X ω + Y ω))
      (fun x => ∫ u, fY (x - u) ∂(μ.map X)) := by
  let μX := μ.map X
  let μY := μ.map Y
  have : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hint_shift : ∀ x : ℝ, Integrable (fun u : ℝ => fY (x - u)) μX := by
    intro x
    refine Integrable.of_mem_Icc 0 B
      (hfY.continuous.comp (continuous_const.sub continuous_id)).aemeasurable
      (Eventually.of_forall fun u => ⟨hfY.nonneg _, hB _⟩)
  -- (1) Continuity of `g x := ∫ u, fY (x - u) ∂μX`
  have hcont : Continuous (fun x : ℝ => ∫ u, fY (x - u) ∂μX) := by
    refine continuous_iff_seqContinuous.2 fun xseq x hx => ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
    · intro k
      exact (hfY.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (hfY.nonneg _)]
      exact hB _
    · refine Eventually.of_forall fun u => ?_
      exact (hfY.continuous.tendsto (x - u)).comp (hx.sub_const u)
  -- (2) Nonnegativity
  have hnn : ∀ x : ℝ, 0 ≤ ∫ u, fY (x - u) ∂μX :=
    fun x => integral_nonneg fun u => hfY.nonneg (x - u)
  -- (3) Measure identity via Tonelli's theorem on `(ℝ, volume)` and `(ℝ, μX)`
  refine ⟨hcont, hnn, ?_⟩
  ext s hs
  let φ : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hmap_add : μ.map (fun ω => X ω + Y ω) = (μX.prod μY).map φ := by
    have hcomp : (fun ω => X ω + Y ω) = φ ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hY),
      hXY.map_prod_eq_prod_map_map hX hY]
  rw [hmap_add, Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  -- Rewrite RHS via `ofReal_integral_eq_lintegral_ofReal` and swap `∫⁻ x` with `∫⁻ u`
  have hrhs_pt : ∀ x : ℝ,
      Set.indicator s (fun x => ENNReal.ofReal (∫ u, fY (x - u) ∂μX)) x =
      ∫⁻ u, Set.indicator s (fun z => ENNReal.ofReal (fY (z - u))) x ∂μX := by
    intro x
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]
      exact ofReal_integral_eq_lintegral_ofReal (hint_shift x)
        (Eventually.of_forall fun u => hfY.nonneg _)
    · have h0 : ∀ u : ℝ,
          Set.indicator s (fun z => ENNReal.ofReal (fY (z - u))) x = 0 :=
        fun _ => Set.indicator_of_notMem hxs _
      rw [Set.indicator_of_notMem hxs _, lintegral_congr h0, lintegral_zero]
  rw [lintegral_congr hrhs_pt]
  have hjoint_meas : AEMeasurable
      (Function.uncurry fun x u => Set.indicator s (fun z => ENNReal.ofReal (fY (z - u))) x)
      (volume.prod μX) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (fY (p.1 - p.2))) :=
      (hfY.continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
    have hm2 : Measurable (Set.indicator (s ×ˢ (Set.univ : Set ℝ))
        (fun p : ℝ × ℝ => ENNReal.ofReal (fY (p.1 - p.2)))) :=
      hm1.indicator (hs.prod MeasurableSet.univ)
    have heq :
        (Function.uncurry fun x u => Set.indicator s (fun z => ENNReal.ofReal (fY (z - u))) x) =
        Set.indicator (s ×ˢ (Set.univ : Set ℝ))
          (fun p : ℝ × ℝ => ENNReal.ofReal (fY (p.1 - p.2))) := by
      ext ⟨x, u⟩
      by_cases hxs : x ∈ s <;> simp [Function.uncurry, Set.indicator, hxs]
    exact (heq ▸ hm2).aemeasurable
  rw [lintegral_lintegral_swap hjoint_meas]
  -- Match inner `∫⁻ v` for each `u : ℝ` by translation invariance of Lebesgue measure
  refine lintegral_congr fun u => ?_
  have hpre : Prod.mk u ⁻¹' (φ ⁻¹' s) = (fun v : ℝ => u + v) ⁻¹' s := rfl
  have hm_pre : MeasurableSet ((fun v : ℝ => u + v) ⁻¹' s) :=
    (measurable_const_add u) hs
  rw [hpre]
  change (μ.map Y) ((fun v : ℝ => u + v) ⁻¹' s) = _
  rw [hfY.map_eq, withDensity_apply _ hm_pre, ← lintegral_indicator hm_pre]
  have hpres : MeasurePreserving (fun v : ℝ => u + v) volume volume :=
    measurePreserving_add_left volume u
  have hF_meas : Measurable
      (Set.indicator s (fun z => ENNReal.ofReal (fY (z - u)))) :=
    ((hfY.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).indicator
      hs
  rw [← hpres.lintegral_comp hF_meas]
  refine lintegral_congr fun v => ?_
  change Set.indicator ((fun w : ℝ => u + w) ⁻¹' s) (fun z => ENNReal.ofReal (fY z)) v =
    Set.indicator s (fun z => ENNReal.ofReal (fY (z - u))) (u + v)
  by_cases huv : u + v ∈ s
  · have hv : v ∈ (fun w : ℝ => u + w) ⁻¹' s := huv
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem huv, add_sub_cancel_left]
  · have hv : v ∉ (fun w : ℝ => u + w) ⁻¹' s := huv
    rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem huv]

/-- Convolution lower bound on `rademacherPrimeDensity`: for every `m ≥ 2`, there exist `u₀ : ℝ`,
`δ₀ > 0`, and `c₀ > 0` (depending only on `m`) such that for every `x : ℝ`,
`c₀ * ℙ(|S_{¬(m ∣ ·)} - (x - u₀)| ≤ δ₀) ≤ rademacherPrimeDensity x`. -/
lemma exists_rademacherPrimeDensity_ge_subseries {m : ℕ} (hm : 2 ≤ m) :
    ∃ (u₀ δ₀ c₀ : ℝ), 0 < δ₀ ∧ 0 < c₀ ∧ ∀ x : ℝ,
      c₀ * rademacherMeasure.real
        {ω | |subseriesSum coinSign (fun n => ¬(m ∣ n)) ω - (x - u₀)| ≤ δ₀} ≤
        rademacherPrimeDensity x := by
  let Am : ℕ → Prop := fun n => ¬(m ∣ n)
  let Bm : ℕ → Prop := fun n => m ∣ n
  have hnotAm : subseriesSum coinSign (fun n => ¬ Am n) = subseriesSum coinSign Bm := by
    have : subseriesTerm coinSign (fun n => ¬ Am n) = subseriesTerm coinSign Bm := by
      ext n ω
      by_cases h : m ∣ n <;> simp [subseriesTerm, Am, Bm, h]
    unfold subseriesSum
    rw [this]
  obtain ⟨_, hmeasA⟩ := isRademacherSeq_coinSign.subseries_converges Am
  obtain ⟨_, hmeasB⟩ := isRademacherSeq_coinSign.subseries_converges Bm
  have hindep : subseriesSum coinSign Am ⟂ᵢ[rademacherMeasure] subseriesSum coinSign Bm := by
    rw [← hnotAm]
    exact isRademacherSeq_coinSign.subseries_indepFun Am
  have hlaw_eq :
      rademacherPrimeLaw =
      rademacherMeasure.map
        (fun ω => subseriesSum coinSign Am ω + subseriesSum coinSign Bm ω) := by
    rw [rademacherPrimeLaw]
    refine Measure.map_congr ?_
    filter_upwards [isRademacherPrimeSeries_canonical.ae_eq_add_subseries Am] with ω hω
    simpa [hnotAm] using hω
  let fB : ℝ → ℝ := invFourierDensity (rademacherMeasure.map (subseriesSum coinSign Bm))
  have hfB : HasContinuousDensity (rademacherMeasure.map (subseriesSum coinSign Bm)) fB :=
    isRademacherSeq_coinSign.hasContinuousDensity_subseries_dvd (by omega : 1 ≤ m)
  set BB : ℝ :=
    max 0 ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun (rademacherMeasure.map (subseriesSum coinSign Bm)) t‖)
  have hfB_bdd : ∀ z : ℝ, fB z ≤ BB := fun z =>
    (le_abs_self (fB z)).trans ((abs_invFourierDensity_le z).trans (le_max_right _ _))
  -- Identity `rademacherPrimeDensity x = ∫ u, fB (x - u) ∂(rademacherMeasure.map S_{Am})`
  have hconv_dens :
      HasContinuousDensity rademacherPrimeLaw
        (fun x => ∫ u, fB (x - u) ∂(rademacherMeasure.map (subseriesSum coinSign Am))) := by
    rw [hlaw_eq]
    exact hasContinuousDensity_add_of_indepFun hmeasA hmeasB hindep hfB (le_max_left _ _) hfB_bdd
  have hdens_eq :
      rademacherPrimeDensity =
      fun x => ∫ u, fB (x - u) ∂(rademacherMeasure.map (subseriesSum coinSign Am)) :=
    hasContinuousDensity_rademacherPrimeLaw.unique hconv_dens
  -- Find `u₀` with `0 < fB u₀`, then use continuity at `u₀`
  have : IsProbabilityMeasure (rademacherMeasure.map (subseriesSum coinSign Bm)) :=
    (Measure.isProbabilityMeasure_map_iff hmeasB).2 inferInstance
  have hex_pos : ∃ u₀ : ℝ, 0 < fB u₀ := by
    by_contra hall
    have hall' : ∀ z : ℝ, fB z ≤ 0 := fun z => not_lt.1 fun hz => hall ⟨z, hz⟩
    have hzero : ∀ z : ℝ, fB z = 0 := fun z => le_antisymm (hall' z) (hfB.nonneg z)
    have h1 := hfB.integral_eq_one
    simp [hzero] at h1
  obtain ⟨u₀, hu₀⟩ := hex_pos
  set c₀ : ℝ := fB u₀ / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.1 (hfB.continuous.continuousAt (x := u₀)) c₀ hc₀_pos
  set δ₀ : ℝ := δ₁ / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hfB_ge : ∀ z : ℝ, |z - u₀| ≤ δ₀ → c₀ ≤ fB z := by
    intro z hz
    have hlt : dist z u₀ < δ₁ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hz (by dsimp [δ₀]; linarith)
    have hdist := hδ₁ hlt
    rw [Real.dist_eq] at hdist
    have := (abs_lt.1 hdist).1
    dsimp [c₀] at this ⊢
    linarith
  refine ⟨u₀, δ₀, c₀, hδ₀_pos, hc₀_pos, fun x => ?_⟩
  rw [congr_fun hdens_eq x]
  let μA := rademacherMeasure.map (subseriesSum coinSign Am)
  have : IsProbabilityMeasure μA := (Measure.isProbabilityMeasure_map_iff hmeasA).2 inferInstance
  let S_ball : Set ℝ := {u : ℝ | |u - (x - u₀)| ≤ δ₀}
  have hS_meas : MeasurableSet S_ball :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      |>.measurableSet
  have hint_fB : Integrable (fun u : ℝ => fB (x - u)) μA :=
    Integrable.of_mem_Icc 0 BB
      (hfB.continuous.comp (continuous_const.sub continuous_id)).aemeasurable
      (Eventually.of_forall fun u => ⟨hfB.nonneg _, hfB_bdd _⟩)
  have hpt_ind : ∀ u : ℝ, Set.indicator S_ball (fun _ => c₀) u ≤ fB (x - u) := by
    intro u
    by_cases hu : u ∈ S_ball
    · rw [Set.indicator_of_mem hu]
      refine hfB_ge (x - u) ?_
      have hu' : |u - (x - u₀)| ≤ δ₀ := hu
      have : |(x - u) - u₀| = |u - (x - u₀)| := by
        rw [← abs_neg]; congr 1; ring
      rwa [this]
    · rw [Set.indicator_of_notMem hu]
      exact hfB.nonneg _
  have hint_le :
      ∫ u, Set.indicator S_ball (fun _ => c₀) u ∂μA ≤ ∫ u, fB (x - u) ∂μA :=
    integral_mono ((integrable_const c₀).indicator hS_meas) hint_fB hpt_ind
  rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm] at hint_le
  have hpre_eq :
      μA.real S_ball =
      rademacherMeasure.real
        {ω | |subseriesSum coinSign Am ω - (x - u₀)| ≤ δ₀} := by
    simp only [measureReal_def, μA,
      Measure.map_apply_of_aemeasurable hmeasA hS_meas]
    rfl
  rwa [hpre_eq] at hint_le

/-- Deterministic greedy sign-approximation lemma: if `0 ≤ a k ≤ η` for all `k ∈ Ico K₀ (K₀ + d)`,
then any target `t : ℝ` with `|t| ≤ (∑ k ∈ Ico K₀ (K₀ + d), a k) + η` can be approximated within
`η` by a ±1 signed sum of `a k`. -/
private lemma exists_sign_sum_approx {a : ℕ → ℝ} {K₀ : ℕ} {η : ℝ}
    (ha_nn : ∀ k ≥ K₀, 0 ≤ a k) (ha_le : ∀ k ≥ K₀, a k ≤ η) :
    ∀ (d : ℕ) (t : ℝ),
      |t| ≤ (∑ k ∈ Finset.Ico K₀ (K₀ + d), a k) + η →
      ∃ σ : ℕ → Bool,
        |t - ∑ k ∈ Finset.Ico K₀ (K₀ + d), (if σ k then (1 : ℝ) else -1) * a k| ≤ η := by
  intro d
  induction d with
  | zero =>
      intro t ht
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty, zero_add] at ht
      refine ⟨fun _ => true, ?_⟩
      simpa using ht
  | succ d ih =>
      intro t ht
      set n := K₀ + d
      have hn_ge : K₀ ≤ n := Nat.le_add_right K₀ d
      have han_nn := ha_nn n hn_ge
      have han_le := ha_le n hn_ge
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico K₀ n, a k :=
        Finset.sum_nonneg fun k hk => ha_nn k (Finset.mem_Ico.1 hk).1
      rw [show K₀ + (d + 1) = n + 1 by omega, Finset.sum_Ico_succ_top hn_ge] at ht
      set b : Bool := decide (0 ≤ t)
      set s_n : ℝ := if b then 1 else -1
      set t' : ℝ := t - s_n * a n
      have ht'_le : |t'| ≤ (∑ k ∈ Finset.Ico K₀ n, a k) + η := by
        rw [abs_le] at ht ⊢
        by_cases h0 : 0 ≤ t
        · have hb : b = true := decide_eq_true h0
          have hsn : s_n = 1 := by simp [s_n, hb]
          have ht'_eq : t' = t - a n := by simp [t', hsn]
          rw [ht'_eq]
          constructor <;> linarith
        · have hb : b = false := decide_eq_false h0
          have hsn : s_n = -1 := by simp [s_n, hb]
          have ht'_eq : t' = t + a n := by simp [t', hsn]
          rw [ht'_eq]
          constructor <;> linarith
      obtain ⟨σ', hσ'⟩ := ih t' ht'_le
      refine ⟨fun k => if k = n then b else σ' k, ?_⟩
      rw [show K₀ + (d + 1) = n + 1 by omega, Finset.sum_Ico_succ_top hn_ge]
      have hcongr :
          ∑ k ∈ Finset.Ico K₀ n, (if (if k = n then b else σ' k) then (1 : ℝ) else -1) * a k =
          ∑ k ∈ Finset.Ico K₀ n, (if σ' k then (1 : ℝ) else -1) * a k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≠ n := ne_of_lt (Finset.mem_Ico.1 hk).2
        simp [hkn]
      rw [hcongr]
      simp only [↓reduceIte]
      have hrew :
          t - ((∑ k ∈ Finset.Ico K₀ n, (if σ' k then (1 : ℝ) else -1) * a k) + s_n * a n) =
          t' - ∑ k ∈ Finset.Ico K₀ n, (if σ' k then (1 : ℝ) else -1) * a k := by
        dsimp [t']; ring
      rw [hrew]
      exact hσ'

/-- Exact value of a finitely-supported Rademacher subseries (`n < N ∧ P n`). -/
private lemma subseriesSum_lt_eq_sum {Ω : Type*} (ε : ℕ → Ω → ℝ)
    (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (ω : Ω) :
    subseriesSum ε (fun n => n < N ∧ P n) ω =
      ∑ n ∈ Finset.range N, subseriesTerm ε P n ω := by
  have hconst : ∀ M ≥ N,
      ∑ n ∈ Finset.range M, subseriesTerm ε (fun k => k < N ∧ P k) n ω =
        ∑ n ∈ Finset.range N, subseriesTerm ε P n ω := by
    intro M hM
    have hsub : Finset.range N ⊆ Finset.range M := Finset.range_mono hM
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ n ∈ Finset.range M \ Finset.range N,
        subseriesTerm ε (fun k => k < N ∧ P k) n ω = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnN : ¬(n < N) := by
        intro hlt
        exact (Finset.mem_sdiff.1 hn).2 (Finset.mem_range.2 hlt)
      simp [subseriesTerm, hnN]
    have hhead : ∑ n ∈ Finset.range N,
        subseriesTerm ε (fun k => k < N ∧ P k) n ω =
        ∑ n ∈ Finset.range N, subseriesTerm ε P n ω := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : n < N := Finset.mem_range.1 hn
      simp [subseriesTerm, hnN]
    rw [hzero, zero_add, hhead]
  have htend : Tendsto
      (fun M : ℕ => ∑ n ∈ Finset.range M, subseriesTerm ε (fun k => k < N ∧ P k) n ω)
      atTop (𝓝 (∑ n ∈ Finset.range N, subseriesTerm ε P n ω)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N, fun M hM => (hconst M hM).symm⟩)
  exact tendsto_nhds_unique (seriesLimit_tendsto_of_exists ⟨_, htend⟩) htend

/-- Sub-Gaussian concentration of the tail `subseriesSum coinSign (fun n => N ≤ n ∧ ¬(m ∣ n))`:
whenever `K₀ ≥ max 2 ⌈64 / δ₀^2⌉₊` and `N ≥ K₀`, we have
`1 / 2 ≤ rademacherMeasure.real {ω | |T_N ω| ≤ δ₀ / 2}`. -/
private lemma rademacherMeasure_tail_subseries_ge {m : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {K₀ N : ℕ} (hK₀2 : 2 ≤ (K₀ : ℝ)) (hK₀_var : 64 / δ₀ ^ 2 ≤ (K₀ : ℝ)) (hNK₀ : K₀ ≤ N) :
    (1 / 2 : ℝ) ≤
      rademacherMeasure.real
        {ω | |subseriesSum coinSign (fun n => N ≤ n ∧ ¬(m ∣ n)) ω| ≤ δ₀ / 2} := by
  let Q : ℕ → Prop := fun n => N ≤ n ∧ ¬(m ∣ n)
  let Y : ℕ → (ℕ → Bool) → ℝ := subseriesTerm coinSign Q
  have hY_meas : ∀ n, Measurable (Y n) := by
    intro n
    unfold Y subseriesTerm
    split_ifs
    · exact (measurable_coinSign n).div_const _
    · exact measurable_const
  have hY_indep : iIndepFun Y rademacherMeasure := by
    let g : ℕ → ℝ → ℝ := fun n u => if Q n then u / (nthPrime n : ℝ) else 0
    have h1 : Y = fun n => g n ∘ coinSign n := by ext n ω; rfl
    rw [h1]
    exact isRademacherSeq_coinSign.indep.comp g (fun n => by dsimp [g]; split_ifs <;> fun_prop)
  let c : ℕ → ℝ≥0 := fun n =>
    ⟨if Q n then (1 / (nthPrime n : ℝ)) ^ 2 else 0, by split_ifs <;> positivity⟩
  have hsubG : ∀ n, HasSubgaussianMGF (Y n) (c n) rademacherMeasure := by
    intro n
    by_cases hQn : Q n
    · set b : ℝ := 1 / (nthPrime n : ℝ)
      have hb_pos : 0 < b := one_div_pos.2 (nthPrime_pos n)
      have hIcc : ∀ᵐ ω ∂rademacherMeasure, Y n ω ∈ Set.Icc (-b) b := by
        filter_upwards [isRademacherSeq_coinSign.ae_abs_le_one n] with ω hω
        refine abs_le.1 ?_
        dsimp [Y, subseriesTerm, b]
        simp only [hQn, ↓reduceIte, abs_div, abs_of_pos (nthPrime_pos n)]
        exact div_le_div_of_nonneg_right hω (nthPrime_pos n).le
      have hmean : ∫ ω, Y n ω ∂rademacherMeasure = 0 := by
        dsimp [Y, subseriesTerm]
        simp only [hQn, ↓reduceIte]
        simpa [div_eq_inv_mul] using
          isRademacherSeq_coinSign.integral_mul_eq_zero n (nthPrime n : ℝ)⁻¹
      have hparam : (‖b - -b‖₊ / 2) ^ 2 = c n := by
        ext
        push_cast
        rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul,
          abs_of_pos (mul_pos zero_lt_two hb_pos)]
        change (2 * b / 2) ^ 2 = if Q n then (1 / (nthPrime n : ℝ)) ^ 2 else 0
        simp [hQn, b]
      rw [← hparam]
      exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas n).aemeasurable hIcc hmean
    · have hY0 : Y n = fun _ => (0 : ℝ) := by ext ω; simp [Y, subseriesTerm, hQn]
      have hc0 : c n = 0 := by
        ext
        change (if Q n then (1 / (nthPrime n : ℝ)) ^ 2 else 0) = 0
        simp [hQn]
      rw [hY0, hc0]
      have h0p : ((‖(0 : ℝ) - -(0 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 0 := by
        ext; push_cast; simp
      rw [← h0p]
      exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := (0 : ℝ)) (b := 0)
        aemeasurable_const (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩) (by simp)
  -- Finite partial sum Hoeffding bound: `ℙ(δ₀ / 2 ≤ |∑_{n < M} Y_n|) ≤ 1 / 2`
  have hM_bound : ∀ M : ℕ,
      rademacherMeasure {ω | δ₀ / 2 ≤ |∑ n ∈ Finset.range M, Y n ω|} ≤ (1 / 2 : ℝ≥0∞) := by
    intro M
    by_cases hczero : ∑ n ∈ Finset.range M, c n = 0
    · have hall0 : ∀ n ∈ Finset.range M, Y n = fun _ => (0 : ℝ) := by
        intro n hn
        have hcn0 : c n = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).1 hczero n hn
        have hnotQ : ¬ Q n := by
          intro hQn
          have : ((c n : ℝ≥0) : ℝ) = (1 / (nthPrime n : ℝ)) ^ 2 := by
            change (if Q n then (1 / (nthPrime n : ℝ)) ^ 2 else 0) = _
            simp [hQn]
          simp only [hcn0, NNReal.coe_zero] at this
          have hpos : 0 < (1 / (nthPrime n : ℝ)) ^ 2 :=
            pow_pos (one_div_pos.2 (nthPrime_pos n)) 2
          linarith
        ext ω; simp [Y, subseriesTerm, hnotQ]
      have hempty : {ω : ℕ → Bool | δ₀ / 2 ≤ |∑ n ∈ Finset.range M, Y n ω|} = ∅ := by
        ext ω
        have hsum0 : ∑ n ∈ Finset.range M, Y n ω = 0 :=
          Finset.sum_eq_zero fun n hn => by rw [hall0 n hn]
        simp [hsum0, not_le_of_gt (half_pos hδ₀)]
      rw [hempty, measure_empty]
      simp
    · have hcs_pos : 0 < (↑(∑ n ∈ Finset.range M, c n) : ℝ) :=
        NNReal.coe_pos.2 (pos_iff_ne_zero.2 hczero)
      have hvar_le : (↑(∑ n ∈ Finset.range M, c n) : ℝ) ≤ δ₀ ^ 2 / 32 := by
        push_cast
        have hsumm_gt : Summable (fun n : ℕ =>
            if (K₀ : ℝ) < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) := by
          refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
            summable_one_div_nthPrime_sq
          split_ifs
          · exact le_rfl
          · positivity
        have hterm_le : ∀ n ∈ Finset.range M,
            ((c n : ℝ≥0) : ℝ) ≤
              if (K₀ : ℝ) < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0 := by
          intro n _
          change (if Q n then (1 / (nthPrime n : ℝ)) ^ 2 else 0) ≤ _
          by_cases hQn : Q n
          · have hgt : (K₀ : ℝ) < (nthPrime n : ℝ) := by
              have h1 : K₀ < nthPrime n := lt_of_le_of_lt (le_trans hNK₀ hQn.1)
                (lt_of_lt_of_le (by omega : n < n + 2) (add_two_le_nthPrime n))
              exact_mod_cast h1
            simp only [hQn, hgt, ↓reduceIte, one_div, inv_pow, le_rfl]
          · simp only [hQn, ↓reduceIte]
            split_ifs <;> positivity
        calc
          ∑ n ∈ Finset.range M, ((c n : ℝ≥0) : ℝ)
            ≤ ∑ n ∈ Finset.range M,
                (if (K₀ : ℝ) < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) :=
              Finset.sum_le_sum hterm_le
          _ ≤ ∑' n : ℕ,
                (if (K₀ : ℝ) < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) :=
              hsumm_gt.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
          _ ≤ 2 / (K₀ : ℝ) := tsum_one_div_nthPrime_sq_gt_le hK₀2
          _ ≤ δ₀ ^ 2 / 32 := by
              have hK₀_pos : 0 < (K₀ : ℝ) := lt_of_lt_of_le zero_lt_two hK₀2
              rw [div_le_div_iff₀ hK₀_pos (by norm_num)]
              have := (div_le_iff₀ (pow_pos hδ₀ 2)).1 hK₀_var
              linarith
      have hsumG : HasSubgaussianMGF (fun ω => ∑ n ∈ Finset.range M, Y n ω)
          (∑ n ∈ Finset.range M, c n) rademacherMeasure :=
        HasSubgaussianMGF.sum_of_iIndepFun hY_indep (fun n _ => hsubG n)
      have hpos_t := hsumG.measure_ge_le (half_pos hδ₀).le
      have hneg_t := hsumG.neg.measure_ge_le (half_pos hδ₀).le
      have hexp_quarter :
          Real.exp (-(δ₀ / 2) ^ 2 / (2 * ↑(∑ n ∈ Finset.range M, c n))) ≤ 1 / 4 := by
        have hexp_le_e4 :
            Real.exp (-(δ₀ / 2) ^ 2 / (2 * ↑(∑ n ∈ Finset.range M, c n))) ≤ Real.exp (-4) := by
          rw [Real.exp_le_exp, neg_div]
          have h1 : (δ₀ / 2) ^ 2 / (2 * (δ₀ ^ 2 / 32)) ≤
              (δ₀ / 2) ^ 2 / (2 * ↑(∑ n ∈ Finset.range M, c n)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos zero_lt_two hcs_pos)
              (mul_le_mul_of_nonneg_left hvar_le zero_le_two)
          have h2 : (δ₀ / 2) ^ 2 / (2 * (δ₀ ^ 2 / 32)) = 4 := by
            field_simp [hδ₀.ne']; ring
          linarith
        have he4_le : Real.exp (-4) ≤ 1 / 4 := by
          rw [Real.exp_neg]
          have he1 : (2 : ℝ) < Real.exp 1 := by
            have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
            linarith
          have he4 : (4 : ℝ) ≤ Real.exp 4 := by
            have hpow : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
              pow_lt_pow_left₀ he1 zero_le_two (by norm_num)
            rw [← Real.exp_natCast_mul] at hpow
            norm_num at hpow
            linarith
          simpa only [one_div] using inv_anti₀ (by norm_num) he4
        exact hexp_le_e4.trans he4_le
      have hset_sub :
          {ω | δ₀ / 2 ≤ |∑ n ∈ Finset.range M, Y n ω|} ⊆
          {ω | δ₀ / 2 ≤ ∑ n ∈ Finset.range M, Y n ω} ∪
          {ω | δ₀ / 2 ≤ -∑ n ∈ Finset.range M, Y n ω} := by
        intro ω hω
        change δ₀ / 2 ≤ |∑ n ∈ Finset.range M, Y n ω| at hω
        exact le_abs.1 hω
      calc
        rademacherMeasure {ω | δ₀ / 2 ≤ |∑ n ∈ Finset.range M, Y n ω|}
          ≤ rademacherMeasure {ω | δ₀ / 2 ≤ ∑ n ∈ Finset.range M, Y n ω} +
              rademacherMeasure {ω | δ₀ / 2 ≤ -∑ n ∈ Finset.range M, Y n ω} :=
            (measure_mono hset_sub).trans (measure_union_le _ _)
        _ = ENNReal.ofReal (rademacherMeasure.real {ω | δ₀ / 2 ≤ ∑ n ∈ Finset.range M, Y n ω}) +
              ENNReal.ofReal
                (rademacherMeasure.real {ω | δ₀ / 2 ≤ -∑ n ∈ Finset.range M, Y n ω}) := by
            rw [ofReal_measureReal, ofReal_measureReal]
        _ ≤ ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) := by
            gcongr
            · exact hpos_t.trans hexp_quarter
            · exact hneg_t.trans hexp_quarter
        _ = (1 / 2 : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num [ennreal_ofReal_one_half]
  -- Pass `M → ∞` to bound `{ω | δ₀ / 2 < |subseriesSum coinSign Q ω|}`
  obtain ⟨haeQ, hmeasQ⟩ := isRademacherSeq_coinSign.subseries_converges Q
  let A : ℕ → Set (ℕ → Bool) := fun M₀ =>
    ⋂ (M : ℕ) (_ : M₀ ≤ M), {ω | δ₀ / 2 ≤ |∑ n ∈ Finset.range M, Y n ω|}
  have hA_mono : Monotone A := by
    intro M₁ M₂ h12 ω hω
    simp only [A, Set.mem_iInter] at hω ⊢
    exact fun M hM => hω M (le_trans h12 hM)
  let E_bad : Set (ℕ → Bool) :=
    {ω | ¬ Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, Y n ω) atTop
      (𝓝 (subseriesSum coinSign Q ω))}
  have hbad_zero : rademacherMeasure E_bad = 0 := ae_iff.1 haeQ
  have hsub_gt :
      {ω | δ₀ / 2 < |subseriesSum coinSign Q ω|} ⊆ E_bad ∪ ⋃ M₀ : ℕ, A M₀ := by
    intro ω hω
    change δ₀ / 2 < |subseriesSum coinSign Q ω| at hω
    by_cases hconv : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, Y n ω) atTop
        (𝓝 (subseriesSum coinSign Q ω))
    · right
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1
        (hconv.abs.eventually (lt_mem_nhds hω))
      refine Set.mem_iUnion.2 ⟨M₀, ?_⟩
      simp only [A, Set.mem_iInter]
      exact fun M hM => (hM₀ M hM).le
    · exact Or.inl hconv
  have hgt_le :
      rademacherMeasure {ω | δ₀ / 2 < |subseriesSum coinSign Q ω|} ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      rademacherMeasure {ω | δ₀ / 2 < |subseriesSum coinSign Q ω|}
        ≤ rademacherMeasure E_bad + rademacherMeasure (⋃ M₀ : ℕ, A M₀) :=
          (measure_mono hsub_gt).trans (measure_union_le _ _)
      _ = ⨆ M₀ : ℕ, rademacherMeasure (A M₀) := by
          rw [hbad_zero, zero_add, hA_mono.measure_iUnion]
      _ ≤ (1 / 2 : ℝ≥0∞) := iSup_le fun M₀ =>
          (measure_mono fun ω hω => by
            simp only [A, Set.mem_iInter] at hω; exact hω M₀ le_rfl).trans (hM_bound M₀)
  -- Complement gives `{ω | |subseriesSum coinSign Q ω| ≤ δ₀ / 2}`
  have hcompl_eq :
      {ω | |subseriesSum coinSign Q ω| ≤ δ₀ / 2} =
      ({ω | δ₀ / 2 < |subseriesSum coinSign Q ω|})ᶜ := by
    ext ω; simp [not_lt]
  have hnull : NullMeasurableSet {ω | δ₀ / 2 < |subseriesSum coinSign Q ω|} rademacherMeasure := by
    have : {ω | δ₀ / 2 < |subseriesSum coinSign Q ω|} =
        (fun ω => ‖subseriesSum coinSign Q ω‖) ⁻¹' Set.Ioi (δ₀ / 2) := by
      ext ω; simp [Real.norm_eq_abs]
    rw [this]
    exact hmeasQ.norm.nullMeasurableSet_preimage measurableSet_Ioi
  have hge_enn :
      (1 / 2 : ℝ≥0∞) ≤ rademacherMeasure {ω | |subseriesSum coinSign Q ω| ≤ δ₀ / 2} := by
    rw [hcompl_eq, prob_compl_eq_one_sub₀ hnull]
    have h1 : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      have hsub : (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [← ennreal_ofReal_one_half, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2), hsub]
    rw [← h1]
    exact tsub_le_tsub_left hgt_le 1
  rw [measureReal_def]
  have htr := ENNReal.toReal_mono (measure_ne_top rademacherMeasure _) hge_enn
  have hhalf_tr : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [← ennreal_ofReal_one_half, ENNReal.toReal_ofReal (by norm_num)]
  rwa [hhalf_tr] at htr

/-- Combined prefix-greedy + independent-tail probability lower bound:
for any `m ≥ 2` and `δ₀ > 0`, there exists `K₀ : ℕ` such that for every `y : ℝ` and every `N ≥ K₀`,
if `|y| + ∑_{n < K₀} 1 / p_n ≤ ∑_{K₀ ≤ n < N, ¬(m ∣ n)} 1 / p_n`, then
`2^{-(N + 1)} ≤ rademacherMeasure.real {ω | |subseriesSum coinSign (fun n => ¬(m ∣ n)) ω - y| ≤ δ₀}`. -/
lemma exists_rademacherMeasure_subseries_approx_ge {m : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ K₀ : ℕ, ∀ (y : ℝ) (N : ℕ), K₀ ≤ N →
      |y| + (∑ n ∈ Finset.range K₀, (1 / (nthPrime n : ℝ))) ≤
        ∑ n ∈ Finset.Ico K₀ N, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) →
      (1 / 2 : ℝ) ^ (N + 1) ≤
        rademacherMeasure.real
          {ω | |subseriesSum coinSign (fun n => ¬(m ∣ n)) ω - y| ≤ δ₀} := by
  have hK₀_exists : ∃ K₀ : ℕ, (2 : ℝ) ≤ (K₀ : ℝ) ∧ 4 / δ₀ ≤ (K₀ : ℝ) ∧ 64 / δ₀ ^ 2 ≤ (K₀ : ℝ) := by
    let M1 : ℕ := ⌈4 / δ₀⌉₊
    let M2 : ℕ := ⌈64 / δ₀ ^ 2⌉₊
    refine ⟨max 2 (max M1 M2), ?_, ?_, ?_⟩
    · exact Nat.ofNat_le_cast.2 (le_max_left 2 (max M1 M2))
    · exact (Nat.le_ceil (4 / δ₀)).trans
        (Nat.cast_le.2 ((le_max_left M1 M2).trans (le_max_right 2 _)))
    · exact (Nat.le_ceil (64 / δ₀ ^ 2)).trans
        (Nat.cast_le.2 ((le_max_right M1 M2).trans (le_max_right 2 _)))
  obtain ⟨K₀, hK₀2, hK₀_step, hK₀_var⟩ := hK₀_exists
  refine ⟨K₀, fun y N hNK₀ hsum_reach => ?_⟩
  let Am : ℕ → Prop := fun n => ¬(m ∣ n)
  let P_pred : ℕ → Prop := fun n => n < N ∧ Am n
  let Q_pred : ℕ → Prop := fun n => N ≤ n ∧ Am n
  -- (1) Tail probability `≥ 1 / 2`
  have htail_prob :
      (1 / 2 : ℝ) ≤
        rademacherMeasure.real {ω | |subseriesSum coinSign Q_pred ω| ≤ δ₀ / 2} :=
    rademacherMeasure_tail_subseries_ge hδ₀ hK₀2 hK₀_var hNK₀
  -- (2) Greedy prefix sign choice on `[K₀, N)` (fixing `false` on `[0, K₀)`)
  let a : ℕ → ℝ := fun k => if Am k then (1 / (nthPrime k : ℝ)) else 0
  have ha_nn : ∀ k ≥ K₀, 0 ≤ a k := fun k _ => by dsimp [a]; split_ifs <;> positivity
  have ha_le : ∀ k ≥ K₀, a k ≤ δ₀ / 4 := by
    intro k hk
    dsimp [a]
    split_ifs with hAk
    · have hpk : (K₀ : ℝ) ≤ (nthPrime k : ℝ) := by
        have : K₀ ≤ nthPrime k := le_trans hk (le_trans (by omega) (add_two_le_nthPrime k))
        exact_mod_cast this
      have hK₀_pos : 0 < (K₀ : ℝ) := lt_of_lt_of_le zero_lt_two hK₀2
      calc
        1 / (nthPrime k : ℝ) ≤ 1 / (K₀ : ℝ) := one_div_le_one_div_of_le hK₀_pos hpk
        _ ≤ δ₀ / 4 := by
            rw [div_le_div_iff₀ hK₀_pos (by norm_num)]
            have := (div_le_iff₀ hδ₀).1 hK₀_step
            linarith
    · positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNK₀
  set head_val : ℝ := ∑ n ∈ Finset.range K₀, (if Am n then (-1 : ℝ) / (nthPrime n : ℝ) else 0)
  set t : ℝ := y - head_val
  have ht_reach : |t| ≤ (∑ k ∈ Finset.Ico K₀ (K₀ + d), a k) + δ₀ / 4 := by
    have hhead_abs : |head_val| ≤ ∑ n ∈ Finset.range K₀, (1 / (nthPrime n : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      split_ifs
      · rw [abs_div, abs_neg, abs_one, abs_of_pos (nthPrime_pos n)]
      · rw [abs_zero]; positivity
    have htri : |t| ≤ |y| + |head_val| := by
      dsimp [t]; exact abs_sub _ _
    linarith
  obtain ⟨σ₀, hσ₀⟩ := exists_sign_sum_approx ha_nn ha_le d t ht_reach
  let σ : ℕ → Bool := fun k => if k < K₀ then false else σ₀ k
  -- Every `ω` matching `σ` on `Finset.range (K₀ + d)` satisfies `|P_N ω - y| ≤ δ₀ / 4`
  let cyl : Set (ℕ → Bool) := Set.pi (Finset.range (K₀ + d)) (fun k => ({σ k} : Set Bool))
  have hcyl_sub :
      cyl ⊆ {ω | |subseriesSum coinSign P_pred ω - y| ≤ δ₀ / 4} := by
    intro ω hω
    change |subseriesSum coinSign P_pred ω - y| ≤ δ₀ / 4
    rw [subseriesSum_lt_eq_sum coinSign Am (K₀ + d) ω]
    have hsplit :
        ∑ n ∈ Finset.range (K₀ + d), subseriesTerm coinSign Am n ω =
        head_val + ∑ k ∈ Finset.Ico K₀ (K₀ + d),
          (if σ₀ k then (1 : ℝ) else -1) * a k := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right K₀ d)]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hnK : n < K₀ := Finset.mem_range.1 hn
        have hωn : ω n = false := by
          have hmem : ω n ∈ ({σ n} : Set Bool) :=
            hω n (Finset.mem_range.2 (lt_of_lt_of_le hnK (Nat.le_add_right K₀ d)))
          rw [Set.mem_singleton_iff] at hmem
          simpa [σ, hnK] using hmem
        dsimp [subseriesTerm, coinSign]
        rw [hωn]
        simp
      · refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
        have hnot : ¬(k < K₀) := not_lt.2 hk1
        have hωk : ω k = σ₀ k := by
          have hmem : ω k ∈ ({σ k} : Set Bool) := hω k (Finset.mem_range.2 hk2)
          rw [Set.mem_singleton_iff] at hmem
          simpa [σ, hnot] using hmem
        dsimp [subseriesTerm, coinSign, a]
        rw [hωk]
        split_ifs <;> ring
    rw [hsplit]
    have hrew :
        |(head_val + ∑ k ∈ Finset.Ico K₀ (K₀ + d),
            (if σ₀ k then (1 : ℝ) else -1) * a k) - y| =
        |t - ∑ k ∈ Finset.Ico K₀ (K₀ + d), (if σ₀ k then (1 : ℝ) else -1) * a k| := by
      rw [← abs_neg]; congr 1; dsimp [t]; ring
    rw [hrew]
    exact hσ₀
  -- Cylinder measure of `cyl` under `rademacherMeasure` is `(1 / 2) ^ (K₀ + d)`
  have hcyl_prob : rademacherMeasure cyl = (1 / 2 : ℝ≥0∞) ^ (K₀ + d) := by
    have hprob_half : ∀ _ : ℕ, IsProbabilityMeasure (coinMeasure (1 / 2 : ℝ)) :=
      fun _ => isProbabilityMeasure_coinMeasure ⟨by norm_num, by norm_num⟩
    have hcoin_half : ∀ b : Bool, coinMeasure (1 / 2 : ℝ) {b} = (1 / 2 : ℝ≥0∞) := by
      intro b
      unfold coinMeasure
      have h12 : (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [h12, ennreal_ofReal_one_half]
      cases b
      · rw [add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)) _,
          Set.indicator_of_mem (Set.mem_singleton false) _,
          Pi.one_apply, smul_zero, zero_add, smul_eq_mul, mul_one]
      · rw [add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton true) _,
          Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)) _,
          Pi.one_apply, smul_zero, add_zero, smul_eq_mul, mul_one]
    unfold rademacherMeasure coinProductMeasure
    rw [@Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => coinMeasure (1 / 2 : ℝ))
      hprob_half (Finset.range (K₀ + d)) (fun k => ({σ k} : Set Bool))
      (fun k _ => measurableSet_singleton (σ k))]
    simp_rw [hcoin_half, Finset.prod_const, Finset.card_range]
  -- (3) Combine prefix and tail events by disjoint-subseries independence
  have hindep_PQ :
      subseriesSum coinSign P_pred ⟂ᵢ[rademacherMeasure] subseriesSum coinSign Q_pred :=
    isRademacherSeq_coinSign.subseries_indepFun_of_disjoint P_pred Q_pred
      (fun n ⟨hp, hq⟩ => not_lt_of_ge hq.1 hp.1)
  let I_P : Set ℝ := Set.Icc (y - δ₀ / 4) (y + δ₀ / 4)
  let I_Q : Set ℝ := Set.Icc (-(δ₀ / 2)) (δ₀ / 2)
  have hpreP :
      {ω | |subseriesSum coinSign P_pred ω - y| ≤ δ₀ / 4} =
      subseriesSum coinSign P_pred ⁻¹' I_P := by
    ext ω
    simp only [I_P, Set.mem_preimage, Set.mem_Icc, abs_le]
    change (-(δ₀ / 4) ≤ subseriesSum coinSign P_pred ω - y ∧
        subseriesSum coinSign P_pred ω - y ≤ δ₀ / 4) ↔ _
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hpreQ :
      {ω | |subseriesSum coinSign Q_pred ω| ≤ δ₀ / 2} =
      subseriesSum coinSign Q_pred ⁻¹' I_Q := by
    ext ω; simp [I_Q, abs_le]
  have hmul_prob :
      rademacherMeasure
        (subseriesSum coinSign P_pred ⁻¹' I_P ∩ subseriesSum coinSign Q_pred ⁻¹' I_Q) =
      rademacherMeasure (subseriesSum coinSign P_pred ⁻¹' I_P) *
        rademacherMeasure (subseriesSum coinSign Q_pred ⁻¹' I_Q) :=
    hindep_PQ.measure_inter_preimage_eq_mul I_P I_Q measurableSet_Icc measurableSet_Icc
  -- Show `S_{Am} =ᵐ P + Q`
  obtain ⟨haeA, _⟩ := isRademacherSeq_coinSign.subseries_converges Am
  obtain ⟨haeP, _⟩ := isRademacherSeq_coinSign.subseries_converges P_pred
  obtain ⟨haeQ, _⟩ := isRademacherSeq_coinSign.subseries_converges Q_pred
  have hae_sum :
      ∀ᵐ ω ∂rademacherMeasure,
        subseriesSum coinSign Am ω =
          subseriesSum coinSign P_pred ω + subseriesSum coinSign Q_pred ω := by
    filter_upwards [haeA, haeP, haeQ] with ω hA hP hQ
    have hPQ := hP.add hQ
    have hterm_add :
        (fun M : ℕ =>
          (∑ n ∈ Finset.range M, subseriesTerm coinSign P_pred n ω) +
          (∑ n ∈ Finset.range M, subseriesTerm coinSign Q_pred n ω)) =
        (fun M : ℕ => ∑ n ∈ Finset.range M, subseriesTerm coinSign Am n ω) := by
      ext M
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [subseriesTerm, P_pred, Q_pred]
      by_cases hn : n < K₀ + d <;> by_cases hAn : Am n <;>
        simp [hn, not_le.2, le_of_not_gt, hAn]
    rw [hterm_add] at hPQ
    exact tendsto_nhds_unique hA hPQ
  let E_good : Set (ℕ → Bool) :=
    {ω | subseriesSum coinSign Am ω =
      subseriesSum coinSign P_pred ω + subseriesSum coinSign Q_pred ω}
  have hbad0 : rademacherMeasure E_goodᶜ = 0 := ae_iff.1 hae_sum
  have hinter_sub :
      (subseriesSum coinSign P_pred ⁻¹' I_P ∩ subseriesSum coinSign Q_pred ⁻¹' I_Q) ⊆
      E_goodᶜ ∪ {ω | |subseriesSum coinSign Am ω - y| ≤ δ₀} := by
    intro ω ⟨h1, h2⟩
    by_cases hg : ω ∈ E_good
    · right
      rw [ ← hpreP ] at h1
      rw [ ← hpreQ ] at h2
      change |subseriesSum coinSign P_pred ω - y| ≤ δ₀ / 4 at h1
      change |subseriesSum coinSign Q_pred ω| ≤ δ₀ / 2 at h2
      change |subseriesSum coinSign Am ω - y| ≤ δ₀
      have hge : subseriesSum coinSign Am ω =
          subseriesSum coinSign P_pred ω + subseriesSum coinSign Q_pred ω := hg
      rw [hge]
      have htri :
          |(subseriesSum coinSign P_pred ω + subseriesSum coinSign Q_pred ω) - y| ≤
          |subseriesSum coinSign P_pred ω - y| + |subseriesSum coinSign Q_pred ω| := by
        have : (subseriesSum coinSign P_pred ω + subseriesSum coinSign Q_pred ω) - y =
            (subseriesSum coinSign P_pred ω - y) + subseriesSum coinSign Q_pred ω := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
    · exact Or.inl hg
  have henn_bound :
      (1 / 2 : ℝ≥0∞) ^ (K₀ + d + 1) ≤
        rademacherMeasure {ω | |subseriesSum coinSign Am ω - y| ≤ δ₀} := by
    have hP_ge : (1 / 2 : ℝ≥0∞) ^ (K₀ + d) ≤
        rademacherMeasure (subseriesSum coinSign P_pred ⁻¹' I_P) := by
      rw [← hcyl_prob, ← hpreP]
      exact measure_mono hcyl_sub
    have hQ_ge : (1 / 2 : ℝ≥0∞) ≤
        rademacherMeasure (subseriesSum coinSign Q_pred ⁻¹' I_Q) := by
      rw [← hpreQ, ← ofReal_measureReal, ← ennreal_ofReal_one_half]
      exact ENNReal.ofReal_le_ofReal htail_prob
    calc
      (1 / 2 : ℝ≥0∞) ^ (K₀ + d + 1)
        = (1 / 2 : ℝ≥0∞) ^ (K₀ + d) * (1 / 2 : ℝ≥0∞) := pow_succ _ _
      _ ≤ rademacherMeasure (subseriesSum coinSign P_pred ⁻¹' I_P) *
            rademacherMeasure (subseriesSum coinSign Q_pred ⁻¹' I_Q) :=
          mul_le_mul' hP_ge hQ_ge
      _ = rademacherMeasure
            (subseriesSum coinSign P_pred ⁻¹' I_P ∩ subseriesSum coinSign Q_pred ⁻¹' I_Q) :=
          hmul_prob.symm
      _ ≤ rademacherMeasure E_goodᶜ +
            rademacherMeasure {ω | |subseriesSum coinSign Am ω - y| ≤ δ₀} :=
          (measure_mono hinter_sub).trans (measure_union_le _ _)
      _ = rademacherMeasure {ω | |subseriesSum coinSign Am ω - y| ≤ δ₀} := by
          rw [hbad0, zero_add]
  rw [measureReal_def]
  have htr := ENNReal.toReal_mono (measure_ne_top rademacherMeasure _) henn_bound
  have htoReal_pow :
      ((1 / 2 : ℝ≥0∞) ^ (K₀ + d + 1)).toReal = (1 / 2 : ℝ) ^ (K₀ + d + 1) := by
    rw [← ennreal_ofReal_one_half, ← ENNReal.ofReal_pow (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  rwa [htoReal_pow] at htr

/-- Lower bound on the `¬(m ∣ n)` reciprocal prime sum over `n < m * J`:
comparing the `m - 1` non-multiples of `m` in block `[m * j, m * (j + 1))` against all `m` primes
in the next block `[m * (j + 1), m * (j + 2))` gives
`((m - 1) / m) * (∑_{n < m * J} 1 / p_n - m) ≤ ∑_{n < m * J, ¬(m ∣ n)} 1 / p_n`. -/
private lemma sum_not_dvd_one_div_nthPrime_ge {m : ℕ} (hm : 2 ≤ m) (J : ℕ) :
    (((m : ℝ) - 1) / (m : ℝ)) *
        ((∑ n ∈ Finset.range (m * J), (1 / (nthPrime n : ℝ))) - (m : ℝ)) ≤
      ∑ n ∈ Finset.range (m * J), (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_sub_nn : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 (by omega)
    linarith
  rcases J with _ | J'
  · simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm_sub_nn hm_pos.le) (by linarith)
  -- Block comparison for each `j < J'`:
  have hblock : ∀ j : ℕ,
      (((m : ℝ) - 1) / (m : ℝ)) *
          (∑ s ∈ Finset.range m, (1 / (nthPrime (m * (j + 1) + s) : ℝ))) ≤
        ∑ r ∈ Finset.range m,
          (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) := by
    intro j
    -- Next block is `≤ m * (1 / p_{m * (j + 1)})`
    have hnext_le :
        ∑ s ∈ Finset.range m, (1 / (nthPrime (m * (j + 1) + s) : ℝ)) ≤
          (m : ℝ) * (1 / (nthPrime (m * (j + 1)) : ℝ)) := by
      calc
        ∑ s ∈ Finset.range m, (1 / (nthPrime (m * (j + 1) + s) : ℝ))
          ≤ ∑ _s ∈ Finset.range m, (1 / (nthPrime (m * (j + 1)) : ℝ)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            refine one_div_le_one_div_of_le (nthPrime_pos _) ?_
            exact Nat.cast_le.2 (nthPrime_strictMono.monotone (Nat.le_add_right _ s))
        _ = (m : ℝ) * (1 / (nthPrime (m * (j + 1)) : ℝ)) := by simp
    -- Current block has `m - 1` non-multiples `r ∈ Ico 1 m`, each `≥ 1 / p_{m * (j + 1)}`
    have hcurr_ge :
        ((m : ℝ) - 1) * (1 / (nthPrime (m * (j + 1)) : ℝ)) ≤
          ∑ r ∈ Finset.range m,
            (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) := by
      have hsub : Finset.Ico 1 m ⊆ Finset.range m := fun r hr =>
        Finset.mem_range.2 (Finset.mem_Ico.1 hr).2
      calc
        ((m : ℝ) - 1) * (1 / (nthPrime (m * (j + 1)) : ℝ))
          = ∑ _r ∈ Finset.Ico 1 m, (1 / (nthPrime (m * (j + 1)) : ℝ)) := by
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              congr 1
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        _ ≤ ∑ r ∈ Finset.Ico 1 m,
              (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) := by
              refine Finset.sum_le_sum fun r hr => ?_
              obtain ⟨hr1, hrm⟩ := Finset.mem_Ico.1 hr
              have hndvd : ¬(m ∣ (m * j + r)) := by
                rw [Nat.dvd_add_right ⟨j, rfl⟩]
                exact Nat.not_dvd_of_pos_of_lt hr1 hrm
              simp only [hndvd, not_false_eq_true, ↓reduceIte]
              refine one_div_le_one_div_of_le (nthPrime_pos _) ?_
              have hlt : m * j + r < m * (j + 1) := by
                have : m * (j + 1) = m * j + m := by ring
                omega
              exact Nat.cast_le.2 (nthPrime_strictMono hlt).le
        _ ≤ ∑ r ∈ Finset.range m,
              (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
                by_cases hd : m ∣ (m * j + n)
                · simp only [hd, not_true_eq_false, ↓reduceIte, le_rfl]
                · simp only [hd, not_false_eq_true, ↓reduceIte]
                  exact one_div_nonneg.2 (nthPrime_pos _).le
    calc
      (((m : ℝ) - 1) / (m : ℝ)) *
          (∑ s ∈ Finset.range m, (1 / (nthPrime (m * (j + 1) + s) : ℝ)))
        ≤ (((m : ℝ) - 1) / (m : ℝ)) * ((m : ℝ) * (1 / (nthPrime (m * (j + 1)) : ℝ))) :=
          mul_le_mul_of_nonneg_left hnext_le (div_nonneg hm_sub_nn hm_pos.le)
      _ = ((m : ℝ) - 1) * (1 / (nthPrime (m * (j + 1)) : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hm_pos.ne']
      _ ≤ ∑ r ∈ Finset.range m,
            (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) := hcurr_ge
  -- Decompose sums over `range (m * K)` into `K` blocks of length `m`
  have hblock_decomp : ∀ (f : ℕ → ℝ) (K : ℕ),
      ∑ n ∈ Finset.range (m * K), f n =
        ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range m, f (m * j + r) := by
    intro f K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  -- Sum `hblock j` over `j < J'`
  have hfirst_le : ∑ n ∈ Finset.range m, (1 / (nthPrime n : ℝ)) ≤ (m : ℝ) := by
    calc
      ∑ n ∈ Finset.range m, (1 / (nthPrime n : ℝ))
        ≤ ∑ _n ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          refine div_le_one_of_le₀ ?_ (nthPrime_pos n).le
          exact Nat.one_le_cast.2 (le_trans (by omega : 1 ≤ 2) (two_le_nthPrime n))
      _ = (m : ℝ) := by simp
  have htail_blocks :
      ∑ n ∈ Finset.range (m * (J' + 1)), (1 / (nthPrime n : ℝ)) -
          ∑ n ∈ Finset.range m, (1 / (nthPrime n : ℝ)) =
        ∑ j ∈ Finset.range J', ∑ s ∈ Finset.range m,
          (1 / (nthPrime (m * (j + 1) + s) : ℝ)) := by
    rw [hblock_decomp (fun n => 1 / (nthPrime n : ℝ)) (J' + 1), Finset.sum_range_succ']
    have h0 : ∑ r ∈ Finset.range m, (1 / (nthPrime (m * 0 + r) : ℝ)) =
        ∑ n ∈ Finset.range m, (1 / (nthPrime n : ℝ)) := by simp
    rw [h0, add_sub_cancel_right]
  calc
    (((m : ℝ) - 1) / (m : ℝ)) *
        ((∑ n ∈ Finset.range (m * (J' + 1)), (1 / (nthPrime n : ℝ))) - (m : ℝ))
      ≤ (((m : ℝ) - 1) / (m : ℝ)) *
          ((∑ n ∈ Finset.range (m * (J' + 1)), (1 / (nthPrime n : ℝ))) -
            ∑ n ∈ Finset.range m, (1 / (nthPrime n : ℝ))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hfirst_le _) (div_nonneg hm_sub_nn hm_pos.le)
    _ = ∑ j ∈ Finset.range J',
          (((m : ℝ) - 1) / (m : ℝ)) *
            (∑ s ∈ Finset.range m, (1 / (nthPrime (m * (j + 1) + s) : ℝ))) := by
        rw [htail_blocks, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range J', ∑ r ∈ Finset.range m,
          (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) :=
        Finset.sum_le_sum fun j _ => hblock j
    _ ≤ ∑ j ∈ Finset.range (J' + 1), ∑ r ∈ Finset.range m,
          (if ¬(m ∣ (m * j + r)) then (1 / (nthPrime (m * j + r) : ℝ)) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ J'))
          fun j _ _ => Finset.sum_nonneg fun r _ => by
            by_cases hd : m ∣ (m * j + r)
            · simp only [hd, not_true_eq_false, ↓reduceIte, le_rfl]
            · simp only [hd, not_false_eq_true, ↓reduceIte]
              exact one_div_nonneg.2 (nthPrime_pos _).le
    _ = ∑ n ∈ Finset.range (m * (J' + 1)),
          (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) :=
        (hblock_decomp (fun n => if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) (J' + 1)).symm

private lemma primeCounting_le_self (M : ℕ) : Nat.primeCounting M ≤ M := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE M ⊆ Finset.Icc 1 M := by
    intro p hp
    exact Finset.mem_Icc.2
      ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Strict Positivity Everywhere**:
`rademacherPrimeDensity x > 0` for every `x ∈ ℝ` (its support is the entire real line). -/
theorem rademacherPrimeDensity_pos (x : ℝ) : 0 < rademacherPrimeDensity x := by
  obtain ⟨u₀, δ₀, c₀, hδ₀, hc₀, hconv⟩ :=
    exists_rademacherPrimeDensity_ge_subseries (m := 2) le_rfl
  obtain ⟨K₀, happrox⟩ := exists_rademacherMeasure_subseries_approx_ge (m := 2) hδ₀
  obtain ⟨C, hC_pos, hMertens⟩ := sum_primesLE_one_div_bounds (ε := 1 / 2) (by norm_num)
  -- Choose `y ≥ 2` large enough that `(1 / 2) * ((1 / 2) * log (log y) - C - 2) ≥ target`
  set target : ℝ :=
    |x - u₀| + 2 * (∑ n ∈ Finset.range K₀, (1 / (nthPrime n : ℝ))) + 1
  set y : ℝ := max 2 (Real.exp (Real.exp (4 * target + 2 * C + 8)))
  have hy2 : (2 : ℝ) ≤ y := le_max_left _ _
  have hlogy : 4 * target + 2 * C + 8 ≤ Real.log (Real.log y) := by
    have h1 : Real.exp (Real.exp (4 * target + 2 * C + 8)) ≤ y := le_max_right _ _
    have h2 : Real.exp (4 * target + 2 * C + 8) ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact h1
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h2)]
    exact h2
  set J : ℕ := max K₀ (Nat.primeCounting ⌊y⌋₊ / 2 + 1)
  set N : ℕ := 2 * J
  have hNK₀ : K₀ ≤ N := by
    have h1 : K₀ ≤ J := le_max_left _ _
    dsimp [N]; omega
  have hπ_le_N : Nat.primeCounting ⌊y⌋₊ ≤ N := by
    have h1 : Nat.primeCounting ⌊y⌋₊ / 2 + 1 ≤ J := le_max_right _ _
    have hdm := Nat.div_add_mod (Nat.primeCounting ⌊y⌋₊) 2
    have hrm : Nat.primeCounting ⌊y⌋₊ % 2 < 2 := Nat.mod_lt _ zero_lt_two
    dsimp [N]; omega
  have hfull_ge : (1 / 2 : ℝ) * Real.log (Real.log y) - C ≤
      ∑ n ∈ Finset.range N, (1 / (nthPrime n : ℝ)) := by
    have hsub : Finset.range (Nat.primeCounting ⌊y⌋₊) ⊆ Finset.range N :=
      Finset.range_mono hπ_le_N
    calc
      (1 / 2 : ℝ) * Real.log (Real.log y) - C
        = (1 - (1 / 2 : ℝ)) * Real.log (Real.log y) - C := by ring
      _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) := (hMertens y hy2).1
      _ = ∑ n ∈ Finset.range (Nat.primeCounting ⌊y⌋₊), (1 / (nthPrime n : ℝ)) :=
          (sum_range_primeCounting_nthPrime (fun k => (1 / (k : ℝ))) ⌊y⌋₊).symm
      _ ≤ ∑ n ∈ Finset.range N, (1 / (nthPrime n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            one_div_nonneg.2 (nthPrime_pos n).le
  have hodd_ge := sum_not_dvd_one_div_nthPrime_ge (m := 2) le_rfl J
  have hhead_le :
      ∑ n ∈ Finset.range K₀, (if ¬(2 ∣ n) then (1 / (nthPrime n : ℝ)) else 0) ≤
        ∑ n ∈ Finset.range K₀, (1 / (nthPrime n : ℝ)) :=
    Finset.sum_le_sum fun n _ => by
      by_cases hd : 2 ∣ n
      · simp only [hd, not_true_eq_false, ↓reduceIte]
        exact one_div_nonneg.2 (nthPrime_pos n).le
      · simp only [hd, not_false_eq_true, ↓reduceIte, le_rfl]
  have hsplit :
      ∑ n ∈ Finset.range N, (if ¬(2 ∣ n) then (1 / (nthPrime n : ℝ)) else 0) =
      (∑ n ∈ Finset.range K₀, (if ¬(2 ∣ n) then (1 / (nthPrime n : ℝ)) else 0)) +
      (∑ n ∈ Finset.Ico K₀ N, (if ¬(2 ∣ n) then (1 / (nthPrime n : ℝ)) else 0)) :=
    (Finset.sum_range_add_sum_Ico _ hNK₀).symm
  have hreach :
      |x - u₀| + (∑ n ∈ Finset.range K₀, (1 / (nthPrime n : ℝ))) ≤
        ∑ n ∈ Finset.Ico K₀ N, (if ¬(2 ∣ n) then (1 / (nthPrime n : ℝ)) else 0) := by
    have hodd_ge' : (1 / 2 : ℝ) *
        ((∑ n ∈ Finset.range N, (1 / (nthPrime n : ℝ))) - 2) ≤
        ∑ n ∈ Finset.range N, (if ¬(2 ∣ n) then (1 / (nthPrime n : ℝ)) else 0) := by
      dsimp [N]
      have h12 : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      have h2r : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h12, h2r] at hodd_ge
      exact hodd_ge
    dsimp [target] at hlogy
    linarith
  have hprob := happrox (x - u₀) N hNK₀ hreach
  have hpos : 0 < c₀ * (1 / 2 : ℝ) ^ (N + 1) := by positivity
  exact lt_of_lt_of_le hpos ((mul_le_mul_of_nonneg_left hprob hc₀.le).trans (hconv x))

/-- **Pointwise Triple-Exponential Lower Bound**:
For every `ε > 0`, for all sufficiently large `|x|`,
`exp (-exp (exp ((1 + ε) * |x|))) ≤ rademacherPrimeDensity x`. -/
theorem rademacherPrimeDensity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, Real.exp 1 < X₀ ∧ ∀ x : ℝ, X₀ ≤ |x| →
      Real.exp (-Real.exp (Real.exp ((1 + ε) * |x|))) ≤ rademacherPrimeDensity x := by
  -- Choose `m ≥ 2` and `0 < η ≤ 1 / 2` so that `((m - 1) / m) * (1 - η) * (1 + ε / 2) > 1`
  set α : ℝ := 1 + ε / 2
  have hα_gt1 : 1 < α := by dsimp [α]; linarith
  -- Choose `m` so `(m - 1) / m ≥ (1 + α) / (2 * α)`, i.e. `1 / m ≤ (α - 1) / (2 * α)`
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = max 2 (⌈(4 * α) / (α - 1)⌉₊ + 1) := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by rw [hm_def]; exact le_max_left _ _
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ratio : (1 + α) / (2 * α) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have hm_gt : (4 * α) / (α - 1) < (m : ℝ) := by
      have h1 : ⌈(4 * α) / (α - 1)⌉₊ + 1 ≤ m := by rw [hm_def]; exact le_max_right _ _
      have h2 : (4 * α) / (α - 1) ≤ (⌈(4 * α) / (α - 1)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(4 * α) / (α - 1)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hα_sub : 0 < α - 1 := by linarith
    have h1m : 1 / (m : ℝ) ≤ (α - 1) / (4 * α) := by
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      have := (div_lt_iff₀ hα_sub).1 hm_gt
      linarith
    have hrew : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have hrew2 : (1 + α) / (2 * α) = 1 - (α - 1) / (2 * α) := by
      field_simp [(by positivity : 0 < 2 * α).ne']; ring
    rw [hrew, hrew2]
    have : (α - 1) / (4 * α) ≤ (α - 1) / (2 * α) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  clear hm_def
  -- Choose `η := (α - 1) / (4 * (1 + α)) > 0`, so `((1 + α) / (2 * α)) * (1 - η) * α > 1`
  set η : ℝ := (α - 1) / (4 * (1 + α))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h1mη_pos : 0 < 1 - η := by
    dsimp [η]
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hprod_gt1 : 1 + (α - 1) / 4 ≤ (((m : ℝ) - 1) / (m : ℝ)) * (1 - η) * α := by
    have h1 : ((1 + α) / (2 * α)) * (1 - η) * α ≤ (((m : ℝ) - 1) / (m : ℝ)) * (1 - η) * α := by
      gcongr
    have h2 : ((1 + α) / (2 * α)) * (1 - η) * α = 1 + (3 / 8 : ℝ) * (α - 1) := by
      dsimp [η]
      field_simp [(by positivity : 0 < α).ne', (by positivity : 0 < 1 + α).ne']
      ring
    linarith
  set β : ℝ := (α - 1) / 4
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  -- Obtain convolution parameters `(u₀, δ₀, c₀)`, greedy cutoff `K₀`, and Mertens constant `C`
  obtain ⟨u₀, δ₀, c₀, hδ₀, hc₀, hconv⟩ := exists_rademacherPrimeDensity_ge_subseries hm2
  obtain ⟨K₀, happrox⟩ := exists_rademacherMeasure_subseries_approx_ge (m := m) hδ₀
  obtain ⟨C, hC_pos, hMertens⟩ := sum_primesLE_one_div_bounds hη_pos
  set H₀ : ℝ := ∑ n ∈ Finset.range K₀, (1 / (nthPrime n : ℝ))
  have hH₀_nn : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ => by positivity
  set D₀ : ℝ := |u₀| + 2 * H₀ + C + (m : ℝ) + 1
  -- Threshold `X₀`:
  -- (a) `β * |x| ≥ D₀`,
  -- (b) `exp (α * |x|) ≥ max 2 ((m * (K₀ + 2) + 1 - log c₀) / 1)` and
  --     `exp (exp ((1 + ε) * |x|)) ≥ (exp (exp (α * |x|)) + m * (K₀ + 2) + 2) * log 2 - log c₀`.
  set M_const : ℝ := (m : ℝ) * ((K₀ : ℝ) + 2) + 2 + |Real.log c₀|
  have hM_pos : 1 ≤ M_const := by
    dsimp [M_const]
    have h1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h2 : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
    have h3 : 0 ≤ |Real.log c₀| := abs_nonneg _
    nlinarith
  set X₁ : ℝ := D₀ / β + 1
  set X₂ : ℝ := max (2 / ε) (Real.log (Real.log (M_const + 1) + 1) / α + 1)
  set X₀ : ℝ := max (max (Real.exp 1 + 1) X₁) X₂
  have hX₀_gt : Real.exp 1 < X₀ :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀_gt, fun x hx => ?_⟩
  have hx_pos : 0 < |x| := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_gt.le.trans hx)
  set y : ℝ := Real.exp (Real.exp (α * |x|))
  have hy2 : (2 : ℝ) ≤ y := by
    have h1 : (1 : ℝ) ≤ Real.exp (α * |x|) := Real.one_le_exp (by positivity)
    have h2 : Real.exp 1 ≤ y := Real.exp_le_exp.2 h1
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
      linarith
    linarith
  set J : ℕ := max K₀ (Nat.primeCounting ⌊y⌋₊ / m + 1)
  set N : ℕ := m * J
  have hNK₀ : K₀ ≤ N := by
    have h1 : K₀ ≤ J := le_max_left _ _
    have : 1 * K₀ ≤ m * J := Nat.mul_le_mul (by omega) h1
    simpa [N] using this
  have hπ_le_N : Nat.primeCounting ⌊y⌋₊ ≤ N := by
    dsimp [N]
    calc
      Nat.primeCounting ⌊y⌋₊
        = m * (Nat.primeCounting ⌊y⌋₊ / m) + Nat.primeCounting ⌊y⌋₊ % m :=
          (Nat.div_add_mod _ m).symm
      _ ≤ m * (Nat.primeCounting ⌊y⌋₊ / m) + m :=
          Nat.add_le_add_left (Nat.mod_lt _ (by omega)).le _
      _ = m * (Nat.primeCounting ⌊y⌋₊ / m + 1) := by ring
      _ ≤ m * J := Nat.mul_le_mul_left m (le_max_right _ _)
  -- Upper bound on `N`: `N ≤ y + m * (K₀ + 1)`
  have hN_le : (N : ℝ) ≤ y + (m : ℝ) * ((K₀ : ℝ) + 1) := by
    have hJ_le : J ≤ Nat.primeCounting ⌊y⌋₊ / m + 1 + K₀ :=
      max_le (Nat.le_add_left K₀ _) (Nat.le_add_right _ K₀)
    have hN_nat : N ≤ m * (Nat.primeCounting ⌊y⌋₊ / m) + m * (K₀ + 1) := by
      calc
        N = m * J := rfl
        _ ≤ m * (Nat.primeCounting ⌊y⌋₊ / m + 1 + K₀) := Nat.mul_le_mul_left m hJ_le
        _ = m * (Nat.primeCounting ⌊y⌋₊ / m) + m * (K₀ + 1) := by ring
    have hdiv_le : m * (Nat.primeCounting ⌊y⌋₊ / m) ≤ ⌊y⌋₊ :=
      (Nat.mul_div_le _ m).trans (primeCounting_le_self ⌊y⌋₊)
    have hN_nat2 : N ≤ ⌊y⌋₊ + m * (K₀ + 1) := le_trans hN_nat (Nat.add_le_add_right hdiv_le _)
    calc
      (N : ℝ) ≤ ((⌊y⌋₊ + m * (K₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hN_nat2
      _ = (⌊y⌋₊ : ℝ) + (m : ℝ) * ((K₀ : ℝ) + 1) := by push_cast; ring
      _ ≤ y + (m : ℝ) * ((K₀ : ℝ) + 1) := add_le_add (Nat.floor_le (Real.exp_nonneg _)) le_rfl
  -- Check greedy reachability condition
  have hreach :
      |x - u₀| + H₀ ≤
        ∑ n ∈ Finset.Ico K₀ N, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) := by
    have hloglog_y : Real.log (Real.log y) = α * |x| := by
      dsimp [y]; rw [Real.log_exp, Real.log_exp]
    have hfull_ge : (1 - η) * (α * |x|) - C ≤
        ∑ n ∈ Finset.range N, (1 / (nthPrime n : ℝ)) := by
      have hmert := (hMertens y hy2).1
      rw [hloglog_y] at hmert
      exact hmert.trans (by
        rw [← sum_range_primeCounting_nthPrime (fun k => (1 / (k : ℝ))) ⌊y⌋₊]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hπ_le_N)
          fun n _ _ => one_div_nonneg.2 (nthPrime_pos n).le)
    have hndvd_ge := sum_not_dvd_one_div_nthPrime_ge hm2 J
    have hratio_le1 : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; linarith
    have hratio_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      exact div_nonneg (by linarith) hm_pos.le
    have h1 : (((m : ℝ) - 1) / (m : ℝ)) * ((1 - η) * (α * |x|) - C - (m : ℝ)) ≤
        ∑ n ∈ Finset.range N, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hfull_ge _) hratio_nn).trans hndvd_ge
    have hsplit :
        ∑ n ∈ Finset.range N, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) =
        (∑ n ∈ Finset.range K₀, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0)) +
        (∑ n ∈ Finset.Ico K₀ N, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0)) :=
      (Finset.sum_range_add_sum_Ico _ hNK₀).symm
    have hhead_le :
        ∑ n ∈ Finset.range K₀, (if ¬(m ∣ n) then (1 / (nthPrime n : ℝ)) else 0) ≤ H₀ :=
      Finset.sum_le_sum fun n _ => by
        by_cases hd : m ∣ n
        · simp only [hd, not_true_eq_false, ↓reduceIte]
          exact one_div_nonneg.2 (nthPrime_pos n).le
        · simp only [hd, not_false_eq_true, ↓reduceIte, le_rfl]
    have hx1 : X₁ ≤ |x| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hβx : D₀ ≤ β * |x| := by
      have : D₀ / β < |x| := lt_of_lt_of_le (by dsimp [X₁]; linarith) hx1
      rw [mul_comm]
      exact ((div_lt_iff₀ hβ_pos).1 this).le
    have habs_xu : |x - u₀| ≤ |x| + |u₀| := abs_sub _ _
    have hCM_le : (((m : ℝ) - 1) / (m : ℝ)) * (C + (m : ℝ)) ≤ C + (m : ℝ) :=
      mul_le_of_le_one_left (by positivity) hratio_le1
    have hprod_x : (1 + β) * |x| ≤ (((m : ℝ) - 1) / (m : ℝ)) * (1 - η) * α * |x| :=
      mul_le_mul_of_nonneg_right hprod_gt1 hx_pos.le
    have halg :
        (((m : ℝ) - 1) / (m : ℝ)) * ((1 - η) * (α * |x|) - C - (m : ℝ)) =
        (((m : ℝ) - 1) / (m : ℝ)) * (1 - η) * α * |x| -
          (((m : ℝ) - 1) / (m : ℝ)) * (C + (m : ℝ)) := by ring
    rw [halg] at h1
    dsimp [D₀] at hβx
    linarith
  -- Apply convolution + greedy lower bound: `f x ≥ c₀ * (1 / 2) ^ (N + 1)`
  have hprob := happrox (x - u₀) N hNK₀ hreach
  have hfx_ge : c₀ * (1 / 2 : ℝ) ^ (N + 1) ≤ rademacherPrimeDensity x :=
    (mul_le_mul_of_nonneg_left hprob hc₀.le).trans (hconv x)
  -- Compare `c₀ * (1 / 2) ^ (N + 1)` with `exp (-exp (exp ((1 + ε) * |x|)))`
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have hc0_pow_eq :
      c₀ * (1 / 2 : ℝ) ^ (N + 1) = Real.exp (Real.log c₀ - ((N : ℝ) + 1) * Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log hc₀]
    have h2pow : (2 : ℝ) ^ (N + 1) = Real.exp (((N : ℝ) + 1) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos zero_lt_two (N + 1)), Real.log_pow]
      push_cast; rfl
    rw [← h2pow, one_div, inv_pow, div_eq_mul_inv]
  rw [hc0_pow_eq] at hfx_ge
  refine le_trans (Real.exp_le_exp.2 ?_) hfx_ge
  -- Bound `((N : ℝ) + 1) * log 2 - log c₀ ≤ y + M_const ≤ 2 * y ≤ exp (exp ((1 + ε) * |x|))`
  have hx2 : X₂ ≤ |x| := le_trans (le_max_right _ _) hx
  have hN_log2_le : ((N : ℝ) + 1) * Real.log 2 - Real.log c₀ ≤ y + M_const := by
    have h1 : ((N : ℝ) + 1) * Real.log 2 ≤ ((N : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt1.le (by positivity)
    have h2 : -Real.log c₀ ≤ |Real.log c₀| := neg_le_abs _
    have hm_nn : 0 ≤ (m : ℝ) := hm_pos.le
    dsimp [M_const]
    linarith
  have hM_le_y : M_const ≤ y := by
    have hx_log : Real.log (Real.log (M_const + 1) + 1) / α + 1 ≤ |x| :=
      le_trans (le_max_right _ _) hx2
    have hαx : Real.log (Real.log (M_const + 1) + 1) ≤ α * |x| := by
      have hα_pos : 0 < α := by linarith
      have hdiv : Real.log (Real.log (M_const + 1) + 1) / α ≤ |x| := by linarith
      rw [mul_comm]
      exact (div_le_iff₀ hα_pos).1 hdiv
    have hpos1 : 0 < Real.log (M_const + 1) + 1 := by
      have : 0 ≤ Real.log (M_const + 1) := Real.log_nonneg (by linarith)
      linarith
    have hexp1 : Real.log (M_const + 1) ≤ Real.exp (α * |x|) := by
      calc
        Real.log (M_const + 1) ≤ Real.log (M_const + 1) + 1 := by linarith
        _ = Real.exp (Real.log (Real.log (M_const + 1) + 1)) := (Real.exp_log hpos1).symm
        _ ≤ Real.exp (α * |x|) := Real.exp_le_exp.2 hαx
    calc
      M_const ≤ M_const + 1 := by linarith
      _ = Real.exp (Real.log (M_const + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.exp (α * |x|)) := Real.exp_le_exp.2 hexp1
  have h2y_le : 2 * y ≤ Real.exp (Real.exp ((1 + ε) * |x|)) := by
    have hx_eps : 2 / ε ≤ |x| := le_trans (le_max_left _ _) hx2
    have heps_one : (1 : ℝ) ≤ (ε / 2) * |x| := by
      have := (div_le_iff₀ hε).1 hx_eps
      linarith
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
      linarith
    have hexp_eps : (2 : ℝ) ≤ Real.exp ((ε / 2) * |x|) :=
      he1.trans (Real.exp_le_exp.2 heps_one)
    have hexp_α1 : (1 : ℝ) ≤ Real.exp (α * |x|) := Real.one_le_exp (by positivity)
    have hexp_sum : Real.exp (α * |x|) + 1 ≤ Real.exp ((1 + ε) * |x|) := by
      have hsplit_arg : (1 + ε) * |x| = α * |x| + (ε / 2) * |x| := by
        dsimp [α]; ring
      rw [hsplit_arg, Real.exp_add]
      calc
        Real.exp (α * |x|) + 1 ≤ Real.exp (α * |x|) + Real.exp (α * |x|) := by linarith
        _ = Real.exp (α * |x|) * 2 := by ring
        _ ≤ Real.exp (α * |x|) * Real.exp ((ε / 2) * |x|) :=
            mul_le_mul_of_nonneg_left hexp_eps (by positivity)
    calc
      2 * y ≤ Real.exp 1 * y := mul_le_mul_of_nonneg_right he1 (by dsimp [y]; positivity)
      _ = Real.exp (Real.exp (α * |x|) + 1) := by
          dsimp [y]; rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp (Real.exp ((1 + ε) * |x|)) := Real.exp_le_exp.2 hexp_sum
  linarith

/-- **Sharp Triple-Exponential Tail Decay of the Rademacher Prime Series Density**:
As `|x| → ∞` (`Filter.cocompact ℝ`),
`log (log (log (1 / rademacherPrimeDensity x))) / |x| → 1`. -/
theorem rademacherPrimeDensity_tripleExponentialTail :
    Tendsto
      (fun x : ℝ =>
        Real.log (Real.log (Real.log (1 / rademacherPrimeDensity x))) / |x|)
      (Filter.cocompact ℝ) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h1mδ_pos : 0 < 1 - δ := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  obtain ⟨X₁, hX₁_gt, hup⟩ := rademacherPrimeDensity_upper_bound hδ_pos
  obtain ⟨X₂, hX₂_gt, hlo⟩ := rademacherPrimeDensity_lower_bound hδ_pos
  set X₀ : ℝ := max X₁ X₂
  have hX₀_gt : Real.exp 1 < X₀ := lt_of_lt_of_le hX₁_gt (le_max_left _ _)
  have hcocomp : {x : ℝ | X₀ ≤ |x|} ∈ Filter.cocompact ℝ := by
    refine Filter.mem_of_superset (isCompact_Icc (a := -X₀) (b := X₀)).compl_mem_cocompact ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    change X₀ ≤ |x|
    rcases hx with h1 | h2
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl h2.le)
  filter_upwards [hcocomp] with x hx
  have hx_ge1 : X₁ ≤ |x| := le_trans (le_max_left _ _) hx
  have hx_ge2 : X₂ ≤ |x| := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < |x| := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_gt.le.trans hx)
  have hfx_pos : 0 < rademacherPrimeDensity x := rademacherPrimeDensity_pos x
  have hfx_up := hup x hx_ge1
  have hfx_lo := hlo x hx_ge2
  set u_lo : ℝ := (1 - δ) * |x|
  set u_hi : ℝ := (1 + δ) * |x|
  have hulo_pos : 0 < u_lo := mul_pos h1mδ_pos hx_pos
  -- Upper bound on `f x` gives lower bound `u_lo ≤ log (log (log (1 / f x)))`
  have hinv_ge :
      Real.exp (Real.exp (Real.exp u_lo)) ≤ 1 / rademacherPrimeDensity x := by
    rw [le_div_iff₀ hfx_pos]
    calc
      Real.exp (Real.exp (Real.exp u_lo)) * rademacherPrimeDensity x
        ≤ Real.exp (Real.exp (Real.exp u_lo)) * Real.exp (-Real.exp (Real.exp u_lo)) :=
          mul_le_mul_of_nonneg_left hfx_up (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog1_ge : Real.exp (Real.exp u_lo) ≤ Real.log (1 / rademacherPrimeDensity x) := by
    have := Real.log_le_log (Real.exp_pos _) hinv_ge
    rwa [Real.log_exp] at this
  have hlog2_ge :
      Real.exp u_lo ≤ Real.log (Real.log (1 / rademacherPrimeDensity x)) := by
    have := Real.log_le_log (Real.exp_pos _) hlog1_ge
    rwa [Real.log_exp] at this
  have hlog3_ge :
      u_lo ≤ Real.log (Real.log (Real.log (1 / rademacherPrimeDensity x))) := by
    have := Real.log_le_log (Real.exp_pos _) hlog2_ge
    rwa [Real.log_exp] at this
  -- Lower bound on `f x` gives upper bound `log (log (log (1 / f x))) ≤ u_hi`
  have hinv_le :
      1 / rademacherPrimeDensity x ≤ Real.exp (Real.exp (Real.exp u_hi)) := by
    rw [div_le_iff₀ hfx_pos]
    calc
      (1 : ℝ) = Real.exp (Real.exp (Real.exp u_hi)) * Real.exp (-Real.exp (Real.exp u_hi)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (Real.exp (Real.exp u_hi)) * rademacherPrimeDensity x :=
        mul_le_mul_of_nonneg_left hfx_lo (Real.exp_pos _).le
  have hlog1_pos : 0 < Real.log (1 / rademacherPrimeDensity x) :=
    lt_of_lt_of_le (Real.exp_pos _) hlog1_ge
  have hlog2_pos : 0 < Real.log (Real.log (1 / rademacherPrimeDensity x)) :=
    lt_of_lt_of_le (Real.exp_pos _) hlog2_ge
  have hlog1_le : Real.log (1 / rademacherPrimeDensity x) ≤ Real.exp (Real.exp u_hi) := by
    have := Real.log_le_log (one_div_pos.2 hfx_pos) hinv_le
    rwa [Real.log_exp] at this
  have hlog2_le :
      Real.log (Real.log (1 / rademacherPrimeDensity x)) ≤ Real.exp u_hi := by
    have := Real.log_le_log hlog1_pos hlog1_le
    rwa [Real.log_exp] at this
  have hlog3_le :
      Real.log (Real.log (Real.log (1 / rademacherPrimeDensity x))) ≤ u_hi := by
    have := Real.log_le_log hlog2_pos hlog2_le
    rwa [Real.log_exp] at this
  -- Divide by `|x|` and conclude `dist (... / |x|) 1 < ε`
  rw [Real.dist_eq]
  have hdiv_ge : 1 - δ ≤
      Real.log (Real.log (Real.log (1 / rademacherPrimeDensity x))) / |x| := by
    rw [le_div_iff₀ hx_pos]; exact hlog3_ge
  have hdiv_le :
      Real.log (Real.log (Real.log (1 / rademacherPrimeDensity x))) / |x| ≤ 1 + δ := by
    rw [div_le_iff₀ hx_pos]; exact hlog3_le
  have habs_le :
      |Real.log (Real.log (Real.log (1 / rademacherPrimeDensity x))) / |x| - 1| ≤ δ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt habs_le hδ_lt_eps

end TLMC.P00000000136
