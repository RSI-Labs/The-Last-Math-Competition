import Main.Vaughan
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Rayleigh

noncomputable section

open Finset Real Complex Filter MeasureTheory
open scoped goldenRatio ArithmeticFunction.vonMangoldt Topology symmDiff

namespace TLMC.P00000000134

/-!
# Prime density in the Rayleigh-complementary Beatty sequences `(⌊nφ⌋, ⌊nφ²⌋)`

This module proves:
1. Fractional-part characterization of Beatty sequences and Rayleigh partitioning of `ℕ_{\ge 1}`
   between `B_φ = {⌊nφ⌋ : n ≥ 1}` and `B_{φ²} = {⌊nφ²⌋ : n ≥ 1}`.
2. Weyl equidistribution weighted by the von Mangoldt function `Λ(n)` on `AddCircle 1`, deduced
   from `Main.Vaughan` and `AddCircle.span_fourier_closure_eq_top`.
3. The asymptotic prime counts
   `π_{B_φ}(x) * log x / x → φ⁻¹` and `π_{B_{φ²}}(x) * log x / x → (φ²)⁻¹`,
   whence `(π_{B_φ}(x) - π_{B_{φ²}}(x)) * log x / x → √5 - 2 > 0`.
-/

/-- Membership of a natural number `m` in the Beatty sequence `(⌊n * α⌋)_{n ≥ 1}`. -/
def InBeattySeq (α : ℝ) (m : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ (m : ℤ) = ⌊(n : ℝ) * α⌋

/-- Count of primes `p ≤ x` belonging to the Beatty sequence `(⌊n * α⌋)_{n ≥ 1}`. -/
def beattyPrimeCount (α x : ℝ) : ℕ :=
  Set.ncard {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime ∧ InBeattySeq α p}

/-- Difference of the counts of primes `≤ x` in the Rayleigh-complementary Beatty pair
`(⌊nφ⌋, ⌊nφ²⌋)`. -/
def beattyPrimeDiff (x : ℝ) : ℝ :=
  (beattyPrimeCount φ x : ℝ) - (beattyPrimeCount (φ ^ 2) x : ℝ)

/-! ### Relating `beattyPrimeCount` to finite prime filters -/

lemma beattyPrimeCount_eq_card_Ioc {α x : ℝ} (hx : 0 ≤ x) :
    beattyPrimeCount α x =
      by classical exact #{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ InBeattySeq α p} := by
  classical
  unfold beattyPrimeCount
  have hset : {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime ∧ InBeattySeq α p} =
      (({p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ InBeattySeq α p} : Finset ℕ) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpx, hprime, hbeatty⟩
      exact ⟨⟨hprime.pos, (Nat.le_floor_iff hx).mpr hpx⟩, hprime, hbeatty⟩
    · rintro ⟨⟨_, hpfl⟩, hprime, hbeatty⟩
      exact ⟨(Nat.le_floor_iff hx).mp hpfl, hprime, hbeatty⟩
  rw [hset, Set.ncard_coe_finset]

/-! ### Fractional-part characterization and Rayleigh partition -/

lemma inBeattySeq_iff_beattySeq_pos {α : ℝ} {m : ℕ} :
    InBeattySeq α m ↔ (m : ℤ) ∈ {beattySeq α k | k > 0} := by
  constructor
  · rintro ⟨n, hn, hfl⟩
    exact ⟨(n : ℤ), by exact_mod_cast hn, by simpa [beattySeq] using hfl.symm⟩
  · rintro ⟨k, hk, hfl⟩
    refine ⟨k.toNat, ?_, ?_⟩
    · have hk1 : (1 : ℤ) ≤ k := hk
      omega
    · have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by
          rw [Int.toNat_of_nonneg hk.le]
        exact_mod_cast this
      rw [hk_eq]
      simpa [beattySeq] using hfl.symm

lemma inBeattySeq_iff_fract_lt {α : ℝ} (hα1 : 1 < α) (hirr : Irrational α)
    {m : ℕ} (hm : 1 ≤ m) :
    InBeattySeq α m ↔ Int.fract (((m : ℝ) + 1) / α) < α⁻¹ := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  constructor
  · rintro ⟨n, hn, hfl⟩
    have hn0 : n ≠ 0 := by omega
    have h1 : (m : ℝ) ≤ (n : ℝ) * α := by
      have := Int.floor_le ((n : ℝ) * α)
      rwa [← hfl, Int.cast_natCast] at this
    have hne : (n : ℝ) * α ≠ (m : ℝ) := by
      intro heq
      exact (hirr.natCast_mul hn0).ne_int (m : ℤ) (by simpa using heq)
    have h1_strict : (m : ℝ) < (n : ℝ) * α := lt_of_le_of_ne h1 hne.symm
    have h2 : (n : ℝ) * α < (m : ℝ) + 1 := by
      have := Int.lt_floor_add_one ((n : ℝ) * α)
      rwa [← hfl, Int.cast_natCast] at this
    have hdiv1 : (m : ℝ) / α < (n : ℝ) := (div_lt_iff₀ hα0).mpr h1_strict
    have hdiv2 : (n : ℝ) < ((m : ℝ) + 1) / α := (lt_div_iff₀ hα0).mpr h2
    have hfloor : ⌊((m : ℝ) + 1) / α⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      refine ⟨hdiv2.le, ?_⟩
      calc ((m : ℝ) + 1) / α = (m : ℝ) / α + α⁻¹ := by rw [add_div, one_div]
        _ < (n : ℝ) + 1 := add_lt_add hdiv1 hαinv_lt
    rw [Int.fract, hfloor, Int.cast_natCast]
    have : ((m : ℝ) + 1) / α = (m : ℝ) / α + α⁻¹ := by rw [add_div, one_div]
    linarith
  · intro hfract
    set k : ℤ := ⌊((m : ℝ) + 1) / α⌋
    have hfk : ((m : ℝ) + 1) / α - (k : ℝ) < α⁻¹ := by
      rw [Int.fract] at hfract
      exact hfract
    have hmk : (m : ℝ) / α < (k : ℝ) := by
      have : ((m : ℝ) + 1) / α = (m : ℝ) / α + α⁻¹ := by rw [add_div, one_div]
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) / α := div_pos (by exact_mod_cast hm) hα0
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := hm_pos.trans hmk
    have hk_pos : 0 < k := by exact_mod_cast hk_pos_R
    set n : ℕ := k.toNat
    have hn1 : 1 ≤ n := by omega
    have hnk : (n : ℝ) = (k : ℝ) := by
      have : (n : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
      exact_mod_cast this
    have hk_le : (n : ℝ) ≤ ((m : ℝ) + 1) / α := by
      rw [hnk]; exact Int.floor_le _
    have hk_lt : (n : ℝ) < ((m : ℝ) + 1) / α := by
      refine lt_of_le_of_ne hk_le ?_
      intro heq
      have hmul : (n : ℝ) * α = ((m + 1 : ℤ) : ℝ) := by
        have := (eq_div_iff hα0.ne').mp heq
        push_cast
        linarith
      exact (hirr.natCast_mul (by omega : n ≠ 0)).ne_int (m + 1 : ℤ) hmul
    refine ⟨n, hn1, ?_⟩
    symm
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨((div_lt_iff₀ hα0).mp (hnk ▸ hmk)).le, (lt_div_iff₀ hα0).mp hk_lt⟩

lemma holderConjugate_goldenRatio : Real.HolderConjugate φ (φ ^ 2) where
  inv_add_inv_eq_inv := by
    have h1 : φ⁻¹ = φ - 1 := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith [Real.goldenRatio_sq]
    have h2 : (φ ^ 2)⁻¹ = 2 - φ := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith [Real.goldenRatio_sq]
    rw [h1, h2, inv_one]
    ring
  left_pos := Real.goldenRatio_pos
  right_pos := pow_pos Real.goldenRatio_pos 2

lemma goldenRatio_sq_irrational : Irrational (φ ^ 2) := by
  rw [Real.goldenRatio_sq, add_comm]
  simpa using Real.goldenRatio_irrational.ratCast_add (1 : ℚ)

lemma one_lt_goldenRatio_sq : 1 < φ ^ 2 := by
  rw [Real.goldenRatio_sq]
  linarith [Real.one_lt_goldenRatio]

lemma inBeattySeq_goldenRatio_iff_not {m : ℕ} (hm : 1 ≤ m) :
    InBeattySeq (φ ^ 2) m ↔ ¬ InBeattySeq φ m := by
  rw [inBeattySeq_iff_beattySeq_pos, inBeattySeq_iff_beattySeq_pos]
  have hray :=
    Real.goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos holderConjugate_goldenRatio
  have hmem : (m : ℤ) ∈ {beattySeq φ k | k > 0} ∆ {beattySeq (φ ^ 2) k | k > 0} := by
    rw [hray]
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast hm
  rw [Set.mem_symmDiff] at hmem
  tauto

lemma psi_eq_sum_beatty_goldenRatio (x : ℝ) :
    by classical exact
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq φ n, Λ n) +
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq (φ ^ 2) n, Λ n) = Chebyshev.psi x := by
  classical
  have hfilt : {n ∈ Finset.Ioc 0 ⌊x⌋₊ | InBeattySeq (φ ^ 2) n} =
      {n ∈ Finset.Ioc 0 ⌊x⌋₊ | ¬ InBeattySeq φ n} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, and_congr_right_iff]
    intro hn
    exact inBeattySeq_goldenRatio_iff_not hn.1
  rw [hfilt, Finset.sum_filter_add_sum_filter_not]
  rfl

/-! ### Weyl equidistribution on `AddCircle 1` weighted by `Λ` -/

private instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma coe_addCircle_one_eq_fract (y : ℝ) :
    (y : AddCircle (1 : ℝ)) = ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-⌊y⌋, ?_⟩
  simp only [Int.fract, zsmul_eq_mul, mul_one, Int.cast_neg]
  ring

private lemma integrable_haarAddCircle (G : C(AddCircle (1 : ℝ), ℂ)) :
    Integrable (⇑G) AddCircle.haarAddCircle :=
  G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_fourierCoeff_zero_sub_le (F P : C(AddCircle (1 : ℝ), ℂ)) :
    ‖AddCircle.fourierCoeff (⇑F) 0 - AddCircle.fourierCoeff (⇑P) 0‖ ≤ ‖F - P‖ := by
  have hsub : AddCircle.fourierCoeff (⇑F) 0 - AddCircle.fourierCoeff (⇑P) 0 =
      ∫ t : AddCircle (1 : ℝ), (F t - P t) ∂AddCircle.haarAddCircle := by
    simp only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul]
    rw [← MeasureTheory.integral_sub (integrable_haarAddCircle F) (integrable_haarAddCircle P)]
  rw [hsub]
  calc ‖∫ t : AddCircle (1 : ℝ), (F t - P t) ∂AddCircle.haarAddCircle‖
    _ ≤ ∫ t : AddCircle (1 : ℝ), ‖F t - P t‖ ∂AddCircle.haarAddCircle :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _t : AddCircle (1 : ℝ), ‖F - P‖ ∂AddCircle.haarAddCircle := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (MeasureTheory.integrable_const _)
          (Eventually.of_forall fun t ↦ ?_)
        exact ContinuousMap.norm_coe_le_norm (F - P) t
    _ = ‖F - P‖ := by
        simp [MeasureTheory.integral_const]

private lemma tendsto_vonMangoldt_fourier {α : ℝ} (hα0 : 0 < α)
    (hdioph : ∀ k : ℤ, k ≠ 0 → HasQuadraticDiophantine ((k : ℝ) / α)) (k : ℤ) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (Λ n : ℂ) * AddCircle.fourier (T := (1 : ℝ)) k ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) /
        (x : ℂ))
      atTop (nhds (AddCircle.fourierCoeff (⇑(AddCircle.fourier (T := (1 : ℝ)) k)) 0)) := by
  rw [AddCircle.fourierCoeff_fourier]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Pi.single_eq_same, AddCircle.fourier_zero, mul_one]
    have hpsi : Tendsto (fun x : ℝ ↦ ((Chebyshev.psi x : ℂ) / (x : ℂ))) atTop (nhds (1 : ℂ)) := by
      have h1 : Tendsto (Complex.ofReal ∘ fun x : ℝ ↦ Chebyshev.psi x / x) atTop (nhds ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp Chebyshev.tendsto_psi_div_atTop
      simpa using h1.congr (fun x ↦ by simp)
    refine hpsi.congr fun x ↦ ?_
    simp [Chebyshev.psi]
  · have hsingle : (Pi.single k (1 : ℂ) : ℤ → ℂ) 0 = 0 := Pi.single_eq_of_ne (Ne.symm hk) 1
    rw [hsingle]
    have hterm : ∀ n : ℕ,
        AddCircle.fourier (T := (1 : ℝ)) k ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)) =
          eChar ((k : ℝ) / α) * eChar ((n : ℝ) * ((k : ℝ) / α)) := by
      intro n
      rw [AddCircle.fourier_coe_apply]
      push_cast
      rw [div_one, ← eChar_add]
      unfold eChar
      congr 1
      push_cast
      field_simp [hα0.ne']
      ring
    have hlim :=
      (hdioph k hk).tendsto_sum_vonMangoldt_eChar_div.const_mul (eChar ((k : ℝ) / α))
    rw [mul_zero] at hlim
    refine hlim.congr fun x ↦ ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hterm n]
    ring

private lemma tendsto_vonMangoldt_continuous_addCircle {α : ℝ} (hα0 : 0 < α)
    (hdioph : ∀ k : ℤ, k ≠ 0 → HasQuadraticDiophantine ((k : ℝ) / α))
    (F : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (Λ n : ℂ) * F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) / (x : ℂ))
      atTop (nhds (AddCircle.fourierCoeff (⇑F) 0)) := by
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))),
      Tendsto
        (fun x : ℝ ↦
          (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (Λ n : ℂ) * P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) / (x : ℂ))
        atTop (nhds (AddCircle.fourierCoeff (⇑P) 0)) := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, rfl⟩
      exact tendsto_vonMangoldt_fourier hα0 hdioph k
    · simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div]
      have h0 : AddCircle.fourierCoeff (0 : AddCircle (1 : ℝ) → ℂ) 0 = 0 := by
        simp [AddCircle.fourierCoeff]
      rw [h0]
      exact tendsto_const_nhds
    · intro P₁ P₂ _ _ h₁ h₂
      have hadd_coeff :
          AddCircle.fourierCoeff (⇑(P₁ + P₂)) 0 =
            AddCircle.fourierCoeff (⇑P₁) 0 + AddCircle.fourierCoeff (⇑P₂) 0 :=
        congrFun (AddCircle.fourierCoeff_add (integrable_haarAddCircle P₁) (integrable_haarAddCircle P₂)) 0
      rw [hadd_coeff]
      refine (h₁.add h₂).congr fun x ↦ ?_
      simp [mul_add, Finset.sum_add_distrib, add_div]
    · intro c P₁ _ h₁
      have hsmul_coeff :
          AddCircle.fourierCoeff (⇑(c • P₁)) 0 = c * AddCircle.fourierCoeff (⇑P₁) 0 := by
        simpa using AddCircle.fourierCoeff_const_smul (⇑P₁) c 0
      rw [hsmul_coeff]
      refine (h₁.const_mul c).congr fun x ↦ ?_
      simp [ mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cψ : ℝ := Real.log 4 + 4
  have hCψ_pos : 0 < Cψ + 2 := by
    dsimp [Cψ]
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  set δ : ℝ := ε / (Cψ + 2)
  have hδ : 0 < δ := div_pos hε hCψ_pos
  have hmem_top : F ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hP_mem, hFP_dist⟩ := Metric.mem_closure_iff.mp hmem_top δ hδ
  rw [dist_eq_norm] at hFP_dist
  have hP_lim := Metric.tendsto_nhds.mp (hspan P hP_mem) δ hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), hP_lim] with x hx1 hxP
  rw [dist_eq_norm] at hxP ⊢
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  set avgF : ℂ :=
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) / (x : ℂ)
  set avgP : ℂ :=
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) / (x : ℂ)
  have hdiff_avg : ‖avgF - avgP‖ ≤ Cψ * δ := by
    have hrew : avgF - avgP =
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (Λ n : ℂ) * (F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)) -
            P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)))) / (x : ℂ) := by
      dsimp [avgF, avgP]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hrew, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hnum : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (Λ n : ℂ) * (F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)) -
            P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)))‖ ≤ Chebyshev.psi x * δ := by
      calc ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
              (Λ n : ℂ) * (F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)) -
                P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)))‖
        _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
              ‖(Λ n : ℂ) * (F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)) -
                P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * δ := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
            exact (ContinuousMap.norm_coe_le_norm (F - P) _).trans hFP_dist.le
        _ = Chebyshev.psi x * δ := (Finset.sum_mul ..).symm
    calc ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (Λ n : ℂ) * (F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)) -
              P ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ)))‖ / x
      _ ≤ (Chebyshev.psi x * δ) / x := div_le_div_of_nonneg_right hnum hx0.le
      _ ≤ ((Cψ * x) * δ) / x := by
          gcongr
          exact Chebyshev.psi_le_const_mul_self hx0.le
      _ = Cψ * δ := by field_simp [hx0.ne']
  have hdiff_coeff :
      ‖AddCircle.fourierCoeff (⇑P) 0 - AddCircle.fourierCoeff (⇑F) 0‖ ≤ δ := by
    rw [norm_sub_rev]
    exact (norm_fourierCoeff_zero_sub_le F P).trans hFP_dist.le
  calc ‖avgF - AddCircle.fourierCoeff (⇑F) 0‖
    _ = ‖(avgF - avgP) + (avgP - AddCircle.fourierCoeff (⇑P) 0) +
          (AddCircle.fourierCoeff (⇑P) 0 - AddCircle.fourierCoeff (⇑F) 0)‖ := by ring_nf
    _ ≤ ‖avgF - avgP‖ + ‖avgP - AddCircle.fourierCoeff (⇑P) 0‖ +
          ‖AddCircle.fourierCoeff (⇑P) 0 - AddCircle.fourierCoeff (⇑F) 0‖ := by
        have h1 := norm_add_le
          ((avgF - avgP) + (avgP - AddCircle.fourierCoeff (⇑P) 0))
          (AddCircle.fourierCoeff (⇑P) 0 - AddCircle.fourierCoeff (⇑F) 0)
        have h2 := norm_add_le (avgF - avgP) (avgP - AddCircle.fourierCoeff (⇑P) 0)
        linarith
    _ < Cψ * δ + δ + δ := by linarith
    _ = ε := by
        dsimp [δ]
        field_simp [hCψ_pos.ne']
        ring

/-! ### Continuous trapezoid lower bound for Beatty von Mangoldt sums -/

private def lowerTrapezoid (α η u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - η) / η) ((α⁻¹ - η - u) / η)))

private lemma continuous_lowerTrapezoid (α η : ℝ) : Continuous (lowerTrapezoid α η) := by
  unfold lowerTrapezoid
  fun_prop

private lemma lowerTrapezoid_nonneg (α η u : ℝ) : 0 ≤ lowerTrapezoid α η u :=
  le_max_left 0 _

private lemma lowerTrapezoid_le_one (α η u : ℝ) : lowerTrapezoid α η u ≤ 1 := by
  unfold lowerTrapezoid
  exact max_le zero_le_one (min_le_left 1 _)

private lemma lowerTrapezoid_zero {α η : ℝ} (hη : 0 < η) : lowerTrapezoid α η 0 = 0 := by
  unfold lowerTrapezoid
  have h1 : (0 - η) / η = -1 := by field_simp [hη.ne']; ring
  rw [h1]
  have : min 1 (min (-1) ((α⁻¹ - η - 0) / η)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  exact max_eq_left this

private lemma lowerTrapezoid_one {α η : ℝ} (hα1 : 1 < α) (hη : 0 < η) :
    lowerTrapezoid α η 1 = 0 := by
  unfold lowerTrapezoid
  have hαinv : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  have hneg : (α⁻¹ - η - 1) / η < 0 := div_neg_of_neg_of_pos (by linarith) hη
  have : min 1 (min ((1 - η) / η) ((α⁻¹ - η - 1) / η)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans hneg.le)
  exact max_eq_left this

private lemma lowerTrapezoid_eq_zero_of_ge {α η u : ℝ} (hη : 0 < η) (hu : α⁻¹ ≤ u) :
    lowerTrapezoid α η u = 0 := by
  unfold lowerTrapezoid
  have hneg : (α⁻¹ - η - u) / η < 0 := div_neg_of_neg_of_pos (by linarith) hη
  have : min 1 (min ((u - η) / η) ((α⁻¹ - η - u) / η)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans hneg.le)
  exact max_eq_left this

private lemma lowerTrapezoid_eq_one_of_mem {α η u : ℝ} (hη : 0 < η)
    (hu1 : 2 * η ≤ u) (hu2 : u ≤ α⁻¹ - 2 * η) :
    lowerTrapezoid α η u = 1 := by
  unfold lowerTrapezoid
  have h1 : 1 ≤ (u - η) / η := (one_le_div hη).mpr (by linarith)
  have h2 : 1 ≤ (α⁻¹ - η - u) / η := (one_le_div hη).mpr (by linarith)
  have hmin : min 1 (min ((u - η) / η) ((α⁻¹ - η - u) / η)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [hmin]
  exact max_eq_right zero_le_one

private lemma eventually_beatty_psi_div_ge {α : ℝ} (hα1 : 1 < α) (hirr : Irrational α)
    (hdioph : ∀ k : ℤ, k ≠ 0 → HasQuadraticDiophantine ((k : ℝ) / α))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      α⁻¹ - ε ≤ (by classical exact (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq α n, Λ n) / x) := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαinv_pos : 0 < α⁻¹ := inv_pos.mpr hα0
  have hαinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  set η : ℝ := min (ε / 8) (α⁻¹ / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have h4η_lt : 4 * η < α⁻¹ := by
    have : η ≤ α⁻¹ / 8 := min_le_right _ _
    linarith
  have h5η_le : 5 * η < ε := by
    have : η ≤ ε / 8 := min_le_left _ _
    linarith
  let g : ℝ → ℝ := lowerTrapezoid α η
  let gC : ℝ → ℂ := fun u ↦ (g u : ℂ)
  have hgC_cont : Continuous gC := Complex.continuous_ofReal.comp (continuous_lowerTrapezoid α η)
  have hgC_end : gC 0 = gC 1 := by
    dsimp [gC, g]
    rw [lowerTrapezoid_zero hη, lowerTrapezoid_one hα1 hη]
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 gC,
      AddCircle.liftIco_zero_continuous hgC_end hgC_cont.continuousOn⟩
  have hF_apply : ∀ y : ℝ, F (y : AddCircle (1 : ℝ)) = (g (Int.fract y) : ℂ) := by
    intro y
    rw [coe_addCircle_one_eq_fract y]
    change AddCircle.liftIco (1 : ℝ) 0 gC ↑(Int.fract y) = gC (Int.fract y)
    exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hF_coeff_re : α⁻¹ - 4 * η ≤ (AddCircle.fourierCoeff (⇑F) 0).re := by
    have hcoeff : AddCircle.fourierCoeff (⇑F) 0 = ∫ u in (0 : ℝ)..1, gC u := by
      change AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 gC) 0 = _
      rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
      simp
    have hcoeff_re : (AddCircle.fourierCoeff (⇑F) 0).re = ∫ u in (0 : ℝ)..1, g u := by
      rw [hcoeff]
      have hint : IntervalIntegrable g MeasureTheory.volume 0 1 :=
        (continuous_lowerTrapezoid α η).intervalIntegrable 0 1
      simpa [gC] using congrArg Complex.re (Complex.ofRealCLM.intervalIntegral_comp_comm hint)
    rw [hcoeff_re]
    -- Bound `∫_0^1 g ≥ ∫_{2η}^{α⁻¹ - 2η} g = α⁻¹ - 4η`
    have hsub1 : (0 : ℝ) ≤ 2 * η := by positivity
    have hsub2 : 2 * η ≤ α⁻¹ - 2 * η := by linarith
    have hsub3 : α⁻¹ - 2 * η ≤ 1 := by linarith
    have hint_g : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
      fun a b ↦ (continuous_lowerTrapezoid α η).intervalIntegrable a b
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_g 0 (2 * η)) (hint_g (2 * η) 1)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_g (2 * η) (α⁻¹ - 2 * η)) (hint_g (α⁻¹ - 2 * η) 1)).symm
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(2 * η), g u :=
      intervalIntegral.integral_nonneg hsub1 (fun u _ ↦ lowerTrapezoid_nonneg α η u)
    have hnn3 : 0 ≤ ∫ u in (α⁻¹ - 2 * η)..1, g u :=
      intervalIntegral.integral_nonneg hsub3 (fun u _ ↦ lowerTrapezoid_nonneg α η u)
    have hmid : ∫ u in (2 * η)..(α⁻¹ - 2 * η), g u = α⁻¹ - 4 * η := by
      have hcongr : ∫ u in (2 * η)..(α⁻¹ - 2 * η), g u =
          ∫ _u in (2 * η)..(α⁻¹ - 2 * η), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hsub2, Set.mem_Icc] at hu
        exact lowerTrapezoid_eq_one_of_mem hη hu.1 hu.2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith
  have hlim_re :
      Tendsto
        (fun x : ℝ ↦
          ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (Λ n : ℂ) * F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) / (x : ℂ)).re)
        atTop (nhds (AddCircle.fourierCoeff (⇑F) 0).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_vonMangoldt_continuous_addCircle hα0 hdioph F)
  have hev := (tendsto_order.mp hlim_re).1 (α⁻¹ - 5 * η) (by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with x hx0 hx_re
  have hre_eq :
      ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (Λ n : ℂ) * F ((((n : ℝ) + 1) / α : ℝ) : AddCircle (1 : ℝ))) / (x : ℂ)).re =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * g (Int.fract (((n : ℝ) + 1) / α))) / x := by
    simp_rw [hF_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hdiv : (((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * g (Int.fract (((n : ℝ) + 1) / α)) : ℝ) : ℂ) /
        (x : ℂ)) =
        ((((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * g (Int.fract (((n : ℝ) + 1) / α))) / x : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hdiv, Complex.ofReal_re]
  rw [hre_eq] at hx_re
  have hsum_le :
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * g (Int.fract (((n : ℝ) + 1) / α)) ≤
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq α n, Λ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    by_cases hb : InBeattySeq α n
    · simp only [hb, ↓reduceIte]
      calc Λ n * g (Int.fract (((n : ℝ) + 1) / α))
        _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (lowerTrapezoid_le_one α η _)
            ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ n := mul_one _
    · simp only [hb, ↓reduceIte]
      have hge : α⁻¹ ≤ Int.fract (((n : ℝ) + 1) / α) := by
        by_contra hlt
        exact hb ((inBeattySeq_iff_fract_lt hα1 hirr hn.1).mpr (not_le.mp hlt))
      dsimp only [g]
      rw [lowerTrapezoid_eq_zero_of_ge hη hge, mul_zero]
  have hdiv_le :
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * g (Int.fract (((n : ℝ) + 1) / α))) / x ≤
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq α n, Λ n) / x :=
    div_le_div_of_nonneg_right hsum_le hx0.le
  linarith

/-! ### Exact von Mangoldt and prime-counting asymptotics in `B_φ` and `B_{φ²}` -/

theorem tendsto_beatty_psi_goldenRatio :
    Tendsto
      (fun x : ℝ ↦ by classical exact (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq φ n, Λ n) / x)
      atTop (nhds φ⁻¹) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow1 := eventually_beatty_psi_div_ge Real.one_lt_goldenRatio Real.goldenRatio_irrational
    (fun _ hk ↦ hasQuadraticDiophantine_div_goldenRatio hk) (half_pos hε)
  have hlow2 := eventually_beatty_psi_div_ge one_lt_goldenRatio_sq goldenRatio_sq_irrational
    (fun _ hk ↦ hasQuadraticDiophantine_div_goldenRatio_sq hk) (half_pos hε)
  have htot := Metric.tendsto_nhds.mp Chebyshev.tendsto_psi_div_atTop (ε / 2) (half_pos hε)
  have hinv_sum : φ⁻¹ + (φ ^ 2)⁻¹ = 1 := by
    simpa using holderConjugate_goldenRatio.inv_add_inv_eq_inv
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlow1, hlow2, htot] with x hx0 h1 h2 hsum
  rw [Real.dist_eq] at hsum ⊢
  have hpart : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq φ n, Λ n) / x +
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq (φ ^ 2) n, Λ n) / x = Chebyshev.psi x / x := by
    rw [← add_div, psi_eq_sum_beatty_goldenRatio]
  rw [← hpart, ← hinv_sum] at hsum
  rw [abs_lt] at hsum ⊢
  constructor <;> linarith

theorem tendsto_beatty_psi_goldenRatio_sq :
    Tendsto
      (fun x : ℝ ↦ by classical exact (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq (φ ^ 2) n, Λ n) / x)
      atTop (nhds ((φ ^ 2)⁻¹)) := by
  classical
  have hinv_sum : (φ ^ 2)⁻¹ = 1 - φ⁻¹ := by
    have h := holderConjugate_goldenRatio.inv_add_inv_eq_inv
    rw [inv_one] at h
    linarith
  rw [hinv_sum]
  refine (Chebyshev.tendsto_psi_div_atTop.sub tendsto_beatty_psi_goldenRatio).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [← sub_div, ← psi_eq_sum_beatty_goldenRatio]
  ring

private lemma tendsto_beattyPrimeCount_of_psi {α : ℝ}
    (hψ : Tendsto
      (fun x : ℝ ↦ by classical exact (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with InBeattySeq α n, Λ n) / x)
      atTop (nhds α⁻¹)) :
    Tendsto (fun x : ℝ ↦ (beattyPrimeCount α x : ℝ) * Real.log x / x) atTop (nhds α⁻¹) := by
  classical
  have hθ : Tendsto
      (fun x : ℝ ↦ (∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime ∧ InBeattySeq α p, Real.log (p : ℝ)) / x)
      atTop (nhds α⁻¹) := by
    have ho := (Chebyshev.isLittleO_sum_vonMangoldt_with_sum_prime_log_with
      (InBeattySeq α)).tendsto_div_nhds_zero
    simpa using (hψ.sub ho).congr (fun x ↦ by dsimp [id]; ring)
  have hπ_card : Tendsto
      (fun x : ℝ ↦
        (#({p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ InBeattySeq α p}) : ℝ) * Real.log x / x)
      atTop (nhds α⁻¹) := by
    have ho := (Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with
      (InBeattySeq α)).tendsto_div_nhds_zero
    simpa using (hθ.add ho).congr (fun x ↦ by dsimp [id]; ring)
  refine hπ_card.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [beattyPrimeCount_eq_card_Ioc hx]

theorem tendsto_beattyPrimeCount_goldenRatio :
    Tendsto (fun x : ℝ ↦ (beattyPrimeCount φ x : ℝ) * Real.log x / x) atTop (nhds φ⁻¹) :=
  tendsto_beattyPrimeCount_of_psi tendsto_beatty_psi_goldenRatio

theorem tendsto_beattyPrimeCount_goldenRatio_sq :
    Tendsto (fun x : ℝ ↦ (beattyPrimeCount (φ ^ 2) x : ℝ) * Real.log x / x)
      atTop (nhds ((φ ^ 2)⁻¹)) :=
  tendsto_beattyPrimeCount_of_psi tendsto_beatty_psi_goldenRatio_sq

theorem tendsto_beattyPrimeDiff_mul_log_div :
    Tendsto (fun x : ℝ ↦ beattyPrimeDiff x * Real.log x / x) atTop (nhds (Real.sqrt 5 - 2)) := by
  have hdiff_lim : φ⁻¹ - (φ ^ 2)⁻¹ = Real.sqrt 5 - 2 := by
    have h1 : φ⁻¹ = φ - 1 := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith [Real.goldenRatio_sq]
    have h2 : (φ ^ 2)⁻¹ = 2 - φ := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith [Real.goldenRatio_sq]
    rw [h1, h2]
    dsimp [Real.goldenRatio]
    ring
  rw [← hdiff_lim]
  refine (tendsto_beattyPrimeCount_goldenRatio.sub tendsto_beattyPrimeCount_goldenRatio_sq).congr
    fun x ↦ ?_
  unfold beattyPrimeDiff
  ring

theorem sqrt_five_sub_two_pos : 0 < Real.sqrt 5 - 2 := by
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_two]
    norm_num
  linarith

/-- The difference `π_{B_φ}(x) - π_{B_{φ²}}(x)` is strictly positive for all sufficiently
large `x`. -/
theorem eventually_beattyPrimeDiff_pos : ∀ᶠ x : ℝ in atTop, 0 < beattyPrimeDiff x := by
  have hev := (tendsto_order.mp tendsto_beattyPrimeDiff_mul_log_div).1
    ((Real.sqrt 5 - 2) / 2) (half_lt_self sqrt_five_sub_two_pos)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev] with x hx1 hlim
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog0 : 0 < Real.log x := Real.log_pos hx1
  have hpos_prod : 0 < beattyPrimeDiff x * Real.log x := by
    have h1 : 0 < beattyPrimeDiff x * Real.log x / x :=
      lt_trans (half_pos sqrt_five_sub_two_pos) hlim
    exact (div_pos_iff_of_pos_right hx0).mp h1
  exact pos_of_mul_pos_left hpos_prod hlog0.le

end TLMC.P00000000134
