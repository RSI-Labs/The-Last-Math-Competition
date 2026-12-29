import Main.ContinuedFraction
import Main.GaussMeasure
import Main.TransferOperator
import Main.StrongLaw

namespace TLMC.P00000000137

open MeasureTheory Filter Set
open scoped Topology

/-- The `j`-th prime number (`nthPrime 0 = 2`, `nthPrime 1 = 3`, `nthPrime 2 = 5`, ...). -/
noncomputable def nthPrime (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime j

/-- The finite set of prime numbers `p ≤ M`. -/
def primesUpTo (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter Nat.Prime

lemma strictMono_nthPrime : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_nthPrime (j : ℕ) : Nat.Prime (nthPrime j) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

lemma one_le_nthPrime (j : ℕ) : 1 ≤ nthPrime j :=
  (prime_nthPrime j).one_le

/-- Specification of `partialQuotient`: for every irrational real `α` and every index `n ≥ 1`,
`partialQuotient α n ≥ 1` and `(GenContFract.of α).partDens.get? (n - 1)` equals
`some (partialQuotient α n : ℝ)`. -/
theorem partialQuotient_spec {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ partialQuotient α n ∧
      (GenContFract.of α).partDens.get? (n - 1) = some (partialQuotient α n : ℝ) :=
  ⟨irrational_partialQuotient_pos hα hn, irrational_partDens_eq_partialQuotient hα hn⟩

/-- Specification of `gaussKuzminMeasure`: its mass over all positive integers sums to `1`. -/
theorem hasSum_gaussKuzminMeasure :
    HasSum (fun j : ℕ => gaussKuzminMeasure (j + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => gaussKuzminMeasure_nonneg (j + 1))]
  have htele : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, gaussKuzminMeasure (j + 1) =
        (Real.log 2 - Real.log (1 + 1 / ((N : ℝ) + 1))) / Real.log 2 := by
    intro N
    induction N with
    | zero =>
      norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, gaussKuzminMeasure_eq_div_log_two]
      have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < 1 + 1 / ((N : ℝ) + 1) := by positivity
      have h3 : (0 : ℝ) < 1 + 1 / (((N + 1 : ℕ) : ℝ) + 1) := by positivity
      have hlog : Real.log (1 + 1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 2))) =
          Real.log (1 + 1 / ((N : ℝ) + 1)) - Real.log (1 + 1 / (((N + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        have hposA : (0 : ℝ) < 1 + 1 / ((N : ℝ) + 1) := by positivity
        have hposB : (0 : ℝ) < 1 + 1 / ((N : ℝ) + 1 + 1) := by positivity
        rw [← Real.log_div hposA.ne' hposB.ne']
        congr 1
        field_simp
        ring
      rw [hlog]
      ring
  simp_rw [htele]
  have hinner : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [add_zero] at hinner
  have hlog_lim : Tendsto (fun N : ℕ => Real.log (1 + 1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
    simpa [Function.comp_def] using this
  have hlim := ((tendsto_const_nhds (x := Real.log 2)).sub hlog_lim).div_const (Real.log 2)
  simpa [div_self log_two_pos.ne'] using hlim

/-- Specification of `khinchinConstant`: its defining infinite product converges (`HasProd`)
and satisfies `1 < khinchinConstant`. -/
theorem khinchinConstant_spec :
    HasProd
      (fun k : ℕ =>
        (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) ^ (Real.logb 2 ((k : ℝ) + 1)))
      khinchinConstant ∧
      1 < khinchinConstant := by
  have hprod : HasProd khinchinFactor khinchinConstant := by
    rw [khinchinConstant_eq_exp]
    exact hasProd_khinchinConstant
  refine ⟨hprod, ?_⟩
  rw [khinchinConstant_eq_exp, Real.one_lt_exp_iff]
  have hterm1 : 0 < Real.log (((1 + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (1 + 1) := by
    have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    exact mul_pos log_two_pos (gaussKuzminMeasure_pos (by omega))
  exact lt_of_lt_of_le hterm1
    (Summable.le_tsum summable_log_gaussKuzminMeasure 1 fun j _ =>
      mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega)))
        (gaussKuzminMeasure_nonneg _))

/-- **Conjecture 00000000137 (Proved)**:
For Lebesgue-almost every `α : ℝ`, the subsequence `(a_{p_j}(α))_{j ≥ 0}` of continued-fraction
partial quotients along the prime indices `p_0 < p_1 < p_2 < ...` obeys the Gauss–Kuzmin
distribution, and its geometric mean converges to Khinchin's constant `K`. -/
theorem main :
    ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun j => partialQuotient α (nthPrime j) = k)).card : ℝ) / (N : ℝ))
          atTop
          (𝓝 (gaussKuzminMeasure k))) ∧
      Tendsto
        (fun N : ℕ =>
          (∏ j ∈ Finset.range N, (partialQuotient α (nthPrime j) : ℝ)) ^
            ((1 : ℝ) / (N : ℝ)))
        atTop
        (𝓝 khinchinConstant) :=
  ae_gaussKuzmin_and_khinchin_along_strictMono strictMono_nthPrime one_le_nthPrime

/-! ### Equivalent formulation indexed by all primes `p ≤ M` as `M → ∞` -/

lemma primesUpTo_eq_image_nthPrime (M : ℕ) :
    primesUpTo M = (Finset.range (primesUpTo M).card).image nthPrime := by
  have hinj : Function.Injective nthPrime := strictMono_nthPrime.injective
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    have hp_mem : p ∈ Finset.Icc 1 M ∧ Nat.Prime p := Finset.mem_filter.mp hp
    have hp_le : p ≤ M := (Finset.mem_Icc.mp hp_mem.1).2
    have hrange : p ∈ Set.range nthPrime := by
      unfold nthPrime
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact hp_mem.2
    obtain ⟨j, rfl⟩ := hrange
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    have hsub : (Finset.range (j + 1)).image nthPrime ⊆ primesUpTo M := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one_le_nthPrime i, ?_⟩, prime_nthPrime i⟩
      exact le_trans (strictMono_nthPrime.monotone hij) hp_le
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma tendsto_card_primesUpTo :
    Tendsto (fun M : ℕ => (primesUpTo M).card) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨nthPrime B, fun M hM => ?_⟩
  have hsub : (Finset.range (B + 1)).image nthPrime ⊆ primesUpTo M := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hiB : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one_le_nthPrime i, ?_⟩, prime_nthPrime i⟩
    exact le_trans (strictMono_nthPrime.monotone hiB) hM
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ strictMono_nthPrime.injective, Finset.card_range] at hcard
  omega

/-- Equivalent prime-cutoff corollary over `{p ≤ M : p.Prime}` as `M → ∞`. -/
theorem main_primes_le :
    ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun M : ℕ =>
            (((primesUpTo M).filter
              (fun p => partialQuotient α p = k)).card : ℝ) /
              ((primesUpTo M).card : ℝ))
          atTop
          (𝓝 (gaussKuzminMeasure k))) ∧
      Tendsto
        (fun M : ℕ =>
          (∏ p ∈ primesUpTo M, (partialQuotient α p : ℝ)) ^
            ((1 : ℝ) / ((primesUpTo M).card : ℝ)))
        atTop
        (𝓝 khinchinConstant) := by
  filter_upwards [main] with α ⟨hgk, hkh⟩
  have hinj : Function.Injective nthPrime := strictMono_nthPrime.injective
  refine ⟨?_, ?_⟩
  · intro k hk
    have hcomp := (hgk k hk).comp tendsto_card_primesUpTo
    refine hcomp.congr fun M => ?_
    dsimp [Function.comp]
    congr 2
    conv_rhs => rw [primesUpTo_eq_image_nthPrime M]
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  · have hcomp := hkh.comp tendsto_card_primesUpTo
    refine hcomp.congr fun M => ?_
    dsimp [Function.comp]
    congr 1
    conv_rhs => rw [primesUpTo_eq_image_nthPrime M]
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]

end TLMC.P00000000137
