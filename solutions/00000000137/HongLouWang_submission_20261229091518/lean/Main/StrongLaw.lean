import Main.TransferOperator
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

namespace TLMC.P00000000137

open MeasureTheory Measure Filter Set
open scoped ENNReal Topology

/-- Measurable surrogate for `partialQuotient x u` on `(0, 1) \ ℚ`. -/
noncomputable def approxPQ (u : ℕ) (x : ℝ) : ℕ :=
  ⌊(gaussMap^[u - 1] x)⁻¹⌋.toNat

/-- Preimage cylinder event `{x : T^{u-1}(x) ∈ J_{j+1}}`. -/
noncomputable def branchEvent (u j : ℕ) : Set ℝ :=
  (gaussMap^[u - 1]) ⁻¹' gaussBranch (j + 1)

lemma measurableSet_branchEvent (u j : ℕ) : MeasurableSet (branchEvent u j) :=
  (measurableSet_gaussBranch (j + 1)).preimage (measurable_gaussMap_iterate (u - 1))

lemma measurable_approxPQ (u : ℕ) : Measurable (approxPQ u) :=
  (measurable_of_countable Int.toNat).comp
    (Int.measurable_floor.comp (measurable_inv.comp (measurable_gaussMap_iterate (u - 1))))

lemma approxPQ_eq_partialQuotient {x : ℝ} (hx_irr : Irrational x) (hx01 : x ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℕ} (hu : 1 ≤ u) :
    approxPQ u x = partialQuotient x u := by
  have hcast := irrational_partialQuotient_cast_int hx_irr hu
  have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx01.1.le, hx01.2⟩
  rw [hfr] at hcast
  unfold approxPQ
  rw [← hcast]
  exact Int.toNat_natCast (partialQuotient x u)

lemma mem_branchEvent_iff_partialQuotient {x : ℝ} (hx_irr : Irrational x)
    (hx01 : x ∈ Set.Ioo (0 : ℝ) 1) {u j : ℕ} (hu : 1 ≤ u) :
    x ∈ branchEvent u j ↔ partialQuotient x u = j + 1 :=
  (irrational_partialQuotient_eq_iff_mem_gaussBranch hx_irr hx01 hu (by omega)).symm

lemma gaussMeasure_real_branchEvent (u j : ℕ) :
    gaussMeasure.real (branchEvent u j) = gaussKuzminMeasure (j + 1) := by
  rw [Measure.real, branchEvent,
    (measurePreserving_gaussMap_iterate (u - 1)).measure_preimage
      (measurableSet_gaussBranch (j + 1)).nullMeasurableSet,
    ← Measure.real, gaussMeasure_real_gaussBranch (by omega)]

lemma summable_gaussKuzminMeasure :
    Summable (fun j : ℕ => gaussKuzminMeasure (j + 1)) := by
  have hsq : Summable (fun j : ℕ => (1 / Real.log 2) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine Summable.of_nonneg_of_le (fun j => gaussKuzminMeasure_nonneg _) (fun j => ?_) hsq
  calc
    gaussKuzminMeasure (j + 1)
      ≤ 1 / (Real.log 2 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2))) :=
        gaussKuzminMeasure_le (by omega)
    _ ≤ (1 / Real.log 2) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [one_div_mul_one_div]
        refine one_div_le_one_div_of_le (mul_pos log_two_pos (by positivity)) ?_
        refine mul_le_mul_of_nonneg_left ?_ log_two_pos.le
        have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
        nlinarith

lemma summable_first_moment_of_second_moment {h : ℕ → ℝ}
    (hh_nn : ∀ j : ℕ, 0 ≤ h (j + 1))
    (hh_sq : Summable (fun j : ℕ => (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1))) :
    Summable (fun j : ℕ => h (j + 1) * gaussKuzminMeasure (j + 1)) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hh_nn j) (gaussKuzminMeasure_nonneg _))
    (fun j => ?_) (summable_gaussKuzminMeasure.add hh_sq)
  have h1 : h (j + 1) ≤ 1 + (h (j + 1)) ^ 2 := by
    nlinarith [sq_nonneg (h (j + 1) - 1)]
  calc
    h (j + 1) * gaussKuzminMeasure (j + 1)
      ≤ (1 + (h (j + 1)) ^ 2) * gaussKuzminMeasure (j + 1) :=
        mul_le_mul_of_nonneg_right h1 (gaussKuzminMeasure_nonneg _)
    _ = gaussKuzminMeasure (j + 1) + (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1) := by ring

/-- Truncated finite-support observable `Y_{u, M}(x) = ∑_{j < M} h(j+1) 1_{A_{u, j}}(x)`. -/
noncomputable def truncObs (h : ℕ → ℝ) (u M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (branchEvent u j).indicator (fun _ => h (j + 1)) x

/-- Mean of the truncated observable `truncObs h u M`. -/
noncomputable def truncMean (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, h (j + 1) * gaussKuzminMeasure (j + 1)

lemma integrable_sum_range {f : ℕ → ℝ → ℝ} (M : ℕ)
    (hf : ∀ j ∈ Finset.range M, Integrable (f j) gaussMeasure) :
    Integrable (fun x => ∑ j ∈ Finset.range M, f j x) gaussMeasure := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact integrable_zero _ _ _
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun j hj => hf j (Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hj)))).add ?_
    exact hf M (Finset.self_mem_range_succ M)

lemma integral_sum_range {f : ℕ → ℝ → ℝ} (M : ℕ)
    (hf : ∀ j ∈ Finset.range M, Integrable (f j) gaussMeasure) :
    ∫ x, (∑ j ∈ Finset.range M, f j x) ∂gaussMeasure =
      ∑ j ∈ Finset.range M, ∫ x, f j x ∂gaussMeasure := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hfM : ∀ j ∈ Finset.range M, Integrable (f j) gaussMeasure :=
      fun j hj => hf j (Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hj)))
    simp_rw [Finset.sum_range_succ]
    have hadd := integral_add (integrable_sum_range M hfM) (hf M (Finset.self_mem_range_succ M))
    rw [hadd, ih hfM]

lemma measurable_sum_range {f : ℕ → ℝ → ℝ} (M : ℕ)
    (hf : ∀ j ∈ Finset.range M, Measurable (f j)) :
    Measurable (fun x => ∑ j ∈ Finset.range M, f j x) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact measurable_const
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj => hf j (Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hj)))).add
      (hf M (Finset.self_mem_range_succ M))

lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (M : ℕ)
    (hf : ∀ j ∈ Finset.range M, Tendsto (f j) atTop (𝓝 (g j))) :
    Tendsto (fun n => ∑ j ∈ Finset.range M, f j n) atTop
      (𝓝 (∑ j ∈ Finset.range M, g j)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj => hf j (Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hj)))).add
      (hf M (Finset.self_mem_range_succ M))

lemma integrable_truncObs (h : ℕ → ℝ) (u M : ℕ) :
    Integrable (truncObs h u M) gaussMeasure := by
  unfold truncObs
  refine integrable_sum_range M fun j _ => ?_
  exact (integrable_const (h (j + 1))).indicator (measurableSet_branchEvent u j)

lemma integral_truncObs (h : ℕ → ℝ) (u M : ℕ) :
    ∫ x, truncObs h u M x ∂gaussMeasure = truncMean h M := by
  unfold truncObs truncMean
  rw [integral_sum_range M fun j _ =>
    (integrable_const (h (j + 1))).indicator (measurableSet_branchEvent u j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (measurableSet_branchEvent u j), smul_eq_mul,
    gaussMeasure_real_branchEvent, mul_comm]

lemma integrable_truncObs_mul (h : ℕ → ℝ) (u v M : ℕ) :
    Integrable (fun x => truncObs h u M x * truncObs h v M x) gaussMeasure := by
  have heq : (fun x => truncObs h u M x * truncObs h v M x) =
      fun x => ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (branchEvent u j ∩ branchEvent v l).indicator (fun _ => h (j + 1) * h (l + 1)) x := by
    ext x
    unfold truncObs
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hxj : x ∈ branchEvent u j <;> by_cases hxl : x ∈ branchEvent v l <;>
      simp [hxj, hxl]
  rw [heq]
  refine integrable_sum_range M fun j _ => ?_
  refine integrable_sum_range M fun l _ => ?_
  exact (integrable_const _).indicator
    ((measurableSet_branchEvent u j).inter (measurableSet_branchEvent v l))

lemma integral_truncObs_mul (h : ℕ → ℝ) (u v M : ℕ) :
    ∫ x, truncObs h u M x * truncObs h v M x ∂gaussMeasure =
      ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        h (j + 1) * h (l + 1) * gaussMeasure.real (branchEvent u j ∩ branchEvent v l) := by
  have heq : (fun x => truncObs h u M x * truncObs h v M x) =
      fun x => ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (branchEvent u j ∩ branchEvent v l).indicator (fun _ => h (j + 1) * h (l + 1)) x := by
    ext x
    unfold truncObs
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hxj : x ∈ branchEvent u j <;> by_cases hxl : x ∈ branchEvent v l <;>
      simp [hxj, hxl]
  rw [heq, integral_sum_range M fun j _ => integrable_sum_range M fun l _ =>
    (integrable_const _).indicator
      ((measurableSet_branchEvent u j).inter (measurableSet_branchEvent v l))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sum_range M fun l _ =>
    (integrable_const _).indicator
      ((measurableSet_branchEvent u j).inter (measurableSet_branchEvent v l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_indicator_const _
      ((measurableSet_branchEvent u j).inter (measurableSet_branchEvent v l)),
    smul_eq_mul, mul_comm]

lemma integrable_centered_truncObs_mul (h : ℕ → ℝ) (u v M : ℕ) :
    Integrable (fun x => (truncObs h u M x - truncMean h M) *
      (truncObs h v M x - truncMean h M)) gaussMeasure := by
  have heq : (fun x => (truncObs h u M x - truncMean h M) * (truncObs h v M x - truncMean h M)) =
      fun x => (truncObs h u M x * truncObs h v M x - truncMean h M * truncObs h u M x) -
        truncMean h M * truncObs h v M x + (truncMean h M) ^ 2 := by
    ext x; ring
  rw [heq]
  exact (((integrable_truncObs_mul h u v M).sub
    ((integrable_truncObs h u M).const_mul _)).sub
    ((integrable_truncObs h v M).const_mul _)).add (integrable_const _)

lemma integral_centered_truncObs_mul (h : ℕ → ℝ) (u v M : ℕ) :
    ∫ x, (truncObs h u M x - truncMean h M) * (truncObs h v M x - truncMean h M) ∂gaussMeasure =
      (∫ x, truncObs h u M x * truncObs h v M x ∂gaussMeasure) - (truncMean h M) ^ 2 := by
  let f1 : ℝ → ℝ := fun x => truncObs h u M x * truncObs h v M x
  let f2 : ℝ → ℝ := fun x => truncMean h M * truncObs h u M x
  let f3 : ℝ → ℝ := fun x => truncMean h M * truncObs h v M x
  let f4 : ℝ → ℝ := fun _ => (truncMean h M) ^ 2
  have hf1 : Integrable f1 gaussMeasure := integrable_truncObs_mul h u v M
  have hf2 : Integrable f2 gaussMeasure := (integrable_truncObs h u M).const_mul _
  have hf3 : Integrable f3 gaussMeasure := (integrable_truncObs h v M).const_mul _
  have hf4 : Integrable f4 gaussMeasure := integrable_const _
  have hf12 : Integrable (fun x => f1 x - f2 x) gaussMeasure := hf1.sub hf2
  have hf123 : Integrable (fun x => (f1 x - f2 x) - f3 x) gaussMeasure := hf12.sub hf3
  have heq : (fun x => (truncObs h u M x - truncMean h M) * (truncObs h v M x - truncMean h M)) =
      fun x => ((f1 x - f2 x) - f3 x) + f4 x := by
    ext x; dsimp [f1, f2, f3, f4]; ring
  rw [heq, integral_add hf123 hf4,
    integral_sub hf12 hf3, integral_sub hf1 hf2]
  dsimp [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul, integral_truncObs, integral_truncObs,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  ring

lemma integral_centered_truncObs_sq_le {h : ℕ → ℝ}
    (hh_sq : Summable (fun j : ℕ => (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)))
    (u M : ℕ) :
    ∫ x, (truncObs h u M x - truncMean h M) * (truncObs h u M x - truncMean h M) ∂gaussMeasure ≤
      ∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1) := by
  rw [integral_centered_truncObs_mul, integral_truncObs_mul]
  have hdiag : ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
      h (j + 1) * h (l + 1) * gaussMeasure.real (branchEvent u j ∩ branchEvent u l) =
      ∑ j ∈ Finset.range M, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single j]
    · rw [Set.inter_self, gaussMeasure_real_branchEvent, sq]
    · intro l _ hlj
      have hdisj : branchEvent u j ∩ branchEvent u l = ∅ := by
        rw [← Set.disjoint_iff_inter_eq_empty]
        exact (pairwiseDisjoint_gaussBranch hlj.symm).preimage _
      rw [hdisj, measureReal_empty, mul_zero]
    · intro hj_not; exact absurd hj hj_not
  rw [hdiag]
  have hsum_le : ∑ j ∈ Finset.range M, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1) ≤
      ∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1) :=
    Summable.sum_le_tsum (Finset.range M)
      (fun j _ => mul_nonneg (sq_nonneg _) (gaussKuzminMeasure_nonneg _)) hh_sq
  linarith [sq_nonneg (truncMean h M)]

lemma integral_centered_truncObs_cov_le {h : ℕ → ℝ}
    (hh_nn : ∀ j : ℕ, 0 ≤ h (j + 1))
    (hh_sum : Summable (fun j : ℕ => h (j + 1) * gaussKuzminMeasure (j + 1)))
    {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) (M : ℕ) :
    ∫ x, (truncObs h u M x - truncMean h M) * (truncObs h v M x - truncMean h M) ∂gaussMeasure ≤
      4 * gaussContraction ^ (v - u - 1) *
        (∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)) ^ 2 := by
  set d := v - u
  have hd1 : 1 ≤ d := by omega
  have hv_eq : v - 1 = d + (u - 1) := by omega
  have hinter : ∀ j l : ℕ,
      gaussMeasure.real (branchEvent u j ∩ branchEvent v l) =
      gaussMeasure.real (gaussBranch (j + 1) ∩ (gaussMap^[d]) ⁻¹' gaussBranch (l + 1)) := by
    intro j l
    have hset : branchEvent u j ∩ branchEvent v l =
        (gaussMap^[u - 1]) ⁻¹'
          (gaussBranch (j + 1) ∩ (gaussMap^[d]) ⁻¹' gaussBranch (l + 1)) := by
      ext x
      simp only [branchEvent, Set.mem_inter_iff, Set.mem_preimage, hv_eq,
        Function.iterate_add_apply]
    rw [hset, Measure.real,
      (measurePreserving_gaussMap_iterate (u - 1)).measure_preimage
        ((measurableSet_gaussBranch (j + 1)).inter
          ((measurableSet_gaussBranch (l + 1)).preimage
            (measurable_gaussMap_iterate d))).nullMeasurableSet,
      ← Measure.real]
  rw [integral_centered_truncObs_mul, integral_truncObs_mul]
  have hmean_sq : (truncMean h M) ^ 2 =
      ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        h (j + 1) * h (l + 1) *
          (gaussKuzminMeasure (j + 1) * gaussKuzminMeasure (l + 1)) := by
    unfold truncMean
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hmean_sq, ← Finset.sum_sub_distrib]
  calc
    ∑ j ∈ Finset.range M,
        ((∑ l ∈ Finset.range M,
            h (j + 1) * h (l + 1) * gaussMeasure.real (branchEvent u j ∩ branchEvent v l)) -
          ∑ l ∈ Finset.range M,
            h (j + 1) * h (l + 1) * (gaussKuzminMeasure (j + 1) * gaussKuzminMeasure (l + 1)))
      = ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
          h (j + 1) * h (l + 1) *
            (gaussMeasure.real (gaussBranch (j + 1) ∩ (gaussMap^[d]) ⁻¹' gaussBranch (l + 1)) -
              gaussKuzminMeasure (j + 1) * gaussKuzminMeasure (l + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hinter j l]
        ring
    _ ≤ ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
          h (j + 1) * h (l + 1) *
            (4 * gaussContraction ^ (d - 1) *
              gaussKuzminMeasure (j + 1) * gaussKuzminMeasure (l + 1)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hh_nn j) (hh_nn l))
        exact le_trans (le_abs_self _)
          (abs_gaussMeasure_real_inter_preimage_sub_le (by omega) (by omega) hd1)
    _ = 4 * gaussContraction ^ (d - 1) * (truncMean h M) ^ 2 := by
        rw [hmean_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ 4 * gaussContraction ^ (d - 1) *
          (∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (by norm_num) (pow_nonneg gaussContraction_nonneg _))
        have htm_nn : 0 ≤ truncMean h M :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hh_nn j) (gaussKuzminMeasure_nonneg _)
        have htm_le : truncMean h M ≤ ∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1) :=
          Summable.sum_le_tsum (Finset.range M)
            (fun j _ => mul_nonneg (hh_nn j) (gaussKuzminMeasure_nonneg _)) hh_sum
        exact pow_le_pow_left₀ htm_nn htm_le 2

/-- Uniform `O(N)` second-moment bound on truncated partial sums along any strictly increasing
subsequence `u` of positive integers. -/
lemma integral_trunc_sum_sq_le {h : ℕ → ℝ}
    (hh_nn : ∀ j : ℕ, 0 ≤ h (j + 1))
    (hh_sq : Summable (fun j : ℕ => (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)))
    {u : ℕ → ℕ} (hu_mono : StrictMono u) (hu_pos : ∀ i : ℕ, 1 ≤ u i)
    (N M : ℕ) :
    ∫ x, (∑ i ∈ Finset.range N, (truncObs h (u i) M x - truncMean h M)) ^ 2 ∂gaussMeasure ≤
      ((∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)) +
        (8 / (1 - gaussContraction)) *
          (∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)) ^ 2) * (N : ℝ) := by
  have hh_sum := summable_first_moment_of_second_moment hh_nn hh_sq
  set v_h := ∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)
  set μ_h := ∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)
  set C_h := v_h + (8 / (1 - gaussContraction)) * μ_h ^ 2
  let Z : ℕ → ℝ → ℝ := fun i x => truncObs h (u i) M x - truncMean h M
  have hZ_sq_int : ∀ n : ℕ, Integrable (fun x => (∑ i ∈ Finset.range n, Z i x) ^ 2) gaussMeasure := by
    intro n
    have heq : (fun x => (∑ i ∈ Finset.range n, Z i x) ^ 2) =
        fun x => ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, Z i x * Z i' x := by
      ext x; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [heq]
    exact integrable_sum_range n fun i _ =>
      integrable_sum_range n fun i' _ => integrable_centered_truncObs_mul h (u i) (u i') M
  induction N with
  | zero =>
    simp
  | succ N ih =>
    let g1 : ℝ → ℝ := fun x => (∑ i ∈ Finset.range N, Z i x) ^ 2
    let g2 : ℝ → ℝ := fun x => Z N x * Z N x
    let g3 : ℝ → ℝ := fun x => ∑ i ∈ Finset.range N, Z i x * Z N x
    let g4 : ℝ → ℝ := fun x => 2 * g3 x
    have hg1 : Integrable g1 gaussMeasure := hZ_sq_int N
    have hg2 : Integrable g2 gaussMeasure := integrable_centered_truncObs_mul h (u N) (u N) M
    have hg3 : Integrable g3 gaussMeasure :=
      integrable_sum_range N fun i _ => integrable_centered_truncObs_mul h (u i) (u N) M
    have hg4 : Integrable g4 gaussMeasure := hg3.const_mul 2
    have hg12 : Integrable (fun x => g1 x + g2 x) gaussMeasure := hg1.add hg2
    have hexp : (fun x => (∑ i ∈ Finset.range (N + 1), Z i x) ^ 2) =
        fun x => (g1 x + g2 x) + g4 x := by
      ext x
      dsimp [g1, g2, g3, g4]
      rw [Finset.sum_range_succ]
      have hsq_add : (∑ i ∈ Finset.range N, Z i x + Z N x) ^ 2 =
          (∑ i ∈ Finset.range N, Z i x) ^ 2 + Z N x * Z N x +
            2 * ((∑ i ∈ Finset.range N, Z i x) * Z N x) := by ring
      rw [hsq_add, Finset.sum_mul]
    rw [hexp, integral_add hg12 hg4, integral_add hg1 hg2]
    dsimp [g1, g2, g3, g4]
    rw [integral_const_mul,
      integral_sum_range N fun i _ => integrable_centered_truncObs_mul h (u i) (u N) M]
    have hdiag : ∫ x, Z N x * Z N x ∂gaussMeasure ≤ v_h :=
      integral_centered_truncObs_sq_le hh_sq (u N) M
    have hoff : ∑ i ∈ Finset.range N, ∫ x, Z i x * Z N x ∂gaussMeasure ≤
        (4 / (1 - gaussContraction)) * μ_h ^ 2 := by
      have hterm : ∀ i ∈ Finset.range N,
          ∫ x, Z i x * Z N x ∂gaussMeasure ≤
          (4 * μ_h ^ 2) * gaussContraction ^ (N - 1 - i) := by
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        have hu_lt : u i < u N := hu_mono hiN
        have hgap : N - 1 - i ≤ u N - u i - 1 := by
          have hmono_diff : N - i ≤ u N - u i := by
            clear ih hdiag
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hiN
            have hstep : ∀ m : ℕ, m ≤ u (i + m) - u i := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [← Nat.add_assoc]
                have hlt : u (i + m) < u (i + m + 1) := hu_mono (Nat.lt_succ_self _)
                have : u i ≤ u (i + m) := hu_mono.monotone (Nat.le_add_right _ _)
                omega
            have := hstep (k + 1)
            have heqN : i + (k + 1) = N := by omega
            rw [heqN] at this
            omega
          omega
        have hpow : gaussContraction ^ (u N - u i - 1) ≤ gaussContraction ^ (N - 1 - i) :=
          pow_le_pow_of_le_one gaussContraction_nonneg gaussContraction_lt_one.le hgap
        calc
          ∫ x, Z i x * Z N x ∂gaussMeasure
            ≤ 4 * gaussContraction ^ (u N - u i - 1) * μ_h ^ 2 :=
              integral_centered_truncObs_cov_le hh_nn hh_sum (hu_pos i) hu_lt M
          _ ≤ 4 * gaussContraction ^ (N - 1 - i) * μ_h ^ 2 := by
              have : 0 ≤ 4 * μ_h ^ 2 := by positivity
              nlinarith
          _ = (4 * μ_h ^ 2) * gaussContraction ^ (N - 1 - i) := by ring
      calc
        ∑ i ∈ Finset.range N, ∫ x, Z i x * Z N x ∂gaussMeasure
          ≤ ∑ i ∈ Finset.range N, (4 * μ_h ^ 2) * gaussContraction ^ (N - 1 - i) :=
            Finset.sum_le_sum hterm
        _ = (4 * μ_h ^ 2) * ∑ i ∈ Finset.range N, gaussContraction ^ (N - 1 - i) := by
            rw [← Finset.mul_sum]
        _ = (4 * μ_h ^ 2) * ∑ k ∈ Finset.range N, gaussContraction ^ k := by
            rw [Finset.sum_range_reflect]
        _ ≤ (4 * μ_h ^ 2) * (1 / (1 - gaussContraction)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpos : 0 < 1 - gaussContraction := sub_pos.mpr gaussContraction_lt_one
            have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, gaussContraction ^ k =
                (1 - gaussContraction ^ m) / (1 - gaussContraction) := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [Finset.sum_range_succ, ihm]
                field_simp [hpos.ne']
                ring
            rw [hgeom N]
            refine div_le_div_of_nonneg_right ?_ hpos.le
            linarith [pow_nonneg gaussContraction_nonneg N]
        _ = (4 / (1 - gaussContraction)) * μ_h ^ 2 := by ring
    push_cast
    dsimp [C_h, Z] at ih hdiag hoff ⊢
    calc
      (∫ a, (∑ i ∈ Finset.range N, (truncObs h (u i) M a - truncMean h M)) ^ 2 ∂gaussMeasure +
          ∫ a, (truncObs h (u N) M a - truncMean h M) *
            (truncObs h (u N) M a - truncMean h M) ∂gaussMeasure) +
          2 * ∑ j ∈ Finset.range N,
            ∫ x, (truncObs h (u j) M x - truncMean h M) *
              (truncObs h (u N) M x - truncMean h M) ∂gaussMeasure
        ≤ ((v_h + 8 / (1 - gaussContraction) * μ_h ^ 2) * (N : ℝ) + v_h) +
            2 * (4 / (1 - gaussContraction) * μ_h ^ 2) :=
          add_le_add (add_le_add ih hdiag) (mul_le_mul_of_nonneg_left hoff zero_le_two)
      _ = (v_h + 8 / (1 - gaussContraction) * μ_h ^ 2) * ((N : ℝ) + 1) := by ring

/-- Fatou limit from truncated observables to the exact centered partial sum. -/
lemma lintegral_exact_sum_sq_le {h : ℕ → ℝ}
    (hh_nn : ∀ j : ℕ, 0 ≤ h (j + 1))
    (hh_sq : Summable (fun j : ℕ => (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)))
    {u : ℕ → ℕ} (hu_mono : StrictMono u) (hu_pos : ∀ i : ℕ, 1 ≤ u i)
    (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal
        ((∑ i ∈ Finset.range N,
          (h (approxPQ (u i) x) - ∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1))) ^ 2)
        ∂gaussMeasure ≤
      ENNReal.ofReal
        (((∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)) +
          (8 / (1 - gaussContraction)) *
            (∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)) ^ 2) * (N : ℝ)) := by
  have hh_sum := summable_first_moment_of_second_moment hh_nn hh_sq
  set μ_h := ∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)
  set C_h := (∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)) +
    (8 / (1 - gaussContraction)) * μ_h ^ 2
  let F : ℕ → ℝ → ℝ≥0∞ := fun M x =>
    ENNReal.ofReal ((∑ i ∈ Finset.range N, (truncObs h (u i) M x - truncMean h M)) ^ 2)
  have hF_meas : ∀ M : ℕ, Measurable (F M) := by
    intro M
    refine ENNReal.measurable_ofReal.comp ((measurable_sum_range N fun i _ => ?_).pow_const 2)
    refine (measurable_sum_range M fun j _ => ?_).sub measurable_const
    exact measurable_const.indicator (measurableSet_branchEvent (u i) j)
  have hae_lim : ∀ᵐ x ∂gaussMeasure,
      ENNReal.ofReal ((∑ i ∈ Finset.range N, (h (approxPQ (u i) x) - μ_h)) ^ 2) =
      liminf (fun M => F M x) atTop := by
    filter_upwards [ae_gaussMeasure_irrational_mem_Ioo] with x ⟨hx_irr, hx01⟩
    have hmean_tendsto : Tendsto (truncMean h) atTop (𝓝 μ_h) :=
      hh_sum.hasSum.tendsto_sum_nat
    have hobs_tendsto : ∀ i : ℕ, Tendsto (fun M => truncObs h (u i) M x) atTop
        (𝓝 (h (approxPQ (u i) x))) := by
      intro i
      rw [approxPQ_eq_partialQuotient hx_irr hx01 (hu_pos i)]
      set k := partialQuotient x (u i)
      have hk1 : 1 ≤ k := irrational_partialQuotient_pos hx_irr (hu_pos i)
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop k] with M hM
      unfold truncObs
      rw [Finset.sum_eq_single (k - 1)]
      · have hmem : x ∈ branchEvent (u i) (k - 1) := by
          rw [mem_branchEvent_iff_partialQuotient hx_irr hx01 (hu_pos i)]
          omega
        simp [hmem, show k - 1 + 1 = k by omega]
      · intro j _ hjk
        have hnotmem : x ∉ branchEvent (u i) j := by
          rw [mem_branchEvent_iff_partialQuotient hx_irr hx01 (hu_pos i)]
          omega
        simp [hnotmem]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        omega
    have hsum_tendsto : Tendsto
        (fun M => ∑ i ∈ Finset.range N, (truncObs h (u i) M x - truncMean h M))
        atTop (𝓝 (∑ i ∈ Finset.range N, (h (approxPQ (u i) x) - μ_h))) :=
      tendsto_sum_range N fun i _ => (hobs_tendsto i).sub hmean_tendsto
    have hF_tendsto : Tendsto (fun M => F M x) atTop
        (𝓝 (ENNReal.ofReal ((∑ i ∈ Finset.range N, (h (approxPQ (u i) x) - μ_h)) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hsum_tendsto.pow 2)
    exact hF_tendsto.liminf_eq.symm
  rw [lintegral_congr_ae hae_lim]
  calc
    ∫⁻ x, liminf (fun M => F M x) atTop ∂gaussMeasure
      ≤ liminf (fun M => ∫⁻ x, F M x ∂gaussMeasure) atTop :=
        lintegral_liminf_le hF_meas
    _ ≤ ENNReal.ofReal (C_h * (N : ℝ)) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun M => ?_)
        have hint : Integrable
            (fun x => (∑ i ∈ Finset.range N, (truncObs h (u i) M x - truncMean h M)) ^ 2)
            gaussMeasure := by
          have heq : (fun x => (∑ i ∈ Finset.range N, (truncObs h (u i) M x - truncMean h M)) ^ 2) =
              fun x => ∑ i ∈ Finset.range N, ∑ i' ∈ Finset.range N,
                (truncObs h (u i) M x - truncMean h M) *
                  (truncObs h (u i') M x - truncMean h M) := by
            ext x; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          rw [heq]
          exact integrable_sum_range N fun i _ => integrable_sum_range N fun i' _ =>
            integrable_centered_truncObs_mul h (u i) (u i') M
        have hnn : 0 ≤ᵐ[gaussMeasure]
            fun x => (∑ i ∈ Finset.range N, (truncObs h (u i) M x - truncMean h M)) ^ 2 :=
          Eventually.of_forall fun _ => sq_nonneg _
        dsimp [F]
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        exact ENNReal.ofReal_le_ofReal (integral_trunc_sum_sq_le hh_nn hh_sq hu_mono hu_pos N M)

/-- Deterministic monotonicity sandwich from `(r + 1)^2` Cesàro convergence to full `N`
Cesàro convergence for non-negative terms. -/
lemma tendsto_cesaro_of_sq_subseq {z : ℕ → ℝ} (hz : ∀ i : ℕ, 0 ≤ z i) {μ : ℝ}
    (hsq : Tendsto (fun r : ℕ =>
      (∑ i ∈ Finset.range ((r + 1) ^ 2), z i) / (((r + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, z i) / (N : ℝ)) atTop (𝓝 μ) := by
  let F : ℕ → ℝ := fun m => (∑ i ∈ Finset.range m, z i) / (m : ℝ)
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun N hN => Nat.le_sqrt.mpr hN⟩
  have hsub1_atTop : Tendsto (fun s : ℕ => s - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun s hs => by omega⟩
  have hF_low : Tendsto (fun N : ℕ => F ((Nat.sqrt N) ^ 2)) atTop (𝓝 μ) := by
    have hcomp := (hsq.comp hsub1_atTop).comp hsqrt_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp [F, Function.comp]
    have hs1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have hse : Nat.sqrt N - 1 + 1 = Nat.sqrt N := by omega
    rw [hse]
  have hF_high : Tendsto (fun N : ℕ => F ((Nat.sqrt N + 1) ^ 2)) atTop (𝓝 μ) :=
    hsq.comp hsqrt_atTop
  have hratio_low_base :
      Tendsto (fun s : ℕ => (((s ^ 2 : ℕ) : ℝ) / (((s + 1) ^ 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℕ => ((1 : ℝ) / (1 + 1 / (s : ℝ))) ^ 2) atTop
        (𝓝 (((1 : ℝ) / (1 + 0)) ^ 2)) := by
      refine (tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by norm_num)).pow 2
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hone : ((1 : ℝ) / (1 + 0)) ^ 2 = 1 := by norm_num
    rw [hone] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    push_cast
    field_simp [hs_pos.ne', hs1_pos.ne']
  have hratio_high_base :
      Tendsto (fun s : ℕ => ((((s + 1) ^ 2 : ℕ) : ℝ) / ((s ^ 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h1 := hratio_low_base.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s _
    simp [inv_div]
  have hlow_lim : Tendsto
      (fun N : ℕ =>
        ((((Nat.sqrt N) ^ 2 : ℕ) : ℝ) / (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ)) *
          F ((Nat.sqrt N) ^ 2))
      atTop (𝓝 μ) := by
    simpa only [one_mul, Function.comp_def] using (hratio_low_base.comp hsqrt_atTop).mul hF_low
  have hhigh_lim : Tendsto
      (fun N : ℕ =>
        ((((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ) / (((Nat.sqrt N) ^ 2 : ℕ) : ℝ)) *
          F ((Nat.sqrt N + 1) ^ 2))
      atTop (𝓝 μ) := by
    simpa only [one_mul, Function.comp_def] using (hratio_high_base.comp hsqrt_atTop).mul hF_high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    set s := Nat.sqrt N
    have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_le : s ^ 2 ≤ N := Nat.sqrt_le' N
    have hN_lt : N ≤ (s + 1) ^ 2 := (Nat.lt_succ_sqrt' N).le
    have hs_pos : (0 : ℝ) < ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s ^ 2 by positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hs1_pos : (0 : ℝ) < (((s + 1) ^ 2 : ℕ) : ℝ) := by positivity
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (s ^ 2), z i :=
      Finset.sum_nonneg fun i _ => hz i
    have hsum_mono : ∑ i ∈ Finset.range (s ^ 2), z i ≤ ∑ i ∈ Finset.range N, z i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs_le) fun i _ _ => hz i
    dsimp [F]
    calc
      (((s ^ 2 : ℕ) : ℝ) / (((s + 1) ^ 2 : ℕ) : ℝ)) *
          ((∑ i ∈ Finset.range (s ^ 2), z i) / ((s ^ 2 : ℕ) : ℝ))
        = (∑ i ∈ Finset.range (s ^ 2), z i) / (((s + 1) ^ 2 : ℕ) : ℝ) := by
          field_simp [hs_pos.ne', hs1_pos.ne']
      _ ≤ (∑ i ∈ Finset.range (s ^ 2), z i) / (N : ℝ) :=
          div_le_div_of_nonneg_left hsum_nn hN_pos (by exact_mod_cast hN_lt)
      _ ≤ (∑ i ∈ Finset.range N, z i) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsum_mono hN_pos.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    set s := Nat.sqrt N
    have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_le : s ^ 2 ≤ N := Nat.sqrt_le' N
    have hN_lt : N ≤ (s + 1) ^ 2 := (Nat.lt_succ_sqrt' N).le
    have hs_pos : (0 : ℝ) < ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s ^ 2 by positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hs1_pos : (0 : ℝ) < (((s + 1) ^ 2 : ℕ) : ℝ) := by positivity
    have hsum1_nn : 0 ≤ ∑ i ∈ Finset.range ((s + 1) ^ 2), z i :=
      Finset.sum_nonneg fun i _ => hz i
    have hsum_mono : ∑ i ∈ Finset.range N, z i ≤ ∑ i ∈ Finset.range ((s + 1) ^ 2), z i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_lt) fun i _ _ => hz i
    dsimp [F]
    calc
      (∑ i ∈ Finset.range N, z i) / (N : ℝ)
        ≤ (∑ i ∈ Finset.range ((s + 1) ^ 2), z i) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsum_mono hN_pos.le
      _ ≤ (∑ i ∈ Finset.range ((s + 1) ^ 2), z i) / ((s ^ 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hsum1_nn hs_pos (by exact_mod_cast hs_le)
      _ = ((((s + 1) ^ 2 : ℕ) : ℝ) / ((s ^ 2 : ℕ) : ℝ)) *
          ((∑ i ∈ Finset.range ((s + 1) ^ 2), z i) / (((s + 1) ^ 2 : ℕ) : ℝ)) := by
          field_simp [hs_pos.ne', hs1_pos.ne']

/-- **General Strong Law of Large Numbers for Continued-Fraction Partial Quotients**
along any strictly increasing sequence `u : ℕ → ℕ` of positive integers:
for Lebesgue-almost every `α : ℝ`,
`N⁻¹ ∑_{i < N} h(a_{u(i)}(α)) → ∑_{j ≥ 0} h(j + 1) P_GK(j + 1)`. -/
theorem ae_strong_law_partialQuotient {h : ℕ → ℝ}
    (hh_nn : ∀ k : ℕ, 0 ≤ h k)
    (hh_sq : Summable (fun j : ℕ => (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)))
    {u : ℕ → ℕ} (hu_mono : StrictMono u) (hu_pos : ∀ i : ℕ, 1 ≤ u i) :
    ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      Tendsto
        (fun N : ℕ => (∑ i ∈ Finset.range N, h (partialQuotient α (u i))) / (N : ℝ))
        atTop
        (𝓝 (∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1))) := by
  set μ_h := ∑' j : ℕ, h (j + 1) * gaussKuzminMeasure (j + 1)
  set C_h := (∑' j : ℕ, (h (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)) +
    (8 / (1 - gaussContraction)) * μ_h ^ 2
  have hC_nn : 0 ≤ C_h := by
    refine add_nonneg (tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (gaussKuzminMeasure_nonneg _)) ?_
    exact mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr gaussContraction_lt_one).le)
      (sq_nonneg _)
  let S_exact : ℕ → ℝ → ℝ := fun N x =>
    ∑ i ∈ Finset.range N, (h (approxPQ (u i) x) - μ_h)
  have hS_meas : ∀ N : ℕ, Measurable (S_exact N) := fun N =>
    measurable_sum_range N fun i _ =>
      ((measurable_of_countable h).comp (measurable_approxPQ (u i))).sub measurable_const
  have hae_bc : ∀ q : ℕ, ∀ᵐ x ∂gaussMeasure, ∀ᶠ r in atTop,
      |S_exact ((r + 1) ^ 2) x| <
        (1 / ((q : ℝ) + 1)) * (((r + 1) ^ 2 : ℕ) : ℝ) := by
    intro q
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    let bad : ℕ → Set ℝ := fun r =>
      {x : ℝ | ε * (((r + 1) ^ 2 : ℕ) : ℝ) ≤ |S_exact ((r + 1) ^ 2) x|}
    have hbad_le : ∀ r : ℕ,
        gaussMeasure (bad r) ≤
        ENNReal.ofReal ((C_h / ε ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
      intro r
      set N := (r + 1) ^ 2
      have hN1 : 1 ≤ N := Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      let g_enn : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((S_exact N x) ^ 2)
      have hg_meas : Measurable g_enn :=
        ENNReal.measurable_ofReal.comp ((hS_meas N).pow_const 2)
      have hsub : bad r ⊆ {x : ℝ | ENNReal.ofReal ((ε * (N : ℝ)) ^ 2) ≤ g_enn x} := by
        intro x hx
        dsimp [bad] at hx
        dsimp [g_enn]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ ε * (N : ℝ) := by positivity
        have hsq_abs : (ε * (N : ℝ)) ^ 2 ≤ |S_exact N x| ^ 2 :=
          pow_le_pow_left₀ h1 hx 2
        rwa [sq_abs] at hsq_abs
      have hmarkov := mul_meas_ge_le_lintegral (μ := gaussMeasure) hg_meas
        (ENNReal.ofReal ((ε * (N : ℝ)) ^ 2))
      have hfatou := lintegral_exact_sum_sq_le (fun j => hh_nn (j + 1)) hh_sq hu_mono hu_pos N
      have hprod_le :
          ENNReal.ofReal ((ε * (N : ℝ)) ^ 2) * gaussMeasure (bad r) ≤
          ENNReal.ofReal (C_h * (N : ℝ)) :=
        le_trans (by gcongr) (le_trans hmarkov hfatou)
      have hc_pos : 0 < (ε * (N : ℝ)) ^ 2 := by positivity
      have hc_enn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε * (N : ℝ)) ^ 2) :=
        ENNReal.ofReal_pos.mpr hc_pos
      have hc_enn_fin : ENNReal.ofReal ((ε * (N : ℝ)) ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
      have hdiv : gaussMeasure (bad r) ≤
          ENNReal.ofReal (C_h * (N : ℝ)) / ENNReal.ofReal ((ε * (N : ℝ)) ^ 2) := by
        rwa [ENNReal.le_div_iff_mul_le (Or.inl hc_enn_pos.ne') (Or.inl hc_enn_fin), mul_comm]
      calc
        gaussMeasure (bad r)
          ≤ ENNReal.ofReal (C_h * (N : ℝ)) / ENNReal.ofReal ((ε * (N : ℝ)) ^ 2) := hdiv
        _ = ENNReal.ofReal ((C_h * (N : ℝ)) / ((ε * (N : ℝ)) ^ 2)) :=
            (ENNReal.ofReal_div_of_pos hc_pos).symm
        _ = ENNReal.ofReal ((C_h / ε ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
            congr 1
            have hN_cast : (N : ℝ) = ((r + 1 : ℕ) : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
            rw [hN_cast]
            have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hε_pos.ne', hr_ne]
    have hsum_fin : ∑' r : ℕ, gaussMeasure (bad r) ≠ ∞ := by
      have hsum_real : Summable (fun r : ℕ =>
          (C_h / ε ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
        refine Summable.mul_left _ ?_
        exact (summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      have hle_tsum : ∑' r : ℕ, gaussMeasure (bad r) ≤
          ∑' r : ℕ, ENNReal.ofReal ((C_h / ε ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) :=
        tsum_le_tsum hbad_le
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun r => by positivity) hsum_real] at hle_tsum
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_tsum
    filter_upwards [ae_eventually_notMem hsum_fin] with x hx
    filter_upwards [hx] with r hr
    exact lt_of_not_ge hr
  have hae_gauss : ∀ᵐ x ∂gaussMeasure,
      Tendsto
        (fun N : ℕ => (∑ i ∈ Finset.range N, h (partialQuotient x (u i))) / (N : ℝ))
        atTop (𝓝 μ_h) := by
    filter_upwards [ae_gaussMeasure_irrational_mem_Ioo, ae_all_iff.mpr hae_bc] with
      x ⟨hx_irr, hx01⟩ hx_bc
    refine tendsto_cesaro_of_sq_subseq (fun i => hh_nn _) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    filter_upwards [hx_bc q] with r hr
    rw [Real.dist_eq]
    have hN_pos : (0 : ℝ) < (((r + 1) ^ 2 : ℕ) : ℝ) := by positivity
    have hS_eq : S_exact ((r + 1) ^ 2) x =
        (∑ i ∈ Finset.range ((r + 1) ^ 2), h (partialQuotient x (u i))) -
          (((r + 1) ^ 2 : ℕ) : ℝ) * μ_h := by
      dsimp [S_exact]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [approxPQ_eq_partialQuotient hx_irr hx01 (hu_pos i)]
    have hdiv_eq :
        (∑ i ∈ Finset.range ((r + 1) ^ 2), h (partialQuotient x (u i))) /
            (((r + 1) ^ 2 : ℕ) : ℝ) - μ_h =
        S_exact ((r + 1) ^ 2) x / (((r + 1) ^ 2 : ℕ) : ℝ) := by
      rw [hS_eq]
      field_simp [hN_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
    have hlt : |S_exact ((r + 1) ^ 2) x| <
        (1 / ((q : ℝ) + 1)) * (((r + 1) ^ 2 : ℕ) : ℝ) := hr
    have hq_le : (1 / ((q : ℝ) + 1)) * (((r + 1) ^ 2 : ℕ) : ℝ) <
        ε * (((r + 1) ^ 2 : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_right hq hN_pos
    exact lt_trans hlt hq_le
  refine ae_volume_of_ae_gaussMeasure_periodic ?_ hae_gauss
  intro x z
  have hcongr : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, h (partialQuotient (x + (z : ℝ)) (u i))) / (N : ℝ) =
      (∑ i ∈ Finset.range N, h (partialQuotient x (u i))) / (N : ℝ) := by
    intro N
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialQuotient_add_int x z (hu_pos i)]
  simp_rw [hcongr]

/-! ### Khinchin's constant and second moment of `log k` under the Gauss–Kuzmin distribution -/

/-- Individual factor `(1 + 1 / ((k + 1)(k + 3)))^(log₂(k + 1))` of Khinchin's infinite product. -/
noncomputable def khinchinFactor (k : ℕ) : ℝ :=
  (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) ^ (Real.logb 2 ((k : ℝ) + 1))

/-- Khinchin's constant `K = ∏_{r=1}^∞ (1 + 1 / (r(r + 2)))^(log₂ r)`. -/
noncomputable def khinchinConstant : ℝ :=
  ∏' k : ℕ, khinchinFactor k

lemma summable_log_sq_gaussKuzminMeasure :
    Summable (fun j : ℕ => (Real.log (((j + 1 : ℕ) : ℝ))) ^ 2 * gaussKuzminMeasure (j + 1)) := by
  have hp : Summable (fun j : ℕ =>
      (16 / Real.log 2) * ((((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (sq_nonneg _) (gaussKuzminMeasure_nonneg _))
    (fun j => ?_) hp
  set r : ℝ := ((j + 1 : ℕ) : ℝ)
  have hr1 : 1 ≤ r := by dsimp [r]; exact_mod_cast (show 1 ≤ j + 1 by omega)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hlog_le : Real.log r ≤ 4 * r ^ (1 / 4 : ℝ) := by
    have hrpow_pos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr_pos _
    have h1 := Real.log_le_sub_one_of_pos hrpow_pos
    rw [Real.log_rpow hr_pos] at h1
    linarith
  have hlog_sq : (Real.log r) ^ 2 ≤ 16 * r ^ (1 / 2 : ℝ) := by
    calc
      (Real.log r) ^ 2 ≤ (4 * r ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 16 * (r ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 16 * r ^ ((1 / 4 : ℝ) * 2) := by
        rw [← Real.rpow_natCast (r ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]
        norm_num
      _ = 16 * r ^ (1 / 2 : ℝ) := by norm_num
  have hgk : gaussKuzminMeasure (j + 1) ≤ (1 / Real.log 2) * r ^ (-2 : ℝ) := by
    calc
      gaussKuzminMeasure (j + 1)
        ≤ 1 / (Real.log 2 * (r * (r + 2))) := gaussKuzminMeasure_le (by omega)
      _ ≤ 1 / (Real.log 2 * (r * r)) := by
          refine one_div_le_one_div_of_le (mul_pos log_two_pos (mul_pos hr_pos hr_pos)) ?_
          refine mul_le_mul_of_nonneg_left ?_ log_two_pos.le
          nlinarith
      _ = (1 / Real.log 2) * r ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hr_pos.le]
          norm_num [sq]
          ring
  calc
    (Real.log r) ^ 2 * gaussKuzminMeasure (j + 1)
      ≤ (16 * r ^ (1 / 2 : ℝ)) * ((1 / Real.log 2) * r ^ (-2 : ℝ)) :=
        mul_le_mul hlog_sq hgk (gaussKuzminMeasure_nonneg _) (by positivity)
    _ = (16 / Real.log 2) * (r ^ (1 / 2 : ℝ) * r ^ (-2 : ℝ)) := by ring
    _ = (16 / Real.log 2) * (r ^ (- (3 / 2 : ℝ))) := by
        rw [← Real.rpow_add hr_pos]
        norm_num
    _ = (16 / Real.log 2) * (r ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.rpow_neg hr_pos.le]

lemma summable_log_gaussKuzminMeasure :
    Summable (fun j : ℕ => Real.log (((j + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (j + 1)) :=
  summable_first_moment_of_second_moment (h := fun m : ℕ => Real.log (m : ℝ))
    (fun j => Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega)))
    summable_log_sq_gaussKuzminMeasure

lemma khinchinFactor_eq_exp (k : ℕ) :
    khinchinFactor k =
      Real.exp (Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1)) := by
  unfold khinchinFactor gaussKuzminMeasure
  have hbase : 0 < 1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) := by positivity
  rw [Real.rpow_def_of_pos hbase, Real.logb, Real.logb]
  congr 1
  push_cast
  have hk3 : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
  rw [hk3]
  ring

lemma exp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Real.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Real.exp_add, ih, Finset.prod_insert ha]

/-- The defining infinite product of Khinchin's constant converges to
`exp (∑_{k=0}^∞ log(k + 1) P_GK(k + 1))`. -/
theorem hasProd_khinchinConstant :
    HasProd khinchinFactor
      (Real.exp (∑' k : ℕ, Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1))) := by
  have hsum : HasSum
      (fun k : ℕ => Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1))
      (∑' k : ℕ, Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1)) :=
    summable_log_gaussKuzminMeasure.hasSum
  unfold HasProd
  have hexp : Tendsto
      (fun s : Finset ℕ =>
        Real.exp (∑ k ∈ s, Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1)))
      atTop
      (𝓝 (Real.exp (∑' k : ℕ, Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1)))) :=
    (Real.continuous_exp.tendsto _).comp hsum
  refine hexp.congr fun s => ?_
  rw [exp_finset_sum]
  exact Finset.prod_congr rfl fun k _ => (khinchinFactor_eq_exp k).symm

lemma khinchinConstant_eq_exp :
    khinchinConstant =
      Real.exp (∑' k : ℕ, Real.log (((k + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (k + 1)) :=
  hasProd_khinchinConstant.tprod_eq

/-- **General Subsequence Gauss–Kuzmin and Khinchin Theorem**:
along any strictly increasing sequence `u : ℕ → ℕ` of positive integers, for Lebesgue-almost
every `α : ℝ`, `(a_{u(j)}(α))` obeys the Gauss–Kuzmin distribution and its geometric mean
converges to Khinchin's constant `K`. -/
theorem ae_gaussKuzmin_and_khinchin_along_strictMono
    {u : ℕ → ℕ} (hu_mono : StrictMono u) (hu_pos : ∀ j : ℕ, 1 ≤ u j) :
    ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun j => partialQuotient α (u j) = k)).card : ℝ) / (N : ℝ))
          atTop
          (𝓝 (gaussKuzminMeasure k))) ∧
      Tendsto
        (fun N : ℕ =>
          (∏ j ∈ Finset.range N, (partialQuotient α (u j) : ℝ)) ^ ((1 : ℝ) / (N : ℝ)))
        atTop
        (𝓝 khinchinConstant) := by
  have hae_gk : ∀ k : ℕ, ∀ᵐ α : ℝ ∂MeasureTheory.volume, 1 ≤ k →
      Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter
            (fun j => partialQuotient α (u j) = k)).card : ℝ) / (N : ℝ))
        atTop
        (𝓝 (gaussKuzminMeasure k)) := by
    intro k
    by_cases hk : 1 ≤ k
    · let h_k : ℕ → ℝ := fun m => if m = k then 1 else 0
      have hh_nn : ∀ m : ℕ, 0 ≤ h_k m := by
        intro m; dsimp [h_k]; split_ifs <;> norm_num
      have hh_sq : Summable (fun j : ℕ => (h_k (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)) := by
        refine summable_of_ne_finset_zero (s := {k - 1}) fun j hj => ?_
        rw [Finset.mem_singleton] at hj
        have : j + 1 ≠ k := by omega
        simp [h_k, this]
      have htsum : ∑' j : ℕ, h_k (j + 1) * gaussKuzminMeasure (j + 1) =
          gaussKuzminMeasure k := by
        rw [tsum_eq_single (k - 1)]
        · have hk_eq : k - 1 + 1 = k := by omega
          simp [h_k, hk_eq]
        · intro j hj
          have : j + 1 ≠ k := by omega
          simp [h_k, this]
      filter_upwards [ae_strong_law_partialQuotient (h := h_k) hh_nn hh_sq hu_mono hu_pos] with α hα _
      rw [htsum] at hα
      refine hα.congr fun N => ?_
      congr 1
      rw [Finset.card_filter]
      push_cast
      rfl
    · exact Eventually.of_forall fun _ h => absurd h hk
  let h_log : ℕ → ℝ := fun m => if 1 ≤ m then Real.log (m : ℝ) else 0
  have hh_log_nn : ∀ m : ℕ, 0 ≤ h_log m := by
    intro m
    dsimp [h_log]
    split_ifs with hm
    · exact Real.log_nonneg (by exact_mod_cast hm)
    · exact le_rfl
  have hh_log_sq : Summable (fun j : ℕ => (h_log (j + 1)) ^ 2 * gaussKuzminMeasure (j + 1)) := by
    refine summable_log_sq_gaussKuzminMeasure.congr fun j => ?_
    have : 1 ≤ j + 1 := by omega
    simp [h_log, this]
  have hae_kh := ae_strong_law_partialQuotient (h := h_log) hh_log_nn hh_log_sq hu_mono hu_pos
  filter_upwards [ae_irrational, ae_all_iff.mpr hae_gk, hae_kh] with α hα_irr hα_gk hα_kh
  refine ⟨hα_gk, ?_⟩
  have htsum_eq : ∑' j : ℕ, h_log (j + 1) * gaussKuzminMeasure (j + 1) =
      ∑' j : ℕ, Real.log (((j + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (j + 1) := by
    refine tsum_congr fun j => ?_
    have : 1 ≤ j + 1 := by omega
    simp [h_log, this]
  rw [htsum_eq] at hα_kh
  rw [khinchinConstant_eq_exp]
  have hexp_lim : Tendsto
      (fun N : ℕ => Real.exp ((∑ i ∈ Finset.range N, h_log (partialQuotient α (u i))) / (N : ℝ)))
      atTop
      (𝓝 (Real.exp (∑' j : ℕ, Real.log (((j + 1 : ℕ) : ℝ)) * gaussKuzminMeasure (j + 1)))) :=
    (Real.continuous_exp.tendsto _).comp hα_kh
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpq_pos : ∀ j : ℕ, 1 ≤ partialQuotient α (u j) :=
    fun j => irrational_partialQuotient_pos hα_irr (hu_pos j)
  have hpq_real_pos : ∀ j : ℕ, (0 : ℝ) < (partialQuotient α (u j) : ℝ) :=
    fun j => by exact_mod_cast (show 0 < partialQuotient α (u j) by have := hpq_pos j; omega)
  have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range N, (partialQuotient α (u j) : ℝ) :=
    Finset.prod_pos fun j _ => hpq_real_pos j
  rw [Real.rpow_def_of_pos hprod_pos,
    Real.log_prod (fun j _ => (hpq_real_pos j).ne')]
  congr 1
  have hsum_eq : ∑ i ∈ Finset.range N, h_log (partialQuotient α (u i)) =
      ∑ i ∈ Finset.range N, Real.log (partialQuotient α (u i) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [h_log, hpq_pos i]
  rw [hsum_eq, div_eq_mul_one_div]

end TLMC.P00000000137
