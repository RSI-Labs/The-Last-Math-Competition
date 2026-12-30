module

public import Main.Defs
public import Main.PrimeTupleSieve
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Linear Combinations of Consecutive Primes & Weyl `L²` Vanishing

We prove that for any `L : ℕ` and any nonzero integer vector `k : Fin L → ℤ`, defining
`primeLinearComb k n := ∑ j : Fin L, k j * (nthPrime (n + j.val) : ℤ)`:
1. The maximum fiber density `max_{v ∈ ℤ} #{n ≤ N | primeLinearComb k n = v} / (N + 1)`
   converges to `0` as `N → ∞` (`tendsto_max_fiber_primeLinearComb`).
2. Consequently, the `L²(UnitAddCircle)` norm of the Weyl average
   `(N + 1)⁻¹ ∑_{n=0}^N AddCircle.fourier (primeLinearComb k n) z`
   converges to `0` as `N → ∞` (`tendsto_weyl_L2_haarAddCircle`).
-/

@[expose] public section

noncomputable section

open scoped Nat.Prime ComplexConjugate Topology
open Filter Finset MeasureTheory

namespace TLMC.P00000000149

/-! ### Part 1: Chebyshev upper bound on the `N`-th prime -/

lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Chebyshev's upper bound on the `N`-th prime: eventually `p_N ≤ 6 N log N`. -/
lemma eventually_nthPrime_le :
    ∀ᶠ N : ℕ in atTop, (nthPrime N : ℝ) ≤ 6 * (N : ℝ) * Real.log (N : ℝ) := by
  have hlog_o : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 6 : ℝ) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 6)
  have hlog_nat : ∀ᶠ N : ℕ in atTop, ‖Real.log (N : ℝ)‖ ≤ (1 / 6 : ℝ) * ‖(N : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlog_o
  have hlog_large : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 10, hlog_nat, hlog_large] with N hN10 hNlog hlog2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hN_pos.le] at hNlog
  set y : ℝ := 6 * (N : ℝ) * Real.log (N : ℝ)
  set m : ℕ := ⌊y⌋₊
  have hy_ge : (120 : ℝ) ≤ y := by
    dsimp [y]
    have : (10 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN10
    nlinarith
  have hm4 : 4 ≤ m := by
    have : 4 ≤ ⌊(120 : ℝ)⌋₊ := by norm_num
    exact this.trans (Nat.floor_mono hy_ge)
  have hm_le_y : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_m1 : y - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one y]
  have hm_le_sq : (m : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc (m : ℝ) ≤ 6 * (N : ℝ) * Real.log (N : ℝ) := hm_le_y
      _ = (N : ℝ) * (6 * Real.log (N : ℝ)) := by ring
      _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
      _ = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogm_le : Real.log (m : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    calc Real.log (m : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) hm_le_sq
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hpi_ge : (m : ℝ) * Real.log 2 / Real.log (m : ℝ) ≤ (π m : ℝ) :=
    Chebyshev.pi_ge_of_four_le hm4
  -- Show `(N : ℝ) < (π m : ℝ)`
  have hN_lt_pi : (N : ℝ) < (π m : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
    have hm_ge : (5.5 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤ (m : ℝ) := by
      have : (10 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN10
      dsimp [y] at hy_lt_m1
      nlinarith
    have hnum_ge : (2.75 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤ (m : ℝ) * Real.log 2 := by
      nlinarith
    have hquot_gt : (N : ℝ) < (m : ℝ) * Real.log 2 / Real.log (m : ℝ) := by
      rw [lt_div_iff₀ hlogm_pos]
      calc (N : ℝ) * Real.log (m : ℝ)
          ≤ (N : ℝ) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogm_le hN_pos.le
        _ < (2.75 : ℝ) * (N : ℝ) * Real.log (N : ℝ) := by nlinarith
        _ ≤ (m : ℝ) * Real.log 2 := hnum_ge
    exact hquot_gt.trans_le hpi_ge
  have hN_lt_pi_nat : N < π m := Nat.cast_lt.mp hN_lt_pi
  -- `nthPrime N ≤ m`: otherwise `m + 1 ≤ nthPrime N`, so `π m = π' (m + 1) ≤ π' (nthPrime N) = N`
  have hnth_le_m : nthPrime N ≤ m := by
    by_contra hgt
    have hm1_le : m + 1 ≤ Nat.nth Nat.Prime N := by dsimp [nthPrime] at hgt; omega
    have hcount_le : π m ≤ N := by
      rw [Nat.primeCounting_eq_primeCounting'_succ]
      calc π' (m + 1) ≤ π' (Nat.nth Nat.Prime N) := Nat.monotone_primeCounting' hm1_le
        _ = N := Nat.primeCounting'_nth_eq N
    omega
  exact (Nat.cast_le.mpr hnth_le_m).trans hm_le_y

/-! ### Part 2: Telescoping prime-gap sums & summation by parts -/

lemma sum_nthPrime_shift_sub_le (N d : ℕ) :
    (∑ n ∈ range (N + 1), (nthPrime (n + d) - nthPrime n)) ≤ d * nthPrime (N + d) := by
  have hmono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : ∀ n, nthPrime (n + (d + 1)) - nthPrime n =
        (nthPrime (n + d) - nthPrime n) + (nthPrime (n + d + 1) - nthPrime (n + d)) := by
      intro n
      have h1 : nthPrime n ≤ nthPrime (n + d) := hmono.monotone (Nat.le_add_right n d)
      have h2 : nthPrime (n + d) ≤ nthPrime (n + d + 1) := hmono.monotone (Nat.le_succ _)
      rw [show n + (d + 1) = n + d + 1 by omega]
      omega
    simp_rw [hsplit, sum_add_distrib]
    -- Telescoping sum `∑_{n=0}^N (p_{n+d+1} - p_{n+d}) ≤ p_{N+d+1}`
    have htele : (∑ n ∈ range (N + 1), (nthPrime (n + d + 1) - nthPrime (n + d))) ≤
        nthPrime (N + 1 + d) := by
      clear ih hsplit
      induction N with
      | zero =>
        simp only [range_one, sum_singleton, Nat.zero_add]
        rw [show 1 + d = d + 1 by omega]
        omega
      | succ M ihM =>
        rw [sum_range_succ]
        have h1 : nthPrime (M + 1 + d) ≤ nthPrime (M + 1 + d + 1) :=
          hmono.monotone (Nat.le_succ _)
        rw [show M + 1 + 1 + d = M + 1 + d + 1 by omega]
        omega
    have hle_next : nthPrime (N + d) ≤ nthPrime (N + (d + 1)) :=
      hmono.monotone (by omega)
    have h1 : nthPrime (N + 1 + d) = nthPrime (N + (d + 1)) := by congr 1; omega
    rw [h1] at htele
    calc (∑ x ∈ range (N + 1), (nthPrime (x + d) - nthPrime x)) +
            (∑ x ∈ range (N + 1), (nthPrime (x + d + 1) - nthPrime (x + d)))
        ≤ d * nthPrime (N + d) + nthPrime (N + (d + 1)) := add_le_add ih htele
      _ ≤ d * nthPrime (N + (d + 1)) + 1 * nthPrime (N + (d + 1)) := by
          rw [one_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left d hle_next) _
      _ = (d + 1) * nthPrime (N + (d + 1)) := (add_mul d 1 _).symm

/-- Abel summation by parts on `range L`:
`∑_{i < L} a_i (P_i - P_0) = ∑_{j < L} (∑_{j+1 ≤ i < L} a_i) (P_{j+1} - P_j)`. -/
lemma sum_mul_sub_eq_sum_tail_mul_diff (L : ℕ) (a P : ℕ → ℤ) :
    (∑ i ∈ range L, a i * (P i - P 0)) =
      ∑ j ∈ range L, (∑ i ∈ Ico (j + 1) L, a i) * (P (j + 1) - P j) := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [Ico_self, sum_empty, zero_mul, add_zero]
    -- For `j < m`, `Ico (j + 1) (m + 1) = insert m (Ico (j + 1) m)`
    have hrew : (∑ j ∈ range m, (∑ i ∈ Ico (j + 1) (m + 1), a i) * (P (j + 1) - P j)) =
        (∑ j ∈ range m, (∑ i ∈ Ico (j + 1) m, a i) * (P (j + 1) - P j)) +
        a m * ∑ j ∈ range m, (P (j + 1) - P j) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      have hIco : Ico (j + 1) (m + 1) = insert m (Ico (j + 1) m) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      have hnot : m ∉ Ico (j + 1) m := by simp
      rw [hIco, sum_insert hnot]
      ring
    rw [hrew, Finset.sum_range_sub (fun j ↦ P j) m]

/-! ### Part 3: Asymptotic `o(N)` bound on fibers of `primeLinearComb` -/

/-- Integer linear combination `∑_{j < L} k_j p_{n+j}` of `L` consecutive primes. -/
def primeLinearComb {L : ℕ} (k : Fin L → ℤ) (n : ℕ) : ℤ :=
  ∑ j : Fin L, k j * (nthPrime (n + j.val) : ℤ)

/-- Case 1 (`∑ k_j ≠ 0`): every fiber of `primeLinearComb k` over `range (N + 1)` is `o(N)`. -/
lemma fiber_primeLinearComb_case_sum_ne_zero {L : ℕ} (k : Fin L → ℤ)
    (hK : (∑ j : Fin L, k j) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℤ,
      (((range (N + 1)).filter (fun n ↦ primeLinearComb k n = v)).card : ℝ) ≤
        ε * ((N + 1 : ℕ) : ℝ) := by
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0; simp at hK
  set K : ℤ := ∑ j : Fin L, k j
  have hK_abs : (1 : ℕ) ≤ K.natAbs := Int.natAbs_pos.mpr hK
  let Ck : ℕ := ∑ j : Fin L, (k j).natAbs
  have hmono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  -- Asymptotic ingredients as `N → ∞`:
  -- Choose `M N = ⌊(log (N + 2)) ^ 2⌋₊ + 1`
  -- 1) `L * nthPrime (N + L) / M N = O(N log N / (log N)^2) = o(N)`
  -- 2) `(2 * Ck * M N + 1) = O((log N)^2) = o(N)`
  have hp_event : ∀ᶠ N : ℕ in atTop,
      (nthPrime (N + L) : ℝ) ≤ 6 * ((N + L : ℕ) : ℝ) * Real.log ((N + L : ℕ) : ℝ) :=
    (tendsto_add_atTop_nat L).eventually eventually_nthPrime_le
  have hlog_inf : Tendsto (fun N : ℕ ↦ Real.log ((N + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hlog_sq_o :
      Tendsto (fun N : ℕ ↦ (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
    -- `(log x)^2 / x = (log x / x^(1/2))^2 → 0`
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ ((1 : ℝ) / 2)) ^ 2) atTop (𝓝 0) := by
      simpa using h1.pow 2
    have h3 : Tendsto (fun N : ℕ ↦
        (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine (h2.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      dsimp
      have hx : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      rw [div_pow, ← Real.rpow_natCast (x := _ ^ _) 2, ← Real.rpow_mul hx.le]
      norm_num
    -- Multiply by `(N + 2) / (N + 1) ≤ 2` via squeeze
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (by rw [← mul_zero (2 : ℝ)]; exact h3.const_mul 2)
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN2 : ((N + 2 : ℕ) : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N + 2 ≤ 2 * (N + 1) by omega)
    rw [div_le_iff₀ hN1]
    calc (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2
        = ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 2 : ℕ) : ℝ)) * ((N + 2 : ℕ) : ℝ) := by
          field_simp
      _ ≤ ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 2 : ℕ) : ℝ)) * (2 * ((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hN2 (by positivity)
      _ = 2 * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 2 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
          ring
  have hsmall_term : ∀ᶠ N : ℕ in atTop,
      ((2 * Ck : ℝ) * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 + 1) + 1) / ((N + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    have ht1 : Tendsto (fun N : ℕ ↦ ((2 * Ck + 1 : ℝ)) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have ht : Tendsto (fun N : ℕ ↦
        (2 * Ck : ℝ) * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 1 : ℕ) : ℝ)) +
          ((2 * Ck + 1 : ℝ)) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using (hlog_sq_o.const_mul (2 * Ck : ℝ)).add ht1
    filter_upwards [ht.eventually (ge_mem_nhds (half_pos hε))] with N hN
    have heq : ((2 * Ck : ℝ) * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 + 1) + 1) / ((N + 1 : ℕ) : ℝ) =
        (2 * Ck : ℝ) * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 / ((N + 1 : ℕ) : ℝ)) +
          ((2 * Ck + 1 : ℝ)) / ((N + 1 : ℕ) : ℝ) := by ring
    linarith
  have hlarge_gap_term : ∀ᶠ N : ℕ in atTop,
      (24 * (L : ℝ)) / Real.log ((N + 2 : ℕ) : ℝ) ≤ ε / 2 := by
    have ht : Tendsto (fun N : ℕ ↦ (24 * (L : ℝ)) / Real.log ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    exact ht.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (L + 4), hp_event,
    hlog_inf.eventually (eventually_ge_atTop 2), hsmall_term, hlarge_gap_term]
    with N hNL hpNL hlog_ge2 hsmall hlarge v
  let M : ℕ := ⌊(Real.log ((N + 2 : ℕ) : ℝ)) ^ 2⌋₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_cast : (M : ℝ) = (⌊(Real.log ((N + 2 : ℕ) : ℝ)) ^ 2⌋₊ : ℝ) + 1 :=
    Nat.cast_add_one _
  have hM_ge : (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 ≤ (M : ℝ) := by
    rw [hM_cast]
    exact (Nat.lt_floor_add_one ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2)).le
  have hM_le : (M : ℝ) ≤ (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 + 1 := by
    rw [hM_cast]
    linarith [Nat.floor_le (sq_nonneg (Real.log ((N + 2 : ℕ) : ℝ)))]
  let S_all := (range (N + 1)).filter (fun n ↦ primeLinearComb k n = v)
  let S_big := (range (N + 1)).filter (fun n ↦ M < nthPrime (n + (L - 1)) - nthPrime n)
  let S_bdd := S_all.filter (fun n ↦ nthPrime (n + (L - 1)) - nthPrime n ≤ M)
  have hsub : S_all ⊆ S_big ∪ S_bdd := by
    intro n hn
    by_cases hgap : nthPrime (n + (L - 1)) - nthPrime n ≤ M
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, hgap⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1, not_le.mp hgap⟩)
  -- Bound `S_big.card` by Markov's inequality
  have hbig_card : (S_big.card : ℝ) ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) := by
    have hmarkov_nat : S_big.card * M ≤ (L - 1) * nthPrime (N + (L - 1)) := by
      calc S_big.card * M
          = ∑ _n ∈ S_big, M := by simp
        _ ≤ ∑ n ∈ S_big, (nthPrime (n + (L - 1)) - nthPrime n) :=
            sum_le_sum fun n hn ↦ (mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ range (N + 1), (nthPrime (n + (L - 1)) - nthPrime n) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
        _ ≤ (L - 1) * nthPrime (N + (L - 1)) := sum_nthPrime_shift_sub_le N (L - 1)
    have hNL_prime : nthPrime (N + (L - 1)) ≤ nthPrime (N + L) :=
      hmono.monotone (by omega)
    have hNL_le_2N : ((N + L : ℕ) : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N + L ≤ 2 * (N + 1) by omega)
    have hNL_le_sq : ((N + L : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2 := by
      have : N + L ≤ (N + 2) * (N + 2) := by nlinarith
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr this)
    have hlogNL_le : Real.log ((N + L : ℕ) : ℝ) ≤ 2 * Real.log ((N + 2 : ℕ) : ℝ) := by
      calc Real.log ((N + L : ℕ) : ℝ)
          ≤ Real.log (((N + 2 : ℕ) : ℝ) ^ 2) := Real.log_le_log (by positivity) hNL_le_sq
        _ = 2 * Real.log ((N + 2 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    have hmarkov_real : (S_big.card : ℝ) * (M : ℝ) ≤
        24 * (L : ℝ) * ((N + 1 : ℕ) : ℝ) * Real.log ((N + 2 : ℕ) : ℝ) := by
      have h1 : (S_big.card : ℝ) * (M : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (nthPrime (N + L) : ℝ) := by
        have hnat := hmarkov_nat.trans (Nat.mul_le_mul_left (L - 1) hNL_prime)
        exact_mod_cast hnat
      have hL1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L 1)
      have hlogNL_nn : 0 ≤ Real.log ((N + L : ℕ) : ℝ) :=
        (Real.log_pos (by norm_cast; omega)).le
      calc (S_big.card : ℝ) * (M : ℝ)
          ≤ (L : ℝ) * (nthPrime (N + L) : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_right hL1 (by positivity))
        _ ≤ (L : ℝ) * (6 * ((N + L : ℕ) : ℝ) * Real.log ((N + L : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpNL (by positivity)
        _ ≤ (L : ℝ) * (6 * (2 * ((N + 1 : ℕ) : ℝ)) * (2 * Real.log ((N + 2 : ℕ) : ℝ))) := by
            gcongr
        _ = 24 * (L : ℝ) * ((N + 1 : ℕ) : ℝ) * Real.log ((N + 2 : ℕ) : ℝ) := by ring
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) := by linarith
    calc (S_big.card : ℝ)
        ≤ (24 * (L : ℝ) * ((N + 1 : ℕ) : ℝ) * Real.log ((N + 2 : ℕ) : ℝ)) / (M : ℝ) := by
          rwa [le_div_iff₀ hM_pos_r]
      _ ≤ (24 * (L : ℝ) * ((N + 1 : ℕ) : ℝ) * Real.log ((N + 2 : ℕ) : ℝ)) /
            (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlog_pos) hM_ge
      _ = ((24 * (L : ℝ)) / Real.log ((N + 2 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
          rw [sq]; field_simp
      _ ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hlarge (by positivity)
  -- Bound `S_bdd.card ≤ 2 * Ck * M + 1`
  have hbdd_card : S_bdd.card ≤ 2 * Ck * M + 1 := by
    rcases S_bdd.eq_empty_or_nonempty with hempty | hne
    · simp [hempty]
    · let n₀ := S_bdd.min' hne
      have hn₀_mem : n₀ ∈ S_bdd := min'_mem S_bdd hne
      -- Show `S_bdd ⊆ Icc n₀ (n₀ + 2 * Ck * M)`
      have hsub_Icc : S_bdd ⊆ Icc n₀ (n₀ + 2 * Ck * M) := by
        intro n hn
        have hn₀_le : n₀ ≤ n := min'_le S_bdd n hn
        rw [mem_Icc]
        refine ⟨hn₀_le, ?_⟩
        -- Bound `|K * p_n - v| ≤ Ck * M` for any `m ∈ S_bdd`
        have hdiff_v : ∀ m ∈ S_bdd, (K * (nthPrime m : ℤ) - v).natAbs ≤ Ck * M := by
          intro m hm
          have hm1 := mem_filter.mp hm
          have hm_eq : primeLinearComb k m = v := (mem_filter.mp hm1.1).2
          have hident : K * (nthPrime m : ℤ) - v =
              -(∑ j : Fin L, k j * ((nthPrime (m + j.val) : ℤ) - (nthPrime m : ℤ))) := by
            rw [← hm_eq, primeLinearComb]
            dsimp [K]
            rw [sum_mul, ← neg_sub, ← sum_sub_distrib]
            refine congrArg Neg.neg (sum_congr rfl fun j _ ↦ ?_)
            ring
          rw [hident, Int.natAbs_neg]
          -- Triangle inequality on `Finset.sum` in `ℤ`
          have hsum_abs : ∀ (S : Finset (Fin L)) (f : Fin L → ℤ),
              (∑ j ∈ S, f j).natAbs ≤ ∑ j ∈ S, (f j).natAbs := by
            intro S f
            refine Finset.induction_on S (by simp) fun a s ha ih ↦ ?_
            rw [sum_insert ha, sum_insert ha]
            exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
          refine (hsum_abs univ _).trans ?_
          dsimp [Ck]
          rw [sum_mul]
          refine sum_le_sum fun j _ ↦ ?_
          rw [Int.natAbs_mul]
          apply Nat.mul_le_mul_left
          have hpm_le : nthPrime m ≤ nthPrime (m + j.val) :=
            hmono.monotone (Nat.le_add_right m j.val)
          have hpm_top : nthPrime (m + j.val) ≤ nthPrime (m + (L - 1)) :=
            hmono.monotone (by omega)
          have hsub_eq : ((nthPrime (m + j.val) : ℤ) - (nthPrime m : ℤ)).natAbs =
              nthPrime (m + j.val) - nthPrime m := by omega
          rw [hsub_eq]
          exact (Nat.sub_le_sub_right hpm_top _).trans hm1.2
        have hb1 := hdiff_v n hn
        have hb0 := hdiff_v n₀ hn₀_mem
        -- `K * (p_n - p_{n₀}) = (K * p_n - v) - (K * p_{n₀} - v)`
        have hK_diff : (K * ((nthPrime n : ℤ) - (nthPrime n₀ : ℤ))).natAbs ≤ 2 * Ck * M := by
          have heq : K * ((nthPrime n : ℤ) - (nthPrime n₀ : ℤ)) =
              (K * (nthPrime n : ℤ) - v) - (K * (nthPrime n₀ : ℤ) - v) := by ring
          rw [heq]
          calc ((K * (nthPrime n : ℤ) - v) - (K * (nthPrime n₀ : ℤ) - v)).natAbs
              ≤ (K * (nthPrime n : ℤ) - v).natAbs + (K * (nthPrime n₀ : ℤ) - v).natAbs :=
                Int.natAbs_sub_le _ _
            _ ≤ Ck * M + Ck * M := Nat.add_le_add hb1 hb0
            _ = 2 * Ck * M := by ring
        rw [Int.natAbs_mul] at hK_diff
        have hpn_ge : nthPrime n₀ ≤ nthPrime n := hmono.monotone hn₀_le
        have hpn_diff : nthPrime n - nthPrime n₀ ≤ 2 * Ck * M := by
          have h1 : ((nthPrime n : ℤ) - (nthPrime n₀ : ℤ)).natAbs = nthPrime n - nthPrime n₀ := by
            omega
          rw [h1] at hK_diff
          calc nthPrime n - nthPrime n₀ = 1 * (nthPrime n - nthPrime n₀) := (one_mul _).symm
            _ ≤ K.natAbs * (nthPrime n - nthPrime n₀) := Nat.mul_le_mul_right _ hK_abs
            _ ≤ 2 * Ck * M := hK_diff
        -- Strict monotonicity `StrictMono nthPrime` implies `n - n₀ ≤ nthPrime n - nthPrime n₀`
        have hn_diff : n - n₀ ≤ nthPrime n - nthPrime n₀ := by
          have hadd : nthPrime n₀ + (n - n₀) ≤ nthPrime (n₀ + (n - n₀)) := by
            set d := n - n₀
            induction d with
            | zero => simp
            | succ j ihj =>
              have hlt : nthPrime (n₀ + j) < nthPrime (n₀ + (j + 1)) :=
                hmono (Nat.lt_succ_self (n₀ + j))
              omega
          rw [Nat.add_sub_of_le hn₀_le] at hadd
          omega
        omega
      calc S_bdd.card ≤ (Icc n₀ (n₀ + 2 * Ck * M)).card := card_le_card hsub_Icc
        _ = 2 * Ck * M + 1 := by simp; omega
  have hbdd_real : (S_bdd.card : ℝ) ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) := by
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [← div_le_iff₀ hN1_pos]
    calc (S_bdd.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ ((2 * Ck * M + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          gcongr
      _ ≤ ((2 * Ck : ℝ) * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 + 1) + 1) / ((N + 1 : ℕ) : ℝ) := by
          have hnum_le_bdd : ((2 * Ck * M + 1 : ℕ) : ℝ) ≤
              (2 * Ck : ℝ) * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 + 1) + 1 := by
            have hcast_eq : ((2 * Ck * M + 1 : ℕ) : ℝ) = (2 * Ck : ℝ) * (M : ℝ) + 1 := by
              push_cast; rfl
            rw [hcast_eq]
            nlinarith [hM_le]
          exact div_le_div_of_nonneg_right hnum_le_bdd hN1_pos.le
      _ ≤ ε / 2 := hsmall
  have htotal_nat : S_all.card ≤ S_big.card + S_bdd.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  calc (S_all.card : ℝ) ≤ (S_big.card : ℝ) + (S_bdd.card : ℝ) := by exact_mod_cast htotal_nat
    _ ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) + (ε / 2) * ((N + 1 : ℕ) : ℝ) :=
        add_le_add hbig_card hbdd_real
    _ = ε * ((N + 1 : ℕ) : ℝ) := by ring

private lemma sieveBound_tendsto_zero (r B : ℕ) (hB_pos : 1 ≤ B) :
    let m : ℕ := r + 2
    let X_fn : ℕ → ℕ := fun N ↦ nthPrime N
    let M_fn : ℕ → ℕ := fun N ↦ B * (⌊Real.log ((N + 2 : ℕ) : ℝ)⌋₊ + 1)
    let H_fn : ℕ → ℕ := fun N ↦ m * M_fn N + 2
    let W_fn : ℕ → ℕ := fun N ↦ ⌊((X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ))))⌋₊
    Tendsto (fun N : ℕ ↦
      ((M_fn N : ℝ) ^ r) *
        ((W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 +
          (X_fn N : ℝ) *
            ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
              Real.log ((W_fn N : ℝ) + 1)) ^ m) /
        ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hB_gt0 : 0 < B := hB_pos
  have hB_pos_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  let m : ℕ := r + 2
  let X_fn : ℕ → ℕ := fun N ↦ nthPrime N
  let M_fn : ℕ → ℕ := fun N ↦ B * (⌊Real.log ((N + 2 : ℕ) : ℝ)⌋₊ + 1)
  let H_fn : ℕ → ℕ := fun N ↦ m * M_fn N + 2
  let W_fn : ℕ → ℕ := fun N ↦ ⌊((X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ))))⌋₊
  let sieveBound : ℕ → ℝ := fun N ↦
    ((M_fn N : ℝ) ^ r) *
      ((W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 +
        (X_fn N : ℝ) *
          ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
            Real.log ((W_fn N : ℝ) + 1)) ^ m) /
      ((N + 1 : ℕ) : ℝ)
  change Tendsto sieveBound atTop (𝓝 0)
  have hlog_inf : Tendsto (fun N : ℕ ↦ Real.log ((N + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hTermA : Tendsto (fun N : ℕ ↦
      (Real.log ((N + 2 : ℕ) : ℝ)) ^ r / ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    by_cases hr0 : r = 0
    · simp only [hr0, pow_zero]
      exact tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    · have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / (4 * (r : ℝ)))) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ ((1 : ℝ) / (4 * (r : ℝ)))) ^ r)
          atTop (𝓝 0) := by simpa [hr0] using h1.pow r
      refine (h2.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      dsimp
      have hx : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      rw [div_pow, ← Real.rpow_natCast (x := _ ^ _) r, ← Real.rpow_mul hx.le]
      congr 2; field_simp
  have hTermB : Tendsto (fun N : ℕ ↦
      (1 + Real.log (Real.log ((N + 2 : ℕ) : ℝ))) ^ m / Real.log ((N + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hm_ne0 : m ≠ 0 := by dsimp [m]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t ^ ((1 : ℝ) / (m : ℝ)) +
        Real.log t / t ^ ((1 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      rw [← add_zero (0 : ℝ)]
      exact (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))).add
        (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun t : ℝ ↦
        ((1 : ℝ) / t ^ ((1 : ℝ) / (m : ℝ)) + Real.log t / t ^ ((1 : ℝ) / (m : ℝ))) ^ m)
        atTop (𝓝 0) := by simpa [hm_ne0] using h1.pow m
    refine (h2.comp hlog_inf).congr' ?_
    filter_upwards [hlog_inf.eventually (eventually_gt_atTop 1)] with N hN
    dsimp
    have ht : 0 < Real.log ((N + 2 : ℕ) : ℝ) := zero_lt_one.trans hN
    rw [← add_div, div_pow, ← Real.rpow_natCast (x := _ ^ _) m, ← Real.rpow_mul ht.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  let C_A : ℝ := (2 * (B : ℝ)) ^ r * 4
  let C_B : ℝ := (2 * (B : ℝ)) ^ r * 6 *
    (16 * (m : ℝ) * (8 * (m : ℝ) ^ 2 / Real.log 2 *
      (2 + Real.log ((2 * (m : ℝ) * (B : ℝ) + 2))) + 2 * (m : ℝ) + 8)) ^ m
  have hsum_zero : Tendsto (fun N : ℕ ↦
      C_A * ((Real.log ((N + 2 : ℕ) : ℝ)) ^ r / ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) +
      C_B * ((1 + Real.log (Real.log ((N + 2 : ℕ) : ℝ))) ^ m /
        Real.log ((N + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (hTermA.const_mul C_A).add (hTermB.const_mul C_B)
  refine squeeze_zero' ?_ ?_ hsum_zero
  · filter_upwards with N
    dsimp [sieveBound]
    have hlogW : 0 ≤ Real.log ((W_fn N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (W_fn N)])
    positivity
  · have hX_le_rpow : ∀ᶠ N : ℕ in atTop, (X_fn N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      have hlog_sub : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 6 : ℝ) * ‖x ^ ((1 : ℝ) / 2)‖ :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num)
      filter_upwards [eventually_ge_atTop 4, eventually_nthPrime_le,
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually hlog_sub]
        with N hN4 hpN hsub
      dsimp [X_fn]
      change ‖Real.log ((N + 2 : ℕ) : ℝ)‖ ≤
        (1 / 6 : ℝ) * ‖((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)‖ at hsub
      have hx2 : (1 : ℝ) < ((N + 2 : ℕ) : ℝ) := by norm_cast; omega
      have hlog2_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := (Real.log_pos hx2).le
      have hrp_nn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      rw [Real.norm_of_nonneg hlog2_nn, Real.norm_of_nonneg hrp_nn] at hsub
      have hlogN : Real.log (N : ℝ) ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      calc (nthPrime N : ℝ)
          ≤ 6 * (N : ℝ) * Real.log (N : ℝ) := hpN
        _ ≤ ((N + 2 : ℕ) : ℝ) * (6 * Real.log ((N + 2 : ℕ) : ℝ)) := by
            have hN_le : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
            have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
              Real.log_nonneg (by norm_cast; omega)
            calc 6 * (N : ℝ) * Real.log (N : ℝ)
                = (N : ℝ) * (6 * Real.log (N : ℝ)) := by ring
              _ ≤ ((N + 2 : ℕ) : ℝ) * (6 * Real.log ((N + 2 : ℕ) : ℝ)) :=
                  mul_le_mul hN_le (by linarith) (by positivity) (by positivity)
        _ ≤ ((N + 2 : ℕ) : ℝ) ^ (1 : ℝ) * ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    filter_upwards [eventually_ge_atTop 10, eventually_nthPrime_le, hX_le_rpow,
      hlog_inf.eventually (eventually_ge_atTop 3)] with N hN10 hpN hXrpow hlog3
    set L_N : ℝ := Real.log ((N + 2 : ℕ) : ℝ)
    have hLN_pos : 0 < L_N := by linarith
    have hLLN_pos : 0 < Real.log L_N := Real.log_pos (by linarith)
    have hM_le : (M_fn N : ℝ) ≤ 2 * (B : ℝ) * L_N := by
      have hM_cast : (M_fn N : ℝ) = (B : ℝ) * ((⌊L_N⌋₊ : ℝ) + 1) := by
        change ((B * (⌊L_N⌋₊ + 1) : ℕ) : ℝ) = _
        rw [Nat.cast_mul, Nat.cast_add_one]
      rw [hM_cast]
      have hf : (⌊L_N⌋₊ : ℝ) ≤ L_N := Nat.floor_le hLN_pos.le
      nlinarith [hlog3]
    have hMr_le : (M_fn N : ℝ) ^ r ≤ (2 * (B : ℝ)) ^ r * L_N ^ r := by
      calc (M_fn N : ℝ) ^ r ≤ (2 * (B : ℝ) * L_N) ^ r :=
            pow_le_pow_left₀ (by positivity) hM_le r
        _ = (2 * (B : ℝ)) ^ r * L_N ^ r := mul_pow _ _ _
    have hX_ge : N + 2 ≤ X_fn N := Nat.add_two_le_nth_prime N
    have hX_ge1 : (1 : ℝ) ≤ (X_fn N : ℝ) := by
      have : 1 ≤ X_fn N := by omega
      exact_mod_cast this
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    have hW_le_rpow : (W_fn N : ℝ) ≤ (X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ))) :=
      Nat.floor_le (by positivity)
    have hW_err : (W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 ≤
        2 * (X_fn N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (W_fn N : ℝ) ≤ (X_fn N : ℝ) ^ ((1 : ℝ) / 2) := by
        refine hW_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_)
        have : (2 : ℝ) ≤ 8 * (m : ℝ) := by dsimp [m]; push_cast; linarith
        exact one_div_le_one_div_of_le zero_lt_two this
      have h2 : (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 ≤ (X_fn N : ℝ) ^ ((1 : ℝ) / 2) := by
        push_cast
        rw [← pow_mul]
        calc (W_fn N : ℝ) ^ (m * 4)
            ≤ ((X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ)))) ^ (m * 4) :=
              pow_le_pow_left₀ (by positivity) hW_le_rpow _
          _ = (X_fn N : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; field_simp; ring
      linarith
    have hlogW_ge : L_N / (8 * (m : ℝ)) ≤ Real.log ((W_fn N : ℝ) + 1) := by
      have hlt : (X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ))) < (W_fn N : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      calc L_N / (8 * (m : ℝ))
          = ((1 : ℝ) / (8 * (m : ℝ))) * L_N := by ring
        _ ≤ ((1 : ℝ) / (8 * (m : ℝ))) * Real.log (X_fn N : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr hX_ge))
              (by positivity)
        _ = Real.log ((X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ)))) :=
            (Real.log_rpow (by positivity) _).symm
        _ ≤ Real.log ((W_fn N : ℝ) + 1) := Real.log_le_log (by positivity) hlt.le
    have hH_le : (H_fn N : ℝ) ≤ (2 * (m : ℝ) * (B : ℝ) + 2) * L_N := by
      dsimp [H_fn]; push_cast
      nlinarith [hM_le, hlog3]
    have hH_pos : (0 : ℝ) < (H_fn N : ℝ) := by dsimp [H_fn]; positivity
    have hlogH_le : Real.log (H_fn N : ℝ) ≤
        Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N := by
      calc Real.log (H_fn N : ℝ)
          ≤ Real.log ((2 * (m : ℝ) * (B : ℝ) + 2) * L_N) := Real.log_le_log hH_pos hH_le
        _ = Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N :=
            Real.log_mul (by positivity) hLN_pos.ne'
    have hceil_le : (⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊ : ℝ) ≤
        Real.log (H_fn N : ℝ) / Real.log 2 + 1 := by
      have hnn : 0 ≤ Real.log (H_fn N : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by dsimp [H_fn]; norm_cast; omega))
          (Real.log_pos one_lt_two).le
      exact (Nat.ceil_lt_add_one hnn).le
    set K_const : ℝ := 8 * (m : ℝ) ^ 2 / Real.log 2 *
        (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2)) + 2 * (m : ℝ) + 8
    have hnum_le : (2 : ℝ) * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ) ≤
        K_const * (1 + Real.log L_N) := by
      push_cast
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hdiv_le : Real.log (H_fn N : ℝ) / Real.log 2 + 1 ≤
          (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N) / Real.log 2 := by
        have h1eq : Real.log (H_fn N : ℝ) / Real.log 2 + 1 =
            (Real.log (H_fn N : ℝ) + Real.log 2) / Real.log 2 := by
          rw [add_div, div_self hlog2_pos.ne']
        rw [h1eq]
        have : Real.log (H_fn N : ℝ) + Real.log 2 ≤
            2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N := by
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          linarith
        exact div_le_div_of_nonneg_right this hlog2_pos.le
      have hC_nn : 0 ≤ Real.log (2 * (m : ℝ) * (B : ℝ) + 2) :=
        Real.log_nonneg (by
          have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
          nlinarith)
      have h1 : 4 * (m : ℝ) ^ 2 * (⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊ : ℝ) ≤
          (4 * (m : ℝ) ^ 2 / Real.log 2) *
            (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N) := by
        have hm2_nn : 0 ≤ 4 * (m : ℝ) ^ 2 := by positivity
        calc 4 * (m : ℝ) ^ 2 * (⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊ : ℝ)
            ≤ 4 * (m : ℝ) ^ 2 * ((2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N) / Real.log 2) :=
              mul_le_mul_of_nonneg_left (hceil_le.trans hdiv_le) hm2_nn
          _ = (4 * (m : ℝ) ^ 2 / Real.log 2) *
                (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N) := by ring
      have h2 : (4 * (m : ℝ) ^ 2 / Real.log 2) *
            (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N) ≤
          (8 * (m : ℝ) ^ 2 / Real.log 2 * (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2))) *
            (1 + Real.log L_N) := by
        have hfac : 0 ≤ 4 * (m : ℝ) ^ 2 / Real.log 2 := by positivity
        have ha : 2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N ≤
            2 * (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2)) * (1 + Real.log L_N) := by
          nlinarith
        calc (4 * (m : ℝ) ^ 2 / Real.log 2) *
              (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2) + Real.log L_N)
            ≤ (4 * (m : ℝ) ^ 2 / Real.log 2) *
                (2 * (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2)) * (1 + Real.log L_N)) :=
              mul_le_mul_of_nonneg_left ha hfac
          _ = (8 * (m : ℝ) ^ 2 / Real.log 2 * (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2))) *
                (1 + Real.log L_N) := by ring
      dsimp [K_const]
      nlinarith [h1.trans h2]
    dsimp [sieveBound]
    rw [mul_add, add_div]
    refine add_le_add ?_ ?_
    · have hX_half : (X_fn N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        calc (X_fn N : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hXrpow (by norm_num)
          _ = ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
      have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hN1_inv : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * ((N + 2 : ℕ) : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hpow_id : ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((N + 2 : ℕ) : ℝ)⁻¹ =
          1 / ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        have hx : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx,
          show (3 : ℝ) / 4 + -1 = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hx.le, inv_eq_one_div]
      calc (M_fn N : ℝ) ^ r * ((W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4) / ((N + 1 : ℕ) : ℝ)
          ≤ ((2 * (B : ℝ)) ^ r * L_N ^ r) * (2 * ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              (2 * ((N + 2 : ℕ) : ℝ)⁻¹) := by
            rw [div_eq_mul_inv]
            have hp1 : (M_fn N : ℝ) ^ r * ((W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4) ≤
                ((2 * (B : ℝ)) ^ r * L_N ^ r) * (2 * ((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) :=
              mul_le_mul hMr_le (hW_err.trans (by linarith)) (by positivity) (by positivity)
            exact mul_le_mul hp1 hN1_inv (by positivity) (by positivity)
        _ = C_A * (L_N ^ r * (((N + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((N + 2 : ℕ) : ℝ)⁻¹)) := by
            dsimp [C_A]; ring
        _ = C_A * (L_N ^ r / ((N + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [hpow_id, mul_one_div]
    · have hX_div : (X_fn N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 6 * L_N := by
        rw [div_le_iff₀ (by positivity)]
        have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlogN_le : Real.log (N : ℝ) ≤ L_N :=
          Real.log_le_log (by positivity) (by push_cast; linarith)
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by norm_cast; omega)
        calc (X_fn N : ℝ) ≤ 6 * (N : ℝ) * Real.log (N : ℝ) := hpN
          _ ≤ 6 * ((N + 1 : ℕ) : ℝ) * L_N := by
              have h6 : 6 * (N : ℝ) ≤ 6 * ((N + 1 : ℕ) : ℝ) := by linarith
              exact mul_le_mul h6 hlogN_le hlogN_nn (by positivity)
          _ = 6 * L_N * ((N + 1 : ℕ) : ℝ) := by ring
      have hK_const_pos : 0 < K_const := by
        dsimp [K_const]
        have hC_nn : 0 ≤ Real.log (2 * (m : ℝ) * (B : ℝ) + 2) :=
          Real.log_nonneg (by
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
            nlinarith)
        have h1 : 0 ≤ 8 * (m : ℝ) ^ 2 / Real.log 2 *
            (2 + Real.log (2 * (m : ℝ) * (B : ℝ) + 2)) := by positivity
        linarith
      have hlogW_pos : 0 < Real.log ((W_fn N : ℝ) + 1) :=
        (div_pos hLN_pos (by positivity)).trans_le hlogW_ge
      have hquot_le :
          ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
            Real.log ((W_fn N : ℝ) + 1)) ^ m ≤
          ((16 * (m : ℝ) * K_const) ^ m) * ((1 + Real.log L_N) ^ m / L_N ^ m) := by
        have h1 : (2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
            Real.log ((W_fn N : ℝ) + 1) ≤
            (8 * (m : ℝ) * K_const) * ((1 + Real.log L_N) / L_N) := by
          calc _ ≤ (K_const * (1 + Real.log L_N)) / (L_N / (8 * (m : ℝ))) :=
                div_le_div₀ (by positivity) hnum_le (div_pos hLN_pos (by positivity)) hlogW_ge
            _ = (8 * (m : ℝ) * K_const) * ((1 + Real.log L_N) / L_N) := by field_simp
        have h8_le_16 : 8 * (m : ℝ) * K_const ≤ 16 * (m : ℝ) * K_const := by
          have : 0 ≤ (m : ℝ) * K_const := by positivity
          linarith
        calc _ ≤ ((16 * (m : ℝ) * K_const) * ((1 + Real.log L_N) / L_N)) ^ m :=
              pow_le_pow_left₀ (by positivity)
                (h1.trans (mul_le_mul_of_nonneg_right h8_le_16 (by positivity))) m
          _ = ((16 * (m : ℝ) * K_const) ^ m) * ((1 + Real.log L_N) ^ m / L_N ^ m) := by
              rw [mul_pow, div_pow]
      have hLm_eq : L_N ^ r * L_N / L_N ^ m = 1 / L_N := by
        dsimp [m]
        rw [pow_add, pow_two]
        field_simp
      calc (M_fn N : ℝ) ^ r *
            ((X_fn N : ℝ) *
              ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
                Real.log ((W_fn N : ℝ) + 1)) ^ m) / ((N + 1 : ℕ) : ℝ)
          = (M_fn N : ℝ) ^ r * ((X_fn N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
              ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
                Real.log ((W_fn N : ℝ) + 1)) ^ m := by ring
        _ ≤ ((2 * (B : ℝ)) ^ r * L_N ^ r) * (6 * L_N) *
              (((16 * (m : ℝ) * K_const) ^ m) * ((1 + Real.log L_N) ^ m / L_N ^ m)) := by
            have hp1 : (M_fn N : ℝ) ^ r * ((X_fn N : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤
                ((2 * (B : ℝ)) ^ r * L_N ^ r) * (6 * L_N) :=
              mul_le_mul hMr_le hX_div (by positivity) (by positivity)
            exact mul_le_mul hp1 hquot_le (by positivity) (by positivity)
        _ = C_B * ((L_N ^ r * L_N / L_N ^ m) * (1 + Real.log L_N) ^ m) := by
            dsimp [C_B, K_const]; ring
        _ = C_B * ((1 + Real.log L_N) ^ m / L_N) := by
            rw [hLm_eq, one_div_mul_eq_div]

/-- Case 2 (`∑ k_j = 0` and `k ≠ 0`): summation by parts expresses `primeLinearComb k n` as a
nonzero combination `∑_{j=0}^r c_j g_{n+j}` (`c_r ≠ 0`) of consecutive prime gaps, and
`card_prime_tuple_le` bounds every fiber by `o(N)` uniformly in `v : ℤ`. -/
lemma fiber_primeLinearComb_case_sum_zero {L : ℕ} (k : Fin L → ℤ) (hk : k ≠ 0)
    (hK : (∑ j : Fin L, k j) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℤ,
      (((range (N + 1)).filter (fun n ↦ primeLinearComb k n = v)).card : ℝ) ≤
        ε * ((N + 1 : ℕ) : ℝ) := by
  let kNat : ℕ → ℤ := fun i ↦ if h : i < L then k ⟨i, h⟩ else 0
  let c : ℕ → ℤ := fun j ↦ ∑ i ∈ Ico (j + 1) L, kNat i
  have hkNat_sum : (∑ i ∈ range L, kNat i) = 0 := by
    have hbij : (∑ i ∈ range L, kNat i) = ∑ j : Fin L, k j := by
      refine (Fin.sum_univ_eq_sum_range kNat L).symm.trans ?_
      refine Fintype.sum_congr _ _ fun j ↦ ?_
      simp [kNat, j.isLt]
    rw [hbij, hK]
  -- Show `{ j ∈ range L | c j ≠ 0 }` is nonempty
  let suppC := (range L).filter (fun j ↦ c j ≠ 0)
  have hsupp_ne : suppC.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hc_zero : ∀ j < L, c j = 0 := by
      intro j hj
      by_contra hne
      have : j ∈ suppC := mem_filter.mpr ⟨mem_range.mpr hj, hne⟩
      rw [hempty] at this
      exact notMem_empty j this
    apply hk
    ext ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0
      -- `k ⟨0, hi⟩ = (∑_{m < L} kNat m) - c 0 = 0 - 0 = 0`
      have h0 : (∑ m ∈ range L, kNat m) = kNat 0 + c 0 := by
        dsimp [c]
        have hIco : range L = insert 0 (Ico 1 L) := by
          ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
        rw [hIco, sum_insert (by simp)]
      rw [hkNat_sum, hc_zero 0 hi, add_zero] at h0
      simpa [kNat, hi] using h0.symm
    · -- For `i ≥ 1`, `c (i - 1) = kNat i + c i`, so `kNat i = 0`
      have hstep : c (i - 1) = kNat i + c i := by
        dsimp [c]
        have h1 : i - 1 + 1 = i := by omega
        rw [h1]
        have hIco : Ico i L = insert i (Ico (i + 1) L) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, sum_insert (by simp)]
      rw [hc_zero (i - 1) (by omega), hc_zero i hi, add_zero] at hstep
      simpa [kNat, hi] using hstep.symm
  set r : ℕ := suppC.max' hsupp_ne
  have hr_mem : r ∈ suppC := max'_mem suppC hsupp_ne
  have hr_lt_L : r < L := mem_range.mp (mem_filter.mp hr_mem).1
  have hcr_ne : c r ≠ 0 := (mem_filter.mp hr_mem).2
  have hc_after : ∀ j ∈ range L, r < j → c j = 0 := by
    intro j hj hgt
    by_contra hne
    have hmem : j ∈ suppC := mem_filter.mpr ⟨hj, hne⟩
    have := le_max' suppC j hmem
    omega
  clear_value r
  clear suppC hsupp_ne hr_mem
  -- Express `primeLinearComb k n = ∑ j ∈ range (r + 1), c j * ((nthPrime (n + j + 1) : ℤ) - (nthPrime (n + j) : ℤ))`
  let gap : ℕ → ℕ := fun m ↦ nthPrime (m + 1) - nthPrime m
  have hmono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hgap_pos : ∀ m, 1 ≤ gap m := fun m ↦ by
    dsimp [gap]; have := hmono (Nat.lt_add_one m); omega
  have hcomb_eq : ∀ n : ℕ,
      primeLinearComb k n = ∑ j ∈ range (r + 1), c j * (gap (n + j) : ℤ) := by
    intro n
    have h1 : primeLinearComb k n =
        ∑ i ∈ range L, kNat i * ((nthPrime (n + i) : ℤ) - (nthPrime n : ℤ)) := by
      have hsum0 : (∑ i ∈ range L, kNat i * (nthPrime n : ℤ)) = 0 := by
        rw [← sum_mul, hkNat_sum, zero_mul]
      calc primeLinearComb k n
          = ∑ i ∈ range L, kNat i * (nthPrime (n + i) : ℤ) := by
            rw [primeLinearComb, ← Fin.sum_univ_eq_sum_range (fun i ↦ kNat i * (nthPrime (n + i) : ℤ)) L]
            refine Fintype.sum_congr _ _ fun j ↦ ?_
            simp [kNat, j.isLt]
        _ = (∑ i ∈ range L, kNat i * (nthPrime (n + i) : ℤ)) -
              (∑ i ∈ range L, kNat i * (nthPrime n : ℤ)) := by rw [hsum0, sub_zero]
        _ = ∑ i ∈ range L, kNat i * ((nthPrime (n + i) : ℤ) - (nthPrime n : ℤ)) := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    have hab := sum_mul_sub_eq_sum_tail_mul_diff L kNat (fun i ↦ (nthPrime (n + i) : ℤ))
    simp only [Nat.add_zero] at hab
    rw [hab]
    have hsub_r : range (r + 1) ⊆ range L := fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega)
    rw [← sum_subset hsub_r]
    · refine sum_congr rfl fun j _ ↦ ?_
      have hle : nthPrime (n + j) ≤ nthPrime (n + j + 1) := hmono.monotone (by omega)
      have hcast : (nthPrime (n + (j + 1)) : ℤ) - (nthPrime (n + j) : ℤ) = (gap (n + j) : ℤ) := by
        dsimp [gap]
        rw [show n + (j + 1) = n + j + 1 by omega, ← Nat.cast_sub hle]
      rw [hcast]
    · intro j hj hnot
      rw [mem_range] at hnot
      change c j * _ = 0
      rw [hc_after j hj (by omega), zero_mul]
  -- Choose `B : ℕ` large so `48 * (r + 1) / B ≤ ε / 2`
  set B : ℕ := ⌈(96 * ((r + 1 : ℕ) : ℝ)) / ε⌉₊ + 1
  have hB_pos : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hB_bound : (48 * ((r + 1 : ℕ) : ℝ)) / (B : ℝ) ≤ ε / 2 := by
    have hB_gt : (96 * ((r + 1 : ℕ) : ℝ)) / ε < (B : ℝ) := by
      have hB_cast : (B : ℝ) = (⌈(96 * ((r + 1 : ℕ) : ℝ)) / ε⌉₊ : ℝ) + 1 :=
        Nat.cast_add_one _
      rw [hB_cast]
      linarith [Nat.le_ceil ((96 * ((r + 1 : ℕ) : ℝ)) / ε)]
    have hB_pos_r : (0 : ℝ) < (B : ℝ) := by positivity
    rw [div_le_iff₀ hB_pos_r]
    have h1 : 96 * ((r + 1 : ℕ) : ℝ) < ε * (B : ℝ) := (div_lt_iff₀' hε).mp hB_gt
    linarith
  clear_value B
  have hB_gt0 : 0 < B := hB_pos
  have hB_pos_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  -- Set `m := r + 2 ≥ 2` for the `(r + 2)`-tuple sieve
  let m : ℕ := r + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  -- Asymptotic bound on the sieve contribution as `N → ∞`
  let X_fn : ℕ → ℕ := fun N ↦ nthPrime N
  let M_fn : ℕ → ℕ := fun N ↦ B * (⌊Real.log ((N + 2 : ℕ) : ℝ)⌋₊ + 1)
  let H_fn : ℕ → ℕ := fun N ↦ m * M_fn N + 2
  let W_fn : ℕ → ℕ := fun N ↦ ⌊((X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ))))⌋₊
  let sieveBound : ℕ → ℝ := fun N ↦
    ((M_fn N : ℝ) ^ r) *
      ((W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 +
        (X_fn N : ℝ) *
          ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
            Real.log ((W_fn N : ℝ) + 1)) ^ m) /
      ((N + 1 : ℕ) : ℝ)
  have hsieve_tendsto : Tendsto sieveBound atTop (𝓝 0) :=
    sieveBound_tendsto_zero r B hB_pos
  -- Now combine large-gap Markov bound and `sieveBound N ≤ ε / 2`!
  have hp_shift : ∀ᶠ N : ℕ in atTop,
      (nthPrime (N + (r + 1)) : ℝ) ≤
        6 * ((N + (r + 1) : ℕ) : ℝ) * Real.log ((N + (r + 1) : ℕ) : ℝ) :=
    (tendsto_add_atTop_nat (r + 1)).eventually eventually_nthPrime_le
  have hW_ge2 : ∀ᶠ N : ℕ in atTop, 2 ≤ W_fn N := by
    have h1 : Tendsto (fun N : ℕ ↦ (X_fn N : ℝ) ^ ((1 : ℝ) / (8 * (m : ℝ)))) atTop atTop := by
      refine (tendsto_rpow_atTop (by dsimp [m]; positivity)).comp ?_
      exact tendsto_atTop_mono (fun N ↦ Nat.cast_le.mpr (Nat.add_two_le_nth_prime N))
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    filter_upwards [h1.eventually (eventually_ge_atTop 2)] with N hN
    exact Nat.le_floor hN
  filter_upwards [eventually_ge_atTop (r + 6), hp_shift, hW_ge2,
    hsieve_tendsto.eventually (ge_mem_nhds (half_pos hε))] with N hNr hpNr hW2 hsieve v
  let M := M_fn N
  have hM_pos : 0 < M := by dsimp [M, M_fn]; positivity
  let S_all := (range (N + 1)).filter (fun n ↦ primeLinearComb k n = v)
  let S_big := (range (N + 1)).filter (fun n ↦ ∃ j : Fin (r + 1), M < gap (n + j.val))
  let S_bdd := S_all.filter (fun n ↦ ∀ j : Fin (r + 1), gap (n + j.val) ≤ M)
  have hsub : S_all ⊆ S_big ∪ S_bdd := by
    intro n hn
    by_cases hok : ∀ j : Fin (r + 1), gap (n + j.val) ≤ M
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, hok⟩)
    · have hex : ∃ j : Fin (r + 1), M < gap (n + j.val) := by
        by_contra hno
        exact hok fun j ↦ not_lt.mp fun hlt ↦ hno ⟨j, hlt⟩
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1, hex⟩)
  -- 1) Large-gap bound `S_big.card ≤ (ε / 2) * (N + 1)`
  have hbig_card : (S_big.card : ℝ) ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) := by
    have hmarkov_nat : S_big.card * M ≤ (r + 1) * nthPrime (N + (r + 1)) := by
      calc S_big.card * M
          = ∑ _n ∈ S_big, M := by simp
        _ ≤ ∑ n ∈ S_big, (nthPrime (n + (r + 1)) - nthPrime n) := by
            refine sum_le_sum fun n hn ↦ ?_
            obtain ⟨j, hjM⟩ := (mem_filter.mp hn).2
            have hj : j.val < r + 1 := j.isLt
            have h1 : nthPrime n ≤ nthPrime (n + j.val) := hmono.monotone (Nat.le_add_right n j.val)
            have h2 : nthPrime (n + j.val + 1) ≤ nthPrime (n + (r + 1)) :=
              hmono.monotone (by omega)
            dsimp [gap] at hjM
            omega
        _ ≤ ∑ n ∈ range (N + 1), (nthPrime (n + (r + 1)) - nthPrime n) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
        _ ≤ (r + 1) * nthPrime (N + (r + 1)) := sum_nthPrime_shift_sub_le N (r + 1)
    have hM_ge : (B : ℝ) * Real.log ((N + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
      have hMc : (M : ℝ) = (B : ℝ) * ((⌊Real.log ((N + 2 : ℕ) : ℝ)⌋₊ : ℝ) + 1) := by
        change ((B * (⌊Real.log ((N + 2 : ℕ) : ℝ)⌋₊ + 1) : ℕ) : ℝ) = _
        rw [Nat.cast_mul, Nat.cast_add_one]
      rw [hMc]
      have := Nat.lt_floor_add_one (Real.log ((N + 2 : ℕ) : ℝ))
      nlinarith
    have hNr_le_2N : ((N + (r + 1) : ℕ) : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N + (r + 1) ≤ 2 * (N + 1) by omega)
    have hNr_le_sq : ((N + (r + 1) : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2 := by
      have : N + (r + 1) ≤ (N + 2) * (N + 2) := by nlinarith
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr this)
    have hlogNr_le : Real.log ((N + (r + 1) : ℕ) : ℝ) ≤ 2 * Real.log ((N + 2 : ℕ) : ℝ) := by
      calc Real.log ((N + (r + 1) : ℕ) : ℝ)
          ≤ Real.log (((N + 2 : ℕ) : ℝ) ^ 2) := Real.log_le_log (by positivity) hNr_le_sq
        _ = 2 * Real.log ((N + 2 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog2_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
    have hlogNr_nn : 0 ≤ Real.log ((N + (r + 1) : ℕ) : ℝ) :=
      (Real.log_pos (by norm_cast; omega)).le
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by positivity
    calc (S_big.card : ℝ)
        ≤ (((r + 1 : ℕ) : ℝ) * (nthPrime (N + (r + 1)) : ℝ)) / (M : ℝ) := by
          rw [le_div_iff₀ hM_pos_r]; exact_mod_cast hmarkov_nat
      _ ≤ (((r + 1 : ℕ) : ℝ) * (6 * (2 * ((N + 1 : ℕ) : ℝ)) *
            (2 * Real.log ((N + 2 : ℕ) : ℝ)))) / ((B : ℝ) * Real.log ((N + 2 : ℕ) : ℝ)) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hB_pos_real hlog2_pos) hM_ge
          refine mul_le_mul_of_nonneg_left (hpNr.trans ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hNr_le_2N (by norm_num))
            hlogNr_le hlogNr_nn (by positivity)
      _ ≤ ((48 * ((r + 1 : ℕ) : ℝ)) / (B : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
          have : (((r + 1 : ℕ) : ℝ) * (6 * (2 * ((N + 1 : ℕ) : ℝ)) *
              (2 * Real.log ((N + 2 : ℕ) : ℝ)))) / ((B : ℝ) * Real.log ((N + 2 : ℕ) : ℝ)) =
            ((24 * ((r + 1 : ℕ) : ℝ)) / (B : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
            field_simp [hB_pos_real.ne', hlog2_pos.ne']; ring
          rw [this]
          have h24_le : (24 * ((r + 1 : ℕ) : ℝ)) / (B : ℝ) ≤
              (48 * ((r + 1 : ℕ) : ℝ)) / (B : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (r + 1)])
              hB_pos_real.le
          exact mul_le_mul_of_nonneg_right h24_le (by positivity)
      _ ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hB_bound (by positivity)
  -- 2) Sieve bound on `S_bdd.card` by fiberwise grouping over `d : Fin r → Icc 1 M`
  have hbdd_card : (S_bdd.card : ℝ) ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) := by
    let D_set := Fintype.piFinset fun _ : Fin r ↦ Icc 1 M
    let projD : ℕ → (Fin r → ℕ) := fun n j ↦ gap (n + j.val)
    have hmaps : ∀ n ∈ S_bdd, projD n ∈ D_set := by
      intro n hn
      rw [Fintype.mem_piFinset]
      intro j
      exact mem_Icc.mpr ⟨hgap_pos _,
        (mem_filter.mp hn).2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩⟩
    have hfiber_le : ∀ d ∈ D_set,
        ((S_bdd.filter (fun n ↦ projD n = d)).card : ℝ) ≤
          (W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 +
            (X_fn N : ℝ) *
              ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
                Real.log ((W_fn N : ℝ) + 1)) ^ m := by
      intro d hd
      let F_d := S_bdd.filter (fun n ↦ projD n = d)
      rcases F_d.eq_empty_or_nonempty with hFe | ⟨n₀, hn₀⟩
      · change (F_d.card : ℝ) ≤ _
        rw [hFe, card_empty, Nat.cast_zero]
        have : 0 ≤ Real.log ((W_fn N : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (W_fn N)])
        positivity
      · -- All `n ∈ F_d` share the exact same `r`-th gap `d_r := gap (n₀ + r)`!
        let d_r : ℕ := gap (n₀ + r)
        have hgap_r_eq : ∀ n ∈ F_d, gap (n + r) = d_r := by
          intro n hn
          have hn1 := mem_filter.mp hn
          have hn₀1 := mem_filter.mp hn₀
          have hfn : primeLinearComb k n = v := (mem_filter.mp (mem_filter.mp hn1.1).1).2
          have hfn₀ : primeLinearComb k n₀ = v := (mem_filter.mp (mem_filter.mp hn₀1.1).1).2
          rw [hcomb_eq n, sum_range_succ] at hfn
          rw [hcomb_eq n₀, sum_range_succ] at hfn₀
          have hprev_eq : (∑ j ∈ range r, c j * (gap (n + j) : ℤ)) =
              (∑ j ∈ range r, c j * (gap (n₀ + j) : ℤ)) := by
            rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
            refine Fintype.sum_congr _ _ fun j ↦ ?_
            have h1 := congrFun hn1.2 j
            have h2 := congrFun hn₀1.2 j
            dsimp [projD] at h1 h2
            rw [h1, h2]
          have hcr_eq : c r * (gap (n + r) : ℤ) = c r * (gap (n₀ + r) : ℤ) := by linarith
          have hcast_eq : (gap (n + r) : ℤ) = (gap (n₀ + r) : ℤ) :=
            mul_left_cancel₀ hcr_ne hcr_eq
          exact Int.ofNat.inj hcast_eq
        -- Construct the strictly increasing shift tuple `h : Fin m → ℕ`
        let dFull : ℕ → ℕ := fun j ↦
          if hj : j < r then d ⟨j, hj⟩ else if j = r then d_r else 1
        have hdFull_pos : ∀ j ≤ r, 1 ≤ dFull j := by
          intro j hj
          dsimp [dFull]
          split_ifs with hlt heq
          · rw [Fintype.mem_piFinset] at hd
            exact (mem_Icc.mp (hd ⟨j, hlt⟩)).1
          · exact hgap_pos (n₀ + r)
          · omega
        have hdFull_le : ∀ j ≤ r, dFull j ≤ M := by
          intro j hj
          dsimp [dFull]
          split_ifs with hlt heq
          · rw [Fintype.mem_piFinset] at hd
            exact (mem_Icc.mp (hd ⟨j, hlt⟩)).2
          · exact (mem_filter.mp (mem_filter.mp hn₀).1).2 ⟨r, Nat.lt_add_one r⟩
          · omega
        let h_shift : Fin m → ℕ := fun i ↦ ∑ j ∈ range i.val, dFull j
        have hh_mono : StrictMono h_shift := by
          intro i₁ i₂ hlt
          dsimp [h_shift]
          have hsub_rg : range i₁.val ⊆ range i₂.val := range_mono hlt.le
          rw [← sum_sdiff hsub_rg]
          have hmem : i₁.val ∈ range i₂.val \ range i₁.val :=
            mem_sdiff.mpr ⟨mem_range.mpr hlt, by simp⟩
          have hi₁_le : i₁.val ≤ r := by have := i₂.isLt; dsimp [m] at this; omega
          have hpos_i₁ : 1 ≤ dFull i₁.val := hdFull_pos i₁.val hi₁_le
          have hsum_pos : 1 ≤ ∑ j ∈ range i₂.val \ range i₁.val, dFull j :=
            hpos_i₁.trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
          omega
        have hh_le_H : ∀ i : Fin m, h_shift i ≤ H_fn N := by
          intro i
          dsimp [h_shift, H_fn]
          have hi_le : i.val ≤ r + 1 := by have := i.isLt; dsimp [m] at this; omega
          calc (∑ j ∈ range i.val, dFull j)
              ≤ ∑ _j ∈ range i.val, M := by
                refine sum_le_sum fun j hj ↦ ?_
                rw [mem_range] at hj
                exact hdFull_le j (by omega)
            _ = i.val * M := by simp
            _ ≤ m * M + 2 := by
                have : i.val ≤ m := by dsimp [m]; omega
                nlinarith
        -- Map `n ∈ F_d` injectively via `nthPrime` into `(Icc 1 (X_fn N)).filter (∀ i, (p + h_shift i).Prime)`
        have hF_le_sieve : F_d.card ≤
            ((Icc 1 (X_fn N)).filter (fun p ↦ ∀ i : Fin m, (p + h_shift i).Prime)).card := by
          have hinj : ∀ a ∈ F_d, ∀ b ∈ F_d, nthPrime a = nthPrime b → a = b :=
            fun a _ b _ hab ↦ hmono.injective hab
          rw [← card_image_of_injOn hinj]
          refine card_le_card fun p hp ↦ ?_
          rcases mem_image.mp hp with ⟨n, hn, rfl⟩
          have hn_bdd := (mem_filter.mp hn).1
          have hn_N : n ≤ N := by
            have := mem_range.mp (mem_filter.mp (mem_filter.mp hn_bdd).1).1
            omega
          rw [mem_filter, mem_Icc]
          refine ⟨⟨(Nat.prime_nth_prime n).one_le, hmono.monotone hn_N⟩, fun i ↦ ?_⟩
          -- Prove `nthPrime n + h_shift i = nthPrime (n + i.val)` by induction on `i.val`
          suffices heq_p : nthPrime n + h_shift i = nthPrime (n + i.val) by
            rw [heq_p]; exact Nat.prime_nth_prime (n + i.val)
          dsimp [h_shift]
          have hi_le : i.val ≤ r + 1 := by have := i.isLt; dsimp [m] at this; omega
          set k_idx := i.val
          clear_value k_idx
          induction k_idx with
          | zero => simp
          | succ u ihu =>
            rw [sum_range_succ, ← add_assoc, ihu (by omega)]
            have hd_eq : dFull u = gap (n + u) := by
              dsimp [dFull]
              split_ifs with hlt heq
              · have hproj := congrFun (mem_filter.mp hn).2 ⟨u, hlt⟩
                exact hproj.symm
              · subst heq
                exact (hgap_r_eq n hn).symm
              · omega
            rw [hd_eq]
            dsimp [gap]
            have hle_p : nthPrime (n + u) ≤ nthPrime (n + u + 1) :=
              hmono.monotone (Nat.le_succ _)
            rw [show n + (u + 1) = n + u + 1 by omega]
            omega
        have hH2 : 2 ≤ H_fn N := by dsimp [H_fn]; omega
        exact (Nat.cast_le.mpr hF_le_sieve).trans
          (card_prime_tuple_le hm1 h_shift hh_mono hH2 hh_le_H (X_fn N) (W_fn N) hW2)
    -- Sum `hfiber_le` over all `d ∈ D_set` (which has cardinality `M ^ r`)
    have hcard_sum : S_bdd.card = ∑ d ∈ D_set, (S_bdd.filter (fun n ↦ projD n = d)).card := by
      rw [← card_eq_sum_card_fiberwise hmaps]
    have hD_card : D_set.card = M ^ r := by simp [D_set]
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [← div_le_iff₀ hN1_pos]
    calc (S_bdd.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        = (∑ d ∈ D_set, ((S_bdd.filter (fun n ↦ projD n = d)).card : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
          rw [hcard_sum]; push_cast; rfl
      _ ≤ (∑ _d ∈ D_set,
            ((W_fn N : ℝ) + (((W_fn N) ^ m : ℕ) : ℝ) ^ 4 +
              (X_fn N : ℝ) *
                ((2 * ((2 * (m * m * ⌈Real.log (H_fn N : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
                  Real.log ((W_fn N : ℝ) + 1)) ^ m)) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (sum_le_sum hfiber_le) hN1_pos.le
      _ = sieveBound N := by
          rw [sum_const, hD_card, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ε / 2 := hsieve
  have htotal_nat : S_all.card ≤ S_big.card + S_bdd.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  calc (S_all.card : ℝ) ≤ (S_big.card : ℝ) + (S_bdd.card : ℝ) := by exact_mod_cast htotal_nat
    _ ≤ (ε / 2) * ((N + 1 : ℕ) : ℝ) + (ε / 2) * ((N + 1 : ℕ) : ℝ) :=
        add_le_add hbig_card hbdd_card
    _ = ε * ((N + 1 : ℕ) : ℝ) := by ring

/-- **Uniform `o(N)` Fiber Theorem**: for every `L : ℕ` and nonzero `k : Fin L → ℤ`,
every fiber of `primeLinearComb k` in `range (N + 1)` has cardinality `o(N + 1)` uniformly. -/
theorem eventually_fiber_primeLinearComb_le {L : ℕ} {k : Fin L → ℤ} (hk : k ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℤ,
      (((range (N + 1)).filter (fun n ↦ primeLinearComb k n = v)).card : ℝ) ≤
        ε * ((N + 1 : ℕ) : ℝ) := by
  by_cases hK : (∑ j : Fin L, k j) = 0
  · exact fiber_primeLinearComb_case_sum_zero k hk hK hε
  · exact fiber_primeLinearComb_case_sum_ne_zero k hK hε

/-! ### Part 4: Weyl `L²(UnitAddCircle)` Vanishing -/

/-- The Weyl average on `UnitAddCircle` associated to `k : Fin L → ℤ` at horizon `N + 1`. -/
def primeWeylSum {L : ℕ} (k : Fin L → ℤ) (N : ℕ) (z : UnitAddCircle) : ℂ :=
  (((N + 1 : ℕ) : ℂ)⁻¹) * ∑ n ∈ range (N + 1), AddCircle.fourier (primeLinearComb k n) z

/-- Orthogonality of `AddCircle.fourier` on `(UnitAddCircle, AddCircle.haarAddCircle)`. -/
lemma integral_conj_fourier_mul_fourier (a b : ℤ) :
    ∫ z : UnitAddCircle, conj (AddCircle.fourier a z) * AddCircle.fourier b z
      ∂AddCircle.haarAddCircle = if a = b then (1 : ℂ) else 0 := by
  have h1 := congrFun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) b) a
  rw [AddCircle.fourierCoeff] at h1
  convert h1 using 1
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← AddCircle.fourier_neg, smul_eq_mul]
  · simp [Pi.single_apply]

/-- **Weyl `L²` Vanishing Theorem**: for every nonzero `k : Fin L → ℤ`,
`∫ z, ‖primeWeylSum k N z‖^2 ∂AddCircle.haarAddCircle → 0` as `N → ∞`. -/
theorem tendsto_weyl_L2_haarAddCircle {L : ℕ} {k : Fin L → ℤ} (hk : k ≠ 0) :
    Tendsto (fun N : ℕ ↦
      ∫ z : UnitAddCircle, ‖primeWeylSum k N z‖ ^ 2 ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  -- Evaluate `∫ z, ‖primeWeylSum k N z‖^2 ∂haarAddCircle` explicitly as diagonal collision density
  have heval : ∀ N : ℕ,
      (∫ z : UnitAddCircle, ‖primeWeylSum k N z‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ range (N + 1),
          (((range (N + 1)).filter (fun n ↦ primeLinearComb k n = primeLinearComb k m)).card : ℝ) := by
    intro N
    -- Express `(‖primeWeylSum k N z‖^2 : ℂ)` via `conj w * w`
    have hnorm_sq : ∀ z : UnitAddCircle,
        ((‖primeWeylSum k N z‖ ^ 2 : ℝ) : ℂ) =
        ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) *
          ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1),
            conj (AddCircle.fourier (primeLinearComb k m) z) *
              AddCircle.fourier (primeLinearComb k n) z := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm _ (conj _), primeWeylSum]
      simp only [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      push_cast
      rw [sq, mul_inv]
      calc ((↑N + 1 : ℂ)⁻¹ * ∑ x ∈ range (N + 1), (conj (AddCircle.fourier (primeLinearComb k x) z))) *
            ((↑N + 1 : ℂ)⁻¹ * ∑ x ∈ range (N + 1), AddCircle.fourier (primeLinearComb k x) z)
          = ((↑N + 1 : ℂ)⁻¹ * (↑N + 1 : ℂ)⁻¹) *
              ((∑ m ∈ range (N + 1), conj (AddCircle.fourier (primeLinearComb k m) z)) *
                (∑ n ∈ range (N + 1), AddCircle.fourier (primeLinearComb k n) z)) := by ring
        _ = (↑N + 1 : ℂ)⁻¹ * (↑N + 1 : ℂ)⁻¹ *
              ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1),
                conj (AddCircle.fourier (primeLinearComb k m) z) *
                  AddCircle.fourier (primeLinearComb k n) z := by
            rw [sum_mul]
            simp_rw [mul_sum]
    -- Integrate in `ℂ` and take real part / injectivity of `ℝ → ℂ`
    have hterm_int : ∀ m n : ℕ, Integrable (fun z : UnitAddCircle ↦
        conj (AddCircle.fourier (primeLinearComb k m) z) *
          AddCircle.fourier (primeLinearComb k n) z) AddCircle.haarAddCircle := by
      intro m n
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (Complex.continuous_conj.comp (AddCircle.fourier _).continuous).mul
        (AddCircle.fourier _).continuous
    have hint_C :
        (∫ z : UnitAddCircle, ((‖primeWeylSum k N z‖ ^ 2 : ℝ) : ℂ) ∂AddCircle.haarAddCircle) =
        (((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ range (N + 1),
            (((range (N + 1)).filter
              (fun n ↦ primeLinearComb k n = primeLinearComb k m)).card : ℝ) : ℝ) : ℂ) := by
      simp_rw [hnorm_sq]
      rw [integral_const_mul, integral_finsetSum _ (fun m _ ↦
        integrable_finsetSum _ fun n _ ↦ hterm_int m n)]
      have hinner : ∀ m ∈ range (N + 1),
          (∫ z : UnitAddCircle, ∑ n ∈ range (N + 1),
            conj (AddCircle.fourier (primeLinearComb k m) z) *
              AddCircle.fourier (primeLinearComb k n) z ∂AddCircle.haarAddCircle) =
          ((((range (N + 1)).filter
            (fun n ↦ primeLinearComb k n = primeLinearComb k m)).card : ℝ) : ℂ) := by
        intro m _
        rw [integral_finsetSum _ fun n _ ↦ hterm_int m n]
        simp_rw [integral_conj_fourier_mul_fourier]
        rw [← sum_filter]
        simp [eq_comm]
      rw [sum_congr rfl hinner]
      push_cast
      rfl
    rw [_root_.integral_complex_ofReal] at hint_C
    exact Complex.ofReal_injective hint_C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_fiber_primeLinearComb_le hk (half_pos hε)] with N hN
  rw [Real.dist_eq, sub_zero, heval N]
  have hnn : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ range (N + 1),
        (((range (N + 1)).filter (fun n ↦ primeLinearComb k n = primeLinearComb k m)).card : ℝ) := by
    positivity
  rw [abs_of_nonneg hnn]
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  calc (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ range (N + 1),
          (((range (N + 1)).filter (fun n ↦ primeLinearComb k n = primeLinearComb k m)).card : ℝ)
      ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ _m ∈ range (N + 1), ((ε / 2) * ((N + 1 : ℕ) : ℝ)) := by
        gcongr with m _
        exact hN (primeLinearComb k m)
    _ = ε / 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ < ε := half_lt_self hε

end TLMC.P00000000149
