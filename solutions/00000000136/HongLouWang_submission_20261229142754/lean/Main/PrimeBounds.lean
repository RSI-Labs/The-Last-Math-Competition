import Mathlib

/-!
# Prime Counting and Reciprocal Sum Bounds

Elementary and analytic bounds on the `n`-th prime sequence `nthPrime n = Nat.nth Nat.Prime n`:
* bijection between indices `n < π M` and `Nat.primesLE M`;
* lower bound on the number of primes in `(x, 3x]`;
* summability and tail bound for `∑ 1 / p_n^2`;
* Mertens-type two-sided asymptotic bounds `(1 ± ε) log (log x) ± C` for `∑_{p ≤ x} 1 / p`.
-/

noncomputable section

open Filter Finset MeasureTheory Real Chebyshev
open scoped Topology Nat.Prime

namespace TLMC.P00000000136

/-- The `n`-th prime number (0-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

lemma nthPrime_zero : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two

lemma nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.prime_nth_prime n

lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

lemma add_two_le_nthPrime (n : ℕ) : n + 2 ≤ nthPrime n :=
  Nat.add_two_le_nth_prime n

lemma two_le_nthPrime (n : ℕ) : 2 ≤ nthPrime n :=
  le_trans (by omega) (add_two_le_nthPrime n)

lemma nthPrime_pos (n : ℕ) : (0 : ℝ) < (nthPrime n : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by norm_num) (two_le_nthPrime n)

lemma nthPrime_ne_zero (n : ℕ) : (nthPrime n : ℝ) ≠ 0 :=
  (nthPrime_pos n).ne'

lemma nthPrime_lt_iff_lt_primeCounting (n M : ℕ) :
    nthPrime n ≤ M ↔ n < π M := by
  rw [← Nat.lt_succ_iff, Nat.primeCounting, Nat.primeCounting']
  exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).symm

lemma image_nthPrime_range_primeCounting (M : ℕ) :
    Finset.image nthPrime (Finset.range (π M)) = Nat.primesLE M := by
  ext p
  simp only [Finset.mem_image, Finset.mem_range, Nat.mem_primesLE]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(nthPrime_lt_iff_lt_primeCounting n M).2 hn, nthPrime_prime n⟩
  · rintro ⟨hpM, hpp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hpp⟩
    have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ M := by
      rwa [Nat.nth_count hpp]
    exact (nthPrime_lt_iff_lt_primeCounting _ M).1 hlt

lemma sum_range_primeCounting_nthPrime {α : Type*} [AddCommMonoid α] (g : ℕ → α) (M : ℕ) :
    ∑ n ∈ Finset.range (π M), g (nthPrime n) = ∑ p ∈ Nat.primesLE M, g p := by
  rw [← image_nthPrime_range_primeCounting M,
    Finset.sum_image (fun a _ b _ h => nthPrime_injective h)]

lemma nthPrime_mem_Ioc_of_mem_Ico {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : n ∈ Finset.Ico (π ⌊x⌋₊) (π ⌊3 * x⌋₊)) :
    x < (nthPrime n : ℝ) ∧ (nthPrime n : ℝ) ≤ 3 * x := by
  rw [Finset.mem_Ico] at hn
  have h1 : ⌊x⌋₊ < nthPrime n := by
    by_contra hle
    have := (nthPrime_lt_iff_lt_primeCounting n ⌊x⌋₊).1 (not_lt.1 hle)
    omega
  have h2 : nthPrime n ≤ ⌊3 * x⌋₊ :=
    (nthPrime_lt_iff_lt_primeCounting n ⌊3 * x⌋₊).2 hn.2
  constructor
  · have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hle : (⌊x⌋₊ : ℝ) + 1 ≤ (nthPrime n : ℝ) := by exact_mod_cast h1
    linarith
  · exact le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))

/-- By the prime number theorem (`θ y / y → 1`), the number of primes in `(x, 3x]` is at least
`x / log (3x)` for all sufficiently large `x`, hence at least `(1 / 2) * x / log x`. -/
lemma eventually_primeCounting_three_mul_sub :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (1 / 2 : ℝ) * x / Real.log x ≤ ((π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ)) ∧
      π ⌊x⌋₊ ≤ π ⌊3 * x⌋₊ := by
  have hθ1 : Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop
  have hθ3 : Tendsto (fun x : ℝ => θ (3 * x) / x) atTop (𝓝 3) := by
    have hcomp : Tendsto (fun x : ℝ => θ (3 * x) / (3 * x)) atTop (𝓝 1) :=
      hθ1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have hmul := hcomp.const_mul (3 : ℝ)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hdiff : Tendsto (fun x : ℝ => (θ (3 * x) - θ x) / x) atTop (𝓝 2) := by
    rw [show (2 : ℝ) = 3 - 1 by norm_num]
    simpa [sub_div] using hθ3.sub hθ1
  have hev1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ (θ (3 * x) - θ x) / x :=
    hdiff.eventually (le_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [Filter.eventually_atTop] at hev1
  obtain ⟨X₁, hX₁⟩ := hev1
  refine ⟨max 27 X₁, by norm_num, fun x hx => ?_⟩
  have hx27 : (27 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3x : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
  have hmono : π ⌊x⌋₊ ≤ π ⌊3 * x⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_le_floor (by linarith))
  refine ⟨?_, hmono⟩
  have hθdiff : x ≤ θ (3 * x) - θ x := by
    have := hX₁ x (le_trans (le_max_right _ _) hx)
    rwa [le_div_iff₀ hxpos, one_mul] at this
  have hsum : θ (3 * x) - θ x =
      ∑ p ∈ Nat.primesLE ⌊3 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊3 * x⌋₊ :=
      Nat.primesLE_mono (Nat.floor_le_floor (by linarith))
    rw [← Finset.sum_sdiff hsub]
    ring
  have hsum_le : ∑ p ∈ Nat.primesLE ⌊3 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p ≤
      ((π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ)) * Real.log (3 * x) := by
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊3 * x⌋₊ :=
      Nat.primesLE_mono (Nat.floor_le_floor (by linarith))
    have hcard : ((Nat.primesLE ⌊3 * x⌋₊ \ Nat.primesLE ⌊x⌋₊).card : ℝ) =
        (π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 := (Finset.mem_sdiff.1 hp).1
    have hp_pos : (0 : ℝ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE hp1).pos
    have hp_le : (p : ℝ) ≤ 3 * x :=
      le_trans (by exact_mod_cast Nat.le_of_mem_primesLE hp1) (Nat.floor_le (by linarith))
    exact Real.log_le_log hp_pos hp_le
  have hlog_bound : Real.log (3 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne', two_mul, add_le_add_iff_right]
    have h3 : (3 : ℝ) ≤ x := by linarith
    exact Real.log_le_log (by norm_num) h3
  have hstep : x ≤ ((π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ)) * (2 * Real.log x) := by
    have hnonneg : 0 ≤ (π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ) :=
      sub_nonneg.2 (by exact_mod_cast hmono)
    calc
      x ≤ θ (3 * x) - θ x := hθdiff
      _ = ∑ p ∈ Nat.primesLE ⌊3 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p := hsum
      _ ≤ ((π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ)) * Real.log (3 * x) := hsum_le
      _ ≤ ((π ⌊3 * x⌋₊ : ℝ) - (π ⌊x⌋₊ : ℝ)) * (2 * Real.log x) := by
          exact mul_le_mul_of_nonneg_left hlog_bound hnonneg
  rw [div_le_iff₀ hlogx]
  linarith

/-- Any contiguous interval `Finset.Ico a b` of natural numbers contains at least
`(b - a) / m` multiples of `m` (minus `1`), expressed cleanly over `ℝ`. -/
lemma card_filter_dvd_Ico_ge (a b m : ℕ) (hm : 0 < m) (hab : a ≤ b) :
    ((b : ℝ) - (a : ℝ)) / (m : ℝ) - 1 ≤
      ((Finset.Ico a b).filter (fun n => m ∣ n)).card := by
  set k₁ := a / m + 1
  set k₂ := (b - 1) / m + 1
  by_cases hlt : b - a < m
  · have hdiv : ((b : ℝ) - (a : ℝ)) / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hm)]
      have : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      rw [← this]
      exact_mod_cast hlt.le
    have h0 : (0 : ℝ) ≤ ((Finset.Ico a b).filter (fun n => m ∣ n)).card := Nat.cast_nonneg _
    linarith
  · have hlt' : m ≤ b - a := not_lt.1 hlt
    have hbpos : 1 ≤ b := by omega
    let g : ℕ → ℕ := fun k => k * m
    have hg_inj : Function.Injective g := fun x y hxy => Nat.eq_of_mul_eq_mul_right hm hxy
    have hsub : Finset.image g (Finset.Ico k₁ ((b + m - 1) / m)) ⊆
        (Finset.Ico a b).filter (fun n => m ∣ n) := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_filter, Finset.mem_Ico]
      dsimp [g]
      refine ⟨⟨?_, ?_⟩, dvd_mul_left m k⟩
      · have hlt_mod : a % m < m := Nat.mod_lt a hm
        have hk1 : a / m + 1 ≤ k := hk.1
        exact (calc
          a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
          _ < m * (a / m) + m := by omega
          _ = (a / m + 1) * m := by ring
          _ ≤ k * m := Nat.mul_le_mul_right m hk1).le
      · have hk2 : k + 1 ≤ (b + m - 1) / m := hk.2
        have hmul : (k + 1) * m ≤ ((b + m - 1) / m) * m := Nat.mul_le_mul_right m hk2
        have hle_bm : ((b + m - 1) / m) * m ≤ b + m - 1 := by
          rw [mul_comm]
          exact Nat.mul_div_le (b + m - 1) m
        have hexp : (k + 1) * m = k * m + m := by ring
        omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Nat.card_Ico] at hcard_le
    have h1 : k₁ ≤ (b + m - 1) / m := by
      dsimp [k₁]
      rw [← Nat.add_div_right a hm]
      exact Nat.div_le_div_right (by omega)
    have hreal : ((b : ℝ) - (a : ℝ)) / (m : ℝ) - 1 ≤
        ((((b + m - 1) / m) - k₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
      have ha_ge : (a : ℝ) ≥ ((a / m : ℕ) : ℝ) * (m : ℝ) - 0 := by
        simp only [sub_zero]
        have : (a / m) * m ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a m
        exact_mod_cast this
      -- From division algorithm on `b + m - 1`:
      have hb_le : b + m - 1 ≤ ((b + m - 1) / m) * m + (m - 1) := by
        have hdm := Nat.div_add_mod (b + m - 1) m
        have hrm : (b + m - 1) % m < m := Nat.mod_lt (b + m - 1) hm
        have : m * ((b + m - 1) / m) = ((b + m - 1) / m) * m := mul_comm _ _
        omega
      have hb_le2 : b ≤ ((b + m - 1) / m) * m := by omega
      have hb_real : (b : ℝ) ≤ (((b + m - 1) / m : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hb_le2
      have ha_lt : a < (a / m + 1) * m := by
        have hdm := Nat.div_add_mod a m
        have hrm : a % m < m := Nat.mod_lt a hm
        calc
          a = m * (a / m) + a % m := hdm.symm
          _ < m * (a / m) + m := by omega
          _ = (a / m + 1) * m := by ring
      have ha_real : (((a / m + 1 : ℕ) : ℝ) - 1) * (m : ℝ) ≤ (a : ℝ) := by
        push_cast
        ring_nf
        have : (a / m) * m ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a m
        have hcast : ((a / m : ℕ) : ℝ) * (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
        linarith
      have hk1_cast : (k₁ : ℝ) = ((a / m : ℕ) : ℝ) + 1 := by simp [k₁]
      rw [hk1_cast]
      nlinarith
    exact le_trans hreal (by exact_mod_cast hcard_le)

/-- Summability of `1 / p_n^2`. -/
lemma summable_one_div_nthPrime_sq :
    Summable (fun n : ℕ => (1 : ℝ) / (nthPrime n : ℝ) ^ 2) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    exact ((summable_nat_add_iff 2).2 h2).congr fun n => by push_cast; rfl
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hle : ((n : ℝ) + 2) ≤ (nthPrime n : ℝ) := by
    exact_mod_cast add_two_le_nthPrime n
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)

/-- Elementary tail bound `∑_{p_n > y} 1 / p_n^2 ≤ 2 / y` for `y ≥ 2`, obtained by comparison
with the telescoping series `∑_{m ≥ ⌊y⌋₊ + 1} 1 / (m * (m - 1)) = 1 / ⌊y⌋₊ ≤ 2 / y`. -/
lemma tsum_one_div_nthPrime_sq_gt_le {y : ℝ} (hy : 2 ≤ y) :
    (∑' n : ℕ, if y < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) ≤ 2 / y := by
  set M := ⌊y⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hy
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hy_le_2M : y ≤ 2 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    linarith
  -- Reindex into `{m : ℕ | M + 1 ≤ m}` via `nthPrime`
  have hsumm_ind :
      Summable (fun n : ℕ => if y < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      summable_one_div_nthPrime_sq
    split_ifs <;> [exact le_rfl; positivity]
  refine (Summable.tsum_le_of_sum_le hsumm_ind fun s => ?_).trans
    (one_div_le_one_div_of_le (by positivity) (by linarith : y / 2 ≤ (M : ℝ)) |>.trans_eq
      (by ring))
  -- Map `s.filter (fun n => y < nthPrime n)` injectively into `Icc (M + 1) K`
  let s' := s.filter (fun n => y < (nthPrime n : ℝ))
  have hsum_eq :
      (∑ n ∈ s, if y < (nthPrime n : ℝ) then (1 : ℝ) / (nthPrime n : ℝ) ^ 2 else 0) =
      ∑ m ∈ s'.image nthPrime, (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => nthPrime_injective h), ← Finset.sum_filter]
  rw [hsum_eq]
  set K := (s'.image nthPrime).sup id + (M + 1)
  have hsub : s'.image nthPrime ⊆ Finset.Ico (M + 1) (K + 1) := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨n, hn, rfl⟩
    have hyn : y < (nthPrime n : ℝ) := (Finset.mem_filter.1 hn).2
    have hMn : M + 1 ≤ nthPrime n := by
      have : M < nthPrime n := by
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le (by linarith)) hyn
      omega
    have hKn : nthPrime n ≤ (s'.image nthPrime).sup id :=
      Finset.le_sup (f := id) hm
    rw [Finset.mem_Ico]
    omega
  calc
    ∑ m ∈ s'.image nthPrime, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Ico (M + 1) (K + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ m ∈ Finset.Ico (M + 1) (K + 1), ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmM : M + 1 ≤ m := (Finset.mem_Ico.1 hm).1
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
        have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        have hprod : (0 : ℝ) < ((m : ℝ) - 1) * (m : ℝ) := mul_pos hm1pos hmpos
        rw [div_sub_div _ _ hm1pos.ne' hmpos.ne']
        have hnum : (1 : ℝ) * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum, one_div_le_one_div (pow_pos hmpos 2) hprod]
        nlinarith
    _ = 1 / (M : ℝ) - 1 / ((K : ℝ) + 1 - 1) := by
        -- Telescoping sum over `Ico (M + 1) (K + 1)`
        have hMK : M + 1 ≤ K + 1 := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMK
        have hdK : (K : ℝ) + 1 - 1 = (M : ℝ) + (d : ℝ) := by
          have : K = M + d := by omega
          rw [this]; push_cast; ring
        rw [hd, hdK]
        clear hd hdK hMK hsub K
        induction d with
        | zero =>
            simp
        | succ d ih =>
            rw [show M + 1 + (d + 1) = (M + 1 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
              ih]
            push_cast
            ring
    _ ≤ 1 / (M : ℝ) := by
        have hKpos : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1 - 1) := by
          have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          rw [add_sub_cancel_right]
          positivity
        linarith

/-- Abel summation representation of `∑_{p ≤ x} 1 / p` in terms of `θ`. -/
lemma sum_primesLE_one_div_eq_theta {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) =
      θ x / (x * Real.log x) +
      ∫ t in (2 : ℝ)..x, θ t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
  let f : ℝ → ℝ := fun t => (t * Real.log t)⁻¹
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = θ t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hsum_fc : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) := by
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
      have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hn.one_lt)).ne'
      simp only [c, f, hn, ↓reduceIte]
      field_simp [hnpos.ne', hlog_ne]
    · simp [c, hn]
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt f (-(Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hlog_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le (by norm_num) ht.1)
    have hd1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
    have hd2 : HasDerivAt f (-(1 * Real.log t + t * t⁻¹) / (t * Real.log t) ^ 2) t :=
      hd1.inv (mul_ne_zero ht_pos.ne' hlog_pos.ne')
    convert hd2 using 1
    field_simp [ht_pos.ne', hlog_pos.ne']
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hcont_d : ContinuousOn (fun t : ℝ => -(Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
      (Set.Icc 2 x) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 :=
      (Real.log_pos (lt_of_lt_of_le (by norm_num) ht.1)).ne'
    have hden_ne : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 ht_ne) (pow_ne_zero 2 hlog_ne)
    fun_prop
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    refine hcont_d.integrableOn_Icc.congr_fun (fun t ht => ?_) measurableSet_Icc
    exact ((hderiv t ht).deriv).symm
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  rw [hsum_fc, hsum_c x] at habel
  rw [habel]
  have hint_eq :
      ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      - ∫ t in (2 : ℝ)..x, θ t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
    rw [intervalIntegral.integral_of_le hx, ← integral_neg]
    refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun t ht => ?_)
    have ht_cc : t ∈ Set.Icc (2 : ℝ) x := ⟨ht.1.le, ht.2⟩
    rw [(hderiv t ht_cc).deriv, hsum_c t]
    ring
  rw [hint_eq, sub_neg_eq_add]
  simp [f, div_eq_mul_inv, mul_comm]

/-- Auxiliary integral `∫ t in a..b, 1 / (t * log t) = log (log b) - log (log a)` for `1 < a ≤ b`. -/
lemma integral_one_div_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (t * Real.log t) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Real.log (Real.log t)) (fun t ht => ?_) ?_
  · rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hlog : 0 < Real.log t := Real.log_pos ht1
    have hd := (Real.hasDerivAt_log ht0.ne').log hlog.ne'
    convert hd using 1
    field_simp [ht0.ne', hlog.ne']
  · refine ContinuousOn.intervalIntegrable (μ := volume) fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := (lt_trans zero_lt_one ht1).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hmul : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog
    fun_prop

/-- Auxiliary integral `∫ t in 2..x, 1 / (t * (log t)^2) ≤ 1 / log 2` for `2 ≤ x`. -/
lemma integral_one_div_mul_log_sq_le {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, (1 : ℝ) / (t * Real.log t ^ 2) ≤ 1 / Real.log 2 := by
  have heq : ∫ t in (2 : ℝ)..x, (1 : ℝ) / (t * Real.log t ^ 2) =
      (-(Real.log x)⁻¹) - (-(Real.log 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(Real.log t)⁻¹) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ht.1
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have hlog : 0 < Real.log t := Real.log_pos ht1
      have hd := ((Real.hasDerivAt_log ht0.ne').inv hlog.ne').neg
      convert hd using 1
      field_simp [ht0.ne', hlog.ne']
    · refine ContinuousOn.intervalIntegrable (μ := volume) fun t ht =>
        ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ht.1
      have ht0 : t ≠ 0 := (lt_trans zero_lt_one ht1).ne'
      have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos ht1).ne'
      have hmul : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlog2
      fun_prop
  rw [heq]
  have hlogx : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.2 (Real.log_pos (by linarith)).le
  linarith [one_div (Real.log 2)]

/-- Two-sided Mertens asymptotic bound: for any `0 < ε < 1`, there exists `C > 0` such that
for all `x ≥ 2`,
`(1 - ε) * log (log x) - C ≤ ∑_{p ≤ x} 1 / p ≤ (1 + ε) * log (log x) + C`. -/
theorem sum_primesLE_one_div_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (1 - ε) * Real.log (Real.log x) - C ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) ∧
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) ≤ (1 + ε) * Real.log (Real.log x) + C := by
  have hθ : Tendsto (fun t : ℝ => θ t / t) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop
  have hev_lo : ∀ᶠ t : ℝ in atTop, 1 - ε ≤ θ t / t :=
    hθ.eventually (le_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ t : ℝ in atTop, θ t / t ≤ 1 + ε :=
    hθ.eventually (ge_mem_nhds (by linarith))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (hev_lo.and hev_hi)
  set T := max 2 T₀
  have hT2 : (2 : ℝ) ≤ T := le_max_left _ _
  have hT1 : (1 : ℝ) < T := lt_of_lt_of_le one_lt_two hT2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  -- Explicit constant C covering the `[2, T]` prefix and the bounded error terms
  set L : ℝ := |Real.log (Real.log T)| + |Real.log (Real.log 2)|
  have hL_nonneg : 0 ≤ L := by positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ,
      C₀ = Real.log 4 / Real.log 2 + Real.log 4 * (1 / Real.log 2) +
        Real.log 4 * L + (1 + ε) * L + 1 := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀]; positivity
  refine ⟨C₀, hC₀_pos, fun x hx => ?_⟩
  rw [sum_primesLE_one_div_eq_theta hx]
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  -- Integrability of the split integrand pieces on `[a, b] ⊆ [2, ∞)`
  have hint_main : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => θ t / (t ^ 2 * Real.log t)) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 : (fun t => θ t / (t ^ 2 * Real.log t)) =
        (fun t => (t ^ 2 * Real.log t)⁻¹ * ∑ p ∈ Finset.Icc 0 ⌊t⌋₊,
          (if p.Prime then Real.log p else 0)) := by
      ext t
      rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, div_eq_inv_mul]
    rw [h1]
    refine integrableOn_mul_sum_Icc (𝕜 := ℝ) _ (by linarith)
      (ContinuousOn.integrableOn_Icc fun t ht => ?_)
    refine ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul : t ^ 2 * Real.log t ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) hlog
    fun_prop
  have hint_err : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => θ t / (t ^ 2 * Real.log t ^ 2)) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 : (fun t => θ t / (t ^ 2 * Real.log t ^ 2)) =
        (fun t => (t ^ 2 * Real.log t ^ 2)⁻¹ * ∑ p ∈ Finset.Icc 0 ⌊t⌋₊,
          (if p.Prime then Real.log p else 0)) := by
      ext t
      rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, div_eq_inv_mul]
    rw [h1]
    refine integrableOn_mul_sum_Icc (𝕜 := ℝ) _ (by linarith)
      (ContinuousOn.integrableOn_Icc fun t ht => ?_)
    refine ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    have hmul : t ^ 2 * Real.log t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) hlog
    fun_prop
  have hint_invlog : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => (1 : ℝ) / (t * Real.log t)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable (μ := volume) fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog
    fun_prop
  have hsplit_int :
      ∫ t in (2 : ℝ)..x, θ t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) =
      (∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t)) +
      (∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add (hint_main le_rfl hx) (hint_err le_rfl hx)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [ht0, hlog]
  rw [hsplit_int]
  -- Bounds on the two small boundary/error terms:
  have hterm1_nonneg : 0 ≤ θ x / (x * Real.log x) :=
    div_nonneg (Chebyshev.theta_nonneg x) (by positivity)
  have hterm1_le : θ x / (x * Real.log x) ≤ Real.log 4 / Real.log 2 := by
    calc
      θ x / (x * Real.log x) ≤ (Real.log 4 * x) / (x * Real.log x) := by
        gcongr
        exact Chebyshev.theta_le_log4_mul_x hx0.le
      _ = Real.log 4 / Real.log x := by field_simp [hx0.ne']
      _ ≤ Real.log 4 / Real.log 2 := by
        refine div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hlog2_pos ?_
        exact Real.log_le_log (by norm_num) hx
  have herr_nonneg : 0 ≤ ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t ^ 2) :=
    intervalIntegral.integral_nonneg hx fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t)
        (mul_nonneg (sq_nonneg t) (sq_nonneg (Real.log t)))
  have herr_le : ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t ^ 2) ≤
      Real.log 4 * (1 / Real.log 2) := by
    have hint_sq0 : IntervalIntegrable (fun t => (1 : ℝ) / (t * Real.log t ^ 2))
        volume 2 x := by
      refine ContinuousOn.intervalIntegrable (μ := volume) fun t ht =>
        ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog2' : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      have hmul : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlog2'
      fun_prop
    have hint_sq : IntervalIntegrable (fun t => Real.log 4 * (1 / (t * Real.log t ^ 2)))
        volume 2 x := hint_sq0.const_mul (Real.log 4)
    calc
      ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t ^ 2)
        ≤ ∫ t in (2 : ℝ)..x, Real.log 4 * (1 / (t * Real.log t ^ 2)) := by
          refine intervalIntegral.integral_mono_on hx (hint_err le_rfl hx) hint_sq fun t ht => ?_
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
          calc
            θ t / (t ^ 2 * Real.log t ^ 2) ≤ (Real.log 4 * t) / (t ^ 2 * Real.log t ^ 2) := by
              gcongr
              exact Chebyshev.theta_le_log4_mul_x ht0.le
            _ = Real.log 4 * (1 / (t * Real.log t ^ 2)) := by field_simp [ht0.ne']
      _ = Real.log 4 * ∫ t in (2 : ℝ)..x, (1 : ℝ) / (t * Real.log t ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.log 4 * (1 / Real.log 2) :=
          mul_le_mul_of_nonneg_left (integral_one_div_mul_log_sq_le hx)
            (Real.log_nonneg (by norm_num))
  -- Now split into `x ≤ T` vs `T < x`:
  by_cases hxT : x ≤ T
  · have hmain_nonneg : 0 ≤ ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t) :=
      intervalIntegral.integral_nonneg hx fun t ht =>
        div_nonneg (Chebyshev.theta_nonneg t)
          (mul_nonneg (sq_nonneg t) (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).le)
    have hmain_le : ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t) ≤ Real.log 4 * L := by
      calc
        ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t)
          ≤ ∫ t in (2 : ℝ)..x, Real.log 4 * (1 / (t * Real.log t)) := by
            refine intervalIntegral.integral_mono_on hx (hint_main le_rfl hx)
              ((hint_invlog le_rfl hx).const_mul _) fun t ht => ?_
            have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
            have hlog_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)
            calc
              θ t / (t ^ 2 * Real.log t) ≤ (Real.log 4 * t) / (t ^ 2 * Real.log t) :=
                div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le) (by positivity)
              _ = Real.log 4 * (1 / (t * Real.log t)) := by field_simp [ht0.ne']
        _ = Real.log 4 * (Real.log (Real.log x) - Real.log (Real.log 2)) := by
            rw [intervalIntegral.integral_const_mul, integral_one_div_mul_log one_lt_two hx]
        _ ≤ Real.log 4 * L := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
            have h2 : Real.log (Real.log x) ≤ Real.log (Real.log T) :=
              Real.log_le_log hlogx_pos (Real.log_le_log hx0 hxT)
            dsimp [L]
            linarith [le_abs_self (Real.log (Real.log T)),
              neg_le_abs (Real.log (Real.log 2))]
    have hllx_abs : |Real.log (Real.log x)| ≤ L := by
      have h1 : Real.log (Real.log 2) ≤ Real.log (Real.log x) :=
        Real.log_le_log hlog2_pos (Real.log_le_log (by norm_num) hx)
      have h2 : Real.log (Real.log x) ≤ Real.log (Real.log T) :=
        Real.log_le_log hlogx_pos (Real.log_le_log hx0 hxT)
      dsimp [L]
      rw [abs_le]
      constructor
      · linarith [neg_le_abs (Real.log (Real.log 2)), abs_nonneg (Real.log (Real.log T))]
      · linarith [le_abs_self (Real.log (Real.log T)), abs_nonneg (Real.log (Real.log 2))]
    have hlo_llx : (1 - ε) * Real.log (Real.log x) ≤ (1 + ε) * L := by
      calc
        (1 - ε) * Real.log (Real.log x) ≤ |(1 - ε) * Real.log (Real.log x)| := le_abs_self _
        _ = |1 - ε| * |Real.log (Real.log x)| := abs_mul _ _
        _ ≤ (1 + ε) * L := by
            gcongr
            rw [abs_le]
            constructor <;> linarith
    have hhi_llx : -(1 + ε) * L ≤ (1 + ε) * Real.log (Real.log x) := by
      have h1 : -L ≤ Real.log (Real.log x) :=
        le_trans (neg_le_neg hllx_abs) (neg_abs_le _)
      have hpos1 : 0 ≤ 1 + ε := by linarith
      nlinarith
    have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog4L : 0 ≤ Real.log 4 * L := mul_nonneg hlog4_pos hL_nonneg
    have h1eL : 0 ≤ (1 + ε) * L := mul_nonneg (by linarith) hL_nonneg
    have h42 : 0 ≤ Real.log 4 / Real.log 2 := div_nonneg hlog4_pos hlog2_pos.le
    have h412 : 0 ≤ Real.log 4 * (1 / Real.log 2) := by positivity
    constructor <;> linarith [hC₀]
  · have hxT' : T < x := not_le.1 hxT
    have hsplitT :
        ∫ t in (2 : ℝ)..x, θ t / (t ^ 2 * Real.log t) =
        (∫ t in (2 : ℝ)..T, θ t / (t ^ 2 * Real.log t)) +
        (∫ t in T..x, θ t / (t ^ 2 * Real.log t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_main le_rfl hT2) (hint_main hT2 hxT'.le)).symm
    rw [hsplitT]
    have hpref_nonneg : 0 ≤ ∫ t in (2 : ℝ)..T, θ t / (t ^ 2 * Real.log t) :=
      intervalIntegral.integral_nonneg hT2 fun t ht =>
        div_nonneg (Chebyshev.theta_nonneg t)
          (mul_nonneg (sq_nonneg t) (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).le)
    have hpref_le : ∫ t in (2 : ℝ)..T, θ t / (t ^ 2 * Real.log t) ≤ Real.log 4 * L := by
      calc
        ∫ t in (2 : ℝ)..T, θ t / (t ^ 2 * Real.log t)
          ≤ ∫ t in (2 : ℝ)..T, Real.log 4 * (1 / (t * Real.log t)) := by
            refine intervalIntegral.integral_mono_on hT2 (hint_main le_rfl hT2)
              ((hint_invlog le_rfl hT2).const_mul _) fun t ht => ?_
            have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
            have hlog_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)
            calc
              θ t / (t ^ 2 * Real.log t) ≤ (Real.log 4 * t) / (t ^ 2 * Real.log t) :=
                div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le) (by positivity)
              _ = Real.log 4 * (1 / (t * Real.log t)) := by field_simp [ht0.ne']
        _ = Real.log 4 * (Real.log (Real.log T) - Real.log (Real.log 2)) := by
            rw [intervalIntegral.integral_const_mul, integral_one_div_mul_log one_lt_two hT2]
        _ ≤ Real.log 4 * L := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
            dsimp [L]
            linarith [le_abs_self (Real.log (Real.log T)),
              neg_le_abs (Real.log (Real.log 2))]
    have htail_lo :
        (1 - ε) * (Real.log (Real.log x) - Real.log (Real.log T)) ≤
        ∫ t in T..x, θ t / (t ^ 2 * Real.log t) := by
      calc
        (1 - ε) * (Real.log (Real.log x) - Real.log (Real.log T))
          = ∫ t in T..x, (1 - ε) * (1 / (t * Real.log t)) := by
              rw [intervalIntegral.integral_const_mul, integral_one_div_mul_log hT1 hxT'.le]
        _ ≤ ∫ t in T..x, θ t / (t ^ 2 * Real.log t) := by
              refine intervalIntegral.integral_mono_on hxT'.le
                ((hint_invlog hT2 hxT'.le).const_mul _) (hint_main hT2 hxT'.le) fun t ht => ?_
              have htT0 : T₀ ≤ t := le_trans (le_max_right _ _) ht.1
              have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
              have hlog_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hT1 ht.1)
              have hlo := (hT₀ t htT0).1
              calc
                (1 - ε) * (1 / (t * Real.log t))
                  ≤ (θ t / t) * (1 / (t * Real.log t)) :=
                    mul_le_mul_of_nonneg_right hlo (by positivity)
                _ = θ t / (t ^ 2 * Real.log t) := by field_simp [ht0.ne']
    have htail_hi :
        ∫ t in T..x, θ t / (t ^ 2 * Real.log t) ≤
        (1 + ε) * (Real.log (Real.log x) - Real.log (Real.log T)) := by
      calc
        ∫ t in T..x, θ t / (t ^ 2 * Real.log t)
          ≤ ∫ t in T..x, (1 + ε) * (1 / (t * Real.log t)) := by
              refine intervalIntegral.integral_mono_on hxT'.le
                (hint_main hT2 hxT'.le) ((hint_invlog hT2 hxT'.le).const_mul _) fun t ht => ?_
              have htT0 : T₀ ≤ t := le_trans (le_max_right _ _) ht.1
              have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
              have hlog_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hT1 ht.1)
              have hhi := (hT₀ t htT0).2
              calc
                θ t / (t ^ 2 * Real.log t)
                  = (θ t / t) * (1 / (t * Real.log t)) := by field_simp [ht0.ne']
                _ ≤ (1 + ε) * (1 / (t * Real.log t)) :=
                    mul_le_mul_of_nonneg_right hhi (by positivity)
        _ = (1 + ε) * (Real.log (Real.log x) - Real.log (Real.log T)) := by
              rw [intervalIntegral.integral_const_mul, integral_one_div_mul_log hT1 hxT'.le]
    have h1 : (1 - ε) * Real.log (Real.log T) ≤ (1 + ε) * L := by
      calc
        (1 - ε) * Real.log (Real.log T) ≤ |(1 - ε) * Real.log (Real.log T)| := le_abs_self _
        _ = |1 - ε| * |Real.log (Real.log T)| := abs_mul _ _
        _ ≤ (1 + ε) * L := by
          gcongr
          · rw [abs_le]; constructor <;> linarith
          · dsimp [L]; linarith [abs_nonneg (Real.log (Real.log 2))]
    have h2 : -(1 + ε) * L ≤ (1 + ε) * Real.log (Real.log T) := by
      have hT_le : -L ≤ Real.log (Real.log T) := by
        dsimp [L]
        linarith [neg_le_abs (Real.log (Real.log T)), abs_nonneg (Real.log (Real.log 2))]
      nlinarith
    have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog4L : 0 ≤ Real.log 4 * L := mul_nonneg hlog4_pos hL_nonneg
    have h42 : 0 ≤ Real.log 4 / Real.log 2 := div_nonneg hlog4_pos hlog2_pos.le
    have h412 : 0 ≤ Real.log 4 * (1 / Real.log 2) := by positivity
    constructor <;> linarith [hC₀]

end TLMC.P00000000136
