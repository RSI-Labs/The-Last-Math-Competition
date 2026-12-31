module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

/-!
# Disproof of Conjecture 00000000167 (Sophomore's Dream Irrationality Measure Bound)

We formalize the sophomore's dream constant `S = ∑_{n ≥ 1} n^{-n}`, its rational series
truncations `S_n = ∑_{k=1}^n k^{-k}`, the irrationality measure `μ(x) ∈ [1, ∞]` of a real
number `x`, and the full statement of Conjecture 00000000167.

## Main results

- `one_le_irrationalityMeasure`: Every real number `x` satisfies `1 ≤ μ(x)`.
- `sophomoreDream_summable`: The defining series `∑_{n ≥ 1} n^{-n}` converges.
- `sophomoreTruncation_eq_div_factorial_pow` and `sophomoreTruncation_hasApproxErrorExponent`:
  The `n`-th truncation `S_n = ∑_{k=1}^n k^{-k}` has `(n!)^n` as a common denominator and
  genuinely satisfies `|S - S_n| = exp(-(1 + o(1)) n log n)`.
- `pow_km_le_factorial_pow` and `pow_kn_le_sophomoreTruncation_den`:
  For every `K ∈ ℕ` and all sufficiently large `n`, both `(n!)^n ≥ n^(K * n)` and the reduced
  denominator `(S_n).den ≥ n^(K * n)`.
- `approx_exponent_tendsto_zero` and `linear_form_tendsto_atTop`:
  Any sequence of rational approximations `(p_k, q_k)` along `n_k → ∞` with denominators of
  `(n!)^n` form (either `q_k = (n_k!)^{n_k}` or the reduced denominators of `S_{n_k}`) and
  approximation error `exp(-(1 + o(1)) n_k log n_k)` satisfies
  `-log |S - p_k / q_k| / log q_k → 0` and `|q_k S - p_k| → +∞`.
- `not_attains_any_pos_bound` and `TLMC.P00000000167.main`:
  No such sequence can attain the irrationality-measure bound `3` (or any positive bound `B > 0`),
  disproving Conjecture 00000000167.
-/

namespace TLMC.P00000000167

open Filter Topology BigOperators

/-! ## Definitions -/

/-- The sophomore's dream constant `S = ∑_{n ≥ 1} n^{-n}`. -/
noncomputable def sophomoreDream : ℝ :=
  ∑' n : ℕ+, (n : ℝ) ^ (-(n : ℤ))

/-- The `n`-th truncation (partial sum) `S_n = ∑_{k=1}^n k^{-k}` as a rational number. -/
def sophomoreTruncation (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (-(k : ℤ))

/-- The set of real exponents `μ₀ > 0` (embedded in `ENNReal`) for which the Diophantine
inequality `0 < |x - p / q| < 1 / q^μ₀` has at most finitely many coprime integer solutions
`(p, q)` with `q > 0`. -/
def finiteApproxExponents (x : ℝ) : Set ENNReal :=
  { μ : ENNReal | ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ = ENNReal.ofReal μ₀ ∧
    { pq : ℤ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1.natAbs pq.2 ∧
      0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ₀) }.Finite }

/-- The irrationality measure `μ(x) ∈ [1, ∞]` of a real number `x`, defined as the infimum in
`ENNReal` of `finiteApproxExponents x` (taking value `⊤` when no finite exponent exists, i.e.,
for Liouville numbers). -/
noncomputable def irrationalityMeasure (x : ℝ) : ENNReal :=
  sInf (finiteApproxExponents x)

/-- A sequence of rational approximations `(p_k, q_k)` along `n_k → ∞` has denominators of
`(n!)^n` form if either:
- eventually `q_k = (n_k!)^{n_k}` (covering all fractions with denominator `(n_k!)^{n_k}`,
  whether reduced or unreduced), or
- eventually `(p_k, q_k)` is the reduced numerator and reduced denominator of the `(n_k!)^{n_k}`
  series truncation `sophomoreTruncation (n_k) = ∑_{j=1}^{n_k} j^{-j}`. -/
def HasFactorialPowDenominator (n : ℕ → ℕ) (p : ℕ → ℤ) (q : ℕ → ℕ) : Prop :=
  (∀ᶠ k in atTop, q k = (Nat.factorial (n k)) ^ (n k)) ∨
  (∀ᶠ k in atTop,
    p k = (sophomoreTruncation (n k)).num ∧ q k = (sophomoreTruncation (n k)).den)

/-- A sequence of rational approximations `(p_k, q_k)` to `x` along `n_k → ∞` has approximation
error exponent `-(1 + o(1)) n_k log n_k`: there exists `o : ℕ → ℝ` tending to `0` such that
eventually `|x - p_k / q_k| = exp(-(1 + o(k)) * n_k * log n_k)`. -/
def HasApproxErrorExponent (x : ℝ) (n : ℕ → ℕ) (p : ℕ → ℤ) (q : ℕ → ℕ) : Prop :=
  ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
    ∀ᶠ k in atTop,
      |x - (p k : ℝ) / (q k : ℝ)| = Real.exp (-(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ))

/-- A sequence of rational approximations `(p_k, q_k)` attains the irrationality-measure upper
bound `B` for `x`: for every `ε > 0`, `|x - p_k / q_k| < 1 / q_k^(B - ε)` holds for infinitely
many indices `k`. -/
def AttainsIrrationalityBound (x : ℝ) (B : ℝ) (p : ℕ → ℤ) (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ᶠ k in atTop,
      |x - (p k : ℝ) / (q k : ℝ)| < 1 / ((q k : ℝ) ^ (B - ε))

/-- Formal statement of Conjecture 00000000167:
The irrationality measure of `S = ∑_{n ≥ 1} n^{-n}` satisfies `μ(S) ≤ 3`, and this bound is
attained by a sequence of rational approximations with denominators of the form `(n!)^n` and
approximation error exponent `-(1 + o(1)) n log n`. -/
def Conjecture167 : Prop :=
  irrationalityMeasure sophomoreDream ≤ 3 ∧
  ∃ (n : ℕ → ℕ) (p : ℕ → ℤ) (q : ℕ → ℕ),
    Tendsto n atTop atTop ∧
    HasFactorialPowDenominator n p q ∧
    HasApproxErrorExponent sophomoreDream n p q ∧
    AttainsIrrationalityBound sophomoreDream 3 p q

/-! ## Section 1: Basic properties of `irrationalityMeasure` -/

/-- For any real `x` and any odd prime `q ≥ 3`, there exists an integer `p` coprime to `q`
satisfying `0 < |x - p / q| ≤ 1 / q`. -/
lemma exists_coprime_approx_of_prime (x : ℝ) {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
      0 < |x - (p : ℝ) / (q : ℝ)| ∧ |x - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  by_cases hint : ∃ m : ℤ, (q : ℝ) * x = (m : ℝ)
  · rcases hint with ⟨m, hm⟩
    have hx : x = (m : ℝ) / (q : ℝ) := by
      rw [← hm, mul_div_cancel_left₀ _ hq_ne]
    by_cases hdvd : (q : ℤ) ∣ (m + 1)
    · refine ⟨m - 1, ?_, ?_, ?_⟩
      · rw [Nat.coprime_comm]
        refine hq.coprime_iff_not_dvd.mpr ?_
        intro h
        have h1 : (q : ℤ) ∣ (m - 1) := Int.ofNat_dvd_left.mpr h
        have h2 : (q : ℤ) ∣ ((m + 1) - (m - 1)) := dvd_sub hdvd h1
        have h3 : (q : ℤ) ∣ 2 := by simpa using h2
        have h4 : q ∣ 2 := Int.ofNat_dvd.mp h3
        have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h4
        omega
      · rw [hx]
        have : (m : ℝ) / (q : ℝ) - ((m - 1 : ℤ) : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
          push_cast; ring
        rw [this, abs_of_pos (one_div_pos.mpr hq_pos)]
        exact one_div_pos.mpr hq_pos
      · rw [hx]
        have : (m : ℝ) / (q : ℝ) - ((m - 1 : ℤ) : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
          push_cast; ring
        rw [this, abs_of_pos (one_div_pos.mpr hq_pos)]
    · refine ⟨m + 1, ?_, ?_, ?_⟩
      · rw [Nat.coprime_comm]
        refine hq.coprime_iff_not_dvd.mpr ?_
        intro h
        exact hdvd (Int.ofNat_dvd_left.mpr h)
      · rw [hx]
        have : (m : ℝ) / (q : ℝ) - ((m + 1 : ℤ) : ℝ) / (q : ℝ) = -(1 / (q : ℝ)) := by
          push_cast; ring
        rw [this, abs_neg, abs_of_pos (one_div_pos.mpr hq_pos)]
        exact one_div_pos.mpr hq_pos
      · rw [hx]
        have : (m : ℝ) / (q : ℝ) - ((m + 1 : ℤ) : ℝ) / (q : ℝ) = -(1 / (q : ℝ)) := by
          push_cast; ring
        rw [this, abs_neg, abs_of_pos (one_div_pos.mpr hq_pos)]
  · push Not at hint
    let m : ℤ := ⌊(q : ℝ) * x⌋
    have hlt1 : (m : ℝ) < (q : ℝ) * x :=
      lt_of_le_of_ne (Int.floor_le ((q : ℝ) * x)) (Ne.symm (hint m))
    have hlt2 : (q : ℝ) * x < ((m + 1 : ℤ) : ℝ) := by
      push_cast
      exact Int.lt_floor_add_one ((q : ℝ) * x)
    by_cases hdvd : (q : ℤ) ∣ m
    · refine ⟨m + 1, ?_, ?_, ?_⟩
      · rw [Nat.coprime_comm]
        refine hq.coprime_iff_not_dvd.mpr ?_
        intro h
        have h1 : (q : ℤ) ∣ (m + 1) := Int.ofNat_dvd_left.mpr h
        have h2 : (q : ℤ) ∣ ((m + 1) - m) := dvd_sub h1 hdvd
        have h3 : q ∣ 1 := Int.ofNat_dvd.mp (by simpa using h2)
        have hle : q ≤ 1 := Nat.le_of_dvd (by norm_num) h3
        omega
      · have hdiff : x - ((m + 1 : ℤ) : ℝ) / (q : ℝ) < 0 := by
          rw [sub_neg, lt_div_iff₀ hq_pos]; linarith
        exact abs_pos.mpr (ne_of_lt hdiff)
      · have hdiff1 : -1 < (q : ℝ) * x - ((m + 1 : ℤ) : ℝ) := by
          push_cast at hlt1 ⊢; linarith
        have hdiff2 : (q : ℝ) * x - ((m + 1 : ℤ) : ℝ) < 0 := by linarith
        have heq : x - ((m + 1 : ℤ) : ℝ) / (q : ℝ) =
            ((q : ℝ) * x - ((m + 1 : ℤ) : ℝ)) / (q : ℝ) := by
          rw [sub_div, mul_div_cancel_left₀ _ hq_ne]
        rw [heq, abs_div, abs_of_pos hq_pos, one_div]
        have habs : |(q : ℝ) * x - ((m + 1 : ℤ) : ℝ)| ≤ 1 := by
          rw [abs_of_neg hdiff2]; linarith
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hq_pos.le)
    · refine ⟨m, ?_, ?_, ?_⟩
      · rw [Nat.coprime_comm]
        refine hq.coprime_iff_not_dvd.mpr ?_
        intro h
        exact hdvd (Int.ofNat_dvd_left.mpr h)
      · have hdiff : 0 < x - (m : ℝ) / (q : ℝ) := by
          rw [sub_pos, div_lt_iff₀ hq_pos]; linarith
        exact abs_pos.mpr (ne_of_gt hdiff)
      · have hdiff1 : 0 < (q : ℝ) * x - (m : ℝ) := by linarith
        have hdiff2 : (q : ℝ) * x - (m : ℝ) < 1 := by
          push_cast at hlt2; linarith
        have heq : x - (m : ℝ) / (q : ℝ) = ((q : ℝ) * x - (m : ℝ)) / (q : ℝ) := by
          rw [sub_div, mul_div_cancel_left₀ _ hq_ne]
        rw [heq, abs_div, abs_of_pos hq_pos, one_div]
        have habs : |(q : ℝ) * x - (m : ℝ)| ≤ 1 := by
          rw [abs_of_pos hdiff1]; linarith
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hq_pos.le)

/-- Every real number `x` has irrationality measure `μ(x) ≥ 1`. -/
theorem one_le_irrationalityMeasure (x : ℝ) : (1 : ENNReal) ≤ irrationalityMeasure x := by
  refine le_sInf ?_
  rintro μ ⟨μ₀, _, rfl, hfin⟩
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  have hfin_q : ({ pq : ℤ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1.natAbs pq.2 ∧
      0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ₀) }.image Prod.snd).Finite :=
    hfin.image Prod.snd
  rcases hfin_q.bddAbove with ⟨B, hB⟩
  rcases Nat.exists_infinite_primes (max B 2 + 1) with ⟨q, hq_ge, hq_prime⟩
  have hq3 : 3 ≤ q := by omega
  rcases exists_coprime_approx_of_prime x hq_prime hq3 with ⟨p, hcop, hpos, hle⟩
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hrpow : ((q : ℝ) ^ μ₀) < (q : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hlt
  have hrpow_pos : 0 < (q : ℝ) ^ μ₀ := Real.rpow_pos_of_pos (by linarith) μ₀
  have hstrict : 1 / (q : ℝ) < 1 / ((q : ℝ) ^ μ₀) :=
    one_div_lt_one_div_of_lt hrpow_pos hrpow
  have hmem : (p, q) ∈ { pq : ℤ × ℕ | 0 < pq.2 ∧ Nat.Coprime pq.1.natAbs pq.2 ∧
      0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ₀) } := by
    refine ⟨by omega, hcop, hpos, lt_of_le_of_lt hle hstrict⟩
  have hq_le_B : q ≤ B := hB ⟨(p, q), hmem, rfl⟩
  omega

/-- Sanity check on `irrationalityMeasure`: every rational number `r ∈ ℚ` has irrationality
measure `μ(r) = 1`. -/
theorem irrationalityMeasure_rat (r : ℚ) : irrationalityMeasure (r : ℝ) = 1 := by
  refine le_antisymm ?_ (one_le_irrationalityMeasure (r : ℝ))
  rw [← ENNReal.ofReal_one]
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro y hy
  by_cases htop : y = ⊤
  · rw [htop]; exact le_top
  · lift y to NNReal using htop
    have hy_gt1 : (1 : ℝ) < (y : ℝ) := by
      by_contra! hle
      have : (y : ENNReal) ≤ ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hle
      exact not_le_of_gt hy this
    let μ₀ : ℝ := (y : ℝ)
    have hμ₀_gt1 : 1 < μ₀ := hy_gt1
    have hy_eq : (y : ENNReal) = ENNReal.ofReal μ₀ := (ENNReal.ofReal_coe_nnreal).symm
    rw [hy_eq]
    refine sInf_le ⟨μ₀, by linarith, rfl, ?_⟩
    let ε : ℝ := μ₀ - 1
    have hε : 0 < ε := by dsimp [ε]; linarith
    let Q : ℕ := Nat.ceil ((r.den : ℝ) ^ (1 / ε)) + 1
    let P : ℕ := Q * (r.num.natAbs + r.den + 2)
    let box : Finset (ℤ × ℕ) := Finset.Icc (-(P : ℤ)) (P : ℤ) ×ˢ Finset.Icc 0 Q
    refine box.finite_toSet.subset ?_
    rintro ⟨p, q⟩ ⟨hq_pos, _, hne0, hlt⟩
    dsimp [box]
    rw [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Finset.coe_Icc]
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have hr_cast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    have hdiff_eq : (r : ℝ) - (p : ℝ) / (q : ℝ) =
        ((r.num * (q : ℤ) - p * (r.den : ℤ) : ℤ) : ℝ) / ((r.den : ℝ) * (q : ℝ)) := by
      rw [hr_cast, div_sub_div _ _ (ne_of_gt hden_pos) (ne_of_gt hq_real_pos)]
      push_cast
      ring
    have hnum_ne : r.num * (q : ℤ) - p * (r.den : ℤ) ≠ 0 := by
      intro hzero
      rw [hdiff_eq, hzero, Int.cast_zero, zero_div, abs_zero] at hne0
      exact lt_irrefl 0 hne0
    have hnum_ge1 : (1 : ℝ) ≤ |((r.num * (q : ℤ) - p * (r.den : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |r.num * (q : ℤ) - p * (r.den : ℤ)| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hlower : 1 / ((r.den : ℝ) * (q : ℝ)) ≤ |(r : ℝ) - (p : ℝ) / (q : ℝ)| := by
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hden_pos hq_real_pos)]
      exact div_le_div_of_nonneg_right hnum_ge1 (mul_pos hden_pos hq_real_pos).le
    have hcomb : 1 / ((r.den : ℝ) * (q : ℝ)) < 1 / ((q : ℝ) ^ μ₀) :=
      lt_of_le_of_lt hlower hlt
    have hrpow_lt : (q : ℝ) ^ μ₀ < (r.den : ℝ) * (q : ℝ) := by
      have hpos1 : 0 < (q : ℝ) ^ μ₀ := Real.rpow_pos_of_pos hq_real_pos μ₀
      have hpos2 : 0 < (r.den : ℝ) * (q : ℝ) := mul_pos hden_pos hq_real_pos
      exact (one_div_lt_one_div hpos2 hpos1).mp hcomb
    have hq_eps_lt : (q : ℝ) ^ ε < (r.den : ℝ) := by
      have hsplit : (q : ℝ) ^ μ₀ = (q : ℝ) ^ ε * (q : ℝ) := by
        have : μ₀ = ε + 1 := by dsimp [ε]; ring
        rw [this, Real.rpow_add hq_real_pos, Real.rpow_one]
      rw [hsplit] at hrpow_lt
      exact lt_of_mul_lt_mul_right hrpow_lt hq_real_pos.le
    have hq_le_Q : q ≤ Q := by
      have h1 : (q : ℝ) = ((q : ℝ) ^ ε) ^ (1 / ε) := by
        rw [← Real.rpow_mul hq_real_pos.le, mul_one_div_cancel (ne_of_gt hε), Real.rpow_one]
      have h2 : ((q : ℝ) ^ ε) ^ (1 / ε) ≤ (r.den : ℝ) ^ (1 / ε) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hq_real_pos.le ε) hq_eps_lt.le (by positivity)
      have h3 : (q : ℝ) ≤ (Q : ℝ) := by
        dsimp [Q]
        have hceil := Nat.le_ceil ((r.den : ℝ) ^ (1 / ε))
        push_cast
        linarith
      exact_mod_cast h3
    have hp_abs_le : |p| ≤ (P : ℤ) := by
      have h1 : |(r : ℝ) - (p : ℝ) / (q : ℝ)| < 1 := by
        have hq_pow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ μ₀ :=
          Real.one_le_rpow (by exact_mod_cast hq_pos) (by linarith)
        have : 1 / ((q : ℝ) ^ μ₀) ≤ 1 := div_le_one_of_le₀ hq_pow_ge1 (by positivity)
        linarith
      have h2 : |(p : ℝ)| < (q : ℝ) * (|(r : ℝ)| + 1) := by
        have hsub : |(p : ℝ) / (q : ℝ)| - |(r : ℝ)| ≤ |(r : ℝ) - (p : ℝ) / (q : ℝ)| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub _ _
        have hdiv_lt : |(p : ℝ)| / (q : ℝ) < |(r : ℝ)| + 1 := by
          rw [abs_div, abs_of_pos hq_real_pos] at hsub
          linarith
        linarith [(div_lt_iff₀ hq_real_pos).mp hdiv_lt]
      have hr_le : |(r : ℝ)| ≤ (r.num.natAbs : ℝ) := by
        rw [hr_cast, abs_div, abs_of_pos hden_pos]
        have hnum_abs : |(r.num : ℝ)| = (r.num.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hnum_abs]
        exact div_le_self (by positivity) (by exact_mod_cast r.den_pos)
      have hp_real : |(p : ℝ)| ≤ (P : ℝ) := by
        dsimp [P]
        have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq_le_Q
        have hden1 : (0 : ℝ) ≤ (r.den : ℝ) := by positivity
        push_cast
        nlinarith
      have hp_cast : ((|p| : ℤ) : ℝ) ≤ (P : ℝ) := by
        simpa using hp_real
      exact_mod_cast hp_cast
    refine ⟨?_, ⟨Nat.zero_le q, hq_le_Q⟩⟩
    rw [Set.mem_Icc]
    exact abs_le.mp hp_abs_le

/-! ## Section 2: Convergence of `sophomoreDream` and truncation error asymptotics -/

/-- Explicit equivalence `ℕ ≃ ℕ+` given by `k ↦ k + 1`. -/
def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := n.1 - 1
  left_inv k := by simp
  right_inv n := PNat.eq (Nat.sub_add_cancel n.2)

@[simp]
lemma coe_natEquivPNat (k : ℕ) : ((natEquivPNat k : ℕ+) : ℕ) = k + 1 := rfl

lemma two_pow_le_succ_pow_succ (k : ℕ) : 2 ^ k ≤ (k + 1) ^ (k + 1) := by
  cases k with
  | zero => simp
  | succ m =>
    calc
      2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_left (by omega) (m + 2)

/-- The shifted series `k ↦ (k + 1)^{-(k + 1)}` is summable over `ℕ`. -/
theorem summable_sophomore_nat :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_geometric_two
  · positivity
  · rw [zpow_neg, zpow_natCast, one_div_pow]
    have hpow : (2 : ℝ) ^ k ≤ (k + 1 : ℝ) ^ (k + 1) := by
      exact_mod_cast two_pow_le_succ_pow_succ k
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simpa [one_div] using inv_anti₀ h2pos hpow

/-- The defining series `∑_{n : ℕ+} n^{-n}` of `sophomoreDream` is summable. -/
theorem sophomoreDream_summable :
    Summable (fun n : ℕ+ => (n : ℝ) ^ (-(n : ℤ))) := by
  rw [← natEquivPNat.summable_iff]
  refine summable_sophomore_nat.congr (fun k => ?_)
  dsimp [Function.comp]
  exact congr_arg₂ _ (by exact_mod_cast (coe_natEquivPNat k).symm)
    (congr_arg Neg.neg (by exact_mod_cast (coe_natEquivPNat k).symm))

lemma sophomoreDream_eq_tsum_nat :
    sophomoreDream = ∑' k : ℕ, ((k + 1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
  rw [sophomoreDream, ← natEquivPNat.tsum_eq]
  refine tsum_congr (fun k => ?_)
  exact congr_arg₂ _ (by exact_mod_cast coe_natEquivPNat k)
    (congr_arg Neg.neg (by exact_mod_cast coe_natEquivPNat k))

lemma cast_sophomoreTruncation (n : ℕ) :
    (sophomoreTruncation n : ℝ) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
  induction n with
  | zero =>
    simp [sophomoreTruncation]
  | succ m ih =>
    rw [sophomoreTruncation] at ih ⊢
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, Rat.cast_add, ih, Finset.sum_range_succ, add_comm]
    simp

/-- Every truncation `S_n = ∑_{k=1}^n k^{-k}` can be written as an integer divided by `(n!)^n`. -/
theorem sophomoreTruncation_eq_div_factorial_pow (n : ℕ) :
    ∃ P : ℤ, sophomoreTruncation n = (P : ℚ) / (((Nat.factorial n) ^ n : ℕ) : ℚ) := by
  let D : ℕ := (Nat.factorial n) ^ n
  have hD_pos : 0 < D := pow_pos (Nat.factorial_pos n) n
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hdvd : ∀ k ∈ Finset.Icc 1 n, k ^ k ∣ D := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : k ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hk.2
    have h2 : k ^ k ∣ (Nat.factorial n) ^ k := pow_dvd_pow_of_dvd h1 k
    have h3 : (Nat.factorial n) ^ k ∣ (Nat.factorial n) ^ n := pow_dvd_pow _ hk.2
    exact dvd_trans h2 h3
  refine ⟨∑ k ∈ Finset.Icc 1 n, ((D / (k ^ k) : ℕ) : ℤ), ?_⟩
  rw [eq_div_iff hD_ne, sophomoreTruncation, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk_mem := Finset.mem_Icc.mp hk
  have hk_pos : 0 < k ^ k := pow_pos (by omega) k
  have hk_ne : ((k : ℚ) ^ k) ≠ 0 := by exact_mod_cast (ne_of_gt hk_pos)
  have hmul : (D / (k ^ k)) * (k ^ k) = D := Nat.div_mul_cancel (hdvd k hk)
  have hq : ((k : ℚ) ^ (-(k : ℤ))) * (D : ℚ) = ((D / (k ^ k) : ℕ) : ℚ) := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_eq_iff hk_ne]
    exact_mod_cast hmul.symm
  exact hq

/-- Tight two-sided bounds on the truncation error `S - S_n`:
`(n + 1)^{-(n + 1)} ≤ S - S_n ≤ 2 * (n + 1)^{-(n + 1)}` for all `n ≥ 1`. -/
theorem sophomoreTruncation_tail_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℝ) ^ (n + 1))⁻¹ ≤ sophomoreDream - (sophomoreTruncation n : ℝ) ∧
    sophomoreDream - (sophomoreTruncation n : ℝ) ≤ 2 * ((n + 1 : ℝ) ^ (n + 1))⁻¹ := by
  let f : ℕ → ℝ := fun k => ((k + 1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
  have hf_eq : ∀ k : ℕ, f k = ((k + 1 : ℝ) ^ (k + 1))⁻¹ := by
    intro k
    dsimp [f]
    rw [zpow_neg]
    norm_cast
  have hf_sum : Summable f := summable_sophomore_nat
  have hdecomp : sophomoreDream - (sophomoreTruncation n : ℝ) = ∑' m : ℕ, f (m + n) := by
    rw [sophomoreDream_eq_tsum_nat, cast_sophomoreTruncation]
    have hsplit := hf_sum.sum_add_tsum_nat_add n
    linarith
  rw [hdecomp]
  have hf_shift : Summable (fun m : ℕ => f (m + n)) := hf_sum.comp_injective (add_left_injective n)
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f (m + n) := fun m => by rw [hf_eq]; positivity
  constructor
  · have h0 : f (0 + n) ≤ ∑' m : ℕ, f (m + n) :=
      hf_shift.le_tsum 0 (fun m _ => hf_nonneg m)
    simpa [hf_eq] using h0
  · have hdom : ∀ m : ℕ, f (m + n) ≤ f n * ((1 / 2 : ℝ) ^ m) := by
      intro m
      rw [hf_eq, hf_eq, one_div_pow]
      have hpow_nat : (n + 1) ^ (n + 1) * 2 ^ m ≤ (m + n + 1) ^ (m + n + 1) := by
        calc
          (n + 1) ^ (n + 1) * 2 ^ m
            ≤ (n + 1) ^ (n + 1) * (n + 1) ^ m :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
          _ = (n + 1) ^ (m + n + 1) := by rw [← pow_add]; ring_nf
          _ ≤ (m + n + 1) ^ (m + n + 1) :=
              Nat.pow_le_pow_left (by omega) (m + n + 1)
      have hpow_real :
          ((n + 1 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ m) ≤ ((m + n + 1 : ℝ) ^ (m + n + 1)) := by
        exact_mod_cast hpow_nat
      have hpos_lhs : 0 < ((n + 1 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ m) := by positivity
      have hinv := inv_anti₀ hpos_lhs hpow_real
      have hcast : ((m + n : ℕ) + 1 : ℝ) = (m + n + 1 : ℝ) := by push_cast; ring
      rw [hcast, one_div]
      rw [mul_inv] at hinv
      exact hinv
    have hsum_geom : Summable (fun m : ℕ => f n * ((1 / 2 : ℝ) ^ m)) :=
      summable_geometric_two.mul_left (f n)
    calc
      (∑' m : ℕ, f (m + n))
        ≤ ∑' m : ℕ, f n * ((1 / 2 : ℝ) ^ m) := hf_shift.tsum_le_tsum hdom hsum_geom
      _ = f n * ∑' m : ℕ, ((1 / 2 : ℝ) ^ m) := tsum_mul_left
      _ = 2 * ((n + 1 : ℝ) ^ (n + 1))⁻¹ := by
        rw [tsum_geometric_two, hf_eq, mul_comm]

/-- Positive verification: the series truncations `S_n = ∑_{k=1}^n k^{-k}` genuinely have
approximation error exponent `-(1 + o(1)) n log n`, i.e.
`log |S - S_n| / (n log n) → -1` as `n → ∞`. -/
theorem sophomoreTruncation_log_error_tendsto :
    Tendsto (fun n : ℕ =>
      Real.log |sophomoreDream - (sophomoreTruncation n : ℝ)| /
        ((n : ℝ) * Real.log (n : ℝ))) atTop (nhds (-1)) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_n : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv_log : Tendsto (fun n : ℕ => (2 * Real.log 2) / Real.log (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * Real.log 2)).mul (tendsto_inv_atTop_zero.comp hlog_atTop)
  have hlow_tendsto :
      Tendsto (fun n : ℕ => -1 - (1 : ℝ) / (n : ℝ) - (2 * Real.log 2) / Real.log (n : ℝ))
        atTop (nhds (-1)) := by
    have h1 : Tendsto (fun n : ℕ => -1 - (1 : ℝ) / (n : ℝ)) atTop (nhds (-1 - 0)) :=
      tendsto_const_nhds.sub hinv_n
    have h2 := h1.sub hinv_log
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    rcases sophomoreTruncation_tail_bounds hn1 with ⟨hlo, hhi⟩
    have hbase_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (n + 1) := by positivity
    have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ) ^ (n + 1))⁻¹ := inv_pos.mpr hbase_pos
    have herr_pos : 0 < sophomoreDream - (sophomoreTruncation n : ℝ) := lt_of_lt_of_le hinv_pos hlo
    rw [abs_of_pos herr_pos]
    have hlog_lo : -((n + 1 : ℝ) * Real.log (n + 1 : ℝ)) ≤
        Real.log (sophomoreDream - (sophomoreTruncation n : ℝ)) := by
      have h := Real.log_le_log hinv_pos hlo
      rw [Real.log_inv, Real.log_pow] at h
      push_cast at h
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
    have hlog_succ : Real.log (n + 1 : ℝ) ≤ Real.log (n : ℝ) + Real.log 2 := by
      have hle2n : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + 1 ≤ 2 * n := by omega
        exact_mod_cast this
      calc
        Real.log (n + 1 : ℝ) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hle2n
        _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hn_pos)
        _ = Real.log (n : ℝ) + Real.log 2 := add_comm _ _
    have hnum_ge :
        -((n + 1 : ℝ) * (Real.log (n : ℝ) + Real.log 2)) ≤
          Real.log (sophomoreDream - (sophomoreTruncation n : ℝ)) := by
      have : (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤
          (n + 1 : ℝ) * (Real.log (n : ℝ) + Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_succ (by positivity)
      linarith
    rw [le_div_iff₀ hden_pos]
    have hle2n_real : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : n + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcalc :
        (-1 - 1 / (n : ℝ) - (2 * Real.log 2) / Real.log (n : ℝ)) *
          ((n : ℝ) * Real.log (n : ℝ)) =
        -((n : ℝ) * Real.log (n : ℝ) + Real.log (n : ℝ) + 2 * (n : ℝ) * Real.log 2) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hlogn_pos]
      ring
    rw [hcalc]
    have hmul2 : (n + 1 : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hle2n_real hlog2_pos
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    rcases sophomoreTruncation_tail_bounds hn1 with ⟨hlo, hhi⟩
    have hbase_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (n + 1) := by positivity
    have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ) ^ (n + 1))⁻¹ := inv_pos.mpr hbase_pos
    have herr_pos : 0 < sophomoreDream - (sophomoreTruncation n : ℝ) := lt_of_lt_of_le hinv_pos hlo
    rw [abs_of_pos herr_pos]
    have hlog_hi : Real.log (sophomoreDream - (sophomoreTruncation n : ℝ)) ≤
        Real.log 2 - (n + 1 : ℝ) * Real.log (n + 1 : ℝ) := by
      have h := Real.log_le_log herr_pos hhi
      rw [Real.log_mul (by norm_num) (ne_of_gt hinv_pos), Real.log_inv, Real.log_pow] at h
      push_cast at h
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlogn_le_succ : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℝ) :=
      Real.log_le_log hn_pos (by linarith)
    have hmul_le : (n + 1 : ℝ) * Real.log (n : ℝ) ≤ (n + 1 : ℝ) * Real.log (n + 1 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn_le_succ (by positivity)
    rw [div_le_iff₀ hden_pos]
    linarith

/-- Positive verification: the reduced truncation sequence `S_n` satisfies
`HasApproxErrorExponent sophomoreDream id ...`. -/
theorem sophomoreTruncation_hasApproxErrorExponent :
    HasApproxErrorExponent sophomoreDream id
      (fun n => (sophomoreTruncation n).num) (fun n => (sophomoreTruncation n).den) := by
  refine ⟨fun n =>
    -(Real.log |sophomoreDream - (sophomoreTruncation n : ℝ)| /
      ((n : ℝ) * Real.log (n : ℝ))) - 1, ?_, ?_⟩
  · have h := sophomoreTruncation_log_error_tendsto.neg.sub_const 1
    simpa using h
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hrat : ((sophomoreTruncation n).num : ℝ) / ((sophomoreTruncation n).den : ℝ) =
        (sophomoreTruncation n : ℝ) := by
      exact_mod_cast Rat.num_div_den (sophomoreTruncation n)
    rw [hrat]
    rcases sophomoreTruncation_tail_bounds (by omega : 1 ≤ n) with ⟨hlo, _⟩
    have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ) ^ (n + 1))⁻¹ := by positivity
    have herr_pos : 0 < |sophomoreDream - (sophomoreTruncation n : ℝ)| :=
      abs_pos.mpr (ne_of_gt (lt_of_lt_of_le hinv_pos hlo))
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    dsimp [id]
    have hexp_arg :
        -(1 + (-(Real.log |sophomoreDream - (sophomoreTruncation n : ℝ)| /
          ((n : ℝ) * Real.log (n : ℝ))) - 1)) * (n : ℝ) * Real.log (n : ℝ) =
        Real.log |sophomoreDream - (sophomoreTruncation n : ℝ)| := by
      field_simp [hn_ne, hlogn_ne]
      ring
    rw [hexp_arg, Real.exp_log herr_pos]

/-! ## Section 3: Super-`n log n` growth of `(n!)^n` and `(sophomoreTruncation n).den` -/

/-- Recursive falling product `a * (a - 1) * ... * (a - r + 1)`. -/
def descProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, r + 1 => (a + 1) * descProd a r

lemma descProd_le_factorial : ∀ a r : ℕ, descProd a r ≤ Nat.factorial a
  | a, 0 => by
    rw [descProd]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero a)
  | 0, _ + 1 => Nat.zero_le _
  | a + 1, r + 1 => by
    rw [descProd, Nat.factorial_succ]
    exact Nat.mul_le_mul_left (a + 1) (descProd_le_factorial a r)

lemma pow_le_descProd (b : ℕ) : ∀ r a : ℕ, r + b ≤ a → b ^ r ≤ descProd a r
  | 0, _, _ => by simp [descProd]
  | r + 1, 0, h => by omega
  | r + 1, a + 1, h => by
    rw [pow_succ', descProd]
    exact Nat.mul_le_mul (by omega) (pow_le_descProd b r a (by omega))

/-- Elementary polynomial lower bound on factorials: `m^K ≤ m!` for all `m ≥ 4K + 6`. -/
theorem pow_le_factorial (K : ℕ) {m : ℕ} (hm : 4 * K + 6 ≤ m) :
    m ^ K ≤ Nat.factorial m := by
  let q : ℕ := m / 2
  have hq3 : 3 ≤ q := by omega
  have hm_le_q2 : m ≤ q ^ 2 := by
    have h1 : m ≤ 2 * q + 1 := by omega
    nlinarith
  have hrq : 2 * K + q ≤ m := by omega
  calc
    m ^ K ≤ (q ^ 2) ^ K := Nat.pow_le_pow_left hm_le_q2 K
    _ = q ^ (2 * K) := by rw [← pow_mul]
    _ ≤ descProd m (2 * K) := pow_le_descProd q (2 * K) m hrq
    _ ≤ Nat.factorial m := descProd_le_factorial m (2 * K)

/-- Super-exponential bound on `(m!)^m`: `m^(K * m) ≤ (m!)^m` for all `m ≥ 4K + 6`. -/
theorem pow_km_le_factorial_pow (K : ℕ) {m : ℕ} (hm : 4 * K + 6 ≤ m) :
    m ^ (K * m) ≤ (Nat.factorial m) ^ m := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (pow_le_factorial K hm) m

lemma prime_not_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : Nat.Prime p)
    (s : Finset α) (g : α → ℕ) (hg : ∀ x ∈ s, ¬ (p ∣ g x)) :
    ¬ (p ∣ ∏ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hp.dvd_mul.mp hd with hda | hds
    · exact hg a (Finset.mem_insert_self a s) hda
    · exact ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) hds

/-- For any prime `p` with `p ≤ n < p^2`, the reduced denominator of `sophomoreTruncation n`
is divisible by `p^((n / p) * p)`. -/
theorem prime_pow_dvd_sophomoreTruncation_den {p n : ℕ}
    (hp : Nat.Prime p) (hpn : p ≤ n) (hnp2 : n < p ^ 2) :
    p ^ ((n / p) * p) ∣ (sophomoreTruncation n).den := by
  let M : ℕ := n / p
  have hp_pos : 0 < p := hp.pos
  have hM_pos : 1 ≤ M := Nat.div_pos hpn hp_pos
  have hM_lt_p : M < p := by
    rw [Nat.div_lt_iff_lt_mul hp_pos]
    simpa [sq] using hnp2
  have hMp_le_n : M * p ≤ n := Nat.div_mul_le_self n p
  have hMp_pos : 1 ≤ M * p := by nlinarith
  let u : ℕ → ℕ := fun k => if p ∣ k then k / p else k
  have hu_not_dvd : ∀ k ∈ Finset.Icc 1 n, ¬ (p ∣ u k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    dsimp [u]
    split_ifs with hd
    · intro hd2
      rcases hd with ⟨c, rfl⟩
      rw [Nat.mul_div_right _ hp_pos] at hd2
      rcases hd2 with ⟨d, rfl⟩
      have hd_pos : 1 ≤ d := by
        by_contra! hd0
        have : d = 0 := by omega
        subst this
        simp at hk
      have : p ^ 2 ≤ p * (p * d) := by nlinarith
      omega
    · exact hd
  let W : ℕ := ∏ k ∈ Finset.Icc 1 n, (u k) ^ k
  have hW_not_dvd : ¬ (p ∣ W) := by
    refine prime_not_dvd_finset_prod hp (Finset.Icc 1 n) (fun k => (u k) ^ k) ?_
    intro k hk hdk
    exact hu_not_dvd k hk (hp.dvd_of_dvd_pow hdk)
  have hu_pow_dvd_W : ∀ k ∈ Finset.Icc 1 n, (u k) ^ k ∣ W :=
    fun k hk => Finset.dvd_prod_of_mem (fun j => (u j) ^ j) hk
  have hterm_dvd : ∀ k ∈ Finset.Icc 1 n, k ^ k ∣ p ^ (M * p) * W := by
    intro k hk
    have huW := hu_pow_dvd_W k hk
    rw [Finset.mem_Icc] at hk
    dsimp [u] at huW
    split_ifs at huW with hd
    · have hk_eq : p * (k / p) = k := Nat.mul_div_cancel' hd
      have hk_le : k ≤ M * p := by
        have hdiv_le : k / p ≤ M := Nat.div_le_div_right hk.2
        calc k = (k / p) * p := by rw [mul_comm, hk_eq]
          _ ≤ M * p := Nat.mul_le_mul_right p hdiv_le
      have hkk : k ^ k = p ^ k * (k / p) ^ k := by
        calc k ^ k = (p * (k / p)) ^ k := by rw [hk_eq]
          _ = p ^ k * (k / p) ^ k := mul_pow p (k / p) k
      rw [hkk]
      exact mul_dvd_mul (pow_dvd_pow p hk_le) huW
    · exact dvd_mul_of_dvd_right huW _
  let term : ℕ → ℕ := fun k => (p ^ (M * p) * W) / (k ^ k)
  let N : ℕ := ∑ k ∈ Finset.Icc 1 n, term k
  have hMp_mem : M * p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hMp_pos, hMp_le_n⟩
  have hterm_Mp : ¬ (p ∣ term (M * p)) := by
    dsimp [term]
    have hdMp : p ∣ M * p := dvd_mul_left p M
    have huMp : u (M * p) = M := by
      simp only [u, hdMp, ↓reduceIte, Nat.mul_div_left M hp_pos]
    have huW : M ^ (M * p) ∣ W := by
      simpa [huMp] using hu_pow_dvd_W (M * p) hMp_mem
    rcases huW with ⟨Q, hW_eq⟩
    have hpow_eq : (M * p) ^ (M * p) = p ^ (M * p) * M ^ (M * p) := by
      rw [mul_pow, mul_comm]
    have hpos_denom : 0 < (M * p) ^ (M * p) := pow_pos (by omega) _
    have hquot : (p ^ (M * p) * W) / ((M * p) ^ (M * p)) = Q := by
      rw [hW_eq, hpow_eq]
      have : p ^ (M * p) * (M ^ (M * p) * Q) = Q * (p ^ (M * p) * M ^ (M * p)) := by ring
      rw [this, ← hpow_eq]
      exact Nat.mul_div_left Q hpos_denom
    rw [hquot]
    intro hpQ
    apply hW_not_dvd
    rw [hW_eq]
    exact dvd_mul_of_dvd_right hpQ _
  have hterm_other : ∀ k ∈ (Finset.Icc 1 n).erase (M * p), p ∣ term k := by
    intro k hk
    have hk_ne : k ≠ M * p := (Finset.mem_erase.mp hk).1
    have hk_mem : k ∈ Finset.Icc 1 n := (Finset.mem_erase.mp hk).2
    have huW := hu_pow_dvd_W k hk_mem
    rcases huW with ⟨Q, hW_eq⟩
    rw [Finset.mem_Icc] at hk_mem
    dsimp [term]
    by_cases hd : p ∣ k
    · have hu_eq : u k = k / p := by simp only [u, hd, ↓reduceIte]
      rw [hu_eq] at hW_eq
      have hk_eq : p * (k / p) = k := Nat.mul_div_cancel' hd
      have hdiv_le : k / p ≤ M := Nat.div_le_div_right hk_mem.2
      have hdiv_lt : k / p < M := by
        refine lt_of_le_of_ne hdiv_le ?_
        intro heq
        apply hk_ne
        calc k = (k / p) * p := by rw [mul_comm, hk_eq]
          _ = M * p := by rw [heq]
      have hk_lt : k < M * p := by
        calc k = (k / p) * p := by rw [mul_comm, hk_eq]
          _ < M * p := Nat.mul_lt_mul_of_pos_right hdiv_lt hp_pos
      have hkk : k ^ k = p ^ k * (k / p) ^ k := by
        calc k ^ k = (p * (k / p)) ^ k := by rw [hk_eq]
          _ = p ^ k * (k / p) ^ k := mul_pow p (k / p) k
      have hpos_kk : 0 < k ^ k := pow_pos (by omega) k
      have hrew : p ^ (M * p) * W = (p ^ (M * p - k) * Q) * (k ^ k) := by
        rw [hW_eq, hkk]
        have hexp : p ^ (M * p) = p ^ (M * p - k) * p ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
        rw [hexp]
        ring
      rw [hrew, Nat.mul_div_left _ hpos_kk]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) Q
    · have hu_eq : u k = k := by simp only [u, hd, ↓reduceIte]
      rw [hu_eq] at hW_eq
      have hpos_kk : 0 < k ^ k := pow_pos (by omega) k
      have hrew : p ^ (M * p) * W = (p ^ (M * p) * Q) * (k ^ k) := by
        rw [hW_eq]; ring
      rw [hrew, Nat.mul_div_left _ hpos_kk]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) Q
  have hN_not_dvd : ¬ (p ∣ N) := by
    intro hpN
    have hsplit : N = term (M * p) + ∑ k ∈ (Finset.Icc 1 n).erase (M * p), term k := by
      dsimp [N]
      rw [← Finset.add_sum_erase _ _ hMp_mem]
    have hsum_dvd : p ∣ ∑ k ∈ (Finset.Icc 1 n).erase (M * p), term k :=
      Finset.dvd_sum hterm_other
    rw [hsplit] at hpN
    exact hterm_Mp ((Nat.dvd_add_iff_left hsum_dvd).mpr hpN)
  have hrat_eq : ((p ^ (M * p) * W : ℕ) : ℚ) * sophomoreTruncation n = (N : ℚ) := by
    dsimp [N, sophomoreTruncation]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_pos : 0 < k ^ k := pow_pos (by omega) k
    have hk_ne : ((k : ℚ) ^ k) ≠ 0 := by exact_mod_cast (ne_of_gt hk_pos)
    have hmul : term k * (k ^ k) = p ^ (M * p) * W := Nat.div_mul_cancel (hterm_dvd k hk)
    rw [zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀ hk_ne]
    exact_mod_cast hmul.symm
  let r : ℚ := sophomoreTruncation n
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hint_eq : ((p ^ (M * p) * W : ℕ) : ℤ) * r.num = (N : ℤ) * (r.den : ℤ) := by
    have hq1 : ((p ^ (M * p) * W : ℕ) : ℚ) * r = (N : ℚ) := hrat_eq
    rw [← Rat.num_div_den r, mul_div_assoc', div_eq_iff hden_ne] at hq1
    exact_mod_cast hq1
  have hnat_eq : p ^ (M * p) * (W * r.num.natAbs) = N * r.den := by
    have h := congr_arg Int.natAbs hint_eq
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Int.natAbs_natCast, Nat.mul_assoc] at h
    exact h
  have hdvd_prod : p ^ (M * p) ∣ N * r.den := ⟨W * r.num.natAbs, hnat_eq.symm⟩
  have hcop : Nat.Coprime (p ^ (M * p)) N :=
    (hp.coprime_iff_not_dvd.mpr hN_not_dvd).pow_left (M * p)
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

lemma coprime_finset_prod_left {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ s, Nat.Coprime (g x) b) : Nat.Coprime (∏ x ∈ s, g x) b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_left
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma prod_prime_pow_dvd_of_strictAnti (D : ℕ) (P E : ℕ → ℕ) :
    ∀ r : ℕ,
      (∀ j < r, Nat.Prime (P j) ∧ (P j) ^ (E j) ∣ D) →
      (∀ i j, i < j → j < r → P j < P i) →
      (∏ j ∈ Finset.range r, (P j) ^ (E j)) ∣ D
  | 0, _, _ => by simp
  | r + 1, hP, hanti => by
    rw [Finset.prod_range_succ]
    have hd1 : (∏ j ∈ Finset.range r, (P j) ^ (E j)) ∣ D :=
      prod_prime_pow_dvd_of_strictAnti D P E r
        (fun j hj => hP j (by omega)) (fun i j hij hjr => hanti i j hij (by omega))
    have hd2 : (P r) ^ (E r) ∣ D := (hP r (by omega)).2
    have hcop : Nat.Coprime (∏ j ∈ Finset.range r, (P j) ^ (E j)) ((P r) ^ (E r)) := by
      refine coprime_finset_prod_left (Finset.range r) (fun j => (P j) ^ (E j)) ((P r) ^ (E r)) ?_
      intro j hj
      rw [Finset.mem_range] at hj
      have hpj : Nat.Prime (P j) := (hP j (by omega)).1
      have hpr : Nat.Prime (P r) := (hP r (by omega)).1
      have hne : P j ≠ P r := ne_of_gt (hanti j r hj (by omega))
      exact ((Nat.coprime_primes hpj hpr).mpr hne).pow (E j) (E r)
    exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2

/-- Super-exponential lower bound on the reduced denominator of `sophomoreTruncation n`:
for every `K ∈ ℕ` and all `n ≥ 4^(4K + 1)`, `n^(K * n) ≤ (sophomoreTruncation n).den`. -/
theorem pow_kn_le_sophomoreTruncation_den (K : ℕ) {n : ℕ} (hn : 4 ^ (4 * K + 1) ≤ n) :
    n ^ (K * n) ≤ (sophomoreTruncation n).den := by
  have hn_pos : 1 ≤ n := by
    have : 1 ≤ 4 ^ (4 * K + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  let m : ℕ → ℕ := fun j => n / (2 ^ (j + 1))
  have hm_pos : ∀ j < 4 * K, m j ≠ 0 := by
    intro j hj
    dsimp [m]
    have hB_le : 2 ^ (j + 1) ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4B2 : 4 * (2 ^ (4 * K)) ^ 2 = 4 ^ (4 * K + 1) := by
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      calc 4 * (2 ^ (4 * K)) ^ 2 = 4 * ((2 ^ 2) ^ (4 * K)) := by
            rw [← pow_mul, mul_comm (4 * K) 2, pow_mul]
        _ = 4 * 4 ^ (4 * K) := by rw [h22]
        _ = 4 ^ (4 * K + 1) := (pow_succ' 4 (4 * K)).symm
    have hn_ge : 2 ^ (j + 1) ≤ n := by
      have h1 : 2 ^ (4 * K) ≤ 4 * (2 ^ (4 * K)) ^ 2 := by
        have : 1 ≤ 2 ^ (4 * K) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      omega
    have hdiv : 1 ≤ n / (2 ^ (j + 1)) := Nat.div_pos hn_ge (by positivity)
    omega
  have hex_prime : ∀ j : ℕ, ∃ p : ℕ,
      (j < 4 * K → Nat.Prime p ∧ m j < p ∧ p ≤ 2 * m j) := by
    intro j
    by_cases hj : j < 4 * K
    · rcases Nat.exists_prime_lt_and_le_two_mul (m j) (hm_pos j hj) with ⟨p, hp1, hp2, hp3⟩
      exact ⟨p, fun _ => ⟨hp1, hp2, hp3⟩⟩
    · exact ⟨2, fun h => False.elim (hj h)⟩
  choose P hP using hex_prime
  let E : ℕ → ℕ := fun j => (n / P j) * P j
  have hP_bounds : ∀ j < 4 * K, Nat.Prime (P j) ∧ P j ≤ n ∧ n < (P j) ^ 2 := by
    intro j hj
    rcases hP j hj with ⟨hp, hm_lt, hp_le⟩
    refine ⟨hp, ?_, ?_⟩
    · have h2m_le_n : 2 * m j ≤ n := by
        dsimp [m]
        have h1 : 2 * (n / 2 ^ (j + 1)) ≤ 2 ^ (j + 1) * (n / 2 ^ (j + 1)) := by
          have : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact Nat.mul_le_mul_right _ this
        exact le_trans h1 (Nat.mul_div_le n (2 ^ (j + 1)))
      omega
    · let B : ℕ := 2 ^ (j + 1)
      have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by norm_num)
      have hB_le : B ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4B2 : 4 * (2 ^ (4 * K)) ^ 2 = 4 ^ (4 * K + 1) := by
        have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
        calc 4 * (2 ^ (4 * K)) ^ 2 = 4 * ((2 ^ 2) ^ (4 * K)) := by
              rw [← pow_mul, mul_comm (4 * K) 2, pow_mul]
          _ = 4 * 4 ^ (4 * K) := by rw [h22]
          _ = 4 ^ (4 * K + 1) := (pow_succ' 4 (4 * K)).symm
      have hn_ge_4B2 : 4 * B ^ 2 ≤ n := by
        have : B ^ 2 ≤ (2 ^ (4 * K)) ^ 2 := Nat.pow_le_pow_left hB_le 2
        nlinarith
      have hq_ge : 4 * B ≤ m j := by
        dsimp [m]
        change 4 * B ≤ n / B
        rw [Nat.le_div_iff_mul_le hB_pos]
        simpa [sq, mul_assoc] using hn_ge_4B2
      have hmod : n = B * m j + n % B := (Nat.div_add_mod n B).symm
      have hrem : n % B < B := Nat.mod_lt n hB_pos
      have hm2_gt_n : n < (m j) ^ 2 := by nlinarith
      have hp2_gt : (m j) ^ 2 < (P j) ^ 2 := Nat.pow_lt_pow_left hm_lt (by norm_num)
      omega
  have hP_anti : ∀ i j, i < j → j < 4 * K → P j < P i := by
    intro i j hij hj
    rcases hP i (by omega) with ⟨_, hmi_lt, _⟩
    rcases hP j hj with ⟨_, _, hpj_le⟩
    have h2mj_le_mi : 2 * m j ≤ m i := by
      dsimp [m]
      have hpow : 2 ^ (j + 1) = 2 ^ (i + 1) * (2 * 2 ^ (j - i - 1)) := by
        calc 2 ^ (j + 1) = 2 ^ ((i + 1) + ((j - i - 1) + 1)) := by congr 1; omega
          _ = 2 ^ (i + 1) * 2 ^ ((j - i - 1) + 1) := by rw [pow_add]
          _ = 2 ^ (i + 1) * (2 * 2 ^ (j - i - 1)) := by rw [pow_succ' 2 (j - i - 1)]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      let A : ℕ := n / 2 ^ (i + 1)
      change 2 * (A / (2 * 2 ^ (j - i - 1))) ≤ A
      have h1 : 2 * (A / (2 * 2 ^ (j - i - 1))) ≤
          (2 * 2 ^ (j - i - 1)) * (A / (2 * 2 ^ (j - i - 1))) := by
        have hge1 : 1 ≤ 2 ^ (j - i - 1) := Nat.one_le_pow _ _ (by norm_num)
        exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans h1 (Nat.mul_div_le A _)
    omega
  let D : ℕ := (sophomoreTruncation n).den
  have hprod_dvd : (∏ j ∈ Finset.range (4 * K), (P j) ^ (E j)) ∣ D := by
    refine prod_prime_pow_dvd_of_strictAnti D P E (4 * K) ?_ hP_anti
    intro j hj
    rcases hP_bounds j hj with ⟨hp, hpn, hnp2⟩
    exact ⟨hp, prime_pow_dvd_sophomoreTruncation_den hp hpn hnp2⟩
  have hprod_le : (∏ j ∈ Finset.range (4 * K), (P j) ^ (E j)) ≤ D :=
    Nat.le_of_dvd (sophomoreTruncation n).den_pos hprod_dvd
  have hfactor_pow4 : ∀ j ∈ Finset.range (4 * K), n ^ n ≤ ((P j) ^ (E j)) ^ 4 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hP_bounds j hj with ⟨hp, hpn, hnp2⟩
    dsimp [E]
    let M : ℕ := n / P j
    have hM_pos : 1 ≤ M := Nat.div_pos hpn hp.pos
    have hmod : n = P j * M + n % P j := (Nat.div_add_mod n (P j)).symm
    have hrem : n % P j < P j := Nat.mod_lt n hp.pos
    have hn_le_2Mp : n ≤ 2 * (M * P j) := by nlinarith
    calc
      n ^ n ≤ n ^ (2 * (M * P j)) := Nat.pow_le_pow_right hn_pos hn_le_2Mp
      _ ≤ ((P j) ^ 2) ^ (2 * (M * P j)) := Nat.pow_le_pow_left (le_of_lt hnp2) _
      _ = ((P j) ^ (M * P j)) ^ 4 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
  have hprod_ge : (∏ _j ∈ Finset.range (4 * K), n ^ n) ≤
      ∏ j ∈ Finset.range (4 * K), ((P j) ^ (E j)) ^ 4 := by
    have haux : ∀ r : ℕ, r ≤ 4 * K →
        (∏ _j ∈ Finset.range r, n ^ n) ≤ ∏ j ∈ Finset.range r, ((P j) ^ (E j)) ^ 4 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact Nat.mul_le_mul (ih (by omega)) (hfactor_pow4 r (Finset.mem_range.mpr (by omega)))
    exact haux (4 * K) (le_refl _)
  have hpow4 : (n ^ (K * n)) ^ 4 ≤ D ^ 4 := by
    calc
      (n ^ (K * n)) ^ 4 = (n ^ n) ^ (4 * K) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = ∏ _j ∈ Finset.range (4 * K), n ^ n := by simp
      _ ≤ ∏ j ∈ Finset.range (4 * K), ((P j) ^ (E j)) ^ 4 := hprod_ge
      _ = (∏ j ∈ Finset.range (4 * K), (P j) ^ (E j)) ^ 4 := by
        rw [Finset.prod_pow]
      _ ≤ D ^ 4 := Nat.pow_le_pow_left hprod_le 4
  exact (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp hpow4

/-! ## Section 4: Master disproof theorems and `TLMC.P00000000167.main` -/

/-- Unified super-exponential denominator bound for any sequence satisfying
`HasFactorialPowDenominator n p q` along `n_k → ∞`:
for every `K ∈ ℕ`, eventually `(n k)^(K * (n k)) ≤ q k`. -/
theorem eventually_pow_kn_le_of_hasFactorialPowDenominator
    {n : ℕ → ℕ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hden : HasFactorialPowDenominator n p q) (K : ℕ) :
    ∀ᶠ k in atTop, (n k) ^ (K * (n k)) ≤ q k := by
  rcases hden with hfact | htrunc
  · filter_upwards [hfact, hn.eventually_ge_atTop (4 * K + 6)] with k hqk hnk
    rw [hqk]
    exact pow_km_le_factorial_pow K hnk
  · filter_upwards [htrunc, hn.eventually_ge_atTop (4 ^ (4 * K + 1))] with k hqk hnk
    rw [hqk.2]
    exact pow_kn_le_sophomoreTruncation_den K hnk

/-- Logarithmic denominator growth: for every real `C`, eventually
`C * n_k * log n_k ≤ log q_k` and `2 ≤ q_k`. -/
theorem eventually_log_denom_ge_mul_nlogn
    {n : ℕ → ℕ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hden : HasFactorialPowDenominator n p q) (C : ℝ) :
    ∀ᶠ k in atTop, 2 ≤ q k ∧ C * (n k : ℝ) * Real.log (n k : ℝ) ≤ Real.log (q k : ℝ) := by
  let K : ℕ := Nat.ceil (max C 1)
  have hC_le_K : C ≤ (K : ℝ) := le_trans (le_max_left C 1) (Nat.le_ceil _)
  have h1_le_K : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := le_trans (le_max_right C 1) (Nat.le_ceil _)
    exact_mod_cast this
  filter_upwards [eventually_pow_kn_le_of_hasFactorialPowDenominator hn hden K,
    hn.eventually_ge_atTop 2] with k hpow hnk2
  have hkn_ge1 : 1 ≤ K * (n k) := Nat.mul_pos h1_le_K (by omega)
  have h2_le_pow : 2 ≤ (n k) ^ (K * (n k)) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (K * (n k)) := Nat.pow_le_pow_right (by norm_num) hkn_ge1
      _ ≤ (n k) ^ (K * (n k)) := Nat.pow_le_pow_left hnk2 _
  have h2_le_q : 2 ≤ q k := le_trans h2_le_pow hpow
  refine ⟨h2_le_q, ?_⟩
  have hpow_real : ((n k : ℝ) ^ (K * (n k))) ≤ (q k : ℝ) := by exact_mod_cast hpow
  have hpos_lhs : (0 : ℝ) < (n k : ℝ) ^ (K * (n k)) := by positivity
  have hlog_le : Real.log ((n k : ℝ) ^ (K * (n k))) ≤ Real.log (q k : ℝ) :=
    Real.log_le_log hpos_lhs hpow_real
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le
  have hnlog_nonneg : 0 ≤ (n k : ℝ) * Real.log (n k : ℝ) := by
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n k)))
  have hCK : C * (n k : ℝ) * Real.log (n k : ℝ) ≤ (K : ℝ) * ((n k : ℝ) * Real.log (n k : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hC_le_K hnlog_nonneg
    linarith
  linarith

/-- Any sequence `(p_k, q_k)` along `n_k → ∞` with `(n!)^n`-type denominators and approximation
error exponent `-(1 + o(1)) n_k log n_k` has effective Diophantine approximation exponent `0`:
`-log |x - p_k / q_k| / log q_k → 0`. -/
theorem approx_exponent_tendsto_zero
    {x : ℝ} {n : ℕ → ℕ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hden : HasFactorialPowDenominator n p q)
    (herr : HasApproxErrorExponent x n p q) :
    Tendsto (fun k => -Real.log |x - (p k : ℝ) / (q k : ℝ)| / Real.log (q k : ℝ))
      atTop (nhds 0) := by
  rcases herr with ⟨o, ho, herr_eq⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ho_ev : ∀ᶠ k in atTop, |o k| < 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [ho hball] with k hk
    simpa [Real.dist_eq] using hk
  have hden_ev := eventually_log_denom_ge_mul_nlogn hn hden (3 / ε)
  have hall := herr_eq.and (ho_ev.and (hden_ev.and (hn.eventually_ge_atTop 2)))
  rcases eventually_atTop.mp hall with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rcases hN k hk with ⟨heq, habs_o, ⟨hq2, hlogq⟩, hnk2⟩
  rw [Real.dist_eq, sub_zero, heq, Real.log_exp]
  have hn_pos : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 0 < n k)
  have hlogn_pos : 0 < Real.log (n k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n k))
  have hnlog_pos : 0 < (n k : ℝ) * Real.log (n k : ℝ) := mul_pos hn_pos hlogn_pos
  have hlogq_pos : 0 < Real.log (q k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q k))
  have h1o : |1 + o k| ≤ 2 := by
    rw [abs_lt] at habs_o
    rw [abs_le]
    constructor <;> linarith
  have hnum_abs :
      |-(-(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ))| ≤
        2 * ((n k : ℝ) * Real.log (n k : ℝ)) := by
    have hrew : -(-(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ)) =
        (1 + o k) * ((n k : ℝ) * Real.log (n k : ℝ)) := by ring
    rw [hrew, abs_mul, abs_of_pos hnlog_pos]
    exact mul_le_mul_of_nonneg_right h1o hnlog_pos.le
  rw [abs_div, abs_of_pos hlogq_pos, div_lt_iff₀ hlogq_pos]
  have h3_le : 3 * ((n k : ℝ) * Real.log (n k : ℝ)) ≤ ε * Real.log (q k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogq hε.le
    have hsimp : ε * ((3 / ε) * (n k : ℝ) * Real.log (n k : ℝ)) =
        3 * ((n k : ℝ) * Real.log (n k : ℝ)) := by
      field_simp [ne_of_gt hε]
    linarith
  linarith

/-- Under the same hypotheses, the linear-form errors `|q_k * x - p_k|` diverge to `+∞`
(rather than tending to `0` as required by linear-form irrationality-measure criteria). -/
theorem linear_form_tendsto_atTop
    {x : ℝ} {n : ℕ → ℕ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hden : HasFactorialPowDenominator n p q)
    (herr : HasApproxErrorExponent x n p q) :
    Tendsto (fun k => |(q k : ℝ) * x - (p k : ℝ)|) atTop atTop := by
  rcases herr with ⟨o, ho, herr_eq⟩
  rw [tendsto_atTop_atTop]
  intro M
  have ho_ev : ∀ᶠ k in atTop, |o k| < 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [ho hball] with k hk
    simpa [Real.dist_eq] using hk
  have hden_ev := eventually_log_denom_ge_mul_nlogn hn hden 3
  let M_nat : ℕ := 2 * Nat.ceil (max M 1) + 2
  have hall := herr_eq.and (ho_ev.and (hden_ev.and (hn.eventually_ge_atTop M_nat)))
  rcases eventually_atTop.mp hall with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rcases hN k hk with ⟨heq, habs_o, ⟨hq2, hlogq⟩, hnkM⟩
  have hq_pos : (0 : ℝ) < (q k : ℝ) := by exact_mod_cast (by omega : 0 < q k)
  have hlin : |(q k : ℝ) * x - (p k : ℝ)| = (q k : ℝ) * |x - (p k : ℝ) / (q k : ℝ)| := by
    have : (q k : ℝ) * x - (p k : ℝ) = (q k : ℝ) * (x - (p k : ℝ) / (q k : ℝ)) := by
      field_simp [ne_of_gt hq_pos]
    rw [this, abs_mul, abs_of_pos hq_pos]
  rw [hlin, heq, ← Real.exp_log hq_pos, ← Real.exp_add]
  have hn_pos : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 0 < n k)
  have hlogn_ge : Real.log 2 ≤ Real.log (n k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n k))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hneg : (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / 2) := by
        have := Real.add_one_le_exp (-(1 : ℝ) / 2)
        linarith
      have hprod : Real.exp ((1 : ℝ) / 2) * Real.exp (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
      nlinarith
    have := Real.log_le_log (Real.exp_pos _) hexp1
    simpa using this
  have h1o : 1 + o k < 2 := by
    rw [abs_lt] at habs_o; linarith
  have hnlog_pos : 0 < (n k : ℝ) * Real.log (n k : ℝ) := by
    have : 0 < Real.log (n k : ℝ) := by linarith
    exact mul_pos hn_pos this
  have hexp_ge : (n k : ℝ) * Real.log (n k : ℝ) ≤
      Real.log (q k : ℝ) + -(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ) := by
    have hmul : -(2 : ℝ) * ((n k : ℝ) * Real.log (n k : ℝ)) ≤
        -(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ) := by
      nlinarith
    linarith
  have hM_le : M ≤ (n k : ℝ) * Real.log (n k : ℝ) := by
    have hnk_ge : (M_nat : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hnkM
    have hM_le_nat : M ≤ (M_nat : ℝ) / 2 := by
      dsimp [M_nat]
      have h1 : M ≤ (Nat.ceil (max M 1) : ℝ) := le_trans (le_max_left M 1) (Nat.le_ceil _)
      push_cast
      linarith
    nlinarith
  calc
    M ≤ (n k : ℝ) * Real.log (n k : ℝ) := hM_le
    _ ≤ Real.log (q k : ℝ) + -(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ) := hexp_ge
    _ ≤ Real.exp (Real.log (q k : ℝ) + -(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ)) := by
      linarith [Real.add_one_le_exp
        (Real.log (q k : ℝ) + -(1 + o k) * (n k : ℝ) * Real.log (n k : ℝ))]

/-- Master impossibility theorem: for ANY real `x`, ANY positive bound `B > 0`, and ANY sequence
`(p_k, q_k)` along `n_k → ∞` with `(n!)^n`-type denominators and approximation error exponent
`-(1 + o(1)) n_k log n_k`, the sequence cannot attain the irrationality bound `B`. -/
theorem not_attains_any_pos_bound
    {x : ℝ} {B : ℝ} (hB : 0 < B)
    {n : ℕ → ℕ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hden : HasFactorialPowDenominator n p q)
    (herr : HasApproxErrorExponent x n p q) :
    ¬ AttainsIrrationalityBound x B p q := by
  intro hatt
  have hfreq := hatt (B / 2) (half_pos hB)
  have hexp0 := approx_exponent_tendsto_zero hn hden herr
  have hev_lt : ∀ᶠ k in atTop,
      -Real.log |x - (p k : ℝ) / (q k : ℝ)| / Real.log (q k : ℝ) < B / 2 := by
    have hmem : Set.Iio (B / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (half_pos hB)
    exact hexp0.eventually hmem
  rcases herr with ⟨o, _, herr_eq⟩
  have hden_ev := eventually_log_denom_ge_mul_nlogn hn hden 1
  have hev_not : ∀ᶠ k in atTop,
      ¬ (|x - (p k : ℝ) / (q k : ℝ)| < 1 / ((q k : ℝ) ^ (B - B / 2))) := by
    filter_upwards [hev_lt, herr_eq, hden_ev] with k hratio heq ⟨hq2, _⟩
    intro hlt
    have hq_pos : (0 : ℝ) < (q k : ℝ) := by exact_mod_cast (by omega : 0 < q k)
    have hlogq_pos : 0 < Real.log (q k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < q k))
    have herr_pos : 0 < |x - (p k : ℝ) / (q k : ℝ)| := by
      rw [heq]; exact Real.exp_pos _
    have hlog_lt : Real.log |x - (p k : ℝ) / (q k : ℝ)| <
        Real.log (1 / ((q k : ℝ) ^ (B - B / 2))) :=
      Real.log_lt_log herr_pos hlt
    rw [one_div, Real.log_inv, Real.log_rpow hq_pos] at hlog_lt
    rw [div_lt_iff₀ hlogq_pos] at hratio
    linarith
  exact hfreq.and_eventually hev_not |>.exists |> fun ⟨_, h1, h2⟩ => h2 h1

/-- **Main Theorem (Disproof of Conjecture 00000000167):**
Conjecture 00000000167 is false. -/
theorem main : ¬ Conjecture167 := by
  rintro ⟨_, n, p, q, hn, hden, herr, hatt⟩
  exact not_attains_any_pos_bound (by norm_num : (0 : ℝ) < 3) hn hden herr hatt

/-- Direct corollary for sequences indexed by `n ∈ ℕ` with literal denominators `(n!)^n`. -/
theorem not_conjecture167_direct_factorial_pow :
    ¬ (irrationalityMeasure sophomoreDream ≤ 3 ∧
      ∃ (p : ℕ → ℤ) (q : ℕ → ℕ),
        (∀ᶠ n in atTop, q n = (Nat.factorial n) ^ n) ∧
        HasApproxErrorExponent sophomoreDream id p q ∧
        AttainsIrrationalityBound sophomoreDream 3 p q) := by
  rintro ⟨hμ, p, q, hq, herr, hatt⟩
  exact main ⟨hμ, id, p, q, tendsto_id, Or.inl hq, herr, hatt⟩

/-- Direct corollary for the reduced rational truncation sequence `S_n = ∑_{k=1}^n k^{-k}`. -/
theorem not_conjecture167_reduced_truncation :
    ¬ AttainsIrrationalityBound sophomoreDream 3
        (fun n => (sophomoreTruncation n).num) (fun n => (sophomoreTruncation n).den) := by
  exact not_attains_any_pos_bound (by norm_num : (0 : ℝ) < 3) tendsto_id
    (Or.inr (Eventually.of_forall fun _ => ⟨rfl, rfl⟩))
    sophomoreTruncation_hasApproxErrorExponent

/-- Even attaining `μ(S)` itself (rather than the upper bound `3`) is impossible for any sequence
with `(n!)^n`-form denominators and approximation error exponent `-(1 + o(1)) n log n`, assuming
`μ(S) ≤ 3` (or merely `μ(S) < ⊤`). -/
theorem not_conjecture167_attaining_irrationalityMeasure :
    ¬ (irrationalityMeasure sophomoreDream ≤ 3 ∧
      ∃ (n : ℕ → ℕ) (p : ℕ → ℤ) (q : ℕ → ℕ),
        Tendsto n atTop atTop ∧
        HasFactorialPowDenominator n p q ∧
        HasApproxErrorExponent sophomoreDream n p q ∧
        AttainsIrrationalityBound sophomoreDream
          (irrationalityMeasure sophomoreDream).toReal p q) := by
  rintro ⟨hμ_le3, n, p, q, hn, hden, herr, hatt⟩
  have h1_le : (1 : ENNReal) ≤ irrationalityMeasure sophomoreDream :=
    one_le_irrationalityMeasure sophomoreDream
  have hne_top : irrationalityMeasure sophomoreDream ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hμ_le3
  have hpos : 0 < (irrationalityMeasure sophomoreDream).toReal := by
    have : (1 : ℝ) ≤ (irrationalityMeasure sophomoreDream).toReal := by
      simpa using ENNReal.toReal_mono hne_top h1_le
    linarith
  exact not_attains_any_pos_bound hpos hn hden herr hatt

end TLMC.P00000000167
end
