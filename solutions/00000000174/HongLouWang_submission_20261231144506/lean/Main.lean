module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic

@[expose] public section

/-!
# Disproof of Conjecture 00000000174

Conjecture 00000000174 defines `P(3) = ∑_p p⁻³` (the value of the prime zeta function at three)
and asserts:
1. The irrationality measure of `P(3)` satisfies `μ(P(3)) ≤ 5/2`; and
2. The bound is attained by truncated Euler products with denominators `q_N = ∏_{p ≤ N} p³`,
   with error exponent `-(2 + o(1)) log q_N`.

We prove that Conjecture 00000000174 is **false** (`TLMC.P00000000174.main : ¬ Conjecture`).

More generally, we prove a divisibility-chain rigidity theorem
(`eventually_eq_of_superlinear_q_approx`): because `q_N ∣ q_{N+1}` with step ratio
`q_{N+1} / q_N ≤ (N + 1)³` whereas `(log q_N) / N → 3` by the Prime Number Theorem, any sequence
of rational approximations `a_N / q_N` (`a_N ∈ ℤ`) to *any* real number `α` satisfying
`|α - a_N / q_N| ≤ exp(-c log q_N)` eventually for some `c > 1` must become eventually constant
and equal to `α` (`a_N / q_N = α` for all sufficiently large `N`), and hence cannot have positive
error `exp(-(c + o(1)) log q_N)`.

We also formalize and verify:
* Equivalence of the coprime and unreduced definitions of `irrationalityMeasure` (`μ(α) ≥ 1`),
* Equivalence of `HasErrorExponent` with `(log |α - a_N / q_N|) / (log q_N) → -c`,
* Refutation of the inequality variant, the linear-form error variant (`|q_N α - a_N|`), and the
  prime-indexed cutoff variant (`N = p` prime),
* Exact arithmetic and asymptotic properties of the prime-zeta partial sums `S_N = ∑_{p ≤ N} p⁻³`
  (reduced denominator `q_N`, error bounds `1 / (8 N³) ≤ P(3) - S_N < 1`, and true log-error ratio
  `(log |P(3) - S_N|) / (log q_N) → 0`), as well as uniform positive error lower bounds for the
  multiplicative truncated Euler products `∏_{p ≤ N} (1 - p⁻³)` and `1 - ∏_{p ≤ N} (1 - p⁻³)`.
-/

namespace TLMC.P00000000174

open Filter Topology BigOperators

/-! ## 1. The prime zeta function at three: `P(3) = ∑_p p⁻³` -/

/-- The value `P(3) = ∑_p p⁻³` of the prime zeta function at `3`, summed over all prime numbers. -/
noncomputable def P3 : ℝ :=
  ∑' p : { p : ℕ // Nat.Prime p }, ((p : ℕ) : ℝ) ^ (-3 : ℝ)

theorem summable_P3 :
    Summable (fun p : { p : ℕ // Nat.Prime p } => ((p : ℕ) : ℝ) ^ (-3 : ℝ)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact h.subtype _

theorem prime_term_eq_inv_cube (n : ℕ) :
    ((n : ℝ) ^ (-3 : ℝ)) = 1 / ((n : ℝ) ^ 3) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  norm_cast

theorem P3_eq_tsum_inv_cube :
    P3 = ∑' p : { p : ℕ // Nat.Prime p }, 1 / ((p : ℕ) : ℝ) ^ 3 := by
  unfold P3
  congr 1
  ext p
  exact prime_term_eq_inv_cube p.1

theorem one_eighth_le_P3 : (1 / 8 : ℝ) ≤ P3 := by
  unfold P3
  let p2 : { p : ℕ // Nat.Prime p } := ⟨2, Nat.prime_two⟩
  have hle : ((p2 : ℕ) : ℝ) ^ (-3 : ℝ) ≤
      ∑' p : { p : ℕ // Nat.Prime p }, ((p : ℕ) : ℝ) ^ (-3 : ℝ) :=
    summable_P3.le_tsum p2 (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg q.1) _)
  have hp2 : ((p2 : ℕ) : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
    rw [prime_term_eq_inv_cube]
    norm_num [p2]
  exact hp2 ▸ hle

theorem P3_pos : 0 < P3 := lt_of_lt_of_le (by norm_num) one_eighth_le_P3

theorem P3_le_eleven_div_54 : P3 ≤ 11 / 54 := by
  unfold P3
  refine summable_P3.tsum_le_of_sum_le (fun s => ?_)
  let M : ℕ := s.sup Subtype.val + 5
  have hmap : ∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-3 : ℝ) =
      ∑ n ∈ s.image Subtype.val, (n : ℝ) ^ (-3 : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  rw [hmap]
  have himg_sub : s.image Subtype.val ⊆ insert 2 (insert 3 (Finset.Ico 5 (M + 1))) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    have hpM : p.1 < M + 1 := Nat.lt_succ_of_le
      (le_trans (Finset.le_sup (f := Subtype.val) hp) (Nat.le_add_right _ 5))
    have hp2 : 2 ≤ p.1 := p.2.two_le
    have hp_ne4 : p.1 ≠ 4 := by
      intro h4
      have : ¬ Nat.Prime 4 := by decide
      exact this (h4 ▸ p.2)
    by_cases h2 : p.1 = 2
    · simp [h2]
    · by_cases h3 : p.1 = 3
      · simp [h3]
      · simp only [Finset.mem_insert, Finset.mem_Ico]
        right; right
        omega
  have hle1 : ∑ n ∈ s.image Subtype.val, (n : ℝ) ^ (-3 : ℝ) ≤
      ∑ n ∈ insert 2 (insert 3 (Finset.Ico 5 (M + 1))), (n : ℝ) ^ (-3 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub
      (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h2_notin : (2 : ℕ) ∉ insert 3 (Finset.Ico 5 (M + 1)) := by simp
  have h3_notin : (3 : ℕ) ∉ Finset.Ico 5 (M + 1) := by simp
  rw [Finset.sum_insert h2_notin, Finset.sum_insert h3_notin] at hle1
  have htail : ∑ n ∈ Finset.Ico 5 (M + 1), (n : ℝ) ^ (-3 : ℝ) ≤ 1 / 24 := by
    have hterm : ∀ n ∈ Finset.Ico 5 (M + 1),
        (n : ℝ) ^ (-3 : ℝ) ≤
          (1 / 2 : ℝ) * (1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) - 1 / (((n : ℝ) - 1) * (n : ℝ))) := by
      intro n hn
      have hn5 : 5 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      rw [prime_term_eq_inv_cube]
      have hd1 : (0 : ℝ) < ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have hdiff_eq :
          (1 / 2 : ℝ) * (1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) - 1 / (((n : ℝ) - 1) * (n : ℝ))) =
          1 / (((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)) := by
        have h1 : (n : ℝ) - 2 ≠ 0 := by linarith
        have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
        have h3 : (n : ℝ) ≠ 0 := by linarith
        field_simp [h1, h2, h3]
        ring
      rw [hdiff_eq]
      have hcube_ge : ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
        have hsub_prod : ((n : ℝ) - 2) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)
            ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hsub_prod (by linarith)
          _ = (n : ℝ) ^ 3 := by ring
      exact one_div_le_one_div_of_le hd1 hcube_ge
    refine le_trans (Finset.sum_le_sum hterm) ?_
    have hK : 5 ≤ M + 1 := by dsimp [M]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK
    rw [hk]
    clear hk
    have htele : ∑ n ∈ Finset.Ico 5 (5 + k),
        (1 / 2 : ℝ) * (1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) - 1 / (((n : ℝ) - 1) * (n : ℝ))) =
        (1 / 24 : ℝ) - (1 / 2 : ℝ) / ((((5 + k : ℕ) : ℝ) - 2) * (((5 + k : ℕ) : ℝ) - 1)) := by
      induction k with
      | zero => simp; norm_num
      | succ j ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right 5 j), ih]
        push_cast
        ring
    rw [htele]
    have h5k : (5 : ℝ) ≤ ((5 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 5 k
    have h1 : (0 : ℝ) ≤ ((5 + k : ℕ) : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) ≤ ((5 + k : ℕ) : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) / ((((5 + k : ℕ) : ℝ) - 2) * (((5 + k : ℕ) : ℝ) - 1)) :=
      div_nonneg (by norm_num) (mul_nonneg h1 h2)
    linarith
  have h2val : ((2 : ℕ) : ℝ) ^ (-3 : ℝ) = 1 / 8 := by rw [prime_term_eq_inv_cube]; norm_num
  have h3val : ((3 : ℕ) : ℝ) ^ (-3 : ℝ) = 1 / 27 := by rw [prime_term_eq_inv_cube]; norm_num
  rw [h2val, h3val] at hle1
  linarith

theorem P3_lt_one : P3 < 1 := lt_of_le_of_lt P3_le_eleven_div_54 (by norm_num)

/-! ## 2. Irrationality measure `μ(α)` -/

/-- `ApproximableAt α μ` holds when `0 < |α - a / q| < 1 / q^μ` has infinitely many coprime
solutions `(a, q) ∈ ℤ × ℕ` with `q > 0`. -/
def ApproximableAt (α : ℝ) (μ : ℝ) : Prop :=
  Set.Infinite
    { pq : ℤ × ℕ |
      0 < pq.2 ∧
      Nat.Coprime pq.1.natAbs pq.2 ∧
      0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ) }

/-- Unreduced variant without the coprimality condition `gcd(|a|, q) = 1`. -/
def ApproximableAtUnreduced (α : ℝ) (μ : ℝ) : Prop :=
  Set.Infinite
    { pq : ℤ × ℕ |
      0 < pq.2 ∧
      0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ) }

/-- The irrationality measure (irrationality exponent) `μ(α) ∈ EReal` of a real number `α`,
taking values in `[1, +∞]`. Using `EReal` ensures unbounded exponent sets (Liouville numbers)
evaluate to `⊤ = +∞` rather than `0`. -/
noncomputable def irrationalityMeasure (α : ℝ) : EReal :=
  sSup ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | ApproximableAt α μ })

/-- Unreduced irrationality measure of `α` (proved equal to `irrationalityMeasure α` below). -/
noncomputable def irrationalityMeasureUnreduced (α : ℝ) : EReal :=
  sSup ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | ApproximableAtUnreduced α μ })

theorem approximableAt_of_lt_one (α : ℝ) {μ : ℝ} (hμ : μ < 1) : ApproximableAt α μ := by
  unfold ApproximableAt
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - μ)) atTop atTop := by
    have hpos : 0 < 1 - μ := sub_pos.mpr hμ
    exact (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  rcases Filter.eventually_atTop.mp
      (hpow.eventually (Filter.eventually_gt_atTop (2 : ℝ))) with ⟨N₀, hN₀⟩
  let S := { pq : ℤ × ℕ |
      0 < pq.2 ∧
      Nat.Coprime pq.1.natAbs pq.2 ∧
      0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ) }
  suffices h_unb : ∀ M : ℕ, ∃ pq ∈ S, M ≤ pq.2 by
    intro hfin
    have hfin2 : (Prod.snd '' S).Finite := hfin.image Prod.snd
    rcases hfin2.bddAbove with ⟨B, hB⟩
    rcases h_unb (B + 1) with ⟨pq, hpq, hle⟩
    have : pq.2 ≤ B := hB ⟨pq, hpq, rfl⟩
    omega
  intro M
  rcases Nat.exists_infinite_primes (max M (max N₀ 5)) with ⟨p, hp_ge, hp_prime⟩
  have hpM : M ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpN₀ : N₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
  have hp5 : 5 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hp_pos : 0 < p := by omega
  have hpr_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let m : ℤ := ⌊(p : ℝ) * α⌋
  have hm_lt : (p : ℝ) * α < ((m + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one ((p : ℝ) * α)
  have hm_le : ((m : ℤ) : ℝ) ≤ (p : ℝ) * α := Int.floor_le ((p : ℝ) * α)
  have hex_a : ∃ a : ℤ, (a = m + 1 ∨ a = m + 2) ∧ Nat.Coprime a.natAbs p := by
    by_cases h1 : Nat.Coprime (m + 1).natAbs p
    · exact ⟨m + 1, Or.inl rfl, h1⟩
    · refine ⟨m + 2, Or.inr rfl, ?_⟩
      rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd] at h1 ⊢
      rw [not_not] at h1
      intro h2
      have hd1 : (p : ℤ) ∣ (m + 1) := Int.natCast_dvd.mpr h1
      have hd2 : (p : ℤ) ∣ (m + 2) := Int.natCast_dvd.mpr h2
      have hd_diff : (p : ℤ) ∣ ((m + 2) - (m + 1)) := dvd_sub hd2 hd1
      have hd_one : (p : ℤ) ∣ 1 := by simpa using hd_diff
      have h_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hd_one
      exact hp_prime.not_dvd_one h_nat
  rcases hex_a with ⟨a, ha_choice, ha_cop⟩
  refine ⟨(a, p), ?_, hpM⟩
  refine ⟨hp_pos, ha_cop, ?_, ?_⟩
  · have ha_gt : (p : ℝ) * α < (a : ℝ) := by
      rcases ha_choice with rfl | rfl
      · exact hm_lt
      · have : ((m + 1 : ℤ) : ℝ) < ((m + 2 : ℤ) : ℝ) := by push_cast; linarith
        linarith
    have hdiv_gt : α < (a : ℝ) / (p : ℝ) := (lt_div_iff₀ hpr_pos).mpr (by linarith)
    exact abs_pos.mpr (by linarith)
  · have ha_ub : (a : ℝ) - (p : ℝ) * α ≤ 2 := by
      rcases ha_choice with rfl | rfl
      · push_cast at hm_le ⊢; linarith
      · push_cast at hm_le ⊢; linarith
    have ha_lb : 0 < (a : ℝ) - (p : ℝ) * α := by
      rcases ha_choice with rfl | rfl
      · push_cast at hm_lt ⊢; linarith
      · push_cast at hm_lt ⊢; linarith
    have habs_le : |α - (a : ℝ) / (p : ℝ)| ≤ 2 / (p : ℝ) := by
      have heq : α - (a : ℝ) / (p : ℝ) = -(((a : ℝ) - (p : ℝ) * α) / (p : ℝ)) := by
        field_simp [hpr_pos.ne']
        ring
      rw [heq, abs_neg, abs_of_pos (div_pos ha_lb hpr_pos)]
      exact div_le_div_of_nonneg_right ha_ub hpr_pos.le
    have h2_lt : (2 : ℝ) < (p : ℝ) ^ (1 - μ) := hN₀ p hpN₀
    have hdiv_lt : 2 / (p : ℝ) < 1 / ((p : ℝ) ^ μ) := by
      have hrpow_pos : (0 : ℝ) < (p : ℝ) ^ μ := Real.rpow_pos_of_pos hpr_pos μ
      rw [div_lt_div_iff₀ hpr_pos hrpow_pos, one_mul]
      have hmul : (p : ℝ) ^ (1 - μ) * (p : ℝ) ^ μ = (p : ℝ) := by
        rw [← Real.rpow_add hpr_pos]
        simp
      nlinarith
    exact lt_of_le_of_lt habs_le hdiv_lt

theorem one_le_irrationalityMeasure (α : ℝ) : (1 : EReal) ≤ irrationalityMeasure α := by
  unfold irrationalityMeasure
  by_contra hlt
  have hlt' : sSup ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | ApproximableAt α μ }) < (1 : EReal) :=
    not_le.mp hlt
  rcases EReal.lt_iff_exists_real_btwn.mp hlt' with ⟨μ, hμ_gt, hμ_lt⟩
  have hμ1 : μ < 1 := by exact_mod_cast hμ_lt
  have hμ_mem : ((μ : ℝ) : EReal) ∈ ((fun r : ℝ => (r : EReal)) '' { r : ℝ | ApproximableAt α r }) :=
    ⟨μ, approximableAt_of_lt_one α hμ1, rfl⟩
  exact not_le_of_gt hμ_gt (le_sSup hμ_mem)

theorem approximableAt_iff_unreduced_of_pos (α : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ApproximableAt α μ ↔ ApproximableAtUnreduced α μ := by
  unfold ApproximableAt ApproximableAtUnreduced
  constructor
  · intro h
    refine h.mono ?_
    rintro pq ⟨h1, _, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · intro hunred
    let S := { pq : ℤ × ℕ |
      0 < pq.2 ∧
      0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ) }
    let T := { pq : ℤ × ℕ |
      0 < pq.2 ∧
      Nat.Coprime pq.1.natAbs pq.2 ∧
      0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ μ) }
    let red : ℤ × ℕ → ℤ × ℕ := fun pq =>
      let g := Nat.gcd pq.1.natAbs pq.2
      (pq.1 / (g : ℤ), pq.2 / g)
    have hmaps : ∀ pq ∈ S, red pq ∈ T := by
      intro pq ⟨hq_pos, herr_pos, herr_lt⟩
      dsimp [red]
      set g := Nat.gcd pq.1.natAbs pq.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right pq.1.natAbs hq_pos
      have hg_dvd_q : g ∣ pq.2 := Nat.gcd_dvd_right pq.1.natAbs pq.2
      have hg_dvd_a : (g : ℤ) ∣ pq.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left pq.1.natAbs pq.2)
      have hq'_pos : 0 < pq.2 / g := Nat.div_pos (Nat.le_of_dvd hq_pos hg_dvd_q) hg_pos
      have ha_eq : pq.1 = (pq.1 / (g : ℤ)) * (g : ℤ) := (Int.ediv_mul_cancel hg_dvd_a).symm
      have hq_eq : pq.2 = (pq.2 / g) * g := (Nat.div_mul_cancel hg_dvd_q).symm
      have hcop : Nat.Coprime (pq.1 / (g : ℤ)).natAbs (pq.2 / g) := by
        have hnat_abs : (pq.1 / (g : ℤ)).natAbs = pq.1.natAbs / g := by
          rw [Int.natAbs_ediv pq.1 (g : ℤ), Int.natAbs_natCast]
          simp [hg_dvd_a]
        rw [hnat_abs]
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      have hrat_eq : (pq.1 : ℝ) / (pq.2 : ℝ) = ((pq.1 / (g : ℤ) : ℤ) : ℝ) / ((pq.2 / g : ℕ) : ℝ) := by
        conv_lhs => rw [ha_eq, hq_eq]
        have hg_ne : (g : ℝ) ≠ 0 := by positivity
        push_cast
        exact mul_div_mul_right _ _ hg_ne
      have hq'_le : ((pq.2 / g : ℕ) : ℝ) ≤ (pq.2 : ℝ) := by
        exact_mod_cast Nat.div_le_self pq.2 g
      have hrpow_le : ((pq.2 / g : ℕ) : ℝ) ^ μ ≤ (pq.2 : ℝ) ^ μ :=
        Real.rpow_le_rpow (by positivity) hq'_le hμ.le
      have hinv_le : 1 / ((pq.2 : ℝ) ^ μ) ≤ 1 / (((pq.2 / g : ℕ) : ℝ) ^ μ) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) μ) hrpow_le
      refine ⟨hq'_pos, hcop, ?_, ?_⟩
      · rwa [← hrat_eq]
      · rw [← hrat_eq]
        exact lt_of_lt_of_le herr_lt hinv_le
    intro hT_fin
    have hS_sub : S ⊆ ⋃ uv ∈ T, { pq ∈ S | red pq = uv } := by
      intro pq hpq
      exact Set.mem_biUnion (hmaps pq hpq) ⟨hpq, rfl⟩
    have hfib_fin : ∀ uv ∈ T, { pq ∈ S | red pq = uv }.Finite := by
      intro uv ⟨huv_pos, _, huv_err_pos, _⟩
      set δ := |α - (uv.1 : ℝ) / (uv.2 : ℝ)|
      have hpow_unb : Tendsto (fun g : ℕ => ((g * uv.2 : ℕ) : ℝ) ^ μ) atTop atTop := by
        have hmul_tend : Tendsto (fun g : ℕ => ((g * uv.2 : ℕ) : ℝ)) atTop atTop := by
          have : Tendsto (fun g : ℕ => g * uv.2) atTop atTop :=
            Filter.Tendsto.atTop_mul_const' huv_pos Filter.tendsto_id
          exact tendsto_natCast_atTop_atTop.comp this
        exact (tendsto_rpow_atTop hμ).comp hmul_tend
      rcases Filter.eventually_atTop.mp
          (hpow_unb.eventually (Filter.eventually_gt_atTop (1 / δ))) with ⟨G, hG⟩
      let box : Finset (ℤ × ℕ) :=
        (Finset.Icc (-((G : ℤ) * |uv.1|)) ((G : ℤ) * |uv.1|)) ×ˢ (Finset.Iic (G * uv.2))
      refine box.finite_toSet.subset (fun pq ⟨hpqS, hred_eq⟩ => ?_)
      rcases hpqS with ⟨hq_pos, _, herr_lt⟩
      set g := Nat.gcd pq.1.natAbs pq.2
      have hg_dvd_q : g ∣ pq.2 := Nat.gcd_dvd_right pq.1.natAbs pq.2
      have hg_dvd_a : (g : ℤ) ∣ pq.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left pq.1.natAbs pq.2)
      have ha_eq : pq.1 = uv.1 * (g : ℤ) := by
        have h1 : pq.1 / (g : ℤ) = uv.1 := congrArg Prod.fst hred_eq
        rw [← h1]
        exact (Int.ediv_mul_cancel hg_dvd_a).symm
      have hq_eq : pq.2 = g * uv.2 := by
        have h2 : pq.2 / g = uv.2 := congrArg Prod.snd hred_eq
        rw [← h2, mul_comm]
        exact (Nat.div_mul_cancel hg_dvd_q).symm
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right pq.1.natAbs hq_pos
      have hrat_eq : (pq.1 : ℝ) / (pq.2 : ℝ) = (uv.1 : ℝ) / (uv.2 : ℝ) := by
        rw [ha_eq, hq_eq]
        have hg_ne : (g : ℝ) ≠ 0 := by positivity
        push_cast
        rw [mul_comm (g : ℝ) (uv.2 : ℝ)]
        exact mul_div_mul_right _ _ hg_ne
      have hg_lt_G : g < G := by
        by_contra hge
        have hgG : G ≤ g := not_lt.mp hge
        have hpow_gt : 1 / δ < ((g * uv.2 : ℕ) : ℝ) ^ μ := hG g hgG
        have hδ_lt : δ < 1 / ((pq.2 : ℝ) ^ μ) := by
          dsimp [δ]
          rwa [← hrat_eq]
        have hrpow_pos : (0 : ℝ) < ((pq.2 : ℝ) ^ μ) := Real.rpow_pos_of_pos (by positivity) μ
        have hmul1 : δ * ((pq.2 : ℝ) ^ μ) < 1 := (lt_div_iff₀ hrpow_pos).mp hδ_lt
        have hmul2 : 1 < δ * (((g * uv.2 : ℕ) : ℝ) ^ μ) :=
          (div_lt_iff₀' huv_err_pos).mp hpow_gt
        rw [hq_eq] at hmul1
        linarith
      have hg_le_G : g ≤ G := Nat.le_of_lt hg_lt_G
      rw [Finset.mem_coe]
      dsimp only [box]
      rw [Finset.mem_product]
      refine ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Iic.mpr ?_⟩
      · have habs_le : |pq.1| ≤ (G : ℤ) * |uv.1| := by
          have hg_abs : |(g : ℤ)| = (g : ℤ) := abs_of_nonneg (Nat.cast_nonneg g)
          rw [ha_eq, abs_mul, hg_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg_le_G) (abs_nonneg uv.1)
        exact abs_le.mp habs_le
      · rw [hq_eq]
        exact Nat.mul_le_mul_right uv.2 hg_le_G
    exact hunred ((hT_fin.biUnion hfib_fin).subset hS_sub)

theorem irrationalityMeasure_eq_unreduced (α : ℝ) :
    irrationalityMeasure α = irrationalityMeasureUnreduced α := by
  apply le_antisymm
  · unfold irrationalityMeasure irrationalityMeasureUnreduced
    refine sSup_le (fun x hx => ?_)
    rcases hx with ⟨μ, hμ, rfl⟩
    apply le_sSup
    refine ⟨μ, ?_, rfl⟩
    unfold ApproximableAt ApproximableAtUnreduced at *
    refine hμ.mono ?_
    rintro pq ⟨h1, _, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · unfold irrationalityMeasure irrationalityMeasureUnreduced
    refine sSup_le (fun x hx => ?_)
    rcases hx with ⟨μ, hμ, rfl⟩
    by_cases hpos : 0 < μ
    · apply le_sSup
      exact ⟨μ, (approximableAt_iff_unreduced_of_pos α hpos).mpr hμ, rfl⟩
    · have hle1 : (μ : EReal) ≤ (1 : EReal) := by
        have : μ ≤ 1 := by linarith
        exact_mod_cast this
      exact le_trans hle1 (one_le_irrationalityMeasure α)

/-! ## 3. Primorial-cube denominators `q_N = ∏_{p ≤ N} p³` and PNT asymptotics -/

/-- The denominator `q_N = ∏_{p ≤ N} p³`, where the product runs over all primes `p ≤ N`. -/
def q (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Iic N).filter Nat.Prime, p ^ 3

theorem Iic_eq_range_succ (N : ℕ) : Finset.Iic N = Finset.range (N + 1) := by
  ext x
  simp

theorem q_eq_primorial_cube (N : ℕ) : q N = (primorial N) ^ 3 := by
  unfold q primorial
  rw [Iic_eq_range_succ, Finset.prod_pow]

theorem q_pos (N : ℕ) : 0 < q N := by
  rw [q_eq_primorial_cube]
  exact pow_pos (primorial_pos N) 3

theorem q_mono : Monotone q := by
  intro a b hab
  rw [q_eq_primorial_cube, q_eq_primorial_cube]
  exact Nat.pow_le_pow_left (primorial_mono hab) 3

theorem eight_le_q {N : ℕ} (hN : 2 ≤ N) : 8 ≤ q N := by
  have h2 : q 2 = 8 := by decide
  rw [← h2]
  exact q_mono hN

theorem log_q_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (q N : ℝ) := by
  apply Real.log_pos
  have h8 : (8 : ℝ) ≤ (q N : ℝ) := by exact_mod_cast eight_le_q hN
  linarith

/-- Step multiplier `q_{N+1} / q_N`, equal to `(N + 1)³` if `N + 1` is prime and `1` otherwise. -/
def stepFactor (N : ℕ) : ℕ :=
  if Nat.Prime (N + 1) then (N + 1) ^ 3 else 1

theorem stepFactor_pos (N : ℕ) : 0 < stepFactor N := by
  unfold stepFactor
  split_ifs
  · positivity
  · norm_num

theorem stepFactor_le (N : ℕ) : stepFactor N ≤ (N + 1) ^ 3 := by
  unfold stepFactor
  split_ifs
  · exact le_rfl
  · exact Nat.one_le_pow 3 (N + 1) (Nat.succ_pos N)

theorem q_succ (N : ℕ) : q (N + 1) = q N * stepFactor N := by
  unfold q stepFactor
  rw [Iic_eq_range_succ, Iic_eq_range_succ, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.prod_insert]
    · ring
    · simp
  · ring

theorem tendsto_log_q_div_atTop :
    Tendsto (fun N : ℕ => Real.log (q N : ℝ) / (N : ℝ)) atTop (nhds 3) := by
  have hprim := Nat.tendsto_log_primorial_div_atTop
  have h3 : Tendsto (fun N : ℕ => 3 * (Real.log (primorial N : ℝ) / (N : ℝ))) atTop (nhds (3 * 1)) :=
    hprim.const_mul 3
  rw [mul_one] at h3
  refine h3.congr (fun N => ?_)
  rw [q_eq_primorial_cube, Nat.cast_pow, Real.log_pow]
  norm_num
  ring

theorem tendsto_log_q_atTop :
    Tendsto (fun N : ℕ => Real.log (q N : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop.mpr (fun B => ?_)
  have h1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) < Real.log (q N : ℝ) / (N : ℝ) :=
    tendsto_log_q_div_atTop.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h1, eventually_ge_atTop (Nat.ceil (max B 1) + 1)] with N hdiv hN
  have hN_nat_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos 0) (le_trans (Nat.le_add_left 1 _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_nat_pos
  have hlog : 2 * (N : ℝ) < Real.log (q N : ℝ) := (lt_div_iff₀ hN_pos).mp hdiv
  have hBN : B ≤ (N : ℝ) := by
    have : (Nat.ceil (max B 1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) hN
    exact le_trans (le_trans (le_max_left B 1) (Nat.le_ceil _)) this
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_nat_pos
  linarith

theorem tendsto_log_succ_div_atTop :
    Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + (-1))) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hcomp := hreal.comp hnat
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  simp only [Function.comp_apply, pow_one, Nat.cast_add, Nat.cast_one]
  ring

theorem tendsto_log_succ_div_log_q :
    Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ) / Real.log (q N : ℝ)) atTop (nhds 0) := by
  have hquot : Tendsto
      (fun N : ℕ => (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)) / (Real.log (q N : ℝ) / (N : ℝ)))
      atTop (nhds (0 / 3)) :=
    tendsto_log_succ_div_atTop.div tendsto_log_q_div_atTop (by norm_num)
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : 0 < N := lt_of_lt_of_le (by norm_num) hN
    exact Nat.cast_ne_zero.mpr this.ne'
  rw [div_div_div_cancel_right₀ hN_ne]

/-! ## 4. Divisibility-chain rigidity theorem and main disproof -/

/-- **Divisibility-chain rigidity theorem**:
For any real number `α`, any exponent `c > 1`, and any integer sequence `a : ℕ → ℤ`, if
`|α - a_N / q_N| ≤ exp(-c log q_N)` for all sufficiently large `N`, then `a_N / q_N = α` for all
sufficiently large `N`. -/
theorem eventually_eq_of_superlinear_q_approx
    {α : ℝ} {c : ℝ} (hc : 1 < c) (a : ℕ → ℤ)
    (happrox : ∀ᶠ N in atTop,
      |α - (a N : ℝ) / (q N : ℝ)| ≤ Real.exp (-c * Real.log (q N : ℝ))) :
    ∀ᶠ N in atTop, (a N : ℝ) / (q N : ℝ) = α := by
  set θ : ℝ := c - 1
  have hθ : 0 < θ := sub_pos.mpr hc
  have hsmall_ratio : ∀ᶠ N in atTop,
      Real.log ((N + 1 : ℕ) : ℝ) / Real.log (q N : ℝ) < θ / 6 :=
    tendsto_log_succ_div_log_q.eventually (gt_mem_nhds (by positivity))
  have hbig_log : ∀ᶠ N in atTop, (2 * Real.log 2) / θ < Real.log (q N : ℝ) :=
    tendsto_log_q_atTop.eventually (Filter.eventually_gt_atTop _)
  have hev : ∀ᶠ N in atTop,
      2 ≤ N ∧
      |α - (a N : ℝ) / (q N : ℝ)| ≤ Real.exp (-c * Real.log (q N : ℝ)) ∧
      Real.log ((N + 1 : ℕ) : ℝ) / Real.log (q N : ℝ) < θ / 6 ∧
      (2 * Real.log 2) / θ < Real.log (q N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, happrox, hsmall_ratio, hbig_log] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  have hstep : ∀ N ≥ N₀, (a (N + 1) : ℝ) / (q (N + 1) : ℝ) = (a N : ℝ) / (q N : ℝ) := by
    intro N hN
    obtain ⟨hN2, herrN, hratN, hlogN⟩ := hN₀ N hN
    obtain ⟨_, herrN1, _, _⟩ := hN₀ (N + 1) (Nat.le_succ_of_le hN)
    have hqN_pos : (0 : ℝ) < (q N : ℝ) := by exact_mod_cast q_pos N
    have hqN1_pos : (0 : ℝ) < (q (N + 1) : ℝ) := by exact_mod_cast q_pos (N + 1)
    have hlogqN_pos : 0 < Real.log (q N : ℝ) := log_q_pos hN2
    have hq_le : (q N : ℝ) ≤ (q (N + 1) : ℝ) := by exact_mod_cast q_mono (Nat.le_succ N)
    have hexp_le : Real.exp (-c * Real.log (q (N + 1) : ℝ)) ≤ Real.exp (-c * Real.log (q N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hlog_le : Real.log (q N : ℝ) ≤ Real.log (q (N + 1) : ℝ) :=
        Real.log_le_log hqN_pos hq_le
      nlinarith
    have hdiff : |(a (N + 1) : ℝ) / (q (N + 1) : ℝ) - (a N : ℝ) / (q N : ℝ)| ≤
        2 * Real.exp (-c * Real.log (q N : ℝ)) := by
      have htri : |(a (N + 1) : ℝ) / (q (N + 1) : ℝ) - (a N : ℝ) / (q N : ℝ)| ≤
          |α - (a N : ℝ) / (q N : ℝ)| + |α - (a (N + 1) : ℝ) / (q (N + 1) : ℝ)| := by
        have heq : (a (N + 1) : ℝ) / (q (N + 1) : ℝ) - (a N : ℝ) / (q N : ℝ) =
            (α - (a N : ℝ) / (q N : ℝ)) - (α - (a (N + 1) : ℝ) / (q (N + 1) : ℝ)) := by ring
        rw [heq]
        exact abs_sub _ _
      linarith
    have hq_succ_cast : (q (N + 1) : ℝ) = (q N : ℝ) * (stepFactor N : ℝ) := by
      exact_mod_cast q_succ N
    have hsf_ne : (stepFactor N : ℝ) ≠ 0 := by exact_mod_cast (stepFactor_pos N).ne'
    have hqN_ne : (q N : ℝ) ≠ 0 := hqN_pos.ne'
    have hnum_alg :
        (q (N + 1) : ℝ) * ((a (N + 1) : ℝ) / (q (N + 1) : ℝ) - (a N : ℝ) / (q N : ℝ)) =
        ((a (N + 1) - (stepFactor N : ℤ) * a N : ℤ) : ℝ) := by
      rw [hq_succ_cast]
      push_cast
      field_simp [hqN_ne, hsf_ne]
    have hnum_eq :
        (q (N + 1) : ℝ) * |(a (N + 1) : ℝ) / (q (N + 1) : ℝ) - (a N : ℝ) / (q N : ℝ)| =
        |((a (N + 1) - (stepFactor N : ℤ) * a N : ℤ) : ℝ)| := by
      nth_rw 1 [← abs_of_pos hqN1_pos]
      rw [← abs_mul, hnum_alg]
    have hsf_le : (stepFactor N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast stepFactor_le N
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hq_exp_comb :
        (q N : ℝ) * Real.exp (-c * Real.log (q N : ℝ)) =
        Real.exp (-θ * Real.log (q N : ℝ)) := by
      nth_rw 1 [← Real.exp_log hqN_pos]
      rw [← Real.exp_add]
      congr 1
      dsimp [θ]
      ring
    have hN1_exp :
        (((N + 1 : ℕ) : ℝ) ^ 3) = Real.exp (3 * Real.log ((N + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_log (pow_pos hN1_pos 3), Real.log_pow]
      push_cast
      rfl
    have hbound_lt_one :
        (q (N + 1) : ℝ) * (2 * Real.exp (-c * Real.log (q N : ℝ))) < 1 := by
      calc (q (N + 1) : ℝ) * (2 * Real.exp (-c * Real.log (q N : ℝ)))
          = 2 * (stepFactor N : ℝ) * ((q N : ℝ) * Real.exp (-c * Real.log (q N : ℝ))) := by
              rw [hq_succ_cast]; ring
        _ ≤ 2 * (((N + 1 : ℕ) : ℝ) ^ 3) * ((q N : ℝ) * Real.exp (-c * Real.log (q N : ℝ))) := by
              gcongr
        _ = Real.exp (Real.log 2 + 3 * Real.log ((N + 1 : ℕ) : ℝ) - θ * Real.log (q N : ℝ)) := by
              rw [hq_exp_comb, hN1_exp]
              nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
        _ < Real.exp 0 := by
              apply Real.exp_lt_exp.mpr
              have h1 : Real.log ((N + 1 : ℕ) : ℝ) < (θ / 6) * Real.log (q N : ℝ) :=
                (div_lt_iff₀ hlogqN_pos).mp hratN
              have h2 : 2 * Real.log 2 < Real.log (q N : ℝ) * θ :=
                (div_lt_iff₀ hθ).mp hlogN
              linarith
        _ = 1 := Real.exp_zero
    have hint_lt_one : |((a (N + 1) - (stepFactor N : ℤ) * a N : ℤ) : ℝ)| < 1 := by
      rw [← hnum_eq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff hqN1_pos.le) hbound_lt_one
    have hint_zero : a (N + 1) - (stepFactor N : ℤ) * a N = 0 := by
      have habs : |(a (N + 1) - (stepFactor N : ℤ) * a N : ℤ)| < (1 : ℤ) := by
        exact_mod_cast hint_lt_one
      rcases abs_lt.mp habs with ⟨hgt, hlt⟩
      omega
    have ha_eq : (a (N + 1) : ℝ) = (stepFactor N : ℝ) * (a N : ℝ) := by
      have : a (N + 1) = (stepFactor N : ℤ) * a N := sub_eq_zero.mp hint_zero
      exact_mod_cast this
    rw [hq_succ_cast, ha_eq]
    field_simp [hqN_ne, hsf_ne]
  have hconst : ∀ N ≥ N₀, (a N : ℝ) / (q N : ℝ) = (a N₀ : ℝ) / (q N₀ : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hstep k hk, ih]
  have hlim_zero : Tendsto (fun N : ℕ => Real.exp (-c * Real.log (q N : ℝ))) atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hc_neg : -c < 0 := by linarith
    exact Filter.Tendsto.const_mul_atTop_of_neg hc_neg tendsto_log_q_atTop
  have hlim_const : (a N₀ : ℝ) / (q N₀ : ℝ) = α := by
    by_contra hne
    have hpos : 0 < |α - (a N₀ : ℝ) / (q N₀ : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hlt : ∀ᶠ N in atTop, Real.exp (-c * Real.log (q N : ℝ)) < |α - (a N₀ : ℝ) / (q N₀ : ℝ)| :=
      hlim_zero.eventually (gt_mem_nhds hpos)
    rcases (hlt.and (eventually_ge_atTop N₀)).exists with ⟨N, hltN, hgeN⟩
    obtain ⟨_, herrN, _, _⟩ := hN₀ N hgeN
    rw [hconst N hgeN] at herrN
    linarith
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [hconst N hN, hlim_const]

/-- No sequence `a_N / q_N` can differ from `α` infinitely often while satisfying an upper bound
`|α - a_N / q_N| ≤ exp(-(c + o(1)) log q_N)` for any `c > 1`. -/
theorem not_frequently_ne_of_superlinear_q_approx
    {α : ℝ} {c : ℝ} (hc : 1 < c) (a : ℕ → ℤ) :
    ¬ ((∃ᶠ N in atTop, (a N : ℝ) / (q N : ℝ) ≠ α) ∧
       ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
         ∀ᶠ N in atTop,
           |α - (a N : ℝ) / (q N : ℝ)| ≤ Real.exp (-(c + o N) * Real.log (q N : ℝ))) := by
  rintro ⟨hfreq, o, ho, hub⟩
  set c' : ℝ := (1 + c) / 2
  have hc' : 1 < c' := by dsimp [c']; linarith
  have ho_small : ∀ᶠ N in atTop, -(c - c') < o N :=
    ho.eventually (lt_mem_nhds (by dsimp [c']; linarith))
  have hub' : ∀ᶠ N in atTop, |α - (a N : ℝ) / (q N : ℝ)| ≤ Real.exp (-c' * Real.log (q N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hub, ho_small] with N hN2 hle hoN
    have hlog_pos : 0 < Real.log (q N : ℝ) := log_q_pos hN2
    have hexp_le : Real.exp (-(c + o N) * Real.log (q N : ℝ)) ≤ Real.exp (-c' * Real.log (q N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact le_trans hle hexp_le
  have heq := eventually_eq_of_superlinear_q_approx hc' a hub'
  exact hfreq.and_eventually heq |>.exists |> fun ⟨N, hne, heqN⟩ => hne heqN

/-- `HasErrorExponent α c a` states that the rational approximations `a_N / q_N` with denominators
`q_N = ∏_{p ≤ N} p³` approximate `α` with error exponent `-(c + o(1)) log q_N` as `N → ∞`. -/
def HasErrorExponent (α : ℝ) (c : ℝ) (a : ℕ → ℤ) : Prop :=
  ∃ o : ℕ → ℝ,
    Tendsto o atTop (nhds 0) ∧
    ∀ᶠ N in atTop,
      |α - (a N : ℝ) / (q N : ℝ)| = Real.exp (-(c + o N) * Real.log (q N : ℝ))

/-- Equivalence between `HasErrorExponent α c a` and `(log |α - a_N / q_N|) / (log q_N) → -c`
for all `c > 0` (even under `Real.log 0 = 0`, because a negative limit forces non-zero error). -/
theorem hasErrorExponent_iff_tendsto_log_ratio
    {α : ℝ} {c : ℝ} (hc : 0 < c) (a : ℕ → ℤ) :
    HasErrorExponent α c a ↔
      Tendsto (fun N : ℕ => Real.log |α - (a N : ℝ) / (q N : ℝ)| / Real.log (q N : ℝ))
        atTop (nhds (-c)) := by
  constructor
  · rintro ⟨o, ho, heq⟩
    have hlim : Tendsto (fun N : ℕ => -(c + o N)) atTop (nhds (-c)) := by
      simpa using (tendsto_const_nhds.add ho).neg
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, heq] with N hN2 hN_eq
    have hlog_ne : Real.log (q N : ℝ) ≠ 0 := (log_q_pos hN2).ne'
    rw [hN_eq, Real.log_exp]
    exact (mul_div_cancel_right₀ (-(c + o N)) hlog_ne).symm
  · intro htend
    refine ⟨fun N => -(Real.log |α - (a N : ℝ) / (q N : ℝ)| / Real.log (q N : ℝ)) - c, ?_, ?_⟩
    · have : Tendsto (fun N : ℕ =>
          -(Real.log |α - (a N : ℝ) / (q N : ℝ)| / Real.log (q N : ℝ)) - c)
          atTop (nhds (-(-c) - c)) := htend.neg.sub tendsto_const_nhds
      simpa using this
    · have hlt_zero : ∀ᶠ N in atTop,
          Real.log |α - (a N : ℝ) / (q N : ℝ)| / Real.log (q N : ℝ) < 0 :=
        htend.eventually (gt_mem_nhds (by linarith))
      filter_upwards [eventually_ge_atTop 2, hlt_zero] with N hN2 hneg
      have hlog_pos : 0 < Real.log (q N : ℝ) := log_q_pos hN2
      have hlog_err_neg : Real.log |α - (a N : ℝ) / (q N : ℝ)| < 0 := by
        have := (div_lt_iff₀ hlog_pos).mp hneg
        linarith
      have herr_ne : |α - (a N : ℝ) / (q N : ℝ)| ≠ 0 := by
        intro hz
        rw [hz, Real.log_zero] at hlog_err_neg
        exact lt_irrefl 0 hlog_err_neg
      have herr_pos : 0 < |α - (a N : ℝ) / (q N : ℝ)| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm herr_ne)
      have halg : -(c + (-(Real.log |α - (a N : ℝ) / (q N : ℝ)| / Real.log (q N : ℝ)) - c)) *
          Real.log (q N : ℝ) = Real.log |α - (a N : ℝ) / (q N : ℝ)| := by
        have hne : Real.log (q N : ℝ) ≠ 0 := hlog_pos.ne'
        field_simp [hne]
        ring
      rw [halg, Real.exp_log herr_pos]

/-- For every `α : ℝ` and every `c > 1`, no integer sequence `a : ℕ → ℤ` satisfies
`HasErrorExponent α c a`. -/
theorem not_hasErrorExponent {α : ℝ} {c : ℝ} (hc : 1 < c) (a : ℕ → ℤ) :
    ¬ HasErrorExponent α c a := by
  intro h
  rcases h with ⟨o, ho, heq⟩
  have hfreq : ∃ᶠ N in atTop, (a N : ℝ) / (q N : ℝ) ≠ α := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [heq] with N hN heq_α
    rw [heq_α, sub_self, abs_zero] at hN
    exact (Real.exp_pos _).ne hN
  refine not_frequently_ne_of_superlinear_q_approx hc a ⟨hfreq, o, ho, ?_⟩
  filter_upwards [heq] with N hN
  exact hN.le

/-- **Conjecture 00000000174**:
The irrationality measure of `P(3)` satisfies `μ(P(3)) ≤ 5/2`, and the bound is attained by
approximations (truncated Euler products) with denominators `q_N = ∏_{p ≤ N} p³`, with error
exponent `-(2 + o(1)) log q_N`. -/
def Conjecture : Prop :=
  irrationalityMeasure P3 ≤ ((5 / 2 : ℝ) : EReal) ∧
    ∃ a : ℕ → ℤ, HasErrorExponent P3 2 a

/-- **Main Theorem**: Conjecture 00000000174 is false. -/
theorem main : ¬ Conjecture := by
  rintro ⟨_, a, ha⟩
  exact not_hasErrorExponent (by norm_num : (1 : ℝ) < 2) a ha

/-! ## 5. Companion theorems: alternative readings and explicit truncations -/

/-- Linear-form error variant: `|q_N α - a_N| = exp(-(θ + o(1)) log q_N)`. -/
def HasLinearFormErrorExponent (α : ℝ) (θ : ℝ) (a : ℕ → ℤ) : Prop :=
  ∃ o : ℕ → ℝ,
    Tendsto o atTop (nhds 0) ∧
    ∀ᶠ N in atTop,
      |(q N : ℝ) * α - (a N : ℝ)| = Real.exp (-(θ + o N) * Real.log (q N : ℝ))

/-- Refutation of the linear-form error variant for every `θ > 0` (including `θ = 2`). -/
theorem not_hasLinearFormErrorExponent {α : ℝ} {θ : ℝ} (hθ : 0 < θ) (a : ℕ → ℤ) :
    ¬ HasLinearFormErrorExponent α θ a := by
  rintro ⟨o, ho, heq⟩
  have hrat : HasErrorExponent α (1 + θ) a := by
    refine ⟨o, ho, ?_⟩
    filter_upwards [eventually_ge_atTop 2, heq] with N hN2 hN_eq
    have hq_pos : (0 : ℝ) < (q N : ℝ) := by exact_mod_cast q_pos N
    have hdiv : |α - (a N : ℝ) / (q N : ℝ)| = |(q N : ℝ) * α - (a N : ℝ)| / (q N : ℝ) := by
      have : α - (a N : ℝ) / (q N : ℝ) = ((q N : ℝ) * α - (a N : ℝ)) / (q N : ℝ) := by
        field_simp [hq_pos.ne']
      rw [this, abs_div, abs_of_pos hq_pos]
    rw [hdiv, hN_eq]
    nth_rw 2 [← Real.exp_log hq_pos]
    rw [← Real.exp_sub]
    congr 1
    ring
  exact not_hasErrorExponent (by linarith : 1 < 1 + θ) a hrat

/-- Prime-indexed variant: approximations `a_p / q_p` indexed only by prime cutoffs `p → ∞`. -/
def HasPrimeIndexedErrorExponent
    (α : ℝ) (c : ℝ) (a : { p : ℕ // Nat.Prime p } → ℤ) : Prop :=
  ∃ o : { p : ℕ // Nat.Prime p } → ℝ,
    Tendsto o atTop (nhds 0) ∧
    ∀ᶠ p in atTop,
      |α - (a p : ℝ) / (q p.1 : ℝ)| = Real.exp (-(c + o p) * Real.log (q p.1 : ℝ))

/--Largest prime `≤ N` for `N ≥ 2` (packaged as a subtype element). -/
def largestPrimeLE (N : ℕ) (hN : 2 ≤ N) : { p : ℕ // Nat.Prime p } :=
  have hne : ((Finset.Iic N).filter Nat.Prime).Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN, Nat.prime_two⟩⟩
  ⟨((Finset.Iic N).filter Nat.Prime).max' hne,
   (Finset.mem_filter.mp (((Finset.Iic N).filter Nat.Prime).max'_mem hne)).2⟩

theorem q_largestPrimeLE (N : ℕ) (hN : 2 ≤ N) :
    q (largestPrimeLE N hN).1 = q N := by
  unfold q largestPrimeLE
  dsimp
  set s := (Finset.Iic N).filter Nat.Prime
  have hne : s.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN, Nat.prime_two⟩⟩
  have hset_eq : (Finset.Iic (s.max' hne)).filter Nat.Prime = s := by
    ext p
    simp only [s, Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨hp_le, hp_prime⟩
      have hmax_le : s.max' hne ≤ N := (Finset.mem_Iic.mp (Finset.mem_filter.mp (s.max'_mem hne)).1)
      exact ⟨le_trans hp_le hmax_le, hp_prime⟩
    · rintro ⟨hp_le, hp_prime⟩
      exact ⟨Finset.le_max' s p (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hp_le, hp_prime⟩),
             hp_prime⟩
  rw [hset_eq]

/-- Refutation of the prime-indexed cutoff variant for every `c > 1`. -/
theorem not_hasPrimeIndexedErrorExponent
    {α : ℝ} {c : ℝ} (hc : 1 < c) (a : { p : ℕ // Nat.Prime p } → ℤ) :
    ¬ HasPrimeIndexedErrorExponent α c a := by
  rintro ⟨o, ho, heq⟩
  have : Nonempty { p : ℕ // Nat.Prime p } := ⟨⟨2, Nat.prime_two⟩⟩
  let A : ℕ → ℤ := fun N => if hN : 2 ≤ N then a (largestPrimeLE N hN) else 0
  let O : ℕ → ℝ := fun N => if hN : 2 ≤ N then o (largestPrimeLE N hN) else 0
  have hO_tend : Tendsto O atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at ho ⊢
    intro ε hε
    rcases ho ε hε with ⟨P, hP⟩
    refine ⟨max P.1 2, fun N hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_right P.1 2) hN
    have hNP : P.1 ≤ N := le_trans (le_max_left P.1 2) hN
    simp only [O, hN2, ↓reduceDIte]
    apply hP
    change P.1 ≤ (largestPrimeLE N hN2).1
    dsimp [largestPrimeLE]
    apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hNP, P.2⟩
  have hA_err : HasErrorExponent α c A := by
    refine ⟨O, hO_tend, ?_⟩
    rcases Filter.eventually_atTop.mp heq with ⟨P, hP⟩
    filter_upwards [eventually_ge_atTop (max P.1 2)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_right P.1 2) hN
    have hNP : P.1 ≤ N := le_trans (le_max_left P.1 2) hN
    have hP_le : P ≤ largestPrimeLE N hN2 := by
      change P.1 ≤ (largestPrimeLE N hN2).1
      dsimp [largestPrimeLE]
      apply Finset.le_max'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hNP, P.2⟩
    simp only [A, O, hN2, ↓reduceDIte]
    rw [← q_largestPrimeLE N hN2]
    exact hP (largestPrimeLE N hN2) hP_le
  exact not_hasErrorExponent hc A hA_err

/-- Partial sum `S_N = ∑_{p ≤ N} p⁻³` of `P(3)` (linearized truncated log-Euler product). -/
noncomputable def partialSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Iic N).filter Nat.Prime, ((p : ℕ) : ℝ) ^ (-3 : ℝ)

/-- Exact integer numerator `A_N = ∑_{p ≤ N} ∏_{r ≤ N, r ≠ p} r³` satisfying `S_N = A_N / q_N`. -/
def partialSumNum (N : ℕ) : ℤ :=
  ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
    ∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase p, (r : ℤ) ^ 3

theorem partialSum_eq_div_q (N : ℕ) :
    partialSum N = (partialSumNum N : ℝ) / (q N : ℝ) := by
  unfold partialSum partialSumNum q
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [prime_term_eq_inv_cube]
  have hprod_split :
      (∏ x ∈ (Finset.Iic N).filter Nat.Prime, (x : ℝ) ^ 3) =
      ((p : ℝ) ^ 3) * (∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase p, (r : ℝ) ^ 3) := by
    rw [← Finset.mul_prod_erase _ _ hp]
  rw [hprod_split]
  have hp3_ne : ((p : ℝ) ^ 3) ≠ 0 := by
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    positivity
  have herase_ne : (∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase p, (r : ℝ) ^ 3) ≠ 0 := by
    refine ne_of_gt (Finset.prod_pos (fun r hr => ?_))
    have hr_pos : 0 < r := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2.pos
    positivity
  field_simp [hp3_ne, herase_ne]

/-- `S_N = A_N / q_N` is in lowest terms: `gcd(|A_N|, q_N) = 1`, so `q_N = ∏_{p ≤ N} p³` is the
exact reduced denominator of `S_N`. -/
theorem partialSumNum_coprime_q (N : ℕ) :
    Nat.Coprime (partialSumNum N).natAbs (q N) := by
  refine Nat.coprime_of_dvd' (fun k hk_prime hk_dvd_num hk_dvd_q => ?_)
  unfold q at hk_dvd_q
  have hk_mem : k ∈ (Finset.Iic N).filter Nat.Prime := by
    rw [hk_prime.prime.dvd_finsetProd_iff] at hk_dvd_q
    rcases hk_dvd_q with ⟨p, hp_mem, hk_dvd_p3⟩
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
    have hk_dvd_p : k ∣ p := hk_prime.dvd_of_dvd_pow hk_dvd_p3
    have hkp : k = p := (Nat.dvd_prime hp_prime).mp hk_dvd_p |>.resolve_left hk_prime.ne_one
    rwa [hkp]
  have hk_int_dvd_num : (k : ℤ) ∣ partialSumNum N := Int.ofNat_dvd_left.mpr hk_dvd_num
  unfold partialSumNum at hk_int_dvd_num
  rw [← Finset.add_sum_erase _ _ hk_mem] at hk_int_dvd_num
  have hdvd_rest : (k : ℤ) ∣
      ∑ p ∈ ((Finset.Iic N).filter Nat.Prime).erase k,
        ∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase p, (r : ℤ) ^ 3 := by
    refine Finset.dvd_sum (fun p hp => ?_)
    have hk_ne_p : k ≠ p := (Finset.mem_erase.mp hp).1.symm
    have hk_in_erase : k ∈ ((Finset.Iic N).filter Nat.Prime).erase p :=
      Finset.mem_erase.mpr ⟨hk_ne_p, hk_mem⟩
    have hdvd_k3 : (k : ℤ) ∣ (k : ℤ) ^ 3 := ⟨(k : ℤ) ^ 2, by ring⟩
    exact dvd_trans hdvd_k3 (Finset.dvd_prod_of_mem _ hk_in_erase)
  have hdvd_term : (k : ℤ) ∣
      ∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase k, (r : ℤ) ^ 3 :=
    (dvd_add_left hdvd_rest).mp hk_int_dvd_num
  have hnat_dvd_term : k ∣
      ∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase k, r ^ 3 := by
    have hcast : ((∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase k, r ^ 3 : ℕ) : ℤ) =
        ∏ r ∈ ((Finset.Iic N).filter Nat.Prime).erase k, (r : ℤ) ^ 3 := by
      push_cast; rfl
    rw [← hcast] at hdvd_term
    exact Int.natCast_dvd_natCast.mp hdvd_term
  rw [hk_prime.prime.dvd_finsetProd_iff] at hnat_dvd_term
  rcases hnat_dvd_term with ⟨r, hr_mem, hk_dvd_r3⟩
  have hr_prime : Nat.Prime r := (Finset.mem_filter.mp (Finset.mem_erase.mp hr_mem).2).2
  have hk_dvd_r : k ∣ r := hk_prime.dvd_of_dvd_pow hk_dvd_r3
  have hkr : k = r := (Nat.dvd_prime hr_prime).mp hk_dvd_r |>.resolve_left hk_prime.ne_one
  exact False.elim ((Finset.mem_erase.mp hr_mem).1 hkr.symm)

/-- Explicit error bounds for `S_N`: for every `N ≥ 1`, `1 / (8 N³) ≤ P(3) - S_N < 1`. -/
theorem partialSum_error_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 / (8 * (N : ℝ) ^ 3) ≤ P3 - partialSum N ∧ P3 - partialSum N < 1 := by
  have hN0 : N ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul N hN0 with ⟨p₀, hp₀_prime, hN_lt_p₀, hp₀_le_2N⟩
  let emb : { x : ℕ // x ∈ (Finset.Iic N).filter Nat.Prime } ↪ { p : ℕ // Nat.Prime p } :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
     fun x y h => Subtype.ext (congrArg (Subtype.val : { p : ℕ // Nat.Prime p } → ℕ) h)⟩
  let ssub : Finset { p : ℕ // Nat.Prime p } :=
    Finset.map emb ((Finset.Iic N).filter Nat.Prime).attach
  have hsum_eq : partialSum N = ∑ p ∈ ssub, ((p : ℕ) : ℝ) ^ (-3 : ℝ) := by
    unfold partialSum
    dsimp [ssub]
    rw [Finset.sum_map]
    dsimp [emb]
    exact (Finset.sum_attach ((Finset.Iic N).filter Nat.Prime)
      (fun n => (n : ℝ) ^ (-3 : ℝ))).symm
  let q₀ : { p : ℕ // Nat.Prime p } := ⟨p₀, hp₀_prime⟩
  have hq₀_notin : q₀ ∉ ssub := by
    intro hmem
    dsimp [ssub] at hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hx, hxeq⟩
    have hx_le : x.1 ≤ N := Finset.mem_Iic.mp (Finset.mem_filter.mp x.2).1
    have hval : x.1 = p₀ := congrArg Subtype.val hxeq
    omega
  have hins_le : ∑ p ∈ insert q₀ ssub, ((p : ℕ) : ℝ) ^ (-3 : ℝ) ≤ P3 := by
    unfold P3
    exact summable_P3.sum_le_tsum (insert q₀ ssub)
      (fun r _ => Real.rpow_nonneg (Nat.cast_nonneg r.1) _)
  rw [Finset.sum_insert hq₀_notin, ← hsum_eq] at hins_le
  have hq₀_lb : 1 / (8 * (N : ℝ) ^ 3) ≤ ((q₀ : ℕ) : ℝ) ^ (-3 : ℝ) := by
    rw [prime_term_eq_inv_cube]
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_prime.pos
    have hp₀_le : (p₀ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hp₀_le_2N
    have hcube_le : ((p₀ : ℝ) ^ 3) ≤ 8 * (N : ℝ) ^ 3 := by
      calc (p₀ : ℝ) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ hp₀_pos.le hp₀_le 3
        _ = 8 * (N : ℝ) ^ 3 := by ring
    exact one_div_le_one_div_of_le (pow_pos hp₀_pos 3) hcube_le
  have hps_nonneg : 0 ≤ partialSum N := by
    unfold partialSum
    exact Finset.sum_nonneg (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
  refine ⟨by linarith, ?_⟩
  linarith [P3_lt_one]

/-- The actual error exponent of `S_N = ∑_{p ≤ N} p⁻³` relative to `log q_N` is `0` (not `-2`):
`(log |P(3) - S_N|) / (log q_N) → 0` as `N → ∞`. -/
theorem tendsto_log_partialSum_error_div_log_q :
    Tendsto (fun N : ℕ => Real.log |P3 - partialSum N| / Real.log (q N : ℝ))
      atTop (nhds 0) := by
  have hlow_num : Tendsto (fun N : ℕ => -(Real.log 8 + 3 * Real.log ((N + 1 : ℕ) : ℝ)) / (N : ℝ))
      atTop (nhds 0) := by
    have hconst : Tendsto (fun N : ℕ => Real.log 8 / (N : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log 8)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hsum : Tendsto
        (fun N : ℕ => -(Real.log 8 / (N : ℝ) + 3 * (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ))))
        atTop (nhds (-(0 + 3 * 0))) :=
      (hconst.add (tendsto_log_succ_div_atTop.const_mul 3)).neg
    have hzero : (-(0 + 3 * (0 : ℝ))) = 0 := by norm_num
    rw [hzero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN_ne]
  have hlow : Tendsto
      (fun N : ℕ => -(Real.log 8 + 3 * Real.log ((N + 1 : ℕ) : ℝ)) / Real.log (q N : ℝ))
      atTop (nhds 0) := by
    have hq := hlow_num.div tendsto_log_q_div_atTop (by norm_num)
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := by
      have : 0 < N := lt_of_lt_of_le (by norm_num) hN
      exact Nat.cast_ne_zero.mpr this.ne'
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hN_ne _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    obtain ⟨hlb, _⟩ := partialSum_error_bounds (le_trans (by norm_num) hN2)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := lt_of_lt_of_le (by norm_num) hN2
      exact Nat.cast_pos.mpr this
    have h8N_pos : (0 : ℝ) < 8 * (N : ℝ) ^ 3 := by positivity
    have herr_pos : 0 < P3 - partialSum N := lt_of_lt_of_le (one_div_pos.mpr h8N_pos) hlb
    rw [abs_of_pos herr_pos]
    have hlog_ge : -(Real.log 8 + 3 * Real.log ((N + 1 : ℕ) : ℝ)) ≤
        Real.log (P3 - partialSum N) := by
      have h1 : Real.log (1 / (8 * (N : ℝ) ^ 3)) ≤ Real.log (P3 - partialSum N) :=
        Real.log_le_log (one_div_pos.mpr h8N_pos) hlb
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (pow_ne_zero 3 hN_pos.ne'),
        Real.log_pow] at h1
      have hlog_mono : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_le_log hN_pos (by exact_mod_cast Nat.le_succ N)
      push_cast at h1
      linarith
    exact div_le_div_of_nonneg_right hlog_ge (log_q_pos hN2).le
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    obtain ⟨hlb, hub⟩ := partialSum_error_bounds (le_trans (by norm_num) hN2)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := lt_of_lt_of_le (by norm_num) hN2
      exact Nat.cast_pos.mpr this
    have herr_pos : 0 < P3 - partialSum N := lt_of_lt_of_le (by positivity) hlb
    rw [abs_of_pos herr_pos]
    have hlog_le : Real.log (P3 - partialSum N) ≤ 0 :=
      Real.log_nonpos herr_pos.le hub.le
    exact div_nonpos_of_nonpos_of_nonneg hlog_le (log_q_pos hN2).le

/-- Multiplicative truncated Euler product `∏_{p ≤ N} (1 - p⁻³)` (has denominator `q_N` and
converges to `1 / ζ(3)`, staying at distance at least `16 / 27` from `P(3)`). -/
noncomputable def truncEulerInvZeta (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Iic N).filter Nat.Prime, (1 - 1 / ((p : ℕ) : ℝ) ^ 3)

/-- Complement `1 - ∏_{p ≤ N} (1 - p⁻³)` (also has denominator `q_N` and stays at distance at
least `1 / 216` below `P(3)` for all `N ≥ 3`). -/
noncomputable def truncEulerComplement (N : ℕ) : ℝ :=
  1 - truncEulerInvZeta N

theorem weierstrass_prod_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have iht : 1 - ∑ i ∈ t, f i ≤ ∏ i ∈ t, (1 - f i) :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have ha1 : 0 ≤ 1 - f a := sub_nonneg.mpr (hf1 a (Finset.mem_insert_self a t))
    have hsum0 : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    calc 1 - (f a + ∑ i ∈ t, f i)
        ≤ 1 - (f a + ∑ i ∈ t, f i) + f a * ∑ i ∈ t, f i :=
          le_add_of_nonneg_right (mul_nonneg ha0 hsum0)
      _ = (1 - f a) * (1 - ∑ i ∈ t, f i) := by ring
      _ ≤ (1 - f a) * ∏ i ∈ t, (1 - f i) := mul_le_mul_of_nonneg_left iht ha1

theorem sixteen_div_27_le_truncEulerInvZeta_sub_P3 (N : ℕ) :
    (16 / 27 : ℝ) ≤ truncEulerInvZeta N - P3 := by
  have hweier : 1 - partialSum N ≤ truncEulerInvZeta N := by
    unfold truncEulerInvZeta partialSum
    have heq : (∑ p ∈ (Finset.Iic N).filter Nat.Prime, ((p : ℕ) : ℝ) ^ (-3 : ℝ)) =
        ∑ p ∈ (Finset.Iic N).filter Nat.Prime, 1 / ((p : ℕ) : ℝ) ^ 3 :=
      Finset.sum_congr rfl (fun p _ => prime_term_eq_inv_cube p)
    rw [heq]
    refine weierstrass_prod_ge_one_sub_sum _ _ (fun p _ => by positivity) (fun p hp => ?_)
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have h2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2r 3
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hps_le : partialSum N ≤ P3 := by
    by_cases hN0 : N = 0
    · subst hN0
      have hemp : (Finset.Iic 0).filter Nat.Prime = ∅ := by decide
      have : partialSum 0 = 0 := by unfold partialSum; rw [hemp, Finset.sum_empty]
      rw [this]
      exact P3_pos.le
    · obtain ⟨hlb, _⟩ := partialSum_error_bounds (Nat.one_le_iff_ne_zero.mpr hN0)
      have : (0 : ℝ) ≤ 1 / (8 * (N : ℝ) ^ 3) := by positivity
      linarith
  have hP3 := P3_le_eleven_div_54
  linarith

theorem one_div_216_le_P3_sub_truncEulerComplement {N : ℕ} (hN : 3 ≤ N) :
    (1 / 216 : ℝ) ≤ P3 - truncEulerComplement N := by
  unfold truncEulerComplement truncEulerInvZeta
  let s := (Finset.Iic N).filter Nat.Prime
  have h2_mem : 2 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), Nat.prime_two⟩
  have h3_mem : 3 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN, Nat.prime_three⟩
  let t := (s.erase 2).erase 3
  have h3_in_erase2 : 3 ∈ s.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
  have hprod_split :
      (∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ) ^ 3)) =
      (1 - 1 / ((2 : ℕ) : ℝ) ^ 3) * (1 - 1 / ((3 : ℕ) : ℝ) ^ 3) *
        ∏ p ∈ t, (1 - 1 / ((p : ℕ) : ℝ) ^ 3) := by
    rw [← Finset.mul_prod_erase s _ h2_mem,
        ← Finset.mul_prod_erase (s.erase 2) _ h3_in_erase2, mul_assoc]
  have hsum_split :
      partialSum N = (1 / 8 : ℝ) + (1 / 27 : ℝ) + ∑ p ∈ t, 1 / ((p : ℕ) : ℝ) ^ 3 := by
    unfold partialSum
    have heq : (∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-3 : ℝ)) = ∑ p ∈ s, 1 / ((p : ℕ) : ℝ) ^ 3 :=
      Finset.sum_congr rfl (fun p _ => prime_term_eq_inv_cube p)
    change ∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-3 : ℝ) = _
    rw [heq, ← Finset.add_sum_erase s _ h2_mem,
        ← Finset.add_sum_erase (s.erase 2) _ h3_in_erase2]
    norm_num
    ring
  have ht_weier : 1 - ∑ p ∈ t, 1 / ((p : ℕ) : ℝ) ^ 3 ≤
      ∏ p ∈ t, (1 - 1 / ((p : ℕ) : ℝ) ^ 3) := by
    refine weierstrass_prod_ge_one_sub_sum _ _ (fun p _ => by positivity) (fun p hp => ?_)
    have hp_in_s : p ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp_in_s).2.two_le
    have h2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2r 3
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have ht_sum_nonneg : (0 : ℝ) ≤ ∑ p ∈ t, 1 / ((p : ℕ) : ℝ) ^ 3 :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have h23_val : (1 - 1 / ((2 : ℕ) : ℝ) ^ 3) * (1 - 1 / ((3 : ℕ) : ℝ) ^ 3) = 91 / 108 := by
    norm_num
  change (1 / 216 : ℝ) ≤ P3 - (1 - ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ) ^ 3))
  rw [hprod_split, h23_val]
  have hprod_ge : (91 / 108 : ℝ) * (1 - ∑ p ∈ t, 1 / ((p : ℕ) : ℝ) ^ 3) ≤
      (91 / 108 : ℝ) * ∏ p ∈ t, (1 - 1 / ((p : ℕ) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left ht_weier (by norm_num)
  obtain ⟨hlb, _⟩ := partialSum_error_bounds (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) ≤ 1 / (8 * (N : ℝ) ^ 3) := by positivity
  have hps_le_P3 : partialSum N ≤ P3 := by linarith
  linarith

end TLMC.P00000000174
end
