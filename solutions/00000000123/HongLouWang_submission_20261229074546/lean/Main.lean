module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Conjecture 00000000123: an obstruction modulo three -/

@[expose] public section

open Filter Topology

namespace TLMC.P00000000123

/-- The primes in increasing order, starting with `p 0 = 2`. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- Number of the first `N` prime gaps with least nonnegative remainder `r` modulo `m`. -/
noncomputable def hits (m r N : ℕ) : ℕ :=
  Nat.count (fun n ↦ (p (n + 1) - p n) % m = r) N

/-- The even entries of the standard residue system `0, ..., m - 1`. -/
def evenResidues (m : ℕ) : Finset ℕ := (Finset.range m).filter Even

/-- Each even remainder has its uniform share of all gaps in the limit. -/
def UniformEven (m : ℕ) : Prop :=
  ∀ r ∈ evenResidues m, Tendsto (fun N ↦ (hits m r N : ℝ) / N) atTop
    (𝓝 (1 / ((evenResidues m).card : ℝ)))

/-- The change in prime residue compensates for the weight of a gap. -/
lemma transition {a b : ℕ} (hab : a ≤ b) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (if (b - a) % 3 = 0 then 1 else 0) + 2 * (if (b - a) % 3 = 2 then 1 else 0) +
      b % 3 = 1 + a % 3 := by
  grind

private lemma prime_mod_three_ne_zero (n : ℕ) (hn : 2 ≤ n) : p n % 3 ≠ 0 := by
  have hlarge : 3 < p n := lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime n)
  exact fun h ↦ Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) (by decide) hlarge
    (Nat.prime_nth_prime n)

/-- The weighted hit count plus the last residue telescopes. -/
lemma weighted_count (N : ℕ) (hN : 2 ≤ N) :
    hits 3 0 N + 2 * hits 3 2 N + p N % 3 = N + 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [hits, hits, Nat.count_succ _ 1, Nat.count_succ _ 0, Nat.count_succ _ 1,
      Nat.count_succ _ 0, Nat.count_zero, Nat.count_zero]
    norm_num [p, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ n hn ih =>
    have hstep := transition (a := p n) (b := p (n + 1))
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
      (prime_mod_three_ne_zero n hn) (prime_mod_three_ne_zero _ (Nat.le_succ_of_le hn))
    simp only [hits, Nat.count_succ] at ih ⊢
    omega

/-- Explicit counterexample: the two even remainders modulo three cannot each have density 1/2. -/
theorem not_uniform_three : ¬ UniformEven 3 := by
  intro h
  have lower (r : ℕ) (hr : r ∈ evenResidues 3) :
      ∀ᶠ N in atTop, (2 : ℝ) / 5 < (hits 3 r N : ℝ) / N :=
    (h r hr).eventually_const_lt (by norm_num [show (evenResidues 3).card = 2 by decide])
  obtain ⟨N, hN, h₀, h₂⟩ := ((eventually_ge_atTop 10).and
    ((lower 0 (by decide)).and (lower 2 (by decide)))).exists
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hbound : hits 3 0 N + 2 * hits 3 2 N ≤ N + 2 :=
    (Nat.le_add_right _ _).trans_eq (weighted_count N (by omega))
  have hreal : (hits 3 0 N : ℝ) + 2 * hits 3 2 N ≤ (N : ℝ) + 2 := by exact_mod_cast hbound
  have hlarge : (10 : ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hreal, hlarge, (lt_div_iff₀ hpos).mp h₀, (lt_div_iff₀ hpos).mp h₂]

/-- Negation of the conjecture with the standard nonnegative remainders. -/
theorem main : ¬ (∀ m : ℕ, 3 ≤ m → UniformEven m) :=
  fun h ↦ not_uniform_three (h 3 le_rfl)

end TLMC.P00000000123
