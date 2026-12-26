module

public import Mathlib

/-!
# A threshold for the prime number theorem in arithmetic progressions

For a prime modulus `q`, Mathlib's `Nat.isEquivalent_card_prime_modEq` states that for `c` coprime
to `q` the number of primes `p ≤ x` with `p ≡ c [MOD q]` is asymptotic to `x / (φ q * log x)`.
Here we package this into a single *threshold* `thr q`: for all real `x ≥ thr q` the asymptotic
holds simultaneously for all residue classes `0 < c < q` with relative error at most `1 / (8 q)`.

The point of the threshold is that it is allowed to depend on `q` in an unspecified way: this is
what makes the fixed-modulus statement usable for a sequence of moduli tending to infinity.
-/

@[expose] public section

namespace TLMC.P00000000065

open Nat Finset Asymptotics

/-- `π(x; q, c)`: the number of primes `p ≤ ⌊x⌋₊` with `p ≡ c [MOD q]`. -/
noncomputable def πAP (q c : ℕ) (x : ℝ) : ℕ := #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ c [MOD q]}

/-- The main term `x / ((q - 1) * log x)`; for prime `q` this is `x / (φ q * log x)`. -/
noncomputable def mainTerm (q : ℕ) (x : ℝ) : ℝ := x / (((q - 1 : ℕ) : ℝ) * Real.log x)

/-- A threshold `N` is valid when for all real `x ≥ N` and all `0 < c < q` the count `π(x; q, c)`
is within relative error `1 / (8 q)` of the main term. -/
def thresholds (q : ℕ) : Set ℕ :=
  {N | ∀ x : ℝ, (N : ℝ) ≤ x → ∀ c < q, 0 < c →
      |(πAP q c x : ℝ) - mainTerm q x| ≤ (1 / (8 * (q : ℝ))) * mainTerm q x}

theorem mainTerm_pos {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 < x) : 0 < mainTerm q x := by
  rw [mainTerm]
  have hq' : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hx' : 0 < x := by linarith
  have : 0 < Real.log x := Real.log_pos hx
  positivity

theorem mainTerm_ne_zero {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 < x) : mainTerm q x ≠ 0 :=
  (mainTerm_pos hq hx).ne'

/-- For a prime modulus, a valid threshold exists. -/
theorem thresholds_nonempty {q : ℕ} (hq : q.Prime) : (thresholds q).Nonempty := by
  have hq2 : 2 ≤ q := hq.two_le
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have key : ∀ c : ℕ, 0 < c → c < q → ∃ a : ℝ, ∀ x : ℝ, a ≤ x →
      |(πAP q c x : ℝ) - mainTerm q x| ≤ (1 / (8 * (q : ℝ))) * mainTerm q x := by
    intro c hc0 hcq
    have hc : c.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun h => hc0.ne' (Nat.eq_zero_of_dvd_of_lt h hcq))).symm
    have : NeZero q := ⟨hq.ne_zero⟩
    have heq := Nat.isEquivalent_card_prime_modEq (q := q) (a := c) hc
    rw [Nat.totient_prime hq] at heq
    have heq2 : (fun x => (πAP q c x : ℝ)) ~[Filter.atTop] (fun x => mainTerm q x) := heq
    have hz : ∀ᶠ x in Filter.atTop, mainTerm q x ≠ 0 := by
      filter_upwards [Filter.eventually_gt_atTop 1] with x hx
      exact mainTerm_ne_zero hq2 hx
    rw [isEquivalent_iff_tendsto_one hz] at heq2
    have hev := heq2.eventually
      (Metric.ball_mem_nhds 1 (by positivity : (0 : ℝ) < 1 / (8 * (q : ℝ))))
    simp only [Pi.div_apply] at hev
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hev
    refine ⟨max a 2, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : 1 < x := by linarith
    have hM := mainTerm_ne_zero hq2 hx1
    have hrec := (ha x (le_trans (le_max_left _ _) hx)).le
    have hsplit : (πAP q c x : ℝ) - mainTerm q x =
        ((πAP q c x : ℝ) / mainTerm q x - 1) * mainTerm q x := by
      field_simp
    rw [hsplit]
    calc |((πAP q c x : ℝ) / mainTerm q x - 1) * mainTerm q x|
        = |(πAP q c x : ℝ) / mainTerm q x - 1| * |mainTerm q x| := abs_mul _ _
      _ ≤ (1 / (8 * (q : ℝ))) * |mainTerm q x| := mul_le_mul_of_nonneg_right hrec (abs_nonneg _)
      _ = (1 / (8 * (q : ℝ))) * mainTerm q x := by rw [abs_of_pos (mainTerm_pos hq2 hx1)]
  -- choose the individual thresholds and take a common one
  classical
  choose! a ha using fun (c : ℕ) => key c
  set M : ℝ := (range q).sup' (Finset.nonempty_range_iff.mpr hq.ne_zero)
      (fun c => if 0 < c ∧ c < q then a c else 0) with hM
  refine ⟨⌈M⌉₊, ?_⟩
  rw [thresholds, Set.mem_ofPred_eq]
  intro x hx c hcq hc0
  have hle : a c ≤ (⌈M⌉₊ : ℝ) := by
    have h1 : a c ≤ M := by
      rw [hM]
      simpa only [hc0, hcq, and_self, ite_true] using
        le_sup' (fun c => if 0 < c ∧ c < q then a c else 0) (mem_range.mpr hcq)
    exact h1.trans (Nat.le_ceil _)
  exact ha c hc0 hcq x (hle.trans hx)

/-- The least valid threshold for the modulus `q` (a junk value if `q` is not prime). -/
noncomputable def thr (q : ℕ) : ℕ := sInf (thresholds q)

theorem thr_spec {q : ℕ} (hq : q.Prime) : thr q ∈ thresholds q :=
  Nat.sInf_mem (thresholds_nonempty hq)

/-- **Prime number theorem in arithmetic progressions with a threshold.** For prime `q`, real
`x ≥ thr q` and `0 < c < q`, the number of primes `p ≤ x` in the class `c` is within relative
error `1/(8q)` of `x / ((q-1) log x)`. -/
theorem πAP_approx {q : ℕ} (hq : q.Prime) {x : ℝ} (hx : (thr q : ℝ) ≤ x) {c : ℕ}
    (hc0 : 0 < c) (hcq : c < q) :
    |(πAP q c x : ℝ) - mainTerm q x| ≤ (1 / (8 * (q : ℝ))) * mainTerm q x :=
  thr_spec hq x hx c hcq hc0

end TLMC.P00000000065
