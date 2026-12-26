module

public import Mathlib
public import TLMC.P00000000065.Threshold

/-!
# A Liouville-type number with prime denominators

We construct a strictly increasing sequence of fractions `r k = A k / Q k` whose denominators
`Q k` are primes (for `k ≥ 1`), with `A k` coprime to `Q k`, such that:

* `r (k+1) = r k + 1 / (Q k * Q (k+1))`, so the increments decrease geometrically and
  `α := sSup (Set.range r)` satisfies `0 < 1/(Q k * Q (k+1)) ≤ α - r k ≤ 2 / (Q k * Q (k+1))`;
* `Q (k+1)` exceeds a bound `nextBound k (Q k)` prescribed at stage `k`, and `2 * Q k < Q (k+1)`.

The numerators are kept coprime to the denominators by choosing `Q (k+1)` in the residue class
`-(A k)⁻¹` modulo `Q k` (which contains primes by Dirichlet's theorem,
`Nat.forall_exists_prime_gt_and_eq_mod`), so that `Q k ∣ 1 + A k * Q (k+1)` and
`A (k+1) := (1 + A k * Q (k+1)) / Q k` satisfies `A (k+1) * Q k = 1 + A k * Q (k+1)`.

The gap between `r k` and `α` is so small that `α` is irrational (Liouville's argument).
-/

@[expose] public section

namespace TLMC.P00000000065

open Nat

/-- Lower endpoint of the "good" interval at stage `k` for modulus `q`. -/
noncomputable def lo (k q : ℕ) : ℕ := max (thr q) (4 * k ^ 4 * q ^ 4)

/-- Upper endpoint of the "good" interval at stage `k` for modulus `q`. -/
noncomputable def hi (k q : ℕ) : ℕ := 2 ^ k * lo k q

/-- The lower bound that the next prime denominator has to exceed. -/
noncomputable def nextBound (k q : ℕ) : ℕ := 2 ^ 10 * (hi k q) ^ 2 + 2 * q + 1

/-- Dirichlet's theorem provides the next prime denominator. -/
theorem exists_next_prime (k a q : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    ∃ Q, nextBound k q < Q ∧ Q.Prime ∧ q ∣ 1 + a * Q := by
  by_cases hq1 : q = 1
  · subst hq1
    obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (nextBound k 1 + 1)
    exact ⟨Q, by omega, hQp, Nat.one_dvd _⟩
  · have : NeZero q := ⟨by omega⟩
    have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    have hv : IsUnit ((-(hu.unit⁻¹) : (ZMod q)ˣ) : ZMod q) := (-hu.unit⁻¹ : (ZMod q)ˣ).isUnit
    obtain ⟨Q, hQ, hQp, hQz⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod (q := q) (a := ((-(hu.unit⁻¹) : (ZMod q)ˣ) : ZMod q))
        hv (nextBound k q)
    refine ⟨Q, hQ, hQp, ?_⟩
    have hval : (a : ZMod q) * ((-(hu.unit⁻¹) : (ZMod q)ˣ) : ZMod q) = -1 := by
      have h1 : (a : ZMod q) * ((-(hu.unit⁻¹) : (ZMod q)ˣ) : ZMod q)
          = ((hu.unit : (ZMod q)ˣ) : ZMod q) * ((-(hu.unit⁻¹) : (ZMod q)ˣ) : ZMod q) := by
        rw [hu.unit_spec]
      rw [h1, ← Units.val_mul]
      simp
    have h0 : ((a * Q + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [hQz, hval]
      ring
    have h1 : q ∣ a * Q + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    simpa [Nat.add_comm] using h1

/-- The next prime denominator chosen at stage `k` from the state `(q, a)`. -/
noncomputable def nxt (k : ℕ) (s : ℕ × ℕ) : ℕ :=
  sInf {Q : ℕ | nextBound k s.1 < Q ∧ Q.Prime ∧ s.1 ∣ 1 + s.2 * Q}

theorem nxt_spec (k : ℕ) {s : ℕ × ℕ} (hq : 0 < s.1) (ha : s.2.Coprime s.1) :
    nextBound k s.1 < nxt k s ∧ (nxt k s).Prime ∧ s.1 ∣ 1 + s.2 * nxt k s := by
  obtain ⟨Q, hQ⟩ := exists_next_prime k s.2 s.1 hq ha
  exact Nat.sInf_mem
    (s := {Q : ℕ | nextBound k s.1 < Q ∧ Q.Prime ∧ s.1 ∣ 1 + s.2 * Q}) ⟨Q, hQ⟩

/-- The recursion step. -/
noncomputable def step (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (nxt k s, (1 + s.2 * nxt k s) / s.1)

/-- The state `(Q k, A k)`. -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => step k (st k)

/-- The sequence of prime denominators. -/
noncomputable def Q (k : ℕ) : ℕ := (st k).1

/-- The sequence of numerators. -/
noncomputable def A (k : ℕ) : ℕ := (st k).2

theorem Q_zero : Q 0 = 1 := rfl
theorem A_zero : A 0 = 1 := rfl

theorem Q_succ (k : ℕ) : Q (k + 1) = nxt k (st k) := rfl

theorem A_succ (k : ℕ) : A (k + 1) = (1 + A k * Q (k + 1)) / Q k := rfl

theorem step_spec (k : ℕ) {s : ℕ × ℕ} (hq : 0 < s.1) (ha : 0 < s.2) (hc : s.2.Coprime s.1) :
    0 < (1 + s.2 * nxt k s) / s.1 ∧ ((1 + s.2 * nxt k s) / s.1).Coprime (nxt k s) ∧
      nextBound k s.1 < nxt k s ∧ (nxt k s).Prime ∧
      ((1 + s.2 * nxt k s) / s.1) * s.1 = 1 + s.2 * nxt k s := by
  have h := nxt_spec k hq hc
  have hdiv : s.1 ∣ 1 + s.2 * nxt k s := h.2.2
  have heq2 : ((1 + s.2 * nxt k s) / s.1) * s.1 = 1 + s.2 * nxt k s :=
    Nat.div_mul_cancel hdiv
  refine ⟨?_, ?_, h.1, h.2.1, heq2⟩
  · have hlt : s.1 < nxt k s := by
      have h1 := h.1
      unfold nextBound at h1
      omega
    have hle : s.1 ≤ s.2 * nxt k s :=
      (Nat.le_mul_of_pos_left _ ha).trans (Nat.mul_le_mul_left _ hlt.le)
    have hle2 : s.1 ≤ 1 + s.2 * nxt k s := by omega
    exact Nat.div_pos hle2 hq
  · refine ((h.2.1.coprime_iff_not_dvd).mpr (fun hdvd => ?_)).symm
    have h1 : nxt k s ∣ 1 := by
      have h2 : nxt k s ∣ ((1 + s.2 * nxt k s) / s.1) * s.1 - s.2 * nxt k s :=
        Nat.dvd_sub (hdvd.mul_right s.1) (Nat.dvd_mul_left (nxt k s) s.2)
      rw [heq2] at h2
      simpa using h2
    have := Nat.dvd_one.mp h1
    exact absurd h.2.1.one_lt (by omega)

theorem st_pos : ∀ k, 0 < Q k ∧ 0 < A k ∧ (A k).Coprime (Q k) := by
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
      obtain ⟨hQ, hA, hcop⟩ := ih
      rw [A_succ k, Q_succ k]
      have h := step_spec k (s := st k) hQ hA hcop
      exact ⟨h.2.2.2.1.pos, h.1, h.2.1⟩

theorem st_step (k : ℕ) : nextBound k (Q k) < Q (k + 1) ∧ (Q (k + 1)).Prime ∧
    A (k + 1) * Q k = 1 + A k * Q (k + 1) := by
  obtain ⟨hQ, hA, hcop⟩ := st_pos k
  have h := step_spec k (s := st k) hQ hA hcop
  rw [A_succ k, Q_succ k]
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem Q_pos (k : ℕ) : 0 < Q k := (st_pos k).1
theorem A_pos (k : ℕ) : 0 < A k := (st_pos k).2.1
theorem A_coprime (k : ℕ) : (A k).Coprime (Q k) := (st_pos k).2.2
theorem Q_succ_gt_bound (k : ℕ) : nextBound k (Q k) < Q (k + 1) := (st_step k).1
theorem Q_succ_prime (k : ℕ) : (Q (k + 1)).Prime := (st_step k).2.1
theorem A_succ_mul (k : ℕ) : A (k + 1) * Q k = 1 + A k * Q (k + 1) := (st_step k).2.2

theorem Q_prime {k : ℕ} (hk : 1 ≤ k) : (Q k).Prime := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact Q_succ_prime k

theorem Q_two_pow (k : ℕ) : 2 ^ k ≤ Q k := by
  induction k with
  | zero => simp [Q_zero]
  | succ k ih =>
      have h := Q_succ_gt_bound k
      unfold nextBound at h
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2]
      omega

theorem Q_lt_succ (k : ℕ) : Q k < Q (k + 1) := by
  have h := Q_succ_gt_bound k
  have : nextBound k (Q k) = 2 ^ 10 * (hi k (Q k)) ^ 2 + 2 * Q k + 1 := rfl
  omega

theorem Q_two_le (k : ℕ) : 2 ≤ Q (k + 1) := (Q_succ_prime k).two_le

theorem Q_two_lt_succ (k : ℕ) : 2 * Q k < Q (k + 1) := by
  have h := Q_succ_gt_bound k
  have : nextBound k (Q k) = 2 ^ 10 * (hi k (Q k)) ^ 2 + 2 * Q k + 1 := rfl
  omega

/-- The partial fractions `A k / Q k`. -/
noncomputable def r (k : ℕ) : ℝ := (A k : ℝ) / (Q k : ℝ)

/-- The increments of `r`. -/
noncomputable def d (k : ℕ) : ℝ := 1 / ((Q k : ℝ) * (Q (k + 1) : ℝ))

/-- The limit, as a supremum of the increasing sequence `r`. -/
noncomputable def α : ℝ := sSup (Set.range r)

theorem Q_cast_pos (k : ℕ) : 0 < (Q k : ℝ) := by exact_mod_cast Q_pos k

theorem d_pos (k : ℕ) : 0 < d k :=
  one_div_pos.mpr (mul_pos (Q_cast_pos k) (Q_cast_pos (k + 1)))

theorem r_pos (k : ℕ) : 0 < r k := div_pos (by exact_mod_cast A_pos k) (Q_cast_pos k)

theorem A_succ_mul_real (k : ℕ) :
    (A (k + 1) : ℝ) * (Q k : ℝ) = 1 + (A k : ℝ) * (Q (k + 1) : ℝ) := by
  exact_mod_cast A_succ_mul k

theorem r_succ (k : ℕ) : r (k + 1) = r k + d k := by
  have h := A_succ_mul_real k
  have hQ := Q_cast_pos k
  have hQ1 := Q_cast_pos (k + 1)
  have hA := r_pos k
  unfold r d
  field_simp
  linarith

theorem d_half (k : ℕ) : d (k + 1) ≤ d k / 2 := by
  have h1 := Q_two_lt_succ k
  have h2 := Q_two_lt_succ (k + 1)
  have hQk : (Q k : ℝ) ≠ 0 := (Q_cast_pos k).ne'
  have hQ1 : (Q (k + 1) : ℝ) ≠ 0 := (Q_cast_pos (k + 1)).ne'
  have hQ2 : (Q (k + 2) : ℝ) ≠ 0 := (Q_cast_pos (k + 2)).ne'
  have h1' : 2 * (Q k : ℝ) < (Q (k + 1) : ℝ) := by exact_mod_cast h1
  have h2' : 2 * (Q (k + 1) : ℝ) < (Q (k + 2) : ℝ) := by exact_mod_cast h2
  unfold d
  field_simp
  linarith

theorem r_add (k j : ℕ) (h : k ≤ j) : r j + 2 * d j ≤ r k + 2 * d k := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
      have h1 : r (j + 1) + 2 * d (j + 1) = (r j + d j) + 2 * d (j + 1) := by rw [r_succ]
      have h2 := d_half j
      have hpos : 0 ≤ d j := (d_pos j).le
      linarith

theorem r_mono : Monotone r := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
      have h1 : r (m + 1) = r m + d m := r_succ m
      have h2 : 0 < d m := d_pos m
      linarith

theorem range_bdd : BddAbove (Set.range r) := by
  refine ⟨r 0 + 2 * d 0, ?_⟩
  rintro y ⟨j, rfl⟩
  have h := r_add 0 j (zero_le _)
  have : 0 ≤ 2 * d j := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d_pos j).le
  linarith

theorem alpha_le (k : ℕ) : α ≤ r k + 2 * d k := by
  unfold α
  refine csSup_le ⟨r k, ⟨k, rfl⟩⟩ ?_
  rintro y ⟨j, rfl⟩
  by_cases h : k ≤ j
  · have hadd := r_add k j h
    have : 0 ≤ 2 * d j := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d_pos j).le
    linarith
  · have h1 : r j ≤ r k := r_mono (le_of_lt (by omega : j < k))
    have h2 : 0 ≤ 2 * d k := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d_pos k).le
    linarith

theorem r_le_alpha (k : ℕ) : r k ≤ α := by
  unfold α
  exact le_csSup range_bdd ⟨k, rfl⟩

theorem alpha_pos : 0 < α := by
  have h := r_le_alpha 0
  have : r 0 = 1 := by simp [r, Q_zero, A_zero]
  linarith

/-- The gap between `α` and `r k` is at most `2 / (Q k * Q (k+1))`. -/
theorem alpha_sub_le (k : ℕ) : α - r k ≤ 2 * d k := by
  have h := alpha_le k
  linarith

theorem d_le_alpha_sub (k : ℕ) : d k ≤ α - r k := by
  have h := r_le_alpha (k + 1)
  rw [r_succ] at h
  linarith

theorem two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

/-- **`α` is irrational** (Liouville's argument). -/
theorem alpha_irrational : Irrational α := by
  rw [irrational_iff_ne_rational]
  intro a b hb hα
  have main : ∀ a b : ℤ, 0 < b → α ≠ (a : ℝ) / b := by
    intro a b hbpos hab
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hbpos
    have heq : ∀ k : ℕ, ((a * (Q k : ℤ) - b * (A k : ℤ) : ℤ) : ℝ) =
        (α - r k) * ((b : ℝ) * (Q k : ℝ)) := by
      intro k
      rw [hab]
      unfold r
      have hQ : ((Q k : ℕ) : ℝ) ≠ 0 := (Q_cast_pos k).ne'
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
      push_cast
      field_simp
    -- the integer `a * Q k - b * A k` is a positive integer, hence at least `1`
    have key : ∀ k : ℕ, (1 : ℤ) ≤ a * (Q k : ℤ) - b * (A k : ℤ) := by
      intro k
      have hpos : 0 < α - r k := by
        have h1 := d_le_alpha_sub k
        have h2 := d_pos k
        linarith
      have hm : 0 < (b : ℝ) * (Q k : ℝ) := mul_pos hbR (Q_cast_pos k)
      have hz : (0 : ℝ) < ((a * (Q k : ℤ) - b * (A k : ℤ) : ℤ) : ℝ) := by
        rw [heq k]; exact mul_pos hpos hm
      have hz' : (0 : ℤ) < a * (Q k : ℤ) - b * (A k : ℤ) := by exact_mod_cast hz
      omega
    have hdiff : ∀ k : ℕ, (1 : ℝ) / ((b : ℝ) * (Q k : ℝ)) ≤ α - r k := by
      intro k
      have hm : 0 < (b : ℝ) * (Q k : ℝ) := mul_pos hbR (Q_cast_pos k)
      rw [div_le_iff₀ hm]
      have hm2 : (1 : ℝ) ≤ ((a * (Q k : ℤ) - b * (A k : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast key k
      rw [← heq k]
      exact hm2
    have hQle : ∀ k : ℕ, (Q (k + 1) : ℝ) ≤ 2 * (b : ℝ) := by
      intro k
      have h1 := hdiff k
      have h2 := alpha_sub_le k
      unfold d at h2
      have h : (1 : ℝ) / ((b : ℝ) * (Q k : ℝ)) ≤ 2 * (1 / ((Q k : ℝ) * (Q (k + 1) : ℝ))) :=
        h1.trans h2
      have hQk : (Q k : ℝ) ≠ 0 := (Q_cast_pos k).ne'
      have hQ1 : (Q (k + 1) : ℝ) ≠ 0 := (Q_cast_pos (k + 1)).ne'
      have hbn : (b : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
      field_simp at h
      nlinarith [Q_cast_pos k]
    -- but `Q k ≥ 2 ^ k` is unbounded
    set n := b.toNat with hn
    have hn' : (n : ℤ) = b := Int.toNat_of_nonneg hbpos.le
    have hQ : ((Q (n + 1 + 1) : ℕ) : ℝ) ≤ 2 * (b : ℝ) := hQle (n + 1)
    have hlow : ((2 ^ (n + 1 + 1) : ℕ) : ℝ) ≤ ((Q (n + 1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast Q_two_pow (n + 1 + 1)
    have hexp : ((2 ^ (n + 1 + 1) : ℕ) : ℝ) = 4 * ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      ring
    have hgt : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast two_pow_gt n
    have hncast : (n : ℝ) = (b : ℝ) := by exact_mod_cast hn'
    have hnonneg : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by positivity
    rw [hexp] at hlow
    linarith
  by_cases hbpos : 0 < b
  · exact main a b hbpos hα
  · have hbn : b < 0 := by omega
    refine main (-a) (-b) (by omega) ?_
    rw [hα]
    push_cast
    rw [neg_div_neg_eq]

end TLMC.P00000000065
