module

public import Mathlib
public import TLMC.P00000000065.Threshold
public import TLMC.P00000000065.Liouville

/-!
# The prime sum on the good intervals

For the Liouville-type number `α` of `Liouville.lean` and the test function `f (t) = cos (2π t)` we
bound `∑_{p ≤ x} f ({α p})` on the intervals `[lo k (Q k), hi k (Q k)]`.

On such an interval `α` is within `2 / (Q k * Q (k+1))` of the fraction `r k = A k / Q k`, so
`f ({α p})` is close to `cos (2π A k c / Q k)` where `c = p mod Q k`. Grouping the primes by
residue classes and inserting the prime number theorem in arithmetic progressions modulo the
prime `Q k`, the sum is close to

  `mainTerm (Q k) x * ∑_{c = 1}^{Q k - 1} cos (2π A k c / Q k) = - mainTerm (Q k) x`,

since `∑_{c = 0}^{q - 1} exp (2πi A c / q) = 0` when `q ∤ A`. Hence
`|∑_{p ≤ x} f ({α p})| ≥ (3/4) mainTerm (Q k) x - 1`, which is much larger than `√(x / log x)`.
-/

@[expose] public section

namespace TLMC.P00000000065

open Nat Finset

set_option maxHeartbeats 1000000

/-! ### `cos (2π ·)`, primes as a finset, and elementary bounds -/

/-- `cos (2π t)`. -/
noncomputable def kcos (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)

theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]

theorem abs_cos_le_one (x : ℝ) : |Real.cos x| ≤ 1 :=
  abs_le.2 ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

theorem abs_kcos_le_one (t : ℝ) : |kcos t| ≤ 1 := abs_cos_le_one _

/-- Cosine is `1`-periodic. -/
theorem kcos_fract (t : ℝ) : kcos (Int.fract t) = kcos t := by
  have hfr : Int.fract t = t - (⌊t⌋ : ℝ) := by rw [Int.fract]
  unfold kcos
  have h : 2 * Real.pi * Int.fract t = 2 * Real.pi * t + (-(⌊t⌋) : ℤ) * (2 * Real.pi) := by
    rw [hfr]
    push_cast
    ring
  rw [h]
  exact Real.cos_add_int_mul_two_pi _ _

theorem kcos_add_int (t : ℝ) (n : ℤ) : kcos (t + n) = kcos t := by
  unfold kcos
  have h : 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) := by ring
  rw [h]
  exact Real.cos_add_int_mul_two_pi _ _

theorem kcos_lipschitz (u v : ℝ) : |kcos u - kcos v| ≤ 2 * Real.pi * |u - v| := by
  unfold kcos
  have h := Real.abs_cos_sub_cos_le (2 * Real.pi * u) (2 * Real.pi * v)
  have heq : 2 * Real.pi * u - 2 * Real.pi * v = 2 * Real.pi * (u - v) := by ring
  rw [heq, abs_mul, abs_of_pos two_pi_pos] at h
  exact h

theorem primesLE_eq_filter_Ioc (n : ℕ) : n.primesLE = (Ioc 0 n).filter Nat.Prime := by
  ext p
  rw [Nat.primesLE_eq_filter_range]
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.pos, h1⟩, h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h1, h2⟩

theorem card_primesLE_le (n : ℕ) : n.primesLE.card ≤ n := by
  rw [primesLE_eq_filter_Ioc]
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; simp)

theorem log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith : (0 : ℝ) ≤ x)]
    ring
  rw [h1]
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : 1 ≤ Real.sqrt x := (Real.one_le_sqrt).2 hx
  linarith

/-! ### The cosine sum over a prime modulus -/

theorem exp_two_pi_I_im {t : ℝ} : (2 * Real.pi * Complex.I * (t : ℂ)).im = 2 * Real.pi * t := by
  simp [Complex.mul_im]

theorem exp_two_pi_I_re (u : ℝ) :
    (Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal u)).re = kcos u := by
  unfold kcos
  rw [Complex.exp_re]
  simp [Complex.mul_im]

theorem exp_pow_re (n : ℕ) (t : ℝ) :
    ((Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ^ n).re = kcos (((n : ℕ) : ℝ) * t) := by
  rw [← Complex.exp_natCast_mul]
  have h : (n : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ))
      = 2 * Real.pi * Complex.I * Complex.ofReal (((n : ℕ) : ℝ) * t) := by
    push_cast
    ring
  rw [h, exp_two_pi_I_re]

/-- For `2 ≤ q` and `q ∤ A`, the sum of `cos (2π A c / q)` over a full residue system vanishes. -/
theorem cos_sum_eq_zero' {q A : ℕ} (hq : 2 ≤ q) (hA : ¬ q ∣ A) (t : ℝ)
    (ht : t = ((A : ℕ) : ℝ) / (q : ℝ)) :
    ∑ c ∈ range q, kcos (((A * c : ℕ) : ℝ) / (q : ℝ)) = 0 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · have h1' : (2 * Real.pi : ℝ) = 0 := by exact_mod_cast h1
      linarith [Real.pi_pos]
    · exact Complex.I_ne_zero h2
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have him : 0 ≤ (2 * Real.pi * Complex.I * (t : ℂ)).im := by
    rw [exp_two_pi_I_im]
    exact mul_nonneg two_pi_pos.le ht0
  have hζne : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff_of_im_nonneg him] at h1
    obtain ⟨n, hn⟩ := h1
    have hn' : ((n : ℕ) : ℂ) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I * (((n : ℕ) : ℝ) : ℂ) := by push_cast; ring
    have h5c : (t : ℂ) = (((n : ℕ) : ℝ) : ℂ) :=
      mul_right_cancel₀ hI
        (by rw [mul_comm (t : ℂ) (2 * Real.pi * Complex.I), hn, hn']; ring)
    have h5 : t = (n : ℝ) := by exact_mod_cast h5c
    have h5' : ((A : ℕ) : ℝ) / (q : ℝ) = (n : ℝ) := by rw [← ht]; exact h5
    have h6 : ((A : ℕ) : ℝ) = (n : ℝ) * (q : ℝ) := (div_eq_iff hqR).mp h5'
    exact hA (Dvd.intro n
      (by exact_mod_cast (show (q : ℝ) * (n : ℝ) = ((A : ℕ) : ℝ) by rw [mul_comm]; exact h6.symm)))
  have hqt : (q : ℂ) * (t : ℂ) = ((A : ℕ) : ℂ) := by
    have htC : (t : ℂ) = ((A : ℕ) : ℂ) / ((q : ℕ) : ℂ) := by rw [ht]; push_cast; ring
    rw [htC, mul_comm, div_mul_cancel₀]
    exact hqC
  have hpow : (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ^ q = 1 := by
    rw [← Complex.exp_natCast_mul]
    have h1 : (q : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ))
        = 2 * Real.pi * Complex.I * ((q : ℂ) * (t : ℂ)) := by ring
    rw [h1, hqt]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * ((A : ℕ) : ℂ))
        = Complex.exp (((A : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by rw [mul_comm]
    rw [h2, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hsum : ∑ c ∈ range q, (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ^ c = 0 := by
    rw [geom_sum_eq hζne, hpow, sub_self, zero_div]
  have hre : ∀ c ∈ range q,
      ((Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ^ c).re
        = kcos (((A * c : ℕ) : ℝ) / (q : ℝ)) := by
    intro c hc
    rw [exp_pow_re]
    have hct : ((c : ℕ) : ℝ) * t = ((A * c : ℕ) : ℝ) / (q : ℝ) := by rw [ht]; push_cast; ring
    rw [hct]
  calc ∑ c ∈ range q, kcos (((A * c : ℕ) : ℝ) / (q : ℝ))
      = ∑ c ∈ range q,
          ((Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ^ c).re :=
        sum_congr rfl (fun c hc => (hre c hc).symm)
    _ = (∑ c ∈ range q, (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ^ c).re := by
        rw [Complex.re_sum]
    _ = 0 := by rw [hsum, Complex.zero_re]

theorem cos_sum_eq_zero {q A : ℕ} (hq : 2 ≤ q) (hA : ¬ q ∣ A) :
    ∑ c ∈ range q, kcos (((A * c : ℕ) : ℝ) / (q : ℝ)) = 0 :=
  cos_sum_eq_zero' hq hA _ rfl

/-- The sum over the nonzero residues is `-1`. -/
theorem cos_sum_erase_zero {q A : ℕ} (hq : 2 ≤ q) (hA : ¬ q ∣ A) :
    ∑ c ∈ (range q).erase 0, kcos (((A * c : ℕ) : ℝ) / (q : ℝ)) = -1 := by
  have h0 : 0 ∈ range q := mem_range.mpr (by omega)
  have h0not : 0 ∉ (range q).erase 0 := fun h => (Finset.mem_erase.1 h).1 rfl
  have h := Finset.sum_insert h0not
    (f := fun c : ℕ => kcos (((A * c : ℕ) : ℝ) / (q : ℝ)))
  rw [Finset.insert_erase h0, cos_sum_eq_zero hq hA] at h
  simp only [Nat.cast_zero, zero_div, kcos, mul_zero, Real.cos_zero] at h
  unfold kcos
  linarith

/-! ### Decomposition of the prime sum by residue classes -/

/-- The primes `≤ n`, different from `q`, in the residue class `c` mod `q`. -/
noncomputable def classSet (n q c : ℕ) : Finset ℕ :=
  (n.primesLE.filter (fun p => ¬ (p = q))).filter (fun p => p % q = c)

/-- The primes `≤ n` different from `q`. -/
noncomputable def otherSet (n q : ℕ) : Finset ℕ := n.primesLE.filter (fun p => ¬ (p = q))

/-- The prime `q`, if it is `≤ n`. -/
noncomputable def selfSet (n q : ℕ) : Finset ℕ := n.primesLE.filter (fun p => p = q)

/-- On the residue class `c` mod `q`, the value `cos (2π A p / q)` only depends on `c`. -/
theorem cos_class {q A p c : ℕ} (hq : 0 < q) (hpq : p % q = c) :
    kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ))
      = kcos (((A * c : ℕ) : ℝ) / (q : ℝ)) := by
  have hdm : (p : ℝ) = (q : ℝ) * ((p / q : ℕ) : ℝ) + (c : ℝ) := by
    have h1 := Nat.div_add_mod p q
    rw [hpq] at h1
    exact_mod_cast h1.symm
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have key : ((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ)
      = ((A * c : ℕ) : ℝ) / (q : ℝ) + (((A * (p / q) : ℕ) : ℤ) : ℝ) := by
    have hcast1 : ((A * c : ℕ) : ℝ) = ((A : ℕ) : ℝ) * (c : ℝ) := Nat.cast_mul A c
    have hcast2 : (((A * (p / q) : ℕ) : ℤ) : ℝ) = ((A : ℕ) : ℝ) * (((p / q : ℕ) : ℝ)) := by
      rw [Int.cast_natCast]
      exact Nat.cast_mul _ _
    rw [hcast1, hcast2, hdm]
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hqR, div_mul_eq_mul_div]; ring
  rw [key]
  exact kcos_add_int _ _

/-- Each residue class contributes its size times the common value, plus an error. -/
theorem class_sum (q A : ℕ) (hq : 0 < q) (ρ : ℝ) (x : ℝ) (c : ℕ) :
    ∑ p ∈ classSet (⌊x⌋₊) q c, kcos (ρ * (p : ℝ)) =
      ((classSet (⌊x⌋₊) q c).card : ℝ) * kcos (((A * c : ℕ) : ℝ) / (q : ℝ)) +
      ∑ p ∈ classSet (⌊x⌋₊) q c,
        (kcos (ρ * (p : ℝ)) - kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ))) := by
  classical
  have hmem : ∀ p ∈ classSet (⌊x⌋₊) q c, p % q = c := fun p hp => (Finset.mem_filter.mp hp).2
  have hsplit : ∀ p ∈ classSet (⌊x⌋₊) q c,
      kcos (ρ * (p : ℝ)) = kcos (((A * c : ℕ) : ℝ) / (q : ℝ))
          + (kcos (ρ * (p : ℝ)) - kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ))) := by
    intro p hp
    rw [cos_class hq (hmem p hp)]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- The class `c = 0` contains no prime different from `q`. -/
theorem class_card_zero (q : ℕ) (hq : q.Prime) (x : ℝ) :
    ((classSet (⌊x⌋₊) q 0).card : ℝ) = 0 := by
  have hempty : classSet (⌊x⌋₊) q 0 = ∅ := by
    unfold classSet
    ext p
    constructor
    · intro hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1
      simp only [Finset.mem_range, Nat.lt_succ_iff] at h3
      have hpq : q ∣ p := dvd_of_mod_eq_zero h1.2
      have hne : ¬ (p = q) := h2.2
      rcases Nat.Prime.eq_one_or_self_of_dvd h3.2 q hpq with h | h
      · exact absurd h hq.ne_one
      · exact absurd h.symm hne
    · intro hp
      simp at hp
  rw [hempty]
  simp

/-- For `0 < c < q`, the class set is exactly the set counted by `πAP`. -/
theorem classSet_eq (q c : ℕ) (x : ℝ) (hc0 : 0 < c) (hcq : c < q) :
    classSet (⌊x⌋₊) q c = (Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ c [MOD q]) := by
  have hne : ∀ p : ℕ, p % q = c → p ≠ q := by
    intro p hmod h
    subst h
    rw [Nat.mod_self] at hmod
    omega
  unfold classSet
  rw [primesLE_eq_filter_Ioc, Finset.filter_filter, Finset.filter_filter]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hcq]
  constructor
  · intro h
    have h' : p % q = c ∧ (p.Prime ∧ 0 < p ∧ p ≤ ⌊x⌋₊) := by tauto
    obtain ⟨h1, h2, h3, h4⟩ := h'
    exact ⟨⟨h3, h4⟩, h2, h1⟩
  · rintro ⟨⟨h3, h4⟩, h2, h1⟩
    have h' : (p % q = c ∧ ¬ p = q) ∧ p.Prime ∧ 0 < p ∧ p ≤ ⌊x⌋₊ :=
      ⟨⟨h1, hne p h1⟩, h2, h3, h4⟩
    tauto

theorem class_card (q : ℕ) {c : ℕ} (hc0 : 0 < c) (hcq : c < q) (x : ℝ) :
    (classSet (⌊x⌋₊) q c).card = πAP q c x := by
  rw [classSet_eq q c x hc0 hcq]
  rfl

/-- **Decomposition of the prime sum.** -/
theorem prime_sum_decomp (q A : ℕ) (hq : 0 < q) (ρ : ℝ) (x : ℝ) :
    ∑ p ∈ (⌊x⌋₊).primesLE, kcos (ρ * (p : ℝ)) =
      (∑ c ∈ range q, ((classSet (⌊x⌋₊) q c).card : ℝ) *
          kcos (((A * c : ℕ) : ℝ) / (q : ℝ))) +
      (∑ p ∈ otherSet (⌊x⌋₊) q,
        (kcos (ρ * (p : ℝ)) - kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ)))) +
      ∑ p ∈ selfSet (⌊x⌋₊) q, kcos (ρ * (p : ℝ)) := by
  classical
  have h1 := Finset.sum_filter_add_sum_filter_not (⌊x⌋₊).primesLE (fun p => p = q)
    (fun p : ℕ => kcos (ρ * (p : ℝ)))
  have htriv : ((⌊x⌋₊).primesLE.filter (fun p => ¬ (p = q))).filter
      (fun p => p % q ∈ range q) = (⌊x⌋₊).primesLE.filter (fun p => ¬ (p = q)) :=
    Finset.filter_true_of_mem (fun p _ => mem_range.mpr (Nat.mod_lt p hq))
  have h2 : ∑ c ∈ range q, ∑ p ∈ classSet (⌊x⌋₊) q c, kcos (ρ * (p : ℝ)) =
      ∑ p ∈ otherSet (⌊x⌋₊) q, kcos (ρ * (p : ℝ)) := by
    unfold classSet otherSet
    rw [Finset.sum_fiberwise_eq_sum_filter, htriv]
  have h4 : (∑ c ∈ range q, ∑ p ∈ classSet (⌊x⌋₊) q c,
        (kcos (ρ * (p : ℝ)) - kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ)))) =
      ∑ p ∈ otherSet (⌊x⌋₊) q,
        (kcos (ρ * (p : ℝ)) - kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ))) := by
    unfold classSet otherSet
    rw [Finset.sum_fiberwise_eq_sum_filter, htriv]
  have h3 : (∑ c ∈ range q, ((classSet (⌊x⌋₊) q c).card : ℝ) *
          kcos (((A * c : ℕ) : ℝ) / (q : ℝ))) +
      (∑ c ∈ range q, ∑ p ∈ classSet (⌊x⌋₊) q c,
        (kcos (ρ * (p : ℝ)) - kcos (((A : ℕ) : ℝ) / (q : ℝ) * (p : ℝ)))) =
      ∑ c ∈ range q, ∑ p ∈ classSet (⌊x⌋₊) q c, kcos (ρ * (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ => (class_sum q A hq ρ x c).symm)
  rw [← h4, h3, h2]
  unfold selfSet otherSet
  linarith

/-! ### The bound on the good intervals -/

theorem sqrt_lower {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) {x : ℝ}
    (hx : ((4 * k ^ 4 * q ^ 4 : ℕ) : ℝ) ≤ x) :
    2 * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  calc (2 * (k : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 = ((4 * k ^ 4 * q ^ 4 : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ x := hx

theorem mainTerm_lower {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) {x : ℝ} (hx1 : 1 ≤ x)
    (hx : ((4 * k ^ 4 * q ^ 4 : ℕ) : ℝ) ≤ x) :
    (q : ℝ) ≤ mainTerm q x ∧ x / Real.log x ≤ (q : ℝ) * mainTerm q x ∧
      Real.sqrt x / (2 * (q : ℝ)) ≤ mainTerm q x := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hx0 : (0 : ℝ) < x := by linarith
  have hb : (4 : ℝ) ≤ ((4 * k ^ 4 * q ^ 4 : ℕ) : ℝ) := by
    have hk4 : (1 : ℝ) ≤ (((k : ℕ) ^ 4 : ℕ) : ℝ) := by
      have hkpos : 0 < k := by omega
      have : 0 < k ^ 4 := Nat.pow_pos hkpos
      exact_mod_cast Nat.succ_le_of_lt this
    have hq4 : (1 : ℝ) ≤ ((((q : ℕ) ^ 4 : ℕ) : ℕ) : ℝ) := by
      have : 0 < q ^ 4 := Nat.pow_pos hqpos
      exact_mod_cast Nat.succ_le_of_lt this
    push_cast at hk4 hq4 ⊢
    nlinarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x ≤ 2 * Real.sqrt x := log_le_two_sqrt hx1
  have hsx := sqrt_lower hk (by omega : 1 ≤ q) hx
  have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [this]
  have hm : (0 : ℝ) ≤ ((k : ℝ) ^ 2 - 1) * (q : ℝ) ^ 2 := mul_nonneg (sub_nonneg.mpr hksq) (sq_nonneg _)
  have hden : (((q - 1 : ℕ) : ℝ) * Real.log x) ≤ (q : ℝ) * Real.log x := by
    have : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : q - 1 ≤ q)
    exact mul_le_mul_of_nonneg_right this hlogpos.le
  have hq1' : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have h2 : x / ((q : ℝ) * Real.log x) ≤ mainTerm q x := by
    unfold mainTerm
    exact div_le_div_of_nonneg_left hx0.le (mul_pos hq1' hlogpos) hden
  have h3 : Real.sqrt x / (2 * (q : ℝ)) ≤ x / ((q : ℝ) * Real.log x) := by
    have heq : x / ((q : ℝ) * (2 * Real.sqrt x)) = Real.sqrt x / (2 * (q : ℝ)) := by
      calc x / ((q : ℝ) * (2 * Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) / ((q : ℝ) * (2 * Real.sqrt x)) :=
            by rw [Real.mul_self_sqrt hx0.le]
        _ = Real.sqrt x / (2 * (q : ℝ)) := by
            field_simp
    rw [← heq]
    apply div_le_div_of_nonneg_left hx0.le (mul_pos hqR hlogpos)
    exact mul_le_mul_of_nonneg_left hlog hqR.le
  have h4 : (q : ℝ) ≤ Real.sqrt x / (2 * (q : ℝ)) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (q : ℝ))]
    nlinarith
  have h5 : x / Real.log x = (q : ℝ) * (x / ((q : ℝ) * Real.log x)) := by
    field_simp
  exact ⟨by linarith, by rw [h5]; exact mul_le_mul_of_nonneg_left h2 hqR.le, h3.trans h2⟩

/-- **Bound for the prime sum on the good interval.** For `k ≥ 1` and
`lo k (Q k) ≤ x ≤ hi k (Q k)`, the sum `∑_{p ≤ x} cos (2π α p)` is close to `- mainTerm (Q k) x`. -/
theorem prime_sum_bound {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx1 : ((lo k (Q k) : ℕ) : ℝ) ≤ x) (hx2 : x ≤ ((hi k (Q k) : ℕ) : ℝ)) :
    (∑ p ∈ (⌊x⌋₊).primesLE, kcos (α * (p : ℝ))) ≤ -(3 / 4 : ℝ) * mainTerm (Q k) x + 1 ∧
      (3 / 4 : ℝ) * mainTerm (Q k) x - 1 ≤ -(∑ p ∈ (⌊x⌋₊).primesLE, kcos (α * (p : ℝ))) := by
  have hq : (Q k).Prime := Q_prime hk
  have hq2 : 2 ≤ Q k := hq.two_le
  have hq1 : 1 ≤ Q k := by omega
  have hqR : ((Q k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hA : ¬ (Q k) ∣ A k := (Nat.Prime.coprime_iff_not_dvd hq).mp (A_coprime k).symm
  have hlo : 4 * k ^ 4 * (Q k) ^ 4 ≤ lo k (Q k) := le_max_right _ _
  have hlo' : ((4 * k ^ 4 * (Q k) ^ 4 : ℕ) : ℝ) ≤ x := by
    have h1 : ((4 * k ^ 4 * (Q k) ^ 4 : ℕ) : ℝ) ≤ ((lo k (Q k) : ℕ) : ℝ) := by
      exact_mod_cast hlo
    exact h1.trans hx1
  have hb : (4 : ℝ) ≤ ((4 * k ^ 4 * (Q k) ^ 4 : ℕ) : ℝ) := by
    have hk4 : (1 : ℝ) ≤ (((k : ℕ) ^ 4 : ℕ) : ℝ) := by
      have hkpos : 0 < k := by omega
      have : 0 < k ^ 4 := Nat.pow_pos hkpos
      exact_mod_cast Nat.succ_le_of_lt this
    have hq4 : (1 : ℝ) ≤ ((((Q k : ℕ) ^ 4 : ℕ) : ℕ) : ℝ) := by
      have : 0 < (Q k) ^ 4 := Nat.pow_pos hq.pos
      exact_mod_cast Nat.succ_le_of_lt this
    push_cast at hk4 hq4 ⊢
    nlinarith
  have hx1' : 1 ≤ x := by linarith
  have hx1'' : 1 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx1''
  have hxn : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := by
    exact_mod_cast Nat.floor_le (by linarith)
  have hqRpos : (0 : ℝ) < ((Q k : ℕ) : ℝ) := by exact_mod_cast hq.pos
  have hM := mainTerm_lower hk hq2 hx1' hlo'
  have hMpos : 0 < mainTerm (Q k) x := by linarith
  have hthr : ((thr (Q k) : ℕ) : ℝ) ≤ x := by
    have : ((thr (Q k) : ℕ) : ℝ) ≤ ((lo k (Q k) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    exact this.trans hx1
  -- the gap between `α` and the fraction `A k / Q k`
  have hgap : |α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)|
      ≤ 2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ)) := by
    rw [abs_of_nonneg]
    · have h1 := alpha_sub_le k
      unfold d r at h1
      rw [show 2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))
          = 2 * (1 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))) by ring]
      exact h1
    · have h1 := d_le_alpha_sub k
      have h2 := d_pos k
      unfold d at h1 h2
      unfold r at h1
      linarith
  set M := mainTerm (Q k) x with hMdef
  -- the class `0` contributes nothing
  have hzero : ((classSet (⌊x⌋₊) (Q k) 0).card : ℝ) *
      kcos (((A k * (0 : ℕ) : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) = 0 := by
    rw [class_card_zero (Q k) hq x, zero_mul]
  have hsplit : ∑ c ∈ range (Q k), ((classSet (⌊x⌋₊) (Q k) c).card : ℝ) *
        kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))
      = ∑ c ∈ (range (Q k)).erase 0, ((πAP (Q k) c x : ℕ) : ℝ) *
          kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) := by
    have key : ∀ s : Finset ℕ, 0 ∈ s →
        (∀ c ∈ s.erase 0, ((classSet (⌊x⌋₊) (Q k) c).card : ℝ) = (πAP (Q k) c x : ℝ)) →
        ∑ c ∈ s, ((classSet (⌊x⌋₊) (Q k) c).card : ℝ) *
            kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))
          = ∑ c ∈ s.erase 0, ((πAP (Q k) c x : ℕ) : ℝ) *
              kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) := by
      intro s h0s hcard
      rw [← Finset.insert_erase h0s, Finset.erase_insert (fun h => (Finset.mem_erase.1 h).1 rfl),
        Finset.sum_insert (fun h => (Finset.mem_erase.1 h).1 rfl), hzero, zero_add]
      exact Finset.sum_congr rfl (fun c hc => by rw [hcard c hc])
    refine key (range (Q k)) (mem_range.mpr (by omega)) fun c hc => ?_
    have hc0 : c ≠ 0 := (Finset.mem_erase.1 hc).1
    have hcq : c < Q k := mem_range.mp (Finset.mem_erase.1 hc).2
    exact_mod_cast class_card (Q k) (Nat.pos_of_ne_zero hc0) hcq x
  have hmain : ∑ c ∈ (range (Q k)).erase 0, ((πAP (Q k) c x : ℕ) : ℝ) *
        kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))
      = M * (-1) + ∑ c ∈ (range (Q k)).erase 0, (((πAP (Q k) c x : ℕ) : ℝ) - M) *
          kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) := by
    have h1 : ∀ c ∈ (range (Q k)).erase 0,
        ((πAP (Q k) c x : ℕ) : ℝ) * kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))
          = M * kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) +
            (((πAP (Q k) c x : ℕ) : ℝ) - M) *
              kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) := by
      intro c _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      cos_sum_erase_zero hq2 hA]
  -- the remainder coming from the prime number theorem in arithmetic progressions
  have hR : |∑ c ∈ (range (Q k)).erase 0, (((πAP (Q k) c x : ℕ) : ℝ) - M) *
      kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))| ≤ M / 8 := by
    calc |∑ c ∈ (range (Q k)).erase 0, (((πAP (Q k) c x : ℕ) : ℝ) - M) *
        kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))|
        ≤ ∑ c ∈ (range (Q k)).erase 0, |(((πAP (Q k) c x : ℕ) : ℝ) - M) *
            kcos (((A k * c : ℕ) : ℝ) / ((Q k : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ (range (Q k)).erase 0, (1 / (8 * ((Q k : ℕ) : ℝ))) * M := by
          apply Finset.sum_le_sum
          intro c hc
          have hc0 : 0 < c := Nat.pos_of_ne_zero (Finset.mem_erase.1 hc).1
          have hcq : c < Q k := mem_range.mp (Finset.mem_erase.1 hc).2
          have happ := πAP_approx hq hthr hc0 hcq
          rw [← hMdef] at happ
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_kcos_le_one _) (abs_nonneg _)).trans_eq (mul_one _) |>.trans happ
      _ = (((range (Q k)).erase 0).card : ℝ) * ((1 / (8 * ((Q k : ℕ) : ℝ))) * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M / 8 := by
          rw [Finset.card_erase_of_mem (mem_range.mpr (by omega)), Finset.card_range,
            Nat.cast_sub hq1, Nat.cast_one]
          have hden : (0 : ℝ) < 8 * ((Q k : ℕ) : ℝ) := by positivity
          have hle : ((Q k : ℕ) : ℝ) - 1 ≤ ((Q k : ℕ) : ℝ) := by linarith
          calc (((Q k : ℕ) : ℝ) - 1) * ((1 / (8 * ((Q k : ℕ) : ℝ))) * M)
              = (((Q k : ℕ) : ℝ) - 1) / (8 * ((Q k : ℕ) : ℝ)) * M := by ring
            _ ≤ ((Q k : ℕ) : ℝ) / (8 * ((Q k : ℕ) : ℝ)) * M :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hden.le) hMpos.le
            _ = M / 8 := by
                field_simp
  -- the error coming from replacing `α` by `A k / Q k`
  have hcard_other : (otherSet (⌊x⌋₊) (Q k)).card ≤ ⌊x⌋₊ := by
    unfold otherSet
    exact (card_filter_le _ _).trans (card_primesLE_le _)
  have hsum_p : (∑ p ∈ otherSet (⌊x⌋₊) (Q k), (p : ℝ))
      ≤ ((⌊x⌋₊ : ℕ) : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) := by
    calc (∑ p ∈ otherSet (⌊x⌋₊) (Q k), (p : ℝ))
        ≤ ∑ p ∈ otherSet (⌊x⌋₊) (Q k), ((⌊x⌋₊ : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact_mod_cast Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1
      _ = ((otherSet (⌊x⌋₊) (Q k)).card : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((⌊x⌋₊ : ℕ) : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul hcard_other (Nat.le_refl _)
  have hE : |∑ p ∈ otherSet (⌊x⌋₊) (Q k),
      (kcos (α * (p : ℝ)) - kcos (((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ) * (p : ℝ)))|
      ≤ 2 * Real.pi * (x * x) * (2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))) := by
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := two_pi_pos.le
    calc |∑ p ∈ otherSet (⌊x⌋₊) (Q k),
        (kcos (α * (p : ℝ)) - kcos (((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ) * (p : ℝ)))|
        ≤ ∑ p ∈ otherSet (⌊x⌋₊) (Q k),
          |kcos (α * (p : ℝ)) - kcos (((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ) * (p : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ otherSet (⌊x⌋₊) (Q k),
          2 * Real.pi * ((p : ℝ) * |α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)|) := by
          apply Finset.sum_le_sum
          intro p hp
          calc |kcos (α * (p : ℝ))
              - kcos (((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ) * (p : ℝ))|
              ≤ 2 * Real.pi
                  * |α * (p : ℝ) - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ) * (p : ℝ)| :=
                kcos_lipschitz _ _
            _ = 2 * Real.pi * ((p : ℝ) * |α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)|) := by
                rw [show α * (p : ℝ) - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ) * (p : ℝ)
                    = (p : ℝ) * (α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)) by ring]
                simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) by positivity)]
      _ = 2 * Real.pi * ((∑ p ∈ otherSet (⌊x⌋₊) (Q k), (p : ℝ))
          * |α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)|) := by
          rw [← Finset.mul_sum, Finset.sum_mul]
      _ ≤ 2 * Real.pi * ((((⌊x⌋₊ : ℕ) : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ))
          * |α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum_p (abs_nonneg _)) hpi
      _ ≤ 2 * Real.pi * ((x * x) * |α - ((A k : ℕ) : ℝ) / ((Q k : ℕ) : ℝ)|) := by
        have hxx : ((⌊x⌋₊ : ℕ) : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) ≤ x * x :=
          mul_le_mul hxn hxn (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hxx (abs_nonneg _)) hpi
      _ ≤ 2 * Real.pi * ((x * x) * (2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap (mul_self_nonneg x)) hpi
      _ = 2 * Real.pi * (x * x) * (2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))) := by ring
  -- the contribution of the prime `Q k` itself
  have hT : |∑ p ∈ selfSet (⌊x⌋₊) (Q k), kcos (α * (p : ℝ))| ≤ 1 := by
    have hcard : (selfSet (⌊x⌋₊) (Q k)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb =>
        ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
    calc |∑ p ∈ selfSet (⌊x⌋₊) (Q k), kcos (α * (p : ℝ))|
        ≤ ∑ p ∈ selfSet (⌊x⌋₊) (Q k), |kcos (α * (p : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ selfSet (⌊x⌋₊) (Q k), 1 := Finset.sum_le_sum (fun p _ => abs_kcos_le_one _)
      _ = ((selfSet (⌊x⌋₊) (Q k)).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  -- compare the error with the main term
  have hEb : 2 * Real.pi * (x * x) * (2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))) ≤ M / 8 := by
    have hQnext : ((2 ^ 10 * (hi k (Q k)) ^ 2 + 2 * Q k + 1 : ℕ) : ℝ) < ((Q (k + 1) : ℕ) : ℝ) := by
      have h := Q_succ_gt_bound k
      unfold nextBound at h
      exact_mod_cast h
    have hqnext : ((2 ^ 10 : ℕ) : ℝ) * (((hi k (Q k) : ℕ) : ℝ)) ^ 2 < ((Q (k + 1) : ℕ) : ℝ) := by
      push_cast at hQnext ⊢
      have hnn : (0 : ℝ) ≤ ((2 * (Q k : ℕ) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hnn
      linarith
    have hx2' : x ^ 2 ≤ (((hi k (Q k) : ℕ) : ℝ)) ^ 2 := by
      apply (sq_le_sq₀ (by linarith) (by linarith)).2
      exact_mod_cast hx2
    have hpi : 32 * Real.pi ≤ ((2 ^ 10 : ℕ) : ℝ) := by
      norm_num
      linarith [Real.pi_le_four]
    have hq1R : (1 : ℝ) ≤ ((Q k : ℕ) : ℝ) := by exact_mod_cast hq1
    have hqsq : (1 : ℝ) ≤ ((Q k : ℕ) : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (((Q k : ℕ) : ℝ) - 1)]
    have h1 : 32 * Real.pi * x ^ 2 ≤ ((2 ^ 10 : ℕ) : ℝ) * (((hi k (Q k) : ℕ) : ℝ)) ^ 2 := by
      calc 32 * Real.pi * x ^ 2 ≤ 32 * Real.pi * (((hi k (Q k) : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hx2' (by linarith [Real.pi_pos])
        _ ≤ ((2 ^ 10 : ℕ) : ℝ) * (((hi k (Q k) : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
    have h2 : ((2 ^ 10 : ℕ) : ℝ) * (((hi k (Q k) : ℕ) : ℝ)) ^ 2
        ≤ ((Q k : ℕ) : ℝ) ^ 2 * ((Q (k + 1) : ℕ) : ℝ) := by
      have h2a : ((Q (k + 1) : ℕ) : ℝ) ≤ ((Q k : ℕ) : ℝ) ^ 2 * ((Q (k + 1) : ℕ) : ℝ) := by
        calc ((Q (k + 1) : ℕ) : ℝ) = 1 * ((Q (k + 1) : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ ((Q k : ℕ) : ℝ) ^ 2 * ((Q (k + 1) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hqsq (by linarith)
      exact hqnext.le.trans h2a
    have key : 32 * Real.pi * x ^ 2 ≤ ((Q k : ℕ) : ℝ) ^ 2 * ((Q (k + 1) : ℕ) : ℝ) :=
      h1.trans h2
    have hden : (0 : ℝ) ≤ 8 * (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ)) := by positivity
    have hQ1nz : ((Q (k + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Q_pos (k + 1)).ne'
    calc 2 * Real.pi * (x * x) * (2 / (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ)))
        = (32 * Real.pi * x ^ 2) / (8 * (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))) := by
          field_simp; ring
      _ ≤ (((Q k : ℕ) : ℝ) ^ 2 * ((Q (k + 1) : ℕ) : ℝ))
          / (8 * (((Q k : ℕ) : ℝ) * ((Q (k + 1) : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_right key hden
      _ = ((Q k : ℕ) : ℝ) / 8 := by
          field_simp
      _ ≤ M / 8 := by
          exact div_le_div_of_nonneg_right hM.1 (by norm_num)
  -- combine
  rw [prime_sum_decomp (Q k) (A k) (Q_pos k) α x, hsplit, hmain]
  obtain ⟨hR1, hR2⟩ := abs_le.mp hR
  obtain ⟨hE1, hE2⟩ := abs_le.mp hE
  obtain ⟨hT1, hT2⟩ := abs_le.mp hT
  constructor <;> linarith

/-! ### The normalized sum blows up on the good intervals -/

theorem ratio_lemma {k Q y s x L M : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y) (hs : 0 < s)
    (hyy : y * y = x) (hss : s * s = L) (hkey : k * Q * s ≤ y) (hM2 : x / L ≤ Q * M) :
    k * (y / s) ≤ M := by
  rw [← mul_div_assoc]
  have hA : k * y / s ≤ x / (Q * L) := by
    rw [div_le_div_iff₀ hs (by rw [← hss]; positivity)]
    calc k * y * (Q * L) = (y * s) * (k * Q * s) := by rw [← hss]; ring
      _ ≤ (y * s) * y := mul_le_mul_of_nonneg_left hkey (mul_nonneg hy hs.le)
      _ = x * s := by rw [← hyy]; ring
  have hB : x / (Q * L) ≤ M := by
    rw [mul_comm Q L, div_mul_eq_div_div, div_le_iff₀ hQ, mul_comm]
    exact hM2
  exact hA.trans hB

/-- **Blow-up of the normalized sum (signed form).** For `k ≥ 2` and `lo k (Q k) ≤ x ≤ hi k (Q k)`,
the normalized sum is at most `- k / 2`. -/
theorem normalized_blowup_neg {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx1 : ((lo k (Q k) : ℕ) : ℝ) ≤ x) (hx2 : x ≤ ((hi k (Q k) : ℕ) : ℝ)) :
    (∑ p ∈ (⌊x⌋₊).primesLE, kcos (α * (p : ℝ))) / Real.sqrt (x / Real.log x) ≤ -(k : ℝ) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hq : (Q k).Prime := Q_prime hk1
  have hq1 : 1 ≤ Q k := hq.one_le
  have hq2 : 2 ≤ Q k := hq.two_le
  have hkpos : 0 < k := by omega
  have hqR : (0 : ℝ) < ((Q k : ℕ) : ℝ) := by exact_mod_cast hq.pos
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlo : 4 * k ^ 4 * (Q k) ^ 4 ≤ lo k (Q k) := le_max_right _ _
  have hlo' : ((4 * k ^ 4 * (Q k) ^ 4 : ℕ) : ℝ) ≤ x := by
    have h1 : ((4 * k ^ 4 * (Q k) ^ 4 : ℕ) : ℝ) ≤ ((lo k (Q k) : ℕ) : ℝ) := by
      exact_mod_cast hlo
    exact h1.trans hx1
  have hb : (4 : ℝ) ≤ ((4 * k ^ 4 * (Q k) ^ 4 : ℕ) : ℝ) := by
    have hk4 : (1 : ℝ) ≤ (((k : ℕ) ^ 4 : ℕ) : ℝ) := by
      have : 0 < k ^ 4 := Nat.pow_pos hkpos
      exact_mod_cast Nat.succ_le_of_lt this
    have hq4 : (1 : ℝ) ≤ ((((Q k : ℕ) ^ 4 : ℕ) : ℕ) : ℝ) := by
      have : 0 < (Q k) ^ 4 := Nat.pow_pos hq.pos
      exact_mod_cast Nat.succ_le_of_lt this
    push_cast at hk4 hq4 ⊢
    nlinarith
  have hx1' : 1 ≤ x := by linarith
  have hx1'' : 1 < x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx1''
  have hlog0 : 0 ≤ Real.log x := hlogpos.le
  obtain ⟨hM1, hM2, hM3⟩ := mainTerm_lower hk1 hq2 hx1' hlo'
  have hMpos : 0 < mainTerm (Q k) x := by linarith
  obtain ⟨hS1, hS2⟩ := prime_sum_bound hk1 hx1 hx2
  -- the main term is at least `8`
  have hM8 : (8 : ℝ) ≤ mainTerm (Q k) x := by
    have h1 := sqrt_lower hk1 hq1 hlo'
    have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hq2R : (2 : ℝ) ≤ ((Q k : ℕ) : ℝ) := by exact_mod_cast hq2
    have h4 : (k : ℝ) ^ 2 * ((Q k : ℕ) : ℝ) ≤ Real.sqrt x / (2 * ((Q k : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((Q k : ℕ) : ℝ))]
      nlinarith
    nlinarith
  -- the normalized main term is at least `k`
  have hkey0 : (k : ℝ) * ((Q k : ℕ) : ℝ) * Real.sqrt (Real.log x) ≤ Real.sqrt x := by
    have h1 := sqrt_lower hk1 hq1 hlo'
    refine (sq_le_sq₀ (show 0 ≤ (k : ℝ) * ((Q k : ℕ) : ℝ) * Real.sqrt (Real.log x) by positivity)
      (Real.sqrt_nonneg x)).mp ?_
    have hls : Real.log x ≤ 2 * Real.sqrt x := log_le_two_sqrt hx1'
    calc ((k : ℝ) * ((Q k : ℕ) : ℝ) * Real.sqrt (Real.log x)) ^ 2
        = ((k : ℝ) * ((Q k : ℕ) : ℝ)) ^ 2 * Real.log x := by
          rw [mul_pow, Real.sq_sqrt hlog0]
      _ ≤ ((k : ℝ) * ((Q k : ℕ) : ℝ)) ^ 2 * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hls (sq_nonneg _)
      _ = 2 * (k : ℝ) ^ 2 * ((Q k : ℕ) : ℝ) ^ 2 * Real.sqrt x := by rw [mul_pow]; ring
      _ ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg x)
      _ = Real.sqrt x ^ 2 := (Real.mul_self_sqrt hx0.le).trans (Real.sq_sqrt hx0.le).symm
  have hkN : (k : ℝ) * (Real.sqrt x / Real.sqrt (Real.log x)) ≤ mainTerm (Q k) x :=
    ratio_lemma (Q := ((Q k : ℕ) : ℝ)) (y := Real.sqrt x) (s := Real.sqrt (Real.log x)) hqR
      (Real.sqrt_nonneg x) (Real.sqrt_pos.2 hlogpos)
      (Real.mul_self_sqrt hx0.le) (Real.mul_self_sqrt hlog0) hkey0 hM2
  have hstep1 : (k : ℝ) / 2 * (Real.sqrt x / Real.sqrt (Real.log x)) ≤ mainTerm (Q k) x / 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hkN (by norm_num)
  have hstep2 : mainTerm (Q k) x / 2 ≤ (3 / 4 : ℝ) * mainTerm (Q k) x - 1 := by linarith
  have hNpos : 0 < Real.sqrt x / Real.sqrt (Real.log x) :=
    div_pos (Real.sqrt_pos.2 hx0) (Real.sqrt_pos.2 hlogpos)
  rw [Real.sqrt_div hx0.le, div_le_iff₀ hNpos]
  have hstep1' : -(mainTerm (Q k) x) / 2
      ≤ -(k : ℝ) / 2 * (Real.sqrt x / Real.sqrt (Real.log x)) := by
    nlinarith [hstep1]
  linarith

/-- **Blow-up of the normalized sum.** For `k ≥ 2` and `lo k (Q k) ≤ x ≤ hi k (Q k)`,
`|S (x)| / √ (x / log x) ≥ k / 2`. -/
theorem normalized_blowup {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx1 : ((lo k (Q k) : ℕ) : ℝ) ≤ x) (hx2 : x ≤ ((hi k (Q k) : ℕ) : ℝ)) :
    (k : ℝ) / 2 ≤ |(∑ p ∈ (⌊x⌋₊).primesLE, kcos (α * (p : ℝ))) / Real.sqrt (x / Real.log x)| := by
  have h := (neg_le_neg (normalized_blowup_neg hk hx1 hx2)).trans (neg_le_abs _)
  linarith

end TLMC.P00000000065
