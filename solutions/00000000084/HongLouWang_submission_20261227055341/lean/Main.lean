module

public import Mathlib

@[expose] public section

/-! Classification of perfectly nonlinear functions on prime fields by polynomial moments. -/

namespace TLMC.P00000000084

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every nonzero increment gives a permutation of the field. -/
def PN (f : ZMod p → ZMod p) : Prop :=
  ∀ a : ZMod p, a ≠ 0 → Function.Bijective (fun x ↦ f (x + a) - f x)

/-- Finite sums of the specified Dembowski–Ostrom monomials. -/
def DOType (g : ZMod p → ZMod p) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ZMod p), ∀ x, g x = ∑ i ∈ s, c i * x ^ (p ^ i + 1)

/-- Affine permutations before and after the function. -/
def AffineEquivalent (f g : ZMod p → ZMod p) : Prop :=
  ∃ a b c d : ZMod p, a ≠ 0 ∧ c ≠ 0 ∧ ∀ x, f x = c * g (a * x + b) + d

private lemma choose_ne {n i : ℕ} (hn : n < p) (hi : i ≤ n) :
    (n.choose i : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp
    (hp.out.coprime_iff_not_dvd.mp (hp.out.coprime_choose_of_lt hn hi))

private lemma power_sum (i : ℕ) (hi : i < p - 1) : (∑ x : ZMod p, x ^ i) = 0 :=
  FiniteField.sum_pow_lt_card_sub_one _ _ (by rwa [ZMod.card])

/-- Translating the whole field by a polynomial does not affect these sums. -/
private lemma shift_sum (b : (ZMod p)[X]) (n : ℕ) (hn : n ≤ p - 1) :
    ∑ t : ZMod p, (C t + b) ^ n = C (∑ t : ZMod p, t ^ n) := by
  simp only [add_pow]
  rw [sum_comm, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · simp [map_sum]
  · intro i hi hne
    have h : i < p - 1 := by simp only [mem_range] at hi; omega
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    simp only [← map_pow, ← map_sum, power_sum i h, map_zero, zero_mul]

private noncomputable def line (f : ZMod p → ZMod p) (x : ZMod p) : (ZMod p)[X] :=
  C x * X + C (f x)

private noncomputable def moment (f : ZMod p → ZMod p) (n : ℕ) : (ZMod p)[X] :=
  ∑ x, line f x ^ n

private noncomputable def pairs (g : ZMod p → (ZMod p)[X]) (n : ℕ) : (ZMod p)[X] :=
  ∑ x, ∑ y, (g x - g y) ^ n

private lemma pair_value {f : ZMod p → ZMod p} (hf : PN f) (n : ℕ) (hn : n ≤ p - 1) :
    pairs (line f) n = C (∑ a : ZMod p, if a = 0 then 0 else ∑ t : ZMod p, t ^ n) := by
  have reindex (y : ZMod p) :
      ∑ x, (line f x - line f y) ^ n = ∑ a, (line f (y + a) - line f y) ^ n :=
    (Equiv.sum_comp (Equiv.addLeft y) (fun x ↦ (line f x - line f y) ^ n)).symm
  unfold pairs
  rw [sum_comm]
  simp_rw [reindex]
  rw [sum_comm, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a = 0
  · subst a
    simp [ZMod.card, nsmul_eq_mul]
  · rw [ite_eq_right ha, ← shift_sum (C a * X) n hn,
      ← (Equiv.ofBijective _ (hf a ha)).sum_comp (fun t ↦ (C t + C a * X) ^ n)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (line f (y + a) - line f y) ^ n = (C (f (y + a) - f y) + C a * X) ^ n
    simp only [line, map_add, map_sub]
    ring

private lemma pair_expansion (f : ZMod p → ZMod p) (n : ℕ) :
    pairs (line f) n = ∑ i ∈ range (n + 1),
      (-1) ^ (i + n) * moment f i * moment f (n - i) * (n.choose i : (ZMod p)[X]) := by
  unfold pairs moment
  simp only [sub_pow]
  simp_rw [show ∀ x, (∑ y : ZMod p, ∑ i ∈ range (n + 1),
      (-1) ^ (i + n) * line f x ^ i * line f y ^ (n - i) * (n.choose i : (ZMod p)[X])) =
      ∑ i ∈ range (n + 1), ∑ y : ZMod p,
      (-1) ^ (i + n) * line f x ^ i * line f y ^ (n - i) * (n.choose i : (ZMod p)[X])
      from fun _ ↦ sum_comm]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact sum_comm

/-- The first nonvanishing moment at or below the midpoint must be constant
and must occur exactly at the midpoint. -/
private lemma rigidity {f : ZMod p → ZMod p} (hf : PN f) (k : ℕ) (hk : 2 * k ≤ p - 1)
    (h : moment f k ≠ 0) : 2 * k = p - 1 ∧ (moment f k).natDegree = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have low (i : ℕ) (hi : i < k) : moment f i = 0 := by
      by_contra hne
      have := (ih i hi (by omega) hne).1
      omega
    have e := (pair_expansion f (2 * k)).symm.trans (pair_value hf _ hk)
    rw [sum_eq_single_of_mem k (mem_range.mpr (show k < 2 * k + 1 by omega))] at e
    · rw [show 2 * k - k = k by omega, ← C_eq_natCast] at e
      have hp0 := hp.out.pos
      have hc := choose_ne (p := p) (n := 2 * k) (i := k) (by omega) (by omega)
      have hu : (-1 : (ZMod p)[X]) ^ (k + 2 * k) ≠ 0 := by simp
      constructor
      · by_contra hlt
        have hz := power_sum (p := p) (2 * k) (by omega)
        simp only [hz, ite_self, sum_const_zero, map_zero] at e
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu h) h) (C_ne_zero.mpr hc) e
      · have ed := congrArg Polynomial.natDegree e
        rw [natDegree_mul_C hc, natDegree_mul (mul_ne_zero hu h) h, natDegree_C] at ed
        omega
    · intro i hi hne
      simp only [mem_range] at hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [low i hlt, mul_zero, zero_mul, zero_mul]
      · rw [low (2 * k - i) (by omega), mul_zero, zero_mul]

private lemma moment_coeff (f : ZMod p → ZMod p) (q r : ℕ) :
    (moment f (q + r)).coeff r = (∑ x, x ^ r * f x ^ q) * ((q + r).choose r : ZMod p) := by
  unfold moment
  rw [finsetSum_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold line
  rw [add_pow, finsetSum_coeff, sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C,
      coeff_C_mul_X_pow, ite_eq_left rfl, Nat.add_sub_cancel]
  · intro i _ hne
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C,
      coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne), zero_mul, zero_mul]

/-- In degree exactly p-1 the field sum detects the leading term. -/
private lemma top_sum (P : (ZMod p)[X]) (h : P.natDegree = p - 1) :
    (∑ x : ZMod p, P.eval x) ≠ 0 := by
  have hp2 := hp.out.two_le
  have hn : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  simp_rw [eval_eq_sum_range (p := P)]
  rw [sum_comm, sum_eq_single_of_mem P.natDegree (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [← Finset.mul_sum, coeff_natDegree, h,
      FiniteField.sum_pow_of_ne_zero _ _ (by omega), ZMod.card, ite_eq_left (dvd_refl _)]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (neg_ne_zero.mpr one_ne_zero)
  · intro i hi hne
    simp only [mem_range] at hi
    rw [← Finset.mul_sum, power_sum i (by omega), mul_zero]

/-- Divide the even number p-1 by a proposed degree d. -/
private lemma short_index {N d : ℕ} (he : Even N) (hd : 2 < d) (hle : d ≤ N) :
    ∃ q r : ℕ, q * d + r = N ∧ 2 * (q + r) ≤ N ∧ (r = 0 → 2 * (q + r) < N) := by
  let q := N / d
  let r := N % d
  have eq : q * d + r = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N d
  have hr : r < d := Nat.mod_lt _ (by omega)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa)
  refine ⟨q, r, eq, ?_, ?_⟩
  · by_cases h : q = 1
    · rw [h, one_mul] at eq
      obtain ⟨t, ht⟩ := he
      omega
    · have hq2 : 2 ≤ q := by omega
      nlinarith
  · intro hz
    nlinarith

private lemma degree_bound {f : ZMod p → ZMod p} (hf : PN f) (hodd : 2 < p)
    (P : (ZMod p)[X]) (hev : ∀ x, P.eval x = f x) (hdeg : P.natDegree < p) :
    P.natDegree ≤ 2 := by
  by_contra! hd
  obtain ⟨q, r, he, hk, hs⟩ := short_index (hp.out.even_sub_one (by omega)) hd (by omega)
  have hn : P ≠ 0 := ne_zero_of_natDegree_gt hd
  have ht : (X ^ r * P ^ q).natDegree = p - 1 := by
    rw [natDegree_X_pow_mul _ (pow_ne_zero _ hn), natDegree_pow, he]
  have hsum : (∑ x : ZMod p, x ^ r * f x ^ q) ≠ 0 := by
    simpa only [eval_mul, eval_pow, eval_X, hev] using top_sum _ ht
  have hc : (moment f (q + r)).coeff r ≠ 0 := by
    rw [moment_coeff]
    exact mul_ne_zero hsum (choose_ne (by omega) (by omega))
  have hm : moment f (q + r) ≠ 0 := fun h ↦ hc (by rw [h, coeff_zero])
  obtain ⟨heq, hzero⟩ := rigidity hf _ hk hm
  have hpos : 0 < r := by omega
  exact hc (coeff_eq_zero_of_natDegree_lt (hzero.trans_lt hpos))

/-- Classification before any change of coordinates. -/
theorem quadratic (hodd : 2 < p) {f : ZMod p → ZMod p} (hf : PN f) :
    ∃ a b c : ZMod p, a ≠ 0 ∧ ∀ x, f x = a * x ^ 2 + b * x + c := by
  let P := Lagrange.interpolate (univ : Finset (ZMod p)) id f
  have hev (x : ZMod p) : P.eval x = f x :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (mem_univ x)
  have hdeg : P.natDegree < p := by
    by_cases h : P = 0
    · rw [h, natDegree_zero]; omega
    · rw [natDegree_lt_iff_degree_lt h]
      simpa only [card_univ, ZMod.card] using
        Lagrange.degree_interpolate_lt (s := univ) f (Set.injOn_id _)
  have hle := degree_bound hf hodd P hev hdeg
  have form (x : ZMod p) : f x = P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
    rw [← hev, eval_eq_sum_range' (show P.natDegree < 3 by omega)]
    simp only [sum_range_succ, sum_range_zero]
    ring
  refine ⟨P.coeff 2, P.coeff 1, P.coeff 0, ?_, form⟩
  intro h
  apply zero_ne_one (α := ZMod p)
  apply (hf 1 one_ne_zero).injective
  simp only [form, h]
  ring

/-- Only translations are required to get a single nonzero DO monomial. -/
theorem translate_square (hodd : 2 < p) {f : ZMod p → ZMod p} (hf : PN f) :
    ∃ a u v : ZMod p, a ≠ 0 ∧ ∀ x, f x = a * (x + u) ^ 2 + v := by
  obtain ⟨a, b, c, ha, h⟩ := quadratic hodd hf
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hodd))
  let u := b / (2 * a)
  have hu : 2 * a * u = b := mul_div_cancel₀ b (mul_ne_zero h2 ha)
  refine ⟨a, u, c - a * u ^ 2, ha, fun x ↦ ?_⟩
  rw [h, ← hu]
  ring

/-- The assertion for all sufficiently large primes, with threshold 3. -/
theorem main : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ f : ZMod p → ZMod p, PN f → ∃ g, DOType g ∧ AffineEquivalent f g := by
  refine ⟨3, ?_⟩
  intro p hp hodd f hf
  obtain ⟨a, u, v, _, h⟩ := translate_square hodd hf
  refine ⟨fun x ↦ a * x ^ 2, ⟨{0}, fun _ ↦ a, ?_⟩,
    ⟨1, u, 1, v, one_ne_zero, one_ne_zero, fun x ↦ ?_⟩⟩
  · intro x
    simp
  · simpa only [one_mul] using h x

end TLMC.P00000000084
