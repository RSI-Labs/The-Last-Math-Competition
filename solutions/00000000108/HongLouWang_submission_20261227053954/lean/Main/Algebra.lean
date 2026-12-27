module

public import Mathlib

@[expose] public noncomputable section
open Finset
namespace TLMC.P00000000108

def D (q : ℝ) (n : ℕ) := ∏ i ∈ range n, (q ^ (i + 1) - 1)
def E (q : ℝ) (n : ℕ) := ∏ i ∈ range n, (q ^ (i + 1) + 1)
def R (q : ℝ) (n : ℕ) (x : ℝ) :=
  (∏ i ∈ range n, (1 - q ^ (i + 1) * x)) / (∏ j ∈ range (n + 1), (1 - x / q ^ j))
def term (q : ℝ) (n k : ℕ) :=
  (-1 : ℝ) ^ k * ((1 / q ^ (k + 1)) ^ (n + 1) * R q n (1 / q ^ (k + 1)))

abbrev Z : Subring ℝ := (Int.castRingHom ℝ).range

def coeff (q : ℝ) (n i : ℕ) :=
  (∏ j ∈ range n, (1 - q ^ (j + 1) * q ^ i)) /
    (∏ j ∈ (range (n + 1)).erase i, (1 - q ^ i / q ^ j))

open Polynomial in
theorem fractions {q x : ℝ} (hq : 1 < q) (hx : x < 1) (n : ℕ) :
    R q n x = ∑ i ∈ range (n + 1), coeff q n i / (1 - x / q ^ i) := by
  let p : ℝ[X] := ∏ j ∈ range n, (1 - C (q ^ (j + 1)) * X)
  have he (y : ℝ) : (∏ j ∈ range n, (1 - q ^ (j + 1) * y)) = p.eval y := by
    simp [p, eval_prod]
  have hd : p.natDegree ≤ n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range n, 1 := sum_le_sum fun j _ ↦
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      _ = _ := by simp
  have hdeg : p.degree < ((range (n + 1)).card : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [card_range]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)
  have hp := Lagrange.eq_interpolate (s := range (n + 1))
    (pow_right_strictMono₀ hq).injective.injOn hdeg
  unfold R
  rw [he, hp, Lagrange.interpolate_apply, eval_finsetSum, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hb : (Lagrange.basis (range (n + 1)) (fun j ↦ q ^ j) i).eval x =
      (∏ j ∈ (range (n + 1)).erase i, (1 - x / q ^ j)) /
        (∏ j ∈ (range (n + 1)).erase i, (1 - q ^ i / q ^ j)) := by
    rw [Lagrange.basis, eval_prod, ← prod_div_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    have hq0 := zero_lt_one.trans hq
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    rw [show 1 - x / q ^ j = -(x - q ^ j) / q ^ j by field_simp; ring,
      show 1 - q ^ i / q ^ j = -(q ^ i - q ^ j) / q ^ j by field_simp; ring,
      div_div_div_cancel_right₀ (by positivity : q ^ j ≠ 0), neg_div_neg_eq, div_eq_mul_inv]
    ring
  have hn : (∏ j ∈ (range (n + 1)).erase i, (1 - x / q ^ j)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (sub_pos.mpr ?_)
    exact (div_lt_one (pow_pos (zero_lt_one.trans hq) _)).mpr
      (hx.trans_le (one_le_pow₀ hq.le))
  rw [eval_mul, eval_C, hb, coeff, he, ← prod_erase_mul _ (fun j ↦ 1 - x / q ^ j) hi]
  rw [← mul_div_assoc, mul_div_right_comm, ← div_div, mul_div_cancel_right₀ _ hn]

lemma dne {q : ℝ} (hq : 1 < q) (n : ℕ) : D q n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero _))).ne'

lemma dstep (q : ℝ) (n : ℕ) : D q (n + 1) = D q n * (q ^ (n + 1) - 1) :=
  prod_range_succ _ _

/-- The rectangular form of the Gaussian binomial coefficient. -/
def G (q : ℝ) (a b : ℕ) := D q (a + b) / (D q a * D q b)

lemma Gstep {q : ℝ} (hq : 1 < q) (a b : ℕ) :
    G q (a + 1) (b + 1) = G q a (b + 1) + q ^ (a + 1) * G q (a + 1) b := by
  unfold G
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega,
    show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega,
    dstep q (a + b + 1), show a + b + 1 + 1 = a + 1 + (b + 1) by omega, pow_add]
  have ha := dne hq a
  have hb := dne hq b
  have ha' := dne hq (a + 1)
  have hb' := dne hq (b + 1)
  field_simp
  rw [dstep q a, dstep q b]
  ring

lemma Gint {q : ℝ} (hq : 1 < q) (hz : q ∈ Z) (a b : ℕ) : G q a b ∈ Z := by
  induction a generalizing b with
  | zero => simp [G, show D q 0 = 1 by simp [D], div_self (dne hq b)]
  | succ a ih =>
    induction b with
    | zero => simp [G, show D q 0 = 1 by simp [D], div_self (dne hq (a + 1))]
    | succ b ihb =>
      rw [Gstep hq]
      exact Z.add_mem (ih _) (Z.mul_mem (Z.pow_mem hz _) ihb)

lemma numerator {q : ℝ} (hq : 1 < q) (n i : ℕ) :
    (∏ j ∈ range n, (1 - q ^ (j + 1) * q ^ i)) = (-1) ^ n * (D q (i + n) / D q i) := by
  have H : D q (i + n) = D q i * ∏ j ∈ range n, (q ^ (i + j + 1) - 1) :=
    prod_range_add _ _ _
  rw [H, mul_div_cancel_left₀ _ (dne hq i),
    show (-1 : ℝ) ^ n = ∏ _j ∈ range n, (-1 : ℝ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, show j + 1 + i = i + j + 1 by omega]
  ring

lemma split_prod (f : ℕ → ℝ) (i m : ℕ) :
    (∏ j ∈ (range (i + m + 1)).erase i, f j) =
      (∏ j ∈ range i, f j) * ∏ j ∈ range m, f (i + (j + 1)) := by
  induction m with
  | zero => simp [range_add_one]
  | succ m ih =>
    rw [range_add_one, erase_insert_of_ne (by omega : i + m.succ ≠ i),
      prod_insert (by simp), show i + m.succ = i + m + 1 by omega, ih, prod_range_succ]
    rw [show i + m + 1 = i + (m + 1) by omega]
    ac_rfl

lemma denominator {q : ℝ} (hq : 1 < q) (i m : ℕ) :
    (∏ j ∈ (range (i + m + 1)).erase i, (1 - q ^ i / q ^ j)) =
      ((-1) ^ i * D q i) * (D q m / ∏ j ∈ range m, q ^ (j + 1)) := by
  have hq0 := zero_lt_one.trans hq
  rw [split_prod]
  congr 1
  · rw [← prod_range_reflect (fun j ↦ 1 - q ^ i / q ^ j) i]
    have he : (-1 : ℝ) ^ i = ∏ _j ∈ range i, (-1 : ℝ) := by simp
    rw [he, D, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [show q ^ i / q ^ (i - 1 - j) = q ^ (j + 1) by
      apply (div_eq_iff (by positivity)).mpr
      rw [← pow_add, show j + 1 + (i - 1 - j) = i by omega]]
    ring
  · rw [D, ← prod_div_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    field_simp

lemma coeffInt {q : ℝ} (hq : 1 < q) (hz : q ∈ Z) {n i : ℕ} (hi : i ≤ n) :
    coeff q n i ∈ Z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  let t := ∏ j ∈ range m, q ^ (j + 1)
  have ht : t ∈ Z := Z.prod_mem fun _ _ ↦ Z.pow_mem hz _
  have he : coeff q (i + m) i =
      (-1) ^ (i + m) / (-1) ^ i * G q i (i + m) * G q i m * t := by
    have hi' := dne hq i
    have hm := dne hq m
    have hn := dne hq (i + m)
    have hq0 := zero_lt_one.trans hq
    have ht' : t ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    rw [coeff, numerator hq, denominator hq, G, G]
    change _ / (_ * (_ / t)) = _
    field_simp
  rw [he, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one]
  have h1 := Z.neg_mem Z.one_mem
  exact Z.mul_mem (Z.mul_mem (Z.mul_mem (Z.mul_mem (Z.pow_mem h1 _) (Z.pow_mem h1 _))
    (Gint hq hz _ _)) (Gint hq hz _ _)) ht

end TLMC.P00000000108
