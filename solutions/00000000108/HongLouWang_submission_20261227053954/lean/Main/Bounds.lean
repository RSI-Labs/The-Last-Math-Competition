module

public import Main.Algebra

@[expose] public noncomputable section
open Finset
namespace TLMC.P00000000108

namespace Bounds

variable {q : ℝ} {n : ℕ}

/-- The denominator at the first nonzero term bounds all later denominators below. -/
private def den (q : ℝ) (n : ℕ) := ∏ j ∈ range (n+1), (1-(1/q^(n+1))/q^j)

private lemma den_bound (hq : 2 ≤ q) (hn : 1 ≤ n) (j : ℕ) :
    3/4 ≤ 1 - (1/q^(n+1))/q^j := by
  have h1 : 1 ≤ q := by linarith
  have h4 : 4 ≤ q^(n+1) := calc
    4 = (2 : ℝ)^2 := by norm_num
    _ ≤ q^2 := pow_le_pow_left₀ (by norm_num) hq _
    _ ≤ q^(n+1) := pow_le_pow_right₀ h1 (by omega)
  have hdiv : (1/q^(n+1))/q^j ≤ 1/4 := calc
    _ ≤ (1/q^(n+1))/1 := div_le_div₀ (by positivity) le_rfl zero_lt_one (one_le_pow₀ h1)
    _ ≤ 1/4 := by rw [div_one]; exact one_div_le_one_div_of_le (by norm_num) h4
  linarith

private lemma den_lower (hq : 2 ≤ q) (hn : 1 ≤ n) : (3/4 : ℝ)^(n+1) ≤ den q n := by
  calc
    _ = ∏ _j ∈ range (n+1), (3/4 : ℝ) := by rw [prod_const, card_range]
    _ ≤ den q n := prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun j _ ↦ den_bound hq hn j)

private lemma R_bounds (hq : 2 ≤ q) (hn : 1 ≤ n) {k : ℕ} (hk : n ≤ k) :
    0 < R q n (1/q^(k+1)) ∧ R q n (1/q^(k+1)) ≤ 1 / den q n ∧
    (1/2 : ℝ)^n / den q n ≤ R q n (1/q^(n+1)) := by
  have h1 : 1 ≤ q := by linarith
  have h0 : 0 < q := by linarith
  have num : ∀ m : ℕ, n ≤ m → (1/2 : ℝ)^n ≤
      ∏ i ∈ range n, (1 - q^(i+1) * (1/q^(m+1))) := by
    intro m hm
    calc
      _ = ∏ _i ∈ range n, (1/2 : ℝ) := by rw [prod_const, card_range]
      _ ≤ _ := by
        refine prod_le_prod₀ (fun _ _ ↦ by norm_num) ?_
        intro i hi
        have hi' := mem_range.mp hi
        have hu : q^(i+1) * 2 ≤ q^(m+1) := calc
          _ ≤ q^(i+1) * q := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = q^(i+1+1) := (pow_succ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
        rw [← mul_div_assoc, mul_one]
        have hhalf : q^(i+1) / q^(m+1) ≤ 1/2 := by
          apply (div_le_iff₀ (by positivity : 0 < q^(m+1))).2
          linarith
        linarith
  have hden : 0 < den q n := lt_of_lt_of_le (by positivity) (den_lower hq hn)
  have hd : den q n ≤ ∏ j ∈ range (n+1), (1 - (1/q^(k+1))/q^j) := by
    refine prod_le_prod₀ (fun j _ ↦ le_trans (by norm_num) (den_bound hq hn j)) ?_
    intro j _
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega)))
      (by positivity)) _
  refine ⟨div_pos (lt_of_lt_of_le (by positivity) (num k hk)) (hden.trans_le hd),
    div_le_div₀ zero_le_one ?_ hden hd, div_le_div_of_nonneg_right (num n le_rfl) hden.le⟩
  apply prod_le_one₀
  · intro i hi
    have hi' := mem_range.mp hi
    rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ h1 (by omega)
  · exact fun i _ ↦ sub_le_self _ (by positivity)

private lemma abs_term_eq (hq : 2 ≤ q) (hn : 1 ≤ n) {k : ℕ} (hk : n ≤ k) :
    |term q n k| = (1/q^(k+1))^(n+1) * R q n (1/q^(k+1)) := by
  have h0 : 0 < q := by linarith
  rw [term, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_pos (mul_pos (by positivity) (R_bounds hq hn hk).1)]

private lemma geom_bound (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) :
    (1/q^(k+1))^(n+1) ≤ (1/2 : ℝ)^n * (1/2) * (1/4)^k := by
  have h0 : 0 < q := by linarith
  calc
    _ = (1/q)^((k+1)*(n+1)) := by rw [pow_mul, one_div_pow q]
    _ ≤ (1/2 : ℝ)^((k+1)*(n+1)) :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hq) _
    _ ≤ (1/2 : ℝ)^(n+1+2*k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    _ = _ := by rw [pow_add, pow_succ, pow_mul]; norm_num

private lemma next_abs (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) :
    |term q n (k+(n+1))| ≤ |term q n n| * (1/2) * (1/4)^k := by
  have h0 : 0 < q := by linarith
  have hk : n ≤ k+(n+1) := by omega
  obtain ⟨_, hu, hl⟩ := R_bounds hq hn hk
  have hd : 0 < den q n := lt_of_lt_of_le (by positivity) (den_lower hq hn)
  rw [abs_term_eq hq hn hk, abs_term_eq hq hn le_rfl]
  calc
    _ ≤ (1/q^(k+(n+1)+1))^(n+1) * (1 / den q n) := by gcongr
    _ = (1/q^(k+1))^(n+1) * ((1/q^(n+1))^(n+1) * (1 / den q n)) := by
      rw [show k+(n+1)+1 = k+1+(n+1) by omega, pow_add q (k+1),
        ← one_div_mul_one_div, mul_pow, mul_assoc]
    _ ≤ ((1/2 : ℝ)^n * (1/2) * (1/4)^k) * ((1/q^(n+1))^(n+1) * (1 / den q n)) :=
      mul_le_mul_of_nonneg_right (geom_bound hq hn k) (by positivity)
    _ = (1/q^(n+1))^(n+1) * ((1/2 : ℝ)^n / den q n) * (1/2) * (1/4)^k := by ring
    _ ≤ _ := by gcongr

private lemma sum_bound (hq : 2 ≤ q) (hn : 1 ≤ n) {s : ℝ} (hs : HasSum (term q n) s) :
    0 < |s| ∧ |s| ≤ 2 * |term q n n| := by
  have h0 : 0 < q := by linarith
  have hz : ∑ k ∈ range n, term q n k = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have he : ∏ i ∈ range n, (1 - q^(i+1) * (1/q^(k+1))) = 0 := by
      refine prod_eq_zero hk ?_
      rw [← mul_div_assoc, mul_one, div_self (by positivity), sub_self]
    rw [term, R, he, zero_div, mul_zero, mul_zero]
  have ht := (hasSum_nat_add_iff' (n+1)).2 hs
  rw [sum_range_succ, hz, zero_add] at ht
  have hg := (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num) (by norm_num)).mul_left
    (|term q n n| * (1/2))
  have hr := ht.norm_le_of_bounded hg (fun k ↦ by
    rw [Real.norm_eq_abs]
    exact next_abs hq hn k)
  rw [Real.norm_eq_abs] at hr
  have hp : 0 < |term q n n| := by
    rw [abs_term_eq hq hn le_rfl]
    exact mul_pos (by positivity) (R_bounds hq hn le_rfl).1
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hr)
  constructor <;> linarith

private lemma DE_bounds (hq : 2 ≤ q) (n : ℕ) :
    0 < D q n * E q n ∧ D q n * E q n ≤ q^(n*(n+1)) := by
  have h0 : 0 < q := by linarith
  induction n with
  | zero => simp [D, E]
  | succ n ih =>
    have hq1 : 1 < q^(n+1) := one_lt_pow₀ (by linarith) (by omega)
    have hstep : D q (n+1) * E q (n+1) = D q n * E q n * ((q^(n+1)-1)*(q^(n+1)+1)) := by
      rw [D, E, D, E, prod_range_succ, prod_range_succ]
      ring
    rw [hstep]
    have hpos : 0 < (q^(n+1)-1)*(q^(n+1)+1) :=
      mul_pos (sub_pos.mpr hq1) (by positivity)
    refine ⟨mul_pos ih.1 hpos, ?_⟩
    calc
      _ ≤ q^(n*(n+1)) * (q^(n+1))^2 :=
        mul_le_mul ih.2 (by nlinarith) hpos.le (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add, show n*(n+1) + (n+1)*2 = (n+1)*(n+1+1) by ring]

private lemma first_bound (hq : 2 ≤ q) (hn : 1 ≤ n) :
    D q n * E q n * |term q n n| ≤ (2/3 : ℝ)^(n+1) := by
  have h0 : 0 < q := by linarith
  have hD := (DE_bounds hq n).2
  rw [pow_mul] at hD
  have hu : R q n (1/q^(n+1)) ≤ 1 / (3/4 : ℝ)^(n+1) :=
    (R_bounds hq hn le_rfl).2.1.trans (one_div_le_one_div_of_le (by positivity) (den_lower hq hn))
  calc
    _ ≤ (q^n)^(n+1) * ((1/q^(n+1))^(n+1) * (1 / (3/4 : ℝ)^(n+1))) := by
      refine mul_le_mul hD ?_ (abs_nonneg _) (by positivity)
      rw [abs_term_eq hq hn le_rfl]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (q^n * (1/q^(n+1) * (1 / (3/4))))^(n+1) := by rw [mul_pow, mul_pow, one_div_pow (3/4)]
    _ ≤ _ := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [pow_succ q]
      field_simp
      linarith

end Bounds

open Bounds in
theorem small {q b : ℝ} (hq : 2 ≤ q) (hb : 0 < b) :
    ∃ n : ℕ, ∀ s : ℝ, HasSum (term q n) s →
      0 < |b * D q n * E q n * s| ∧ |b * D q n * E q n * s| < 1 := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2*b) by positivity)
    (show (2/3 : ℝ) < 1 by norm_num)
  let n := m+1
  have hn : 1 ≤ n := Nat.succ_pos m
  have ht : (2/3 : ℝ)^(n+1) < 1 / (2*b) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold n; omega)) hm
  refine ⟨n, fun s hs ↦ ?_⟩
  obtain ⟨hs0, hu⟩ := sum_bound hq hn hs
  have hde := (DE_bounds hq n).1
  rw [mul_assoc b, abs_mul, abs_of_pos (mul_pos hb hde)]
  refine ⟨mul_pos (mul_pos hb hde) hs0, ?_⟩
  calc
    _ ≤ b * (D q n * E q n) * (2 * |term q n n|) :=
      mul_le_mul_of_nonneg_left hu (mul_pos hb hde).le
    _ = (D q n * E q n * |term q n n|) * (2*b) := by ring
    _ < 1 := (lt_div_iff₀ (by positivity : 0 < 2*b)).mp ((first_bound hq hn).trans_lt ht)

end TLMC.P00000000108
