module

public import Main.Algebra
public import Main.Series

@[expose] public noncomputable section
open Finset
namespace TLMC.P00000000108

/-- The series converges, and multiplication by B clears the denominator of its sum. -/
def Clear (B : ℝ) (f : ℕ → ℝ) := ∃ s : ℝ, HasSum f s ∧ B * s ∈ Z

variable {B q b : ℝ} {f g : ℕ → ℝ}

lemma Clear.scale (hf : Clear B f) {c : ℝ} (hc : c ∈ Z) :
    Clear B (fun k ↦ c * f k) := by
  obtain ⟨s, hs, h⟩ := hf
  exact ⟨_, hs.mul_left c, by rw [mul_left_comm]; exact Z.mul_mem hc h⟩

lemma Clear.sub (hf : Clear B f) (hg : Clear B g) : Clear B (fun k ↦ f k - g k) := by
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, h'⟩ := hg
  exact ⟨_, hs.sub ht, by rw [mul_sub]; exact Z.sub_mem h h'⟩

lemma Clear.congr (hf : Clear B f) (he : ∀ k, g k = f k) : Clear B g :=
  (funext he).symm ▸ hf

lemma clear_sum (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (h : ∀ i ∈ s, Clear B (F i)) :
    Clear B (fun k ↦ ∑ i ∈ s, F i k) := by
  have h' (i) (hi : i ∈ s) : HasSum (F i) (∑' k, F i k) ∧ B * (∑' k, F i k) ∈ Z := by
    obtain ⟨t, ht, hz⟩ := h i hi
    rwa [ht.tsum_eq, and_iff_right ht]
  refine ⟨_, hasSum_sum (fun i hi ↦ (h' i hi).1), ?_⟩
  rw [mul_sum]
  exact Z.sum_mem fun i hi ↦ (h' i hi).2

lemma Dint (hz : q ∈ Z) (n : ℕ) : D q n ∈ Z :=
  Z.prod_mem fun _ _ ↦ Z.sub_mem (Z.pow_mem hz _) Z.one_mem

lemma Eint (hz : q ∈ Z) (n : ℕ) : E q n ∈ Z :=
  Z.prod_mem fun _ _ ↦ Z.add_mem (Z.pow_mem hz _) Z.one_mem

lemma cancel_factor (u : ℕ → ℝ) (hu : ∀ k, u k ∈ Z) {n k : ℕ} (hk : k < n) (hne : u k ≠ 0) :
    (∏ j ∈ range n, u j) * (1 / u k) ∈ Z := by
  rw [← prod_erase_mul _ u (mem_range.mpr hk), mul_assoc, mul_one_div_cancel hne, mul_one]
  exact Z.prod_mem fun j _ ↦ hu j

lemma clear_geom (hq : 2 ≤ q) (hz : q ∈ Z) (hb : b ∈ Z) {t n : ℕ} (ht : t < n) :
    Clear (b * D q n * E q n) (fun k ↦ (-1 : ℝ) ^ k * (1 / q ^ (k + 1)) ^ (t + 1)) := by
  have hq0 : 0 < q := by linarith
  refine ⟨_, hasSum_alt_geom hq t, ?_⟩
  rw [mul_assoc]
  exact Z.mul_mem (Z.mul_mem hb (Dint hz n)) (cancel_factor (fun j ↦ q ^ (j + 1) + 1)
    (fun j ↦ Z.add_mem (Z.pow_mem hz _) Z.one_mem) ht (by positivity))

abbrev value (q : ℝ) := ∑' k : ℕ, 1 / (q ^ (k + 1) + 1)

lemma clear_shift (hq : 2 ≤ q) (hz : q ∈ Z) (hb : b ∈ Z) (hs : b * value q ∈ Z)
    {i n : ℕ} (hi : i ≤ n) : Clear (b * D q n * E q n)
      (fun k ↦ (-1 : ℝ) ^ k * (1 / (q ^ (k + i + 1) - 1))) := by
  have hq1 : 1 < q := by linarith
  have hp : D q n * (∑ k ∈ range i, (-1 : ℝ) ^ k * (1 / (q ^ (k + 1) - 1))) ∈ Z := by
    rw [mul_sum]
    refine Z.sum_mem fun k hk ↦ ?_
    rw [mul_left_comm]
    exact Z.mul_mem (Z.pow_mem (Z.neg_mem Z.one_mem) _) (cancel_factor (fun j ↦ q ^ (j + 1) - 1)
      (fun j ↦ Z.sub_mem (Z.pow_mem hz _) Z.one_mem) ((mem_range.mp hk).trans_le hi)
      (sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero k))).ne')
  refine ⟨_, shifted_alt hq i, ?_⟩
  rw [mul_left_comm, mul_comm (b * D q n), mul_assoc (E q n), mul_sub,
    mul_right_comm b, mul_assoc b (D q n)]
  exact Z.mul_mem (Z.pow_mem (Z.neg_mem Z.one_mem) _)
    (Z.mul_mem (Eint hz n) (Z.sub_mem (Z.mul_mem hs (Dint hz n)) (Z.mul_mem hb hp)))

/-- Remove one power of x at a time by polynomial division. -/
lemma clear_piece (hq : 2 ≤ q) (hz : q ∈ Z) (hb : b ∈ Z) (hs : b * value q ∈ Z)
    {i n : ℕ} (hi : i ≤ n) (t : ℕ) (ht : t ≤ n) :
    Clear (b * D q n * E q n) (fun k ↦ (-1 : ℝ) ^ k *
      ((1 / q ^ (k + 1)) ^ (t + 1) / (1 - 1 / q ^ (k + 1) / q ^ i))) := by
  have hq1 : 1 < q := by linarith
  have hq0 := zero_lt_one.trans hq1
  have hd (k : ℕ) : 0 < 1 - 1 / q ^ (k + 1) / q ^ i := by
    rw [div_div, ← pow_add, one_div]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega)))
  induction t with
  | zero =>
    refine ((clear_shift hq hz hb hs hi).scale (Z.pow_mem hz i)).congr fun k ↦ ?_
    have hk := hd k
    have hk' := sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero (k + i)))
    rw [pow_one, show k + i + 1 = k + 1 + i by omega, pow_add q (k + 1) i]
    rw [Nat.succ_eq_add_one, show k + i + 1 = k + 1 + i by omega, pow_add q (k + 1) i] at hk'
    field_simp
  | succ t ih =>
    refine (((ih (by omega)).sub (clear_geom hq hz hb ht)).scale
      (Z.pow_mem hz i)).congr fun k ↦ ?_
    have hk := hd k
    have aux (x y a c : ℝ) (hy : 0 < y) (hd : 0 < 1 - x / y) :
        c * (a * x / (1 - x / y)) = y * (c * (a / (1 - x / y)) - c * a) := by
      rw [← mul_sub, mul_left_comm y]
      congr 1
      apply (div_eq_iff hd.ne').mpr
      rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hd.ne']
      field_simp
      ring
    rw [pow_succ (1 / q ^ (k + 1)) (t + 1)]
    exact aux _ _ _ _ (by positivity) hk

lemma clear_term (hq : 2 ≤ q) (hz : q ∈ Z) (hb : b ∈ Z) (hs : b * value q ∈ Z) (n : ℕ) :
    Clear (b * D q n * E q n) (term q n) := by
  have hq1 : 1 < q := by linarith
  refine (clear_sum (range (n + 1)) (fun i k ↦ coeff q n i * ((-1 : ℝ) ^ k *
    ((1 / q ^ (k + 1)) ^ (n + 1) / (1 - 1 / q ^ (k + 1) / q ^ i))))
    (fun i hi ↦ (clear_piece hq hz hb hs (Nat.le_of_lt_succ (mem_range.mp hi)) n le_rfl).scale
      (coeffInt hq1 hz (Nat.le_of_lt_succ (mem_range.mp hi))))).congr fun k ↦ ?_
  have hx : 1 / q ^ (k + 1) < 1 := by
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (Nat.succ_ne_zero k))
  rw [term, fractions hq1 hx, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

lemma impossible {x : ℝ} (hz : x ∈ Z) (h : 0 < |x| ∧ |x| < 1) : False := by
  obtain ⟨z, hz⟩ := RingHom.mem_range.mp hz
  change (z : ℝ) = x at hz
  subst x
  have hn : z ≠ 0 := fun e ↦ by simp [e] at h
  have he : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact (not_lt_of_ge he) h.2

end TLMC.P00000000108
