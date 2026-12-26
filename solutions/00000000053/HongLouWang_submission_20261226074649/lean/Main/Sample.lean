module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000053

open Finset
open scoped Classical

/-- An exponential moment for one set and one color, summed over all colorings. -/
private theorem sampleMoment {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} (hp : 0 < q)
    (T : Finset V) (ht : T.card ≤ 12 * q * q) (i : Fin q) :
    ∑ f : V → Fin q, (2 : ℕ) ^ ((univ.filter (fun x ↦ f x = i)) ∩ T).card ≤
      Fintype.card (V → Fin q) * 2 ^ (24 * q) :=
  let w := fun (x : V) (j : Fin q) ↦ if j = i ∧ x ∈ T then (2 : ℝ) else 1
  have hpR : 0 < (q : ℝ) := by exact_mod_cast hp
  have hw (f : V → Fin q) :
      (2 : ℝ) ^ ((univ.filter (fun x ↦ f x = i)) ∩ T).card = ∏ x, w x (f x) :=
    calc
      _ = ∏ _x ∈ univ.filter (fun x ↦ f x = i ∧ x ∈ T), (2 : ℝ) := by
        simp [show (univ.filter (fun x ↦ f x = i)) ∩ T =
            univ.filter (fun x ↦ f x = i ∧ x ∈ T) by ext x; simp]
      _ = _ := prod_filter _ _
  have hwSum (x : V) : ∑ j, w x j ≤
      (q : ℝ) * (if x ∈ T then Real.exp (1 / q) else 1) :=
    if h : x ∈ T then
      calc
        _ = ∑ j : Fin q, ((1 : ℝ) + if j = i then 1 else 0) :=
          sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> norm_num [w, h, hj]
        _ = (q : ℝ) * (1 / q + 1) := by simp [sum_add_distrib, mul_add, hpR.ne', add_comm]
        _ ≤ _ := by simpa [h] using
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / q)) hpR.le
    else by simp [w, h]
  have he : Real.exp (1 / (q : ℝ)) ^ T.card ≤ (2 : ℝ) ^ (24 * q) :=
    calc
      _ = Real.exp (T.card / (q : ℝ)) := by rw [← Real.exp_natCast_mul, mul_one_div]
      _ ≤ Real.exp (↑(12 * q : ℕ) * 1) := Real.exp_le_exp.mpr
        ((div_le_iff₀ hpR).mpr (by rw [mul_one]; exact_mod_cast ht))
      _ = Real.exp 1 ^ (12 * q) := Real.exp_natCast_mul _ _
      _ ≤ ((2 : ℝ) ^ 2) ^ (12 * q) := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_d9]) _
      _ = _ := by rw [← pow_mul, ← mul_assoc]; norm_num
  have res : ∑ f : V → Fin q, (2 : ℝ) ^ ((univ.filter (fun x ↦ f x = i)) ∩ T).card ≤
      (Fintype.card (V → Fin q) : ℝ) * 2 ^ (24 * q) :=
    calc
      _ = ∏ x, ∑ j, w x j := by rw [Fintype.prod_sum]; exact sum_congr rfl fun f _ ↦ hw f
      _ ≤ ∏ x, (q : ℝ) * (if x ∈ T then Real.exp (1 / q) else 1) :=
        prod_le_prod₀ (fun x _ ↦ sum_nonneg fun j _ ↦ by unfold w; split <;> norm_num)
          (fun x _ ↦ hwSum x)
      _ = (Fintype.card (V → Fin q) : ℝ) * Real.exp (1 / q) ^ T.card := by
        rw [prod_mul_distrib, ← prod_filter (fun x ↦ x ∈ T) (fun _ ↦ Real.exp (1 / q))]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  by exact_mod_cast res

/-- Account for the number of sets and the number of colors. -/
private theorem sampleBudget {q n N c : ℕ} (hn : 1 ≤ n) (hq : q = 2 ^ n) (h2 : 2 ≤ q)
    (hv : N ≤ q ^ 4) (hc : c ≤ (N + 1) ^ (256 * q * n)) :
    c * q * 2 ^ (24 * q) < 2 ^ (4096 * q * n ^ 2) :=
  have hN : N + 1 ≤ q ^ 5 :=
    calc
      _ ≤ q ^ 4 + q ^ 4 := Nat.add_le_add hv (Nat.one_le_pow _ _ (by omega))
      _ = q ^ 4 * 2 := (mul_two _).symm
      _ ≤ q ^ 4 * q := Nat.mul_le_mul_left _ h2
      _ = _ := (pow_succ q 4).symm
  have hnn : n ≤ n ^ 2 := by nlinarith
  have hnq : n ≤ q * n ^ 2 := hnn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hqn : q ≤ q * n ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ (q ^ 5) ^ (256 * q * n) * q * 2 ^ (24 * q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hN _)))
    _ = 2 ^ (1280 * q * n ^ 2 + n + 24 * q) := by
      rw [show q ^ 5 = 2 ^ (n * 5) by rw [pow_mul, ← hq], ← pow_mul,
        show n * 5 * (256 * q * n) = 1280 * q * n ^ 2 by ring, pow_add, pow_add, ← hq]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith)

/-- Some color class has large cardinality and small intersection with every set in C. -/
theorem sample {V : Type} [Fintype V] [DecidableEq V] (n q : ℕ) (hn : 1 ≤ n)
    (hq : q = 2 ^ n) (hb : 64 * n + 8 ≤ q) (hl : q ^ 4 ≤ 2 * Fintype.card V)
    (hv : Fintype.card V ≤ q ^ 4) (C : Finset (Finset V))
    (hc : C.card ≤ (Fintype.card V + 1) ^ (256 * q * n))
    (ht : ∀ T ∈ C, T.card ≤ 8 * q ^ 2 + 256 * q * n) :
    ∃ S : Finset V, q ^ 3 ≤ 2 * S.card ∧ ∀ T ∈ C, (S ∩ T).card < 4096 * q * n ^ 2 :=
  have hp : 0 < q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hp⟩⟩
  let P := C ×ˢ (univ : Finset (Fin q))
  let cost := fun (f : V → Fin q) (p : Finset V × Fin q) ↦
    (2 : ℕ) ^ ((univ.filter (fun x ↦ f x = p.2)) ∩ p.1).card
  let K := 4096 * q * n ^ 2
  let M := Fintype.card (V → Fin q)
  have hM : 0 < M := Fintype.card_pos
  have hP : P.card * 2 ^ (24 * q) < 2 ^ K := by
    simpa [P, K] using sampleBudget hn hq (by omega) hv hc
  have total : ∑ f : V → Fin q, ∑ p ∈ P, cost f p < ∑ _f : V → Fin q, 2 ^ K :=
    calc
      _ = ∑ p ∈ P, ∑ f, cost f p := sum_comm
      _ ≤ ∑ _p ∈ P, M * 2 ^ (24 * q) :=
        sum_le_sum fun p h ↦ sampleMoment hp p.1
          ((ht p.1 (mem_product.mp h).1).trans (by nlinarith [Nat.mul_le_mul_left q hb])) p.2
      _ = M * (P.card * 2 ^ (24 * q)) := by rw [sum_const, smul_eq_mul, mul_left_comm]
      _ < M * 2 ^ K := Nat.mul_lt_mul_of_pos_left hP hM
      _ = _ := by simp [M]
  let ⟨f, _, hf⟩ := exists_lt_of_sum_lt total
  have size : ∑ _i : Fin q, q ^ 3 ≤ ∑ i, 2 * (univ.filter (fun x ↦ f x = i)).card := by
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
    simpa [pow_succ, mul_comm] using hl
  let ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty size
  ⟨univ.filter (fun x ↦ f x = i), hi, fun T hT ↦
    have bound : cost f (T, i) < 2 ^ K := lt_of_le_of_lt
      (single_le_sum (f := cost f) (fun _ _ ↦ Nat.zero_le _) (mem_product.mpr ⟨hT, mem_univ i⟩)) hf
    lt_of_not_ge fun h ↦ not_le_of_gt bound (Nat.pow_le_pow_right (by decide) h)⟩

end TLMC.P00000000053
