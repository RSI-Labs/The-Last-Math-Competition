module

public import Mathlib

@[expose] public section

/-! A dimension-independent lower tail estimate for signed integer sums. -/

namespace TLMC.P00000000072.Moment

open Finset

/-- Encode the uniform Boolean variable as a sign. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

private def signedSum {n : ℕ} (a : Fin n → ℤ) (x : Fin n → Bool) : ℤ :=
  ∑ i, a i * sign (x i)

private def energy {n : ℕ} (a : Fin n → ℤ) : ℤ := ∑ i, (a i)^2

private def consEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv p := by simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma sum_cons {n : ℕ} (f : (Fin (n+1) → Bool) → ℤ) :
    ∑ x, f x = ∑ x : Fin n → Bool, (f (Fin.cons false x) + f (Fin.cons true x)) := by
  calc
    _ = ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (consEquiv n) _ _ (fun _ ↦ rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type_right]; simp [add_comm]

private lemma signedSum_cons {n : ℕ} (a : Fin (n+1) → ℤ) (b : Bool) (x : Fin n → Bool) :
    signedSum a (Fin.cons b x) = a 0 * sign b + signedSum (fun i ↦ a i.succ) x := by
  simp [signedSum, Fin.sum_univ_succ]

private lemma energy_cons {n : ℕ} (a : Fin (n+1) → ℤ) :
    energy a = (a 0)^2 + energy (fun i ↦ a i.succ) := by
  simp [energy, Fin.sum_univ_succ]

private lemma card_signs (n : ℕ) : Fintype.card (Fin n → Bool) = 2^n := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

private lemma second {n : ℕ} (a : Fin n → ℤ) :
    ∑ x : Fin n → Bool, (signedSum a x)^2 = 2^n * energy a := by
  induction n with
  | zero => simp [signedSum, energy]
  | succ n ih =>
    rw [sum_cons, energy_cons, pow_succ]
    simp only [signedSum_cons, sign, Bool.false_eq_true, ite_false, mul_neg, mul_one,
      ite_true]
    calc
      _ = ∑ x : Fin n → Bool, (2 * (a 0)^2 + 2 * (signedSum (fun i ↦ a i.succ) x)^2) := by
        apply sum_congr rfl
        intro x hx
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ih]
        simp [Nat.cast_pow]
        ring

private lemma fourth {n : ℕ} (a : Fin n → ℤ) :
    ∑ x : Fin n → Bool, (signedSum a x)^4 ≤ 2^n * (3 * (energy a)^2) := by
  induction n with
  | zero => simp [signedSum, energy]
  | succ n ih =>
    rw [sum_cons, energy_cons, pow_succ]
    simp only [signedSum_cons, sign, Bool.false_eq_true, ite_false, mul_neg, mul_one,
      ite_true]
    let a' : Fin n → ℤ := fun i ↦ a i.succ
    calc
      _ = ∑ x : Fin n → Bool, (2 * (a 0)^4 +
          (12 * (a 0)^2 * (signedSum a' x)^2 + 2 * (signedSum a' x)^4)) := by
        apply sum_congr rfl
        intro x hx
        dsimp [a']
        ring
      _ = 2^n * (2 * (a 0)^4) +
          (12 * (a 0)^2 * (2^n * energy a') + 2 * ∑ x : Fin n → Bool, (signedSum a' x)^4) := by
        simp only [sum_add_distrib, ← mul_sum, second]
        simp [Nat.cast_pow]
        ring
      _ ≤ 2^n * (2 * (a 0)^4) +
          (12 * (a 0)^2 * (2^n * energy a') + 2 * (2^n * (3 * (energy a')^2))) := by
        gcongr
        exact ih a'
      _ ≤ _ := by
        change _ ≤ (2:ℤ)^n * 2 * (3 * ((a 0)^2 + energy a')^2)
        have h : 0 ≤ (2:ℤ)^n * (a 0)^4 := mul_nonneg (by positivity) (by positivity)
        linarith only [show (2:ℤ)^n * (2 * (a 0)^4) +
            (12 * (a 0)^2 * (2^n * energy a') + 2 * (2^n * (3 * (energy a')^2))) +
            4 * ((2:ℤ)^n * (a 0)^4) = (2:ℤ)^n * 2 * (3 * ((a 0)^2 + energy a')^2) by ring, h]

/-- If the second moment is at least twice the squared threshold, the tail has mass at least
`1 / 12`. -/
theorem tail {n : ℕ} (a : Fin n → ℤ) (K : ℕ)
    (h : 2 * (K : ℤ)^2 ≤ ∑ i, (a i)^2) (hK : 0 < K) :
    (1 : ℝ)/12 ≤ (∑ x : Fin n → Bool,
      if (∑ i, a i * sign (x i)).natAbs > K then (1 : ℝ) else 0) /
      Fintype.card (Fin n → Bool) := by
  let N : ℝ := Fintype.card (Fin n → Bool)
  let E : ℝ := energy a
  let S : (Fin n → Bool) → ℝ := fun x ↦ signedSum a x
  let I : (Fin n → Bool) → ℝ := fun x ↦ if (signedSum a x).natAbs > K then 1 else 0
  let T : ℝ := ∑ x, I x
  let R : ℝ := ∑ x, I x * S x ^ 2
  change (1:ℝ)/12 ≤ T / N
  have hN : 0 < N := by simp [N]
  have hE : 2 * (K : ℝ)^2 ≤ E := by
    have h' : 2 * (K : ℤ)^2 ≤ energy a := h
    dsimp [E]
    exact_mod_cast h'
  have hEp : 0 < E := by
    have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have h2 : ∑ x, S x ^ 2 = N * E := by
    dsimp [S, N, E]
    rw [card_signs, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast second a
  have h4 : ∑ x, S x ^ 4 ≤ N * (3 * E^2) := by
    dsimp [S, N, E]
    rw [card_signs, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast fourth a
  have hpoint (x : Fin n → Bool) : S x ^ 2 ≤ (K : ℝ)^2 + I x * S x ^ 2 := by
    dsimp [I, S]
    split_ifs with hx
    · simp
    · rw [zero_mul, add_zero]
      have hle : (signedSum a x)^2 ≤ (K : ℤ)^2 :=
        Int.natAbs_le_iff_sq_le.mp (by simpa using (not_lt.mp hx))
      exact_mod_cast hle
  have hbd : N * E ≤ N * (K : ℝ)^2 + R := by
    rw [← h2]
    calc
      _ ≤ ∑ x, ((K : ℝ)^2 + I x * S x^2) := sum_le_sum (fun x _ ↦ hpoint x)
      _ = _ := by simp [sum_add_distrib, N, R, nsmul_eq_mul]
  have hR : N * E / 2 ≤ R := by
    have hm := mul_le_mul_of_nonneg_left hE hN.le
    linarith
  have hT : 0 ≤ T := sum_nonneg (fun x _ ↦ by unfold I; split_ifs <;> norm_num)
  have hCS : R^2 ≤ T * (∑ x, S x ^ 4) := by
    have hh := sum_mul_sq_le_sq_mul_sq univ I (fun x ↦ S x ^ 2)
    have hI (x : Fin n → Bool) : (I x)^2 = I x := by unfold I; split_ifs <;> norm_num
    simpa only [hI, ← pow_mul, show 2*2=4 by decide, R, T] using hh
  have hlo : (N * E / 2)^2 ≤ R^2 := by gcongr
  have hchain : (N * E / 2)^2 ≤ T * (N * (3 * E^2)) :=
    hlo.trans (hCS.trans (mul_le_mul_of_nonneg_left h4 hT))
  apply (le_div_iff₀ hN).2
  by_contra! hbad
  have hp : 0 < N * (3 * E^2) := by positivity
  have hc := (mul_lt_mul_of_pos_right hbad hp).trans_le' hchain
  ring_nf at hc
  exact (lt_irrefl _) hc

end TLMC.P00000000072.Moment
