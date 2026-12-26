module

public import Mathlib

public section

noncomputable section
namespace TLMC.P00000000033
open Polynomial Finset

variable {K : Type} [Field K]

private lemma logPow (u : K[X]) (a : ℕ) :
    u * derivative (u ^ a) = u ^ a * (C (a : K) * derivative u) := by
  cases a with
  | zero => simp
  | succ a => rw [derivative_pow, Nat.succ_sub_one, pow_succ]; ring

private lemma logBasis (a k : ℕ) :
    (X * (X + 1) : K[X]) * derivative (X ^ a * (X + 1) ^ k) =
      X ^ a * (X + 1) ^ k * (C (a : K) * (X + 1) + C (k : K) * X) := by
  have h := logPow (X : K[X]) a
  have g := logPow (X + 1 : K[X]) k
  simp only [derivative_X, map_add, derivative_one, add_zero, mul_one] at h g
  rw [derivative_mul]
  linear_combination (X + 1) ^ k * (X + 1) * h + X ^ a * X * g

private lemma jetStep (e f l q : K[X]) (r : ℕ) (hl : e * derivative f = f * l)
    (hq : e ^ r * derivative^[r] f = f * q) :
    e ^ (r + 1) * derivative^[r+1] f =
      f * ((l - C (r : K) * derivative e) * q + e * derivative q) := by
  have h := congrArg (fun w ↦ derivative w) hq
  rw [derivative_mul, derivative_mul] at h
  rw [Function.iterate_succ_apply', pow_succ]
  linear_combination e * h - (derivative^[r] f) * logPow e r + q * hl -
    (C (r : K) * derivative e) * hq

private lemma jet (a k r : ℕ) : ∃ q : K[X], q.natDegree ≤ 2*r ∧
    (X * (X + 1)) ^ r * derivative^[r] (X ^ a * (X + 1) ^ k) =
      X ^ a * (X + 1) ^ k * q := by
  induction r with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨_, ?_, jetStep _ _ _ q r (logBasis a k) he⟩
    have h1 : natDegree (X + 1 : K[X]) ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    have h2 : natDegree (X * (X + 1) : K[X]) ≤ 2 :=
      natDegree_mul_le.trans (Nat.add_le_add (by simp : natDegree (X : K[X]) ≤ 1) h1)
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      have hl := natDegree_add_le_of_degree_le ((natDegree_C_mul_le (a : K) _).trans h1)
        ((natDegree_C_mul_le (k : K) X).trans (by simp))
      have hd := (natDegree_C_mul_le (r : K) _).trans
        (natDegree_derivative_le (X * (X + 1) : K[X]))
      exact (Nat.add_le_add ((natDegree_sub_le _ _).trans (max_le hl (hd.trans (by omega))))
        hq).trans (by omega)
    · exact natDegree_mul_le.trans ((Nat.add_le_add h2 (natDegree_derivative_le q)).trans
        (by omega))

private lemma smallSystem {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]
    (w : J → I → ZMod p) (h : Fintype.card J < Fintype.card I) :
    ∃ c : I → ZMod p, c ≠ 0 ∧ ∀ j, ∑ i, c i * w j i = 0 := by
  classical
  let L (c : I → ZMod p) (j : J) := ∑ i, c i * w j i
  have hcard : Fintype.card (J → ZMod p) < Fintype.card (I → ZMod p) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt h
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hcard
  refine ⟨u - v, sub_ne_zero.mpr huv, fun j ↦ ?_⟩
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he j)

private lemma vanish {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]
    (m : ℕ) (w : J → I → (ZMod p)[X]) (hw : ∀ j i, (w j i).natDegree < m)
    (h : Fintype.card J * m < Fintype.card I) :
    ∃ c : I → ZMod p, c ≠ 0 ∧ ∀ j, ∑ i, C (c i) * w j i = 0 := by
  obtain ⟨c,hc,he⟩ := smallSystem (fun (z : J × Fin m) i ↦ (w z.1 i).coeff z.2.val)
    (by simpa using h)
  refine ⟨c,hc, fun j ↦ ?_⟩
  ext r
  rw [coeff_zero, finsetSum_coeff]
  simp only [coeff_C_mul]
  by_cases hr : r < m
  · exact he (j, ⟨r, hr⟩)
  · exact sum_eq_zero fun i _ ↦ by rw [coeff_eq_zero_of_natDegree_lt
      ((hw j i).trans_le (le_of_not_gt hr)), mul_zero]

abbrev Index (b : ℕ) := Fin b × Fin b × Fin b

variable {p b n : ℕ} [Fact p.Prime]

@[expose] def auxPoly (n : ℕ) (c : Index b → ZMod p) : (ZMod p)[X] :=
  ∑ t : Index b, C (c t) * X ^ (t.2.1.val * n + t.2.2.val) * (X + 1) ^ (t.1.val * n)

lemma auxDegree (hn : 1 ≤ n) (c : Index b → ZMod p) :
    (auxPoly n c).natDegree ≤ 3*b*n := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans ?_)
  have h1 : natDegree (X + 1 : (ZMod p)[X]) = 1 := by
    simp
  rw [natDegree_X_pow, natDegree_pow, h1, mul_one]
  nlinarith only [Nat.mul_le_mul_right n t.2.1.isLt.le, Nat.mul_le_mul_right n t.1.isLt.le,
    t.2.2.isLt, Nat.mul_le_mul_left b hn]

/-- For each allowed value and derivative order, kill one low-degree polynomial. -/
lemma construct (n b d : ℕ) (T : Finset (ZMod p))
    (h : T.card * d * (b + 2*d) < b * (b*b)) :
    ∃ c : Index b → ZMod p, c ≠ 0 ∧ ∀ x : ZMod p, x ≠ 0 → x + 1 ≠ 0 → x ^ n = 1 →
      (x + 1) ^ n ∈ T → ∀ r : ℕ, r < d → eval x (derivative^[r] (auxPoly n c)) = 0 := by
  choose q hdeg hjet using fun (t : Index b) (r : ℕ) ↦
    jet (K := ZMod p) (t.2.1.val * n + t.2.2.val) (t.1.val * n) r
  let w (j : ↥T × Fin d) (t : Index b) :=
    C (j.1.val ^ t.1.val) * (X ^ t.2.2.val * q t j.2.val)
  have hw : ∀ j t, (w j t).natDegree < b + 2*d := by
    intro j t
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt natDegree_mul_le ?_)
    rw [natDegree_X_pow]
    have := hdeg t j.2.val
    omega
  obtain ⟨c, hc, H⟩ := vanish (b + 2*d) w hw (by simpa [Index] using h)
  refine ⟨c, hc, ?_⟩
  intro x hx hx1 xn xt r hr
  let j : ↥T × Fin d := (⟨_, xt⟩, ⟨r, hr⟩)
  apply mul_left_cancel₀ (pow_ne_zero r (mul_ne_zero hx hx1))
  rw [mul_zero]
  have hz := congrArg (eval x) (H j)
  rw [eval_finsetSum, eval_zero] at hz
  rw [auxPoly, iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Eq.trans (sum_congr rfl ?_) hz
  intro t _
  have ht := congrArg (eval x) (hjet t r)
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one, pow_add,
    mul_comm t.2.1.val n, mul_comm t.1.val n, pow_mul, xn, one_pow, one_mul] at ht
  rw [mul_assoc (C _), iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [w, j, eval_mul, eval_C, eval_pow, eval_X, pow_add,
    mul_comm t.2.1.val n, mul_comm t.1.val n, pow_mul]
  linear_combination c t * ht

end TLMC.P00000000033
