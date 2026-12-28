import Std

namespace DPGap

/-- The number of vertices in each part of the complete bipartite graph. -/
def side (q : Nat) := (q.log2+1)*2*q

theorem sidePositive {q : Nat} (hq : 0 < q) : 0 < side q :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide)) hq

theorem quadratic {q : Nat} (hq : 0 < q) : 2 * side q ≤ 4 * (q*q) := by
  have le : q.log2 + 1 ≤ q :=
    (Nat.log2_lt (Nat.ne_of_gt hq)).mpr Nat.lt_two_pow_self
  calc
    _ ≤ 2 * (q * 2 * q) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right q (Nat.mul_le_mul_right 2 le))
    _ = _ := by rw [Nat.mul_comm q 2, Nat.mul_assoc 2 q q, ← Nat.mul_assoc]

/-- Bernoulli's inequality at 1/u with denominators cleared. -/
private theorem bernoulli (u k : Nat) :
    (u+k) * u^k ≤ u * (u+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (u+k+1)*u ≤ (u+k)*(u+1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    calc
      _ = (u+k+1)*u * u^k := by
        rw [Nat.add_succ, Nat.pow_succ', Nat.mul_assoc]
      _ ≤ (u+k)*(u+1) * u^k := Nat.mul_le_mul_right _ step
      _ = (u+k)*u^k * (u+1) := Nat.mul_right_comm _ _ _
      _ ≤ u*(u+1)^k * (u+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- A block of q edges costs at least a factor of two for a fixed coloring. -/
private theorem block (q : Nat) (hq : 2 ≤ q) :
    2*(q-1)^q ≤ q^q := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
  calc
    _ = 2*(q-1) * (q-1)^q := by rw [← Nat.mul_assoc, Nat.mul_comm (q-1) 2]
    _ ≤ (q-1+q) * (q-1)^q := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (q-1) * (q-1+1)^q := bernoulli (q-1) q
    _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]

/-- The total count of compatible pairs is strictly smaller than the
    number of shift matrices. -/
theorem countBound (q : Nat) (hq : 2 ≤ q) :
    q ^ (2*side q) * (q-1) ^ (side q*side q) < q ^ (side q*side q) := by
  have hpos := sidePositive (show 0 < q by omega)
  have hq2 : q^2 < 2^((q.log2+1)*2) := by
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have row : q^2 * (q-1)^(side q) < q^(side q) := by
    calc
      _ < 2^((q.log2+1)*2) * (q-1)^(side q) :=
        Nat.mul_lt_mul_of_pos_right hq2 (Nat.pow_pos (by omega))
      _ = (2 * (q-1)^q)^((q.log2+1)*2) := by
        unfold side
        rw [Nat.mul_pow, Nat.pow_mul' (q-1)]
      _ ≤ (q^q)^((q.log2+1)*2) := Nat.pow_le_pow_left (block q hq) _
      _ = q^(side q) := (Nat.pow_mul' _ _ _).symm
  rw [Nat.pow_mul q 2, Nat.pow_mul (q-1), Nat.pow_mul q (side q), ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left row (Nat.ne_of_gt hpos)

private theorem linear (r : Nat) : 4*(r+5)+3 ≤ 2^(r+5) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.succ_add, Nat.pow_succ]
    omega

/-- For every positive reciprocal rate, the quadratic bound undercuts
    the exponential beyond any prescribed threshold. -/
theorem beatExp (d N : Nat) (hd : 0 < d) :
    ∃ k : Nat, N ≤ k ∧ 2 * side (k+1) < 2 ^ (k/d) := by
  let m := N+d+5
  have hm : 4*m+3 ≤ 2^m := linear (N+d)
  have hn : N ≤ 2^m := by omega
  have hsmall : d < 2^m := by omega
  refine ⟨d*2^m, Nat.le_trans hn (Nat.le_mul_of_pos_left _ hd), ?_⟩
  rw [Nat.mul_div_cancel_left _ hd]
  have h : d*2^m+1 ≤ 2^(m+m) := by
    rw [Nat.pow_add 2 m m]
    exact Nat.mul_lt_mul_of_pos_right hsmall (Nat.two_pow_pos m)
  calc
    _ ≤ 4*((d*2^m+1)*(d*2^m+1)) := quadratic (Nat.succ_pos _)
    _ ≤ 4*(2^(m+m)*2^(m+m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
    _ < 2^3*(2^(m+m)*2^(m+m)) := Nat.mul_lt_mul_of_pos_right
      (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ = 2^(3+((m+m)+(m+m))) := by rw [Nat.pow_add 2 3, Nat.pow_add 2 (m+m)]
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) (by omega)

end DPGap
