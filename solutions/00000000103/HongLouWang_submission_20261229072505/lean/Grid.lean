module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A grid of distinct binary places obtained from powers of two and three. -/

namespace TLMC.P00000000103

/-- `x` is the least positive common multiple of `a` and `b`. -/
def LeastMultiple (a b x : ℕ) : Prop :=
  0 < x ∧ a ∣ x ∧ b ∣ x ∧
    ∀ y : ℕ, 0 < y → a ∣ y → b ∣ y → x ≤ y

/-- `z` is the greatest power of two not exceeding `x`. -/
def LargestPowTwo (z x : ℕ) : Prop :=
  (∃ k : ℕ, z = 2 ^ k) ∧ z ≤ x ∧
    ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ x → q ≤ z

/-- The binary place assigned to a pair of row and column labels. -/
def Cell (a b z : ℕ) : Prop :=
  ∃ x : ℕ, LeastMultiple a b x ∧ LargestPowTwo z x

lemma leastMultiple_unique {a b x y : ℕ} :
    LeastMultiple a b x → LeastMultiple a b y → x = y := by
  intro hx hy
  exact Nat.le_antisymm (hx.2.2.2 y hy.1 hy.2.1 hy.2.2.1)
    (hy.2.2.2 x hx.1 hx.2.1 hx.2.2.1)

lemma largestPowTwo_unique {x z z' : ℕ} :
    LargestPowTwo z x → LargestPowTwo z' x → z = z' := by
  intro hz hz'
  exact Nat.le_antisymm (hz'.2.2 z hz.1 hz.2.1) (hz.2.2 z' hz'.1 hz'.2.1)

lemma cell_unique {a b z z' : ℕ} :
    Cell a b z → Cell a b z' → z = z' := by
  rintro ⟨x, hx, hz⟩ ⟨y, hy, hz'⟩
  have hxy : x = y := leastMultiple_unique hx hy
  subst y
  exact largestPowTwo_unique hz hz'

private lemma exists_largestPowTwo (x : ℕ) (hx : 0 < x) :
    ∃ z, LargestPowTwo z x := by
  let k := Nat.log 2 x
  refine ⟨2 ^ k, ⟨⟨k, rfl⟩, Nat.pow_log_le_self 2 (by omega), ?_⟩⟩
  intro q hq hqx
  obtain ⟨j, rfl⟩ := hq
  by_cases h : j ≤ k
  · exact Nat.pow_le_pow_right (by decide) h
  · have hkj : k + 1 ≤ j := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hkj
    have hnext : x < 2 ^ (k + 1) := by
      apply Nat.lt_pow_of_log_lt (by decide)
      simp [k]
    omega

private lemma exists_leastMultiple (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x, LeastMultiple a b x := by
  refine ⟨Nat.lcm a b, Nat.lcm_pos ha hb, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _, ?_⟩
  intro y hy hay hby
  exact Nat.le_of_dvd hy (Nat.lcm_dvd hay hby)

lemma cell_exists (i j : ℕ) : ∃ z, Cell (2 ^ i) (3 ^ j) z := by
  have ha : 0 < 2 ^ i := by positivity
  have hb : 0 < 3 ^ j := by positivity
  obtain ⟨x, hx⟩ := exists_leastMultiple (2 ^ i) (3 ^ j) ha hb
  obtain ⟨z, hz⟩ := exists_largestPowTwo x hx.1
  exact ⟨z, x, hx, hz⟩

private lemma pow_two_three_coprime (i j : ℕ) : Nat.Coprime (2 ^ i) (3 ^ j) := by
  exact Nat.Coprime.pow_left i (Nat.Coprime.pow_right j (by decide : Nat.Coprime 2 3))

private lemma least_mul_pow (i j : ℕ) :
    LeastMultiple (2 ^ i) (3 ^ j) (2 ^ i * 3 ^ j) := by
  have hp : 0 < 2 ^ i * 3 ^ j := by positivity
  refine ⟨hp, dvd_mul_right _ _, dvd_mul_left _ _, ?_⟩
  intro y hy h2 h3
  have hd : 2 ^ i * 3 ^ j ∣ y :=
    (pow_two_three_coprime i j).mul_dvd_of_dvd_of_dvd h2 h3
  exact Nat.le_of_dvd hy hd

private lemma double_bound {i j z : ℕ} (h : Cell (2 ^ i) (3 ^ j) z) :
    z ≤ 2 ^ i * 3 ^ j ∧ 2 ^ i * 3 ^ j < 2 * z := by
  obtain ⟨x, hx, hz⟩ := h
  have he := leastMultiple_unique hx (least_mul_pow i j)
  subst x
  refine ⟨hz.2.1, ?_⟩
  obtain ⟨k, hk⟩ := hz.1
  have hpos : 0 < z := hk.symm ▸ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ k)
  apply Nat.lt_of_not_ge
  intro hle
  have hq : 2 * z = 2 ^ (k + 1) := by rw [hk, pow_succ']
  have := hz.2.2 (2 * z) ⟨k + 1, hq⟩ hle
  omega

private lemma row_bound {i i' : ℕ} (b : ℕ) (h : i < i') :
    2 * (2 ^ i * b) ≤ 2 ^ i' * b := by
  rw [← Nat.mul_assoc, ← pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

private lemma col_bound {i i' n n' N : ℕ} (hi : i ≤ N) (h : n < n') :
    2 * (2 ^ i * 3 ^ ((N + 1) * n)) ≤ 2 ^ i' * 3 ^ ((N + 1) * n') := by
  calc
    _ ≤ 2 ^ (N + 1) * 3 ^ ((N + 1) * n) := row_bound _ (Nat.lt_succ_of_le hi)
    _ ≤ 3 ^ (N + 1) * 3 ^ ((N + 1) * n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ ((N + 1) * (n + 1)) := by rw [← pow_add, Nat.mul_succ, Nat.add_comm]
    _ ≤ 3 ^ ((N + 1) * n') := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

/-- For rows `0` through `N`, sufficiently spaced powers of three give distinct cells. -/
theorem grid (N : ℕ) :
    ∃ f : ℕ → ℕ,
      (∀ n, ∃ j : ℕ, f n = 3 ^ j) ∧
      ∀ i i' n n' z z' : ℕ, i ≤ N → i' ≤ N →
        Cell (2 ^ i) (f n) z → Cell (2 ^ i') (f n') z' →
        z = z' → i = i' ∧ n = n' := by
  refine ⟨fun n ↦ 3 ^ ((N + 1) * n), fun n ↦ ⟨_, rfl⟩, ?_⟩
  intro i i' n n' z z' hi hi' hc hc' hzz
  subst z'
  obtain ⟨ha, hb⟩ := double_bound hc
  obtain ⟨hc, hd⟩ := double_bound hc'
  have hn : n = n' := by
    rcases Nat.lt_trichotomy n n' with h | h | h
    · exact False.elim ((not_le_of_gt hd) ((Nat.mul_le_mul_left 2 ha).trans (col_bound hi h)))
    · exact h
    · exact False.elim ((not_le_of_gt hb) ((Nat.mul_le_mul_left 2 hc).trans (col_bound hi' h)))
  subst n'
  refine ⟨?_, rfl⟩
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exact False.elim ((not_le_of_gt hd) ((Nat.mul_le_mul_left 2 ha).trans (row_bound _ h)))
  · exact h
  · exact False.elim ((not_le_of_gt hb) ((Nat.mul_le_mul_left 2 hc).trans (row_bound _ h)))

end TLMC.P00000000103
