/-
Conjecture 00000000002 — Beatty prime asymptotics.

The counterexample parameter: a Liouville-type number `θ = 1/α` whose binary expansion has `1`s
at positions `pos X 0 < pos X 1 < …`, separated by zero-runs of length `runOf (pos X k) (X (pos X k) k)`,
where `X n k` is an arbitrary family of thresholds.  After the `1` at position `pos X k`, the
binary expansion of `θ` agrees with `trunc X k / 2^(pos X k)` on a window that reaches up to
`2^(runOf … - 1) ≥ X (pos X k) k`.
-/
import TLMC.P00000000002.Basic

namespace TLMC.P00000000002

open Filter Topology Finset

/-- Length of the zero-run following the `1` at binary position `m`, for a threshold `t`:
the window `[..., 2^(runOf m t - 1)]` contains `[0, t]`. -/
noncomputable def runOf (m : ℕ) (t : ℝ) : ℕ := 80 * 2 ^ m + 4 + Nat.log 2 ⌈t⌉₊

/-- Binary positions of the digits `1` of `theta X`. -/
noncomputable def pos (X : ℕ → ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => pos X k + runOf (pos X k) (X (pos X k) k) + 1

/-- The `i`th binary digit weight of `theta X`. -/
noncomputable def term (X : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := (1 : ℝ) / (2 : ℝ) ^ (pos X i)

/-- The number `theta X = ∑' k, 2^-(pos X k)` (its binary expansion has `1`s at the `pos X k`). -/
noncomputable def theta (X : ℕ → ℕ → ℝ) : ℝ := ∑' k, term X k

/-- The integer part of `theta X · 2^(pos X k)`, i.e. the truncation of the binary expansion. -/
noncomputable def trunc (X : ℕ → ℕ → ℝ) (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), 2 ^ (pos X k - pos X j)

/-- The remainder `theta X · 2^(pos X k) - trunc X k`. -/
noncomputable def rho (X : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (pos X k) * ∑' i, term X (i + (k + 1))

/-! ### The positions -/

lemma two_pow_ge_succ (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : m + 1 + 1 ≤ 2 ^ m + 1 := Nat.add_le_add_right ih 1
      have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

lemma runOf_ge_four (m : ℕ) (t : ℝ) : 4 ≤ runOf m t := by unfold runOf; omega

lemma two_pow_runOf_gt (m : ℕ) (t : ℝ) : t < (2 : ℝ) ^ (runOf m t - 1) := by
  have hM : t ≤ ((⌈t⌉₊ : ℕ) : ℝ) := Nat.le_ceil t
  have hlog := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) ⌈t⌉₊
  have hle : (Nat.log 2 ⌈t⌉₊).succ ≤ runOf m t - 1 := by unfold runOf; omega
  have h2 : ((2 ^ (Nat.log 2 ⌈t⌉₊).succ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (runOf m t - 1) :=
    by exact_mod_cast Nat.pow_le_pow_right (by decide) hle
  have h3 : ((⌈t⌉₊ : ℕ) : ℝ) < ((2 ^ (Nat.log 2 ⌈t⌉₊).succ : ℕ) : ℝ) := by exact_mod_cast hlog
  linarith

lemma pos_succ (X : ℕ → ℕ → ℝ) (k : ℕ) :
    pos X (k + 1) = pos X k + runOf (pos X k) (X (pos X k) k) + 1 := rfl

lemma pos_zero (X : ℕ → ℕ → ℝ) : pos X 0 = 1 := rfl

lemma one_le_pos (X : ℕ → ℕ → ℝ) (k : ℕ) : 1 ≤ pos X k := by
  cases k with
  | zero => simp [pos]
  | succ k => rw [pos_succ]; have := runOf_ge_four (pos X k) (X (pos X k) k); omega

lemma pos_add_two (X : ℕ → ℕ → ℝ) : ∀ (k i : ℕ), pos X k + 2 * i ≤ pos X (k + i) := by
  intro k i
  induction i with
  | zero => simp
  | succ i ih =>
      have h1 : pos X (k + i) + 2 ≤ pos X (k + i + 1) := by
        rw [pos_succ]; have := runOf_ge_four (pos X (k + i)) (X (pos X (k + i)) (k + i)); omega
      have : k + (i + 1) = k + i + 1 := by omega
      rw [this]
      linarith [ih]

lemma pos_strictMono (X : ℕ → ℕ → ℝ) : StrictMono (pos X) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [pos_succ]; have := runOf_ge_four (pos X k) (X (pos X k) k); omega

lemma two_mul_add_one_le_pos (X : ℕ → ℕ → ℝ) (k : ℕ) : 2 * k + 1 ≤ pos X k := by
  have h : 1 + 2 * k ≤ pos X k := by simpa [pos_zero] using pos_add_two X 0 k
  omega

/-! ### The series -/

lemma term_pos (X : ℕ → ℕ → ℝ) (i : ℕ) : 0 < term X i := by unfold term; positivity

lemma term_inv (X : ℕ → ℕ → ℝ) (i : ℕ) : term X i = ((1 / 2 : ℝ) ^ (pos X i)) := by
  rw [term, one_div]; simp

lemma term_le (X : ℕ → ℕ → ℝ) (k : ℕ) :
    term X k ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := by
  have h := two_mul_add_one_le_pos X k
  have h1 : ((1 / 2 : ℝ) ^ (2 * k + 1)) = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := by
    rw [pow_add, pow_mul, pow_one]; ring
  rw [term_inv]
  calc (1 / 2 : ℝ) ^ (pos X k) ≤ (1 / 2 : ℝ) ^ (2 * k + 1) :=
        pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) h
    _ = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := h1

lemma geom_summable' : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma geom_summable : Summable (fun k : ℕ => (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k)) :=
  geom_summable'.mul_left (1 / 2)

lemma theta_summable (X : ℕ → ℕ → ℝ) : Summable (term X) := by
  exact Summable.of_nonneg_of_le (f := fun k => (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k)) (g := term X)
    (fun k => (term_pos X k).le) (fun k => term_le X k) geom_summable

lemma term_summable_add (X : ℕ → ℕ → ℝ) (k : ℕ) : Summable (fun i => term X (i + k)) := by
  have h := (theta_summable X).comp_injective (i := fun i : ℕ => i + k)
    (fun a b h => by simp only [] at h; omega)
  simpa [Function.comp_def] using h

lemma theta_eq_sum_add_tail (X : ℕ → ℕ → ℝ) (k : ℕ) :
    theta X = ∑ i ∈ Finset.range (k + 1), term X i + ∑' i, term X (i + (k + 1)) :=
  (Summable.sum_add_tsum_nat_add (k + 1) (theta_summable X)).symm

lemma tail_pos (X : ℕ → ℕ → ℝ) (k : ℕ) : 0 < ∑' i, term X (i + (k + 1)) := by
  have h1 := theta_eq_sum_add_tail X k
  have h2 := theta_eq_sum_add_tail X (k + 1)
  have hnn : (0 : ℝ) ≤ ∑' i, term X (i + (k + 2)) := tsum_nonneg (fun i => (term_pos X _).le)
  have hpos : (0 : ℝ) < term X (k + 1) := term_pos X (k + 1)
  rw [Finset.sum_range_succ] at h2
  linarith

lemma theta_pos (X : ℕ → ℕ → ℝ) : 0 < theta X := by
  have h1 := theta_eq_sum_add_tail X 0
  have h2 : ∑ i ∈ Finset.range 1, term X i = 1 / 2 := by simp [term, pos]
  rw [h2] at h1
  have := tail_pos X 0
  linarith

lemma geom_tsum : ∑' (k : ℕ), (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) = (2 : ℝ) / 3 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma theta_lt_one (X : ℕ → ℕ → ℝ) : theta X < 1 := by
  have h := Summable.tsum_mono (theta_summable X) geom_summable (fun k => term_le X k)
  unfold theta at h ⊢
  rw [geom_tsum] at h
  linarith

/-! ### The truncations -/

lemma quarter_pow' (i : ℕ) : ((1 / 4 : ℝ) ^ i) = ((1 / 2 : ℝ) ^ (2 * i)) := by
  rw [show ((1 / 4 : ℝ)) = ((1 / 2 : ℝ)) ^ 2 by norm_num, pow_mul]

lemma tail_le (X : ℕ → ℕ → ℝ) (k : ℕ) :
    ∑' i, term X (i + (k + 1)) ≤ (4 : ℝ) / 3 * term X (k + 1) := by
  have hle : ∀ i, term X (i + (k + 1)) ≤ term X (k + 1) * ((1 / 4 : ℝ) ^ i) := by
    intro i
    have h := pos_add_two X (k + 1) i
    have h2 : pos X (k + 1) + 2 * i ≤ pos X (i + (k + 1)) := by simpa [add_comm] using h
    rw [term_inv, term_inv, quarter_pow', ← pow_add]
    exact pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) h2
  have h := Summable.tsum_mono (f := fun i => term X (i + (k + 1)))
      (g := fun i => term X (k + 1) * ((1 / 4 : ℝ) ^ i))
      (term_summable_add X (k + 1)) (geom_summable'.mul_left (term X (k + 1))) hle
  have hg : ∑' (i : ℕ), term X (k + 1) * ((1 / 4 : ℝ) ^ i) =
      term X (k + 1) * ((1 : ℝ) / (1 - (1 / 4 : ℝ))) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    ring
  rw [hg] at h
  convert h using 1
  ring

/-! ### The truncations of the binary expansion -/

lemma theta_mul_two_pow (X : ℕ → ℕ → ℝ) (k : ℕ) :
    theta X * (2 : ℝ) ^ (pos X k) = (trunc X k : ℝ) + rho X k := by
  have hsum : ∀ j ∈ Finset.range (k + 1), term X j * (2 : ℝ) ^ (pos X k) =
      ((2 ^ (pos X k - pos X j) : ℕ) : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : pos X j ≤ pos X k := (pos_strictMono X).monotone (by omega)
    have hpow : (2 : ℝ) ^ (pos X k) = (2 : ℝ) ^ (pos X j) * (2 : ℝ) ^ (pos X k - pos X j) := by
      rw [← pow_add]; congr 1; omega
    rw [term, hpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [theta_eq_sum_add_tail X k, add_mul, Finset.sum_mul, rho]
  congr 1
  · unfold trunc
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl hsum
  · ring

lemma rho_pos (X : ℕ → ℕ → ℝ) (k : ℕ) : 0 < rho X k :=
  mul_pos (by positivity) (tail_pos X k)

lemma half_pow_mul (R : ℕ) : ((1 / (2 : ℝ)) ^ R) * (2 : ℝ) ^ R = 1 := by
  rw [one_div_pow, div_mul_cancel₀ _ (by positivity)]

lemma rho_lt (X : ℕ → ℕ → ℝ) (k : ℕ) :
    rho X k < (1 / (2 : ℝ)) ^ (runOf (pos X k) (X (pos X k) k)) := by
  have h1 : rho X k ≤ (2 : ℝ) ^ (pos X k) * ((4 : ℝ) / 3 * term X (k + 1)) :=
    mul_le_mul_of_nonneg_left (tail_le X k) (by positivity)
  have hpow : (2 : ℝ) ^ (pos X (k + 1)) =
      (2 : ℝ) ^ (pos X k) * (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) + 1) := by
    rw [pos_succ, pow_add]; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (pos X k) * (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) + 1) := by
    positivity
  have h2 : (2 : ℝ) ^ (pos X k) * ((4 : ℝ) / 3 * term X (k + 1)) =
      (2 : ℝ) / 3 * ((1 / (2 : ℝ)) ^ (runOf (pos X k) (X (pos X k) k))) := by
    have hkey : (2 : ℝ) ^ (pos X k) * ((1 / 2 : ℝ) ^ (pos X k)) = 1 := by
      rw [mul_comm]; exact half_pow_mul _
    rw [term_inv, pos_succ X k, Nat.add_assoc, pow_add]
    calc (2 : ℝ) ^ (pos X k) * ((4 : ℝ) / 3 *
            ((1 / 2 : ℝ) ^ (pos X k) * (1 / 2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) + 1)))
        = ((4 : ℝ) / 3) * (((2 : ℝ) ^ (pos X k) * (1 / 2 : ℝ) ^ (pos X k)) *
            (1 / 2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) + 1)) := by ring
      _ = ((4 : ℝ) / 3) * ((1 / 2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) + 1)) := by
          rw [hkey, one_mul]
      _ = (2 : ℝ) / 3 * (1 / 2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k)) := by rw [pow_succ]; ring
  have hpos2 : (0 : ℝ) < (1 / (2 : ℝ)) ^ (runOf (pos X k) (X (pos X k) k)) := by positivity
  linarith

lemma trunc_odd (X : ℕ → ℕ → ℝ) (k : ℕ) : Odd (trunc X k) := by
  have hdvd : (2 : ℕ) ∣ ∑ j ∈ Finset.range k, 2 ^ (pos X k - pos X j) := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    have hlt : pos X j < pos X k := pos_strictMono X (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    have : pos X k - pos X j = m + 1 := by omega
    exact ⟨2 ^ m, by rw [this, Nat.pow_succ]; ring⟩
  obtain ⟨t, ht⟩ := hdvd
  unfold trunc
  rw [Finset.sum_range_succ, ht]
  exact ⟨t, by simp⟩

lemma trunc_lt (X : ℕ → ℕ → ℝ) (k : ℕ) : trunc X k < 2 ^ (pos X k) := by
  have h := theta_mul_two_pow X k
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (pos X k) := by positivity
  have h1 : theta X * (2 : ℝ) ^ (pos X k) < (2 : ℝ) ^ (pos X k) := by
    simpa using mul_lt_mul_of_pos_right (theta_lt_one X) hpow
  have h1' : ((2 ^ (pos X k) : ℕ) : ℝ) = (2 : ℝ) ^ (pos X k) := by norm_cast
  have h2 : (0 : ℝ) ≤ rho X k := (rho_pos X k).le
  have h3 : ((trunc X k : ℕ) : ℝ) < ((2 ^ (pos X k) : ℕ) : ℝ) := by linarith
  exact_mod_cast h3

lemma theta_irrational (X : ℕ → ℕ → ℝ) : Irrational (theta X) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hθ
  -- the real `b * rho X k` is an integer for every `k`
  have hint : ∀ k : ℕ, ∃ z : ℤ, (z : ℝ) = (b : ℝ) * rho X k := by
    intro k
    refine ⟨a * (2 ^ (pos X k) : ℤ) - b * (trunc X k : ℤ), ?_⟩
    have h := theta_mul_two_pow X k
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have h1 : theta X * (b : ℝ) = (a : ℝ) := by
      rw [hθ]; field_simp
    have h2 : theta X * (2 : ℝ) ^ (pos X k) * (b : ℝ) = (a : ℝ) * (2 : ℝ) ^ (pos X k) := by
      calc theta X * (2 : ℝ) ^ (pos X k) * (b : ℝ) = (theta X * (b : ℝ)) * (2 : ℝ) ^ (pos X k) := by
            ring
        _ = (a : ℝ) * (2 : ℝ) ^ (pos X k) := by rw [h1]
    rw [h] at h2
    push_cast
    nlinarith
  -- choose `m > |b|` with `|b| * (1/2)^(runOf …) < 1`, so that `0 < |b| * rho X m < 1`
  obtain ⟨m0, hm0⟩ := exists_nat_ge ((|b| : ℤ) : ℝ)
  obtain ⟨m, hm, hmp⟩ : ∃ m : ℕ, ((|b| : ℤ) : ℝ) ≤ (m : ℝ) ∧ 1 ≤ m := by
    refine ⟨m0 + 1, ?_, Nat.succ_pos _⟩
    exact le_trans hm0 (by exact_mod_cast Nat.le_succ m0)
  have hRle : m + 1 ≤ runOf (pos X m) (X (pos X m) m) := by
    have h1 := two_pow_ge_succ m
    have h4 : 2 * m + 1 ≤ pos X m := two_mul_add_one_le_pos X m
    have h3 : (2 : ℕ) ^ (2 * m + 1) ≤ (2 : ℕ) ^ (pos X m) := Nat.pow_le_pow_right (by decide) h4
    have h3' : (2 : ℕ) ^ m ≤ (2 : ℕ) ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold runOf
    omega
  have hR1 : ((m : ℕ) : ℝ) * ((1 / (2 : ℝ)) ^ (runOf (pos X m) (X (pos X m) m))) ≤ 1 := by
    have h2 : ((1 / (2 : ℝ)) ^ (runOf (pos X m) (X (pos X m) m))) ≤ ((1 / (2 : ℝ)) ^ (m + 1)) :=
      pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hRle
    have h1 : ((m : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast two_pow_ge_succ m
    have hm0' : (0 : ℝ) ≤ (m : ℕ) := by positivity
    have hstep : ((m : ℕ) : ℝ) * ((1 / (2 : ℝ)) ^ (m + 1)) ≤ 1 := by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      rw [one_div_pow, mul_one_div, div_le_one hpow, pow_succ]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 hm0') hstep
  have hbpos : (0 : ℝ) < ((|b| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hb
  have hR1' : (0 : ℝ) ≤ (1 / (2 : ℝ)) ^ (runOf (pos X m) (X (pos X m) m)) := by positivity
  have hsmall : ((|b| : ℤ) : ℝ) * rho X m < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (rho_lt X m) hbpos)
      (le_trans (mul_le_mul_of_nonneg_right hm hR1') hR1)
  obtain ⟨z, hz⟩ := hint m
  have hzabs : |z| < (1 : ℤ) := by
    apply (Int.cast_lt (R := ℝ)).1
    rw [Int.cast_abs, hz, abs_mul, abs_of_pos (rho_pos X m), ← Int.cast_abs]
    simpa using hsmall
  have hz0 : z = 0 := Int.abs_lt_one_iff.1 hzabs
  have hzero : (b : ℝ) * rho X m = 0 := by
    rw [← hz, hz0]; simp
  have : rho X m = 0 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h (by exact_mod_cast hb)
    · exact h
  exact absurd this (rho_pos X m).ne'

end TLMC.P00000000002

namespace TLMC.P00000000002

/-- The window after the `1` at position `m` reaches at least `2^(80·2^m + 3)`. -/
lemma two_pow_le_runOf (m : ℕ) (t : ℝ) : (2 : ℝ) ^ (80 * 2 ^ m + 3) ≤ (2 : ℝ) ^ (runOf m t - 1) := by
  have hle : 80 * 2 ^ m + 3 ≤ runOf m t - 1 := by unfold runOf; omega
  exact_mod_cast Nat.pow_le_pow_right (by decide) hle

/-- The zero-run has length at least `4`, so `rho < 1/16`. -/
lemma rho_lt_sixteen (X : ℕ → ℕ → ℝ) (k : ℕ) : rho X k < 1 / 16 := by
  have h1 : (1 / (2 : ℝ)) ^ (runOf (pos X k) (X (pos X k) k)) ≤ (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (runOf_ge_four _ _)
  rw [show (1 : ℝ) / 16 = (1 / 2 : ℝ) ^ 4 by norm_num]
  exact lt_of_lt_of_le (rho_lt X k) h1

end TLMC.P00000000002
