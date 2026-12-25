/-
Conjecture 00000000002 — Beatty prime asymptotics.

Refutation.  On the windows supplied by `Theta.lean` the error
`err (theta X)⁻¹ 0 x = π_B(x) - li x / α` is at least `(1/4) · θ · x / log x`.
Since `x / log x` grows faster than any power of `log x`, the error term is not of
"logarithmic size"; it is not even `o (x / log x)`.
-/
import TLMC.P00000000002.Theta
import TLMC.P00000000002.LogIntegral

-- elaborating the literal power `2 ^ 144` in `ℝ` needs a deeper recursion limit
set_option maxRecDepth 4000

namespace TLMC.P00000000002

open Filter Topology MeasureTheory

/-! ### Elementary estimates -/

lemma two_pow_le_two_pow_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by decide) h

/-- Cast identity for powers of two. -/
lemma cast_two_pow (a : ℕ) : ((2 ^ a : ℕ) : ℝ) = (2 : ℝ) ^ a := by
  rw [Nat.cast_pow]
  norm_num

lemma one_lt_two_pow_real {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) < (2 : ℝ) ^ n := by
  exact_mod_cast Nat.one_lt_two_pow hn

lemma two_pow_lt_two_pow_of_lt {a b : ℕ} (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b := by
  exact_mod_cast Nat.pow_lt_pow_right (by decide) h

lemma two_pow_13_lt_two_pow_144 : (8192 : ℝ) < (2 : ℝ) ^ 144 := by
  have h : (2 : ℝ) ^ (13 : ℕ) < (2 : ℝ) ^ 144 := two_pow_lt_two_pow_of_lt (by norm_num)
  have h13 : (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) := by rw [← cast_two_pow 13]; norm_num
  rw [h13]
  exact h

/-- `a ≤ 2 ^ a`. -/
lemma nat_le_two_pow (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
      have := two_pow_ge_succ a
      omega

/-- `a ^ b ≤ 2 ^ (a * b)`. -/
lemma nat_pow_le_two_pow (a b : ℕ) : a ^ b ≤ 2 ^ (a * b) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (nat_le_two_pow a) b
    _ = 2 ^ (a * b) := (pow_mul _ _ _).symm

/-- `log x ≤ 4 · x^(1/4)` for `x ≥ 1`. -/
lemma log_le_fourth_root {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 4 * √(√x) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have hy0 : (0 : ℝ) < √(√x) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hx0)
  have h1 : Real.log x = 2 * Real.log (√x) := by rw [Real.log_sqrt hx0.le]; ring
  have h2 : Real.log (√x) = 2 * Real.log (√(√x)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg x)]; ring
  have h3 : Real.log (√(√x)) ≤ √(√x) - 1 := Real.log_le_sub_one_of_pos hy0
  linarith

/-- If `c ^ 4 ≤ x` then `c ≤ x^(1/4)`. -/
lemma le_sqrt_sqrt_of_pow_four_le {c x : ℝ} (h : c ^ 4 ≤ x) : c ≤ √(√x) := by
  have hc2 : c ^ 2 ≤ √x := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; norm_num; exact h)
  exact Real.le_sqrt_of_sq_le hc2

/-- **A power of the logarithm is dominated by the square root.**  For `x ≥ 1`,
`(log x) ^ (A + 1) ≤ (2A + 2) ^ (A + 1) · √x`. -/
lemma log_pow_le_sqrt (A : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ (A + 1) ≤ (((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have hm : (0 : ℝ) < ((2 * A + 2 : ℕ) : ℝ) := by positivity
  have hm0 : ((2 * A + 2 : ℕ) : ℝ) ≠ 0 := hm.ne'
  -- `log x ≤ m · exp (log x / m)` with `m = 2A + 2`
  have hLm : Real.log x ≤ ((2 * A + 2 : ℕ) : ℝ) * Real.exp (Real.log x / ((2 * A + 2 : ℕ) : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (Real.exp_pos (Real.log x / ((2 * A + 2 : ℕ) : ℝ)))
    rw [Real.log_exp] at h
    have h2 := mul_le_mul_of_nonneg_left h hm.le
    have h3 : ((2 * A + 2 : ℕ) : ℝ) * (Real.log x / ((2 * A + 2 : ℕ) : ℝ)) = Real.log x := by
      field_simp
    linarith
  -- `exp (log x / m) ^ (A + 1) = exp (log x / 2) = √x`
  have hexp : Real.exp (Real.log x / ((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) =
      Real.exp (Real.log x / 2) := by
    rw [← Real.exp_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
  have hsqrt : Real.sqrt x = Real.exp (Real.log x / 2) := by
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).2 ?_
    rw [← Real.exp_add, show Real.log x / 2 + Real.log x / 2 = Real.log x from by ring]
    exact Real.exp_log hx0
  rw [hsqrt, ← hexp]
  calc Real.log x ^ (A + 1) ≤
        (((2 * A + 2 : ℕ) : ℝ) * Real.exp (Real.log x / ((2 * A + 2 : ℕ) : ℝ))) ^ (A + 1) :=
        pow_le_pow_left₀ hL0 hLm (A + 1)
    _ = ((2 * A + 2 : ℕ) : ℝ) ^ (A + 1) *
        Real.exp (Real.log x / ((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) := mul_pow _ _ _

/-- If `ρ < 2⁻ᴿ`, `R ≥ 1`, `0 ≤ x ≤ 2^(R-1) + 1` and `2^(R-1) ≥ 8`, then `⌊x⌋ · ρ < 1`. -/
lemma rho_mul_floor_lt_one {R : ℕ} {ρ x : ℝ} (hR : 1 ≤ R) (hρ : ρ < (1 / 2 : ℝ) ^ R)
    (hx0 : 0 ≤ x) (hx : x ≤ (2 : ℝ) ^ (R - 1) + 1) (hu : (8 : ℝ) ≤ (2 : ℝ) ^ (R - 1)) :
    ((⌊x⌋₊ : ℕ) : ℝ) * ρ < 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (R - 1) := by positivity
  have hne : (2 * (2 : ℝ) ^ (R - 1)) ≠ 0 := by positivity
  have hinv : (1 / 2 : ℝ) ^ R = 1 / (2 * (2 : ℝ) ^ (R - 1)) := by
    refine Eq.symm ((div_eq_iff hne).2 ?_)
    conv_rhs => rw [← Nat.sub_add_cancel hR, pow_succ, Nat.add_sub_cancel]
    rw [show (1 / 2 : ℝ) ^ (R - 1) * (1 / 2) * (2 * (2 : ℝ) ^ (R - 1)) =
      ((1 / 2 : ℝ) ^ (R - 1) * (2 : ℝ) ^ (R - 1)) * ((1 / 2 : ℝ) * 2) from by ring]
    rw [half_pow_mul _]
    norm_num
  have hN : ((⌊x⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R - 1) + 1 := by
    have h1 := Nat.floor_le hx0
    linarith
  have hN0 : (0 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by positivity
  rw [hinv] at hρ
  calc ((⌊x⌋₊ : ℕ) : ℝ) * ρ
      ≤ ((⌊x⌋₊ : ℕ) : ℝ) * (1 / (2 * (2 : ℝ) ^ (R - 1))) :=
        mul_le_mul_of_nonneg_left hρ.le hN0
    _ ≤ ((2 : ℝ) ^ (R - 1) + 1) * (1 / (2 * (2 : ℝ) ^ (R - 1))) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ < 1 := by
      have hid : ((2 : ℝ) ^ (R - 1) + 1) * (1 / (2 * (2 : ℝ) ^ (R - 1))) =
          ((2 : ℝ) ^ (R - 1) + 1) / (2 * (2 : ℝ) ^ (R - 1)) := by
        rw [mul_one_div]
      rw [hid]
      exact (div_lt_one₀ (show (0 : ℝ) < 2 * (2 : ℝ) ^ (R - 1) by positivity)).2 (by linarith)

/-! ### The error is large on each window -/

/-- **Abstract window estimate.**  Suppose `θ · 2ⁿ = B + ρ` with `B` odd, `B < 2ⁿ`, `0 < ρ < 1/16`
(so that, on `[0, x]`, the Beatty sequence of slope `1/θ` contains at least the primes `p` with
`2ⁿ ≤ B + (p·B) mod 2ⁿ`, i.e. the `(B+1)/2` residue classes of the window instead of the
expected `B/2`), that `⌊x⌋ · ρ < 1`, that `x ≥ 2^(72·2ⁿ)`, and that each of these classes
contains at least a `(1 - 2⁻^(2n+4))` fraction of its expected number `x / (2ⁿ⁻¹ log x)` of
primes up to `x`.  Then the error `π_B(x) - li x · θ` is at least `(1/4) · x / (2ⁿ log x)`. -/
theorem err_lower_of_window {θ : ℝ} {n B : ℕ} {ρ x : ℝ}
    (hn : 1 ≤ n) (hBodd : Odd B) (hB : B < 2 ^ n)
    (hθ : θ * (2 : ℝ) ^ n = (B : ℝ) + ρ) (hρ : 0 < ρ) (hρ16 : ρ < 1 / 16)
    (hρN : ((⌊x⌋₊ : ℕ) : ℝ) * ρ < 1)
    (hx : (2 : ℝ) ^ (72 * 2 ^ n) ≤ x)
    (hκ : ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ)) :
    (1 / 4 : ℝ) * ((x / Real.log x) / (2 : ℝ) ^ n) ≤ err θ⁻¹ 0 x := by
  classical
  -- the common factor `P / 2ⁿ` of all the error terms
  set PT : ℝ := (x / Real.log x) / (2 : ℝ) ^ n with hPT
  -- powers of two
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 + 1) by rw [hsub], pow_succ]
    ring
  have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have h1 : (1 : ℕ) ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    exact_mod_cast h1
  have hT : (2 : ℝ) ≤ (2 : ℝ) ^ n := by rw [hpow]; linarith
  have hT0 : (0 : ℝ) < (2 : ℝ) ^ n := lt_of_lt_of_le (by norm_num) hT
  have hTc : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ n / 2 := by rw [hpow, cast_two_pow]; ring
  -- lower bounds for `x`
  have h2n : (2 : ℕ) ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  have hx144 : (2 : ℝ) ^ 144 ≤ x := by
    have h1 : (144 : ℕ) ≤ 72 * 2 ^ n := by omega
    exact le_trans (two_pow_le_two_pow_of_le h1) hx
  have hx4 : (4 : ℝ) ≤ x := by
    have h0 : ((4 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
    linarith [two_pow_le_two_pow_of_le (show 2 ≤ 144 by norm_num)]
  have hx0 : (0 : ℝ) < x := by linarith
  -- `32 · 2ⁿ ≤ log x`
  have hL0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hL : 32 * (2 : ℝ) ^ n ≤ Real.log x := by
    have h1 := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hx
    rw [Real.log_pow] at h1
    have h2 : ((72 * 2 ^ n : ℕ) : ℝ) = 72 * (2 : ℝ) ^ n := by
      rw [Nat.cast_mul, cast_two_pow]
      norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left half_le_log_two
      (show (0 : ℝ) ≤ 72 * (2 : ℝ) ^ n by positivity)
    linarith
  -- `128 · 2ⁿ ≤ x^(1/4)`
  have hy0 : (0 : ℝ) < √(√x) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hy2 : (√(√x)) ^ 2 = √x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hcx : ((2 : ℝ) ^ (18 * 2 ^ n)) ^ 4 ≤ x := by
    have h1 : ((2 : ℝ) ^ (18 * 2 ^ n)) ^ 4 = (2 : ℝ) ^ (72 * 2 ^ n) := by
      rw [← pow_mul]; congr 1; omega
    rw [h1]; exact hx
  have hcy : (128 : ℝ) * (2 : ℝ) ^ n ≤ √(√x) := by
    have h2 : (2 : ℝ) ^ (18 * 2 ^ n) ≤ √(√x) := le_sqrt_sqrt_of_pow_four_le hcx
    have h3 : (128 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 7) := by
      rw [pow_add, show (2 : ℝ) ^ 7 = 128 by norm_num]; ring
    have h4 : n + 7 ≤ 18 * 2 ^ n := by
      have := two_pow_ge_succ n
      omega
    have h5 : (2 : ℝ) ^ (n + 7) ≤ (2 : ℝ) ^ (18 * 2 ^ n) := two_pow_le_two_pow_of_le h4
    linarith
  have hLy : Real.log x ≤ 4 * √(√x) := log_le_fourth_root (by linarith)
  have h32 : 32 * (2 : ℝ) ^ n * Real.log x ≤ √x := by
    have h1 := mul_le_mul_of_nonneg_left hLy (show (0 : ℝ) ≤ 32 * (2 : ℝ) ^ n by positivity)
    have h2 : 32 * (2 : ℝ) ^ n * (4 * √(√x)) = 128 * (2 : ℝ) ^ n * √(√x) := by ring
    have h3 := mul_le_mul_of_nonneg_right hcy hy0.le
    rw [pow_two] at hy2
    linarith
  -- the two secondary terms of `li x`
  have hQ : 4 * x / Real.log x ^ 2 ≤ x / (8 * (2 : ℝ) ^ n * Real.log x) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL0) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hL hL0.le
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    calc 4 * x * (8 * (2 : ℝ) ^ n * Real.log x) = x * (Real.log x * (32 * (2 : ℝ) ^ n)) := by
          ring
      _ ≤ x * (Real.log x * Real.log x) := h2
      _ = x * Real.log x ^ 2 := by ring
  have hlog2sq : (1 / 4 : ℝ) ≤ Real.log 2 ^ 2 := by
    linarith [sq_nonneg (Real.log 2 - 1 / 2), half_le_log_two]
  have hS1 : √x / Real.log 2 ^ 2 ≤ 4 * √x := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hlog2sq (Real.sqrt_nonneg x)
    linarith
  have hS2 : 4 * √x ≤ x / (8 * (2 : ℝ) ^ n * Real.log x) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h32 (Real.sqrt_nonneg x)
    rw [Real.mul_self_sqrt hx0.le] at h1
    calc 4 * √x * (8 * (2 : ℝ) ^ n * Real.log x) = √x * (32 * (2 : ℝ) ^ n * Real.log x) := by
          ring
      _ ≤ x := h1
  have hQS : 4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2 ≤ (1 / 4 : ℝ) * PT := by
    have hid : (1 / 4 : ℝ) * PT =
        x / (8 * (2 : ℝ) ^ n * Real.log x) + x / (8 * (2 : ℝ) ^ n * Real.log x) := by
      rw [hPT]
      field_simp
      ring
    rw [hid]
    exact add_le_add hQ (le_trans hS1 hS2)
  -- the accuracy of the prime number theorem in the progressions
  have hε : (1 / 2 : ℝ) ^ (2 * n + 4) * ((2 : ℝ) ^ n) ^ 2 = 1 / 16 := by
    have h1 : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]; congr 1; omega
    have h2 : (1 / 2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) = 1 := by rw [← mul_pow]; simp
    rw [h1, pow_add]
    have h3 : (1 / 2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n) =
        ((1 / 2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n)) * (1 / 2 : ℝ) ^ 4 := by ring
    rw [h3, h2, one_mul]
    norm_num
  have hε0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * n + 4) := by positivity
  have hεT : (1 / 2 : ℝ) ^ (2 * n + 4) * (2 : ℝ) ^ n ≤ 1 / 32 := by
    by_contra! hc
    have h1 : 1 / 32 * (2 : ℝ) ^ n <
        (1 / 2 : ℝ) ^ (2 * n + 4) * (2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hc hT0
    rw [mul_assoc] at h1
    rw [pow_two] at hε
    have h2 : 1 / 16 ≤ 1 / 32 * (2 : ℝ) ^ n :=
      le_trans (le_of_eq (by ring : (1 / 16 : ℝ) = 1 / 32 * 2))
        (mul_le_mul_of_nonneg_left hT (by norm_num))
    linarith
  have hBT : (B : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    have h1 : ((B + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hB
    push_cast at h1
    linarith
  have hεB : (1 / 2 : ℝ) ^ (2 * n + 4) * ((B : ℝ) + 1) ≤ 1 / 32 :=
    le_trans (mul_le_mul_of_nonneg_left hBT hε0) hεT
  -- facts about `θ`
  have hθ' : θ = ((B : ℝ) + ρ) / (2 : ℝ) ^ n := (eq_div_iff hT0.ne').2 hθ
  have hθ0 : (0 : ℝ) < θ := by rw [hθ']; positivity
  have hθ1 : θ ≤ 1 := by
    have hBρ : (B : ℝ) + ρ ≤ (2 : ℝ) ^ n := by linarith
    rw [hθ', div_le_one hT0]
    exact hBρ
  -- the window lower bound for the prime count
  have hBhalf : (((B + 1) / 2 : ℕ) : ℝ) = ((B : ℝ) + 1) / 2 := by
    have hmod : B % 2 = 1 := Nat.odd_iff.1 hBodd
    have hd := Nat.div_add_mod (B + 1) 2
    have h2 : 2 * ((B + 1) / 2) = B + 1 := by omega
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    have h3 : ((2 * ((B + 1) / 2) : ℕ) : ℝ) = ((B + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hκ' : ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (2 * PT) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ) := by
    intro a ha ha2
    have h := hκ a ha ha2
    have hid : x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x) = 2 * PT := by
      rw [hTc, hPT]
      field_simp
    rw [hid] at h
    exact h
  have hwin : (((B + 1) / 2 : ℕ) : ℝ) * ((1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (2 * PT)) ≤
      (primeCountBeatty θ⁻¹ 0 ⌊x⌋₊ : ℝ) :=
    primeCountBeatty_window_lower hθ hρ hρN hB hBodd hn hκ'
  have hlow : ((B : ℝ) + 1) * (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * PT ≤
      (primeCountBeatty θ⁻¹ 0 ⌊x⌋₊ : ℝ) := by
    have hid : (((B + 1) / 2 : ℕ) : ℝ) * ((1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (2 * PT)) =
        ((B : ℝ) + 1) * (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * PT := by
      rw [hBhalf]
      ring
    rw [← hid]
    exact hwin
  -- the main term
  have hli := li_le x hx4
  have hliθ : li x * θ ≤ (x / Real.log x + 4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) * θ :=
    mul_le_mul_of_nonneg_right hli hθ0.le
  have hPθ : x / Real.log x * θ = ((B : ℝ) + ρ) * PT := by
    rw [hPT, hθ']
    field_simp
  have hid1 : (x / Real.log x + 4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) * θ =
      ((B : ℝ) + ρ) * PT + θ * (4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) := by
    have hdist : (x / Real.log x + 4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) * θ =
        x / Real.log x * θ + θ * (4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) := by ring
    rw [hdist, hPθ]
  -- the error terms, relative to `P / 2ⁿ`
  have hPTnn : (0 : ℝ) ≤ PT := by
    rw [hPT]
    positivity
  have hb1 : (1 / 2 : ℝ) ^ (2 * n + 4) * ((B : ℝ) + 1) * PT ≤ (1 / 32) * PT :=
    mul_le_mul_of_nonneg_right hεB hPTnn
  have hb2 : ρ * PT ≤ (1 / 16) * PT :=
    mul_le_mul_of_nonneg_right hρ16.le hPTnn
  have hb3 : θ * (4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) ≤ (1 / 4 : ℝ) * PT := by
    have h1 : θ * (4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) ≤
        1 * (4 * x / Real.log x ^ 2 + √x / Real.log 2 ^ 2) :=
      mul_le_mul_of_nonneg_right hθ1 (by positivity)
    rw [one_mul] at h1
    linarith
  have herr : err θ⁻¹ 0 x = (primeCountBeatty θ⁻¹ 0 ⌊x⌋₊ : ℝ) - li x * θ := by
    unfold err
    rw [div_eq_mul_inv, inv_inv]
  -- combine:  the error is at least `(1 - 1/32 - 1/16 - 1/4) · P / 2ⁿ ≥ (1/4) · P / 2ⁿ`
  rw [herr]
  linarith

/-- **The error is large on every window.**  If `x` lies in the window following the `1` at
position `pos X k` of the binary expansion of `theta X`, and the prime number theorem in
progressions modulo `2 ^ pos X k` holds with its asserted accuracy at `x`, then
`err ≥ (1/4) · x / (2 ^ pos X k · log x)` at `x`. -/
theorem err_window_lower (X : ℕ → ℕ → ℝ) (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx2 : (2 : ℝ) ^ (72 * 2 ^ pos X k) ≤ x)
    (hx3 : x ≤ (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) - 1))
    (hκ : ∀ a : ℕ, Odd a → a < 2 ^ pos X k →
      (1 - (1 / 2 : ℝ) ^ (2 * pos X k + 4)) *
          (x / (((2 ^ (pos X k - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ pos X k) a : ℕ) : ℝ)) :
    (1 / 4 : ℝ) * ((x / Real.log x) / (2 : ℝ) ^ pos X k) ≤ err (theta X)⁻¹ 0 x := by
  have hn : 1 ≤ pos X k := one_le_pos X k
  have hR : 1 ≤ runOf (pos X k) (X (pos X k) k) := by
    have := runOf_ge_four (pos X k) (X (pos X k) k)
    omega
  have hu8 : (8 : ℝ) ≤ (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) - 1) :=
    le_trans (le_of_eq (show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num))
      (le_trans (two_pow_le_two_pow_of_le (show 3 ≤ 80 * 2 ^ pos X k + 3 by omega))
        (two_pow_le_runOf (pos X k) (X (pos X k) k)))
  have hρN : ((⌊x⌋₊ : ℕ) : ℝ) * rho X k < 1 :=
    rho_mul_floor_lt_one hR (rho_lt X k) hx0 (hx3.trans (by linarith)) hu8
  exact err_lower_of_window hn (trunc_odd X k) (trunc_lt X k) (theta_mul_two_pow X k)
    (rho_pos X k) (rho_lt_sixteen X k) hρN hx2 hκ

/-- **The error is large inside every window.**  For each `k` and each `x₀ ≤ k` there is an `x`
in the window following the `1` at position `pos X k`, with `x₀ ≤ x`, at which
`err ≥ (1/4) · x / (2 ^ pos X k · log x)`. -/
theorem window_error (X : ℕ → ℕ → ℝ)
    (hthr : ∀ k : ℕ, X (pos X k) k < (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) - 1))
    (hacc : ∀ n : ℕ, 1 ≤ n → ∀ (k : ℕ) (x : ℝ), X n k ≤ x → ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ)) :
    ∀ (k : ℕ) (x₀ : ℝ), x₀ ≤ k → ∃ x : ℝ,
      x₀ ≤ x ∧ X (pos X k) k ≤ x ∧ (2 : ℝ) ^ (72 * 2 ^ pos X k) ≤ x ∧
      x ≤ (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) - 1) ∧
      (1 / 4 : ℝ) * ((x / Real.log x) / (2 : ℝ) ^ pos X k) ≤ err (theta X)⁻¹ 0 x := by
  classical
  intro k x₀ hk
  set n := pos X k with hn
  set x := max (max x₀ (X n k)) ((2 : ℝ) ^ (72 * 2 ^ n)) with hx
  have hn1 : 1 ≤ n := one_le_pos X k
  have hnk : k ≤ n := by
    have := two_mul_add_one_le_pos X k
    omega
  have hRun : runOf n (X n k) - 1 = 80 * 2 ^ n + 3 + Nat.log 2 ⌈X n k⌉₊ := by
    have h4 : 4 ≤ runOf n (X n k) := runOf_ge_four _ _
    unfold runOf at h4 ⊢
    omega
  have hnR : n + 1 ≤ runOf n (X n k) - 1 := by
    have h1 := two_pow_ge_succ n
    rw [hRun]
    omega
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
  have hnpow : (n : ℝ) < (2 : ℝ) ^ n := by
    have h1 := two_pow_ge_succ n
    have h2 : ((n : ℕ) : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
    rw [cast_two_pow] at h2
    linarith
  have hx3 : x ≤ (2 : ℝ) ^ (runOf n (X n k) - 1) := by
    apply max_le
    · apply max_le
      · exact le_trans hk (le_trans hkn (le_trans hnpow.le
          (two_pow_le_two_pow_of_le (show n ≤ runOf n (X n k) - 1 by linarith))))
      · exact (hthr k).le
    · exact le_trans (two_pow_le_two_pow_of_le (show 72 * 2 ^ n ≤ 80 * 2 ^ n + 3 by omega))
        (two_pow_le_runOf n (X n k))
  have hx1 : X n k ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx2 : (2 : ℝ) ^ (72 * 2 ^ n) ≤ x := le_max_right _ _
  have hx0 : (0 : ℝ) ≤ x := by
    have : (0 : ℝ) < (2 : ℝ) ^ (72 * 2 ^ n) := by positivity
    linarith
  exact ⟨x, le_trans (le_max_left _ _) (le_max_left _ _), hx1, hx2, hx3,
    err_window_lower X k x hx0 hx2 hx3 (fun a ha ha2 => hacc n hn1 k x hx1 a ha ha2)⟩

/-! ### The lower bound for the logarithmic integral -/

/-- **A lower bound for the logarithmic integral.**  For `x ≥ 2^13`, `x / log x ≤ li x`. -/
lemma li_ge (x : ℝ) (hx : 8192 ≤ x) : x / Real.log x ≤ li x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hsx0 : (0 : ℝ) < √x := Real.sqrt_pos.2 hx0
  have hsq := Real.sq_sqrt hx0.le
  have h90 : (90 : ℝ) ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).2 (by nlinarith)
  have hsxle : √x ≤ x := by nlinarith
  have hsx2 : (2 : ℝ) ≤ √x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx1' : (1 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) < Real.log x := Real.log_pos hx1'
  set y := √(√x) with hy
  have hy2 : y ^ 2 = √x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hLy : Real.log x ≤ 4 * y := log_le_fourth_root hx1
  have hL2 : Real.log x ^ 2 ≤ 16 * √x := by
    calc Real.log x ^ 2 ≤ (4 * y) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hx1) hLy 2
      _ = 16 * y ^ 2 := by ring
      _ = 16 * √x := by rw [hy2]
  have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_one_div_log_sq a b ha
  have hcont : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (Set.Icc √x x) :=
    continuousOn_one_div_log_sq √x x hsx2
  have hlow : (x - √x) * (1 / Real.log x ^ 2) ≤ ∫ t in √x..x, 1 / (Real.log t) ^ 2 := by
    calc (x - √x) * (1 / Real.log x ^ 2) = ∫ t in √x..x, (1 : ℝ) / Real.log x ^ 2 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
      _ ≤ ∫ t in √x..x, 1 / (Real.log t) ^ 2 := by
          refine intervalIntegral.integral_mono_on hsxle (continuousOn_const.intervalIntegrable)
            (hint √x x hsx2 hsxle) ?_
          intro t ht
          have ht1 : (1 : ℝ) < t := by
            have := ht.1
            linarith
          have ht2 : Real.log t ^ 2 ≤ Real.log x ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg ht1.le)
              (Real.log_le_log (by linarith) (by linarith [ht.2])) 2
          exact one_div_le_one_div_of_le (sq_pos_of_pos (Real.log_pos ht1)) ht2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 2 √x le_rfl hsx2)
    (hint √x x hsx2 hsxle)
  have hnn : (0 : ℝ) ≤ ∫ t in (2 : ℝ)..√x, 1 / (Real.log t) ^ 2 := by
    apply intervalIntegral.integral_nonneg
    · exact hsx2
    · intro u _
      exact one_div_nonneg.2 (sq_nonneg _)
  have hkey : 2 * Real.log x ^ 2 ≤ (x - √x) * Real.log 2 := by
    have hp : (0 : ℝ) ≤ √x * (√x - 65) :=
      mul_nonneg (Real.sqrt_nonneg x) (by linarith)
    have hA : 64 * √x ≤ x - √x := by nlinarith
    have hB := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hC := mul_le_mul_of_nonneg_right half_le_log_two (show (0 : ℝ) ≤ x - √x by linarith)
    linarith
  have hintlb : 2 / Real.log 2 ≤ ∫ t in √x..x, 1 / (Real.log t) ^ 2 := by
    have hid : (x - √x) * (1 / Real.log x ^ 2) = (x - √x) / Real.log x ^ 2 :=
      mul_one_div _ _
    rw [hid] at hlow
    exact hlow.trans'
      ((div_le_div_iff₀ (Real.log_pos (by norm_num)) (sq_pos_of_pos hL0)).2 hkey)
  have hli := li_eq x (by linarith)
  rw [← hsplit] at hli
  linarith

/-! ### The main theorem -/

/-- Finishing step for polylogarithmic bounds: where `err ≥ x / (4 · T · log x)` and `√x`
exceeds `4 c T (2A+2)^(A+1)`, the bound `c · (log x)^A` is violated. -/
lemma err_gt_of_sqrt (A : ℕ) {c T x e : ℝ} (hT : 0 < T) (hx : 1 < x)
    (he : (1 / 4 : ℝ) * ((x / Real.log x) / T) ≤ e)
    (hY : 4 * c * T * (((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) < Real.sqrt x) (hc : 0 ≤ c) :
    c * Real.log x ^ A < e := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.le
  have hsx : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hL0 : (0 : ℝ) < Real.log x := Real.log_pos hx
  have h1 : Real.log x ^ (A + 1) ≤ (((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) * Real.sqrt x :=
    log_pow_le_sqrt A hx.le
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * T by positivity)
  have hid : 4 * T * (c * ((((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) * Real.sqrt x)) =
      (4 * c * T * (((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1)) * Real.sqrt x := by ring
  rw [hid] at h3
  have h4 := mul_lt_mul_of_pos_right hY hsx
  conv_rhs at h4 => rw [Real.mul_self_sqrt hx0.le]
  rw [show c * Real.log x ^ (A + 1) = c * Real.log x ^ A * Real.log x from by
    rw [pow_succ]; ring] at h3
  have hid2 : (1 / 4 : ℝ) * ((x / Real.log x) / T) = x / (4 * T * Real.log x) := by
    field_simp
  rw [hid2] at he
  apply lt_of_lt_of_le _ he
  rw [lt_div_iff₀ (show (0 : ℝ) < 4 * T * Real.log x by positivity)]
  linarith

/-- On the window of position `n`, `4 · C · 2ⁿ · (2A+2)^(A+1) < √x` as soon as `n` is large
enough for `A, C` and `x ≥ 2 ^ (72 · 2ⁿ)`. -/
lemma four_mul_lt_sqrt {x : ℝ} {n C A : ℕ} (hn : C + (2 * A + 2) * (A + 1) + 2 ≤ n)
    (hx : (2 : ℝ) ^ (72 * 2 ^ n) ≤ x) :
    4 * (C : ℝ) * (2 : ℝ) ^ n * (((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) < Real.sqrt x := by
  have hp := two_pow_ge_succ n
  have hp36 : 36 * (n + 1) ≤ 36 * 2 ^ n := by linarith
  have hn' : C + (2 * A + 2) * (A + 1) + 2 ≤ n := hn
  generalize hP : (2 * A + 2) * (A + 1) = P at hn'
  have hnat : (4 * C * (2 * A + 2) ^ (A + 1) : ℕ) ≤ 2 ^ (36 * 2 ^ n - n - 1) := by
    calc (4 * C * (2 * A + 2) ^ (A + 1) : ℕ) ≤ 2 ^ 2 * 2 ^ C * ((2 ^ (2 * A + 2)) ^ (A + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl (nat_le_two_pow C))
            (Nat.pow_le_pow_left (nat_le_two_pow (2 * A + 2)) (A + 1))
      _ = 2 ^ (2 + C) * ((2 ^ (2 * A + 2)) ^ (A + 1)) := by rw [← pow_add]
      _ = 2 ^ (2 + C) * 2 ^ ((2 * A + 2) * (A + 1)) := by rw [pow_mul]
      _ = 2 ^ (2 + C + (2 * A + 2) * (A + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ (36 * 2 ^ n - n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : ((4 * C * (2 * A + 2) ^ (A + 1) : ℕ) : ℝ) ≤ ((2 ^ (36 * 2 ^ n - n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h2 : ((2 ^ (36 * 2 ^ n - n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (36 * 2 ^ n - 1) := by
    rw [cast_two_pow, ← pow_add]
    congr 1
    omega
  have h3 : (2 : ℝ) ^ (36 * 2 ^ n - 1) < (2 : ℝ) ^ (36 * 2 ^ n) := by
    apply two_pow_lt_two_pow_of_lt
    omega
  have h4 : (2 : ℝ) ^ (36 * 2 ^ n) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    calc ((2 : ℝ) ^ (36 * 2 ^ n)) ^ 2 = (2 : ℝ) ^ ((36 * 2 ^ n) * 2) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (72 * 2 ^ n) := by congr 1; omega
      _ ≤ x := hx
  have h5 : 4 * (C : ℝ) * (2 : ℝ) ^ n * (((2 * A + 2 : ℕ) : ℝ)) ^ (A + 1) =
      ((4 * C * (2 * A + 2) ^ (A + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n := by
    push_cast
    ring
  rw [h5]
  calc ((4 * C * (2 * A + 2) ^ (A + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n
      ≤ ((2 ^ (36 * 2 ^ n - n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ (36 * 2 ^ n - 1) := h2
    _ < (2 : ℝ) ^ (36 * 2 ^ n) := h3
    _ ≤ Real.sqrt x := h4

/-- The counterexample parameter `θ`, together with the window structure it satisfies:
each window reaches its own threshold, and the prime number theorem in progressions modulo
`2 ^ n` holds with accuracy `2 ^ -(2n+4)` from the threshold `X n k` on. -/
theorem counterexample : ∃ X : ℕ → ℕ → ℝ,
    (∀ k : ℕ, X (pos X k) k < (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (k : ℕ) (x : ℝ), X n k ≤ x → ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ)) := by
  obtain ⟨Xap, hX3, hX2⟩ := exists_ap_threshold
  refine ⟨fun n _ => Xap n, ?_, ?_⟩
  · intro k
    exact two_pow_runOf_gt (pos (fun n _ => Xap n) k) (Xap (pos (fun n _ => Xap n) k))
  · intro n hn k x hx a ha ha2
    exact hX2 n hn x hx a ha ha2

/-- Any quantity `e` that dominates the error of the counterexample (from `x ≥ 2^144` on)
is positive and violates every polylogarithmic bound `C (log x)^A` at some large `x`. -/
theorem polylog_violated (X : ℕ → ℕ → ℝ)
    (hthr : ∀ k : ℕ, X (pos X k) k < (2 : ℝ) ^ (runOf (pos X k) (X (pos X k) k) - 1))
    (hacc : ∀ n : ℕ, 1 ≤ n → ∀ (k : ℕ) (x : ℝ), X n k ≤ x → ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ))
    {e : ℝ → ℝ} (hle : ∀ x : ℝ, (2 : ℝ) ^ 144 ≤ x → err (theta X)⁻¹ 0 x ≤ e x)
    (A C : ℕ) (x₀ : ℝ) :
    ∃ x : ℝ, x₀ ≤ x ∧ 0 < e x ∧ (C : ℝ) * (Real.log x) ^ A < e x := by
  classical
  have hθ0 : (0 : ℝ) < theta X := theta_pos X
  have hgt : (1 : ℝ) < (2 : ℝ) ^ 144 := one_lt_two_pow_real (by norm_num)
  -- a window whose position is large enough for `A` and `C`
  obtain ⟨m, hm⟩ := exists_nat_ge x₀
  set j := max m (C + (2 * A + 2) * (A + 1) + 2) with hj
  have hjx : x₀ ≤ j := le_trans hm (by exact_mod_cast le_max_left _ _)
  obtain ⟨x, hx0, _, hx72, _, hW⟩ := window_error X hthr hacc j x₀ hjx
  set n := pos X j with hn
  have hnbig : C + (2 * A + 2) * (A + 1) + 2 ≤ n := by
    have h1 := two_mul_add_one_le_pos X j
    have h2 : C + (2 * A + 2) * (A + 1) + 2 ≤ j := le_max_right _ _
    omega
  have hx144 : (2 : ℝ) ^ 144 ≤ x := by
    have hn1 : 1 ≤ n := one_le_pos X j
    have h2n : (2 : ℕ) ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
    exact le_trans (two_pow_le_two_pow_of_le (show 144 ≤ 72 * 2 ^ n by omega)) hx72
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le hgt hx144
  have hT0 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfin := err_gt_of_sqrt (c := (C : ℝ)) (T := (2 : ℝ) ^ n) (e := e x) A hT0 hx1
    (hW.trans (hle x hx144)) (four_mul_lt_sqrt hnbig hx72) (by positivity)
  have hpos : (0 : ℝ) < e x := by
    have hpx : (0 : ℝ) < x / Real.log x := div_pos (by linarith) (Real.log_pos hx1)
    have hPT : (0 : ℝ) < (x / Real.log x) / (2 : ℝ) ^ n := div_pos hpx hT0
    have hz : (0 : ℝ) < (1 / 4 : ℝ) * ((x / Real.log x) / (2 : ℝ) ^ n) := by positivity
    have hlex := hle x hx144
    linarith
  exact ⟨x, hx0, hpos, hfin⟩

/-- The conjecture, read with a polylogarithmic error bound and main term `li x / α`:
for every irrational `α > 1` and every `β` the error is eventually bounded by `C (log x)^A`. -/
def polylogError (α β : ℝ) : Prop :=
  ∃ (A C : ℕ) (x₀ : ℝ), ∀ x : ℝ, x₀ ≤ x → |err α β x| ≤ (C : ℝ) * (Real.log x) ^ A

/-- **Main theorem: the conjecture is false.**  There is an irrational `α > 1` (with `β = 0`)
for which no bound `|π_B(x) - li x / α| ≤ C (log x)^A` can hold. -/
theorem main : ¬ ∀ α : ℝ, 1 < α → Irrational α → ∀ β : ℝ, polylogError α β := by
  intro h
  obtain ⟨X, hthr, hacc⟩ := counterexample
  have hθ0 : (0 : ℝ) < theta X := theta_pos X
  have hθ1 : theta X < 1 := theta_lt_one X
  obtain ⟨A, C, x₀, hC⟩ :=
    h (theta X)⁻¹ (one_lt_inv_iff₀.2 ⟨hθ0, hθ1⟩) (theta_irrational X).inv 0
  obtain ⟨x, hx0, hpos, hx⟩ :=
    polylog_violated (e := err (theta X)⁻¹ 0) X hthr hacc (fun x _ => le_rfl) A C x₀
  have hbound := hC x hx0
  rw [abs_of_pos hpos] at hbound
  linarith

/-- **No error bound of "logarithmic size" can hold.**  Given any sequence of candidate error
bounds `f k`, each of them negligible compared with the main term (`f k x / (x / log x) → 0`),
there is a single irrational `α > 1` (with `β = 0`) for which the error is not `O (f k)` for
any `k`. -/
theorem main_general (f : ℕ → ℝ → ℝ)
    (hf : ∀ k : ℕ, Tendsto (fun x => f k x / (x / Real.log x)) atTop (𝓝 0)) :
    ∃ α : ℝ, 1 < α ∧ Irrational α ∧
      ∀ (k C : ℕ) (x₀ : ℝ), ∃ x : ℝ, x₀ ≤ x ∧ (C : ℝ) * f k x < |err α 0 x| := by
  classical
  -- thresholds beyond which all `f k` with `k ≤ K` are `< 2 ^ -(n+2) / (K+1)` times `x / log x`
  have hΦ : ∀ (n K : ℕ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ k ≤ K,
      f k x / (x / Real.log x) < (1 / 2 : ℝ) ^ (n + 2) / ((K : ℝ) + 1) := by
    intro n K
    have hev : ∀ᶠ x in atTop, ∀ k ∈ Finset.range (K + 1),
        f k x / (x / Real.log x) < (1 / 2 : ℝ) ^ (n + 2) / ((K : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact (hf k).eventually_lt_const (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine ⟨M, fun x hx k hk => hM x hx k ?_⟩
    simp only [Finset.mem_range]
    omega
  choose Φ hΦ using hΦ
  obtain ⟨Xap, hX3, hX2⟩ := exists_ap_threshold
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ → ℝ, ∀ n k, X n k = max (Xap n) (Φ n k) :=
    ⟨fun n k => max (Xap n) (Φ n k), fun _ _ => rfl⟩
  refine ⟨(theta X)⁻¹, one_lt_inv_iff₀.2 ⟨theta_pos X, theta_lt_one X⟩,
    (theta_irrational X).inv, ?_⟩
  have hthr : ∀ j : ℕ, X (pos X j) j < (2 : ℝ) ^ (runOf (pos X j) (X (pos X j) j) - 1) :=
    fun j => two_pow_runOf_gt _ _
  have hacc : ∀ n : ℕ, 1 ≤ n → ∀ (j : ℕ) (x : ℝ), X n j ≤ x → ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ) := by
    intro n hn j x hx a ha ha2
    refine hX2 n hn x (le_trans (by rw [hX n j]; exact le_max_left _ _) hx) a ha ha2
  intro k C x₀
  -- the window index `j` is at least `k`, `C` and `x₀`
  obtain ⟨m, hm⟩ := exists_nat_ge x₀
  set j := max m (max k C) with hj
  have hjx : x₀ ≤ j := le_trans hm (by exact_mod_cast le_max_left _ _)
  obtain ⟨x, hx0, hxx, hx72, _, hW⟩ := window_error X hthr hacc j x₀ hjx
  set n := pos X j with hn
  have hnj : j ≤ n := by
    have := two_mul_add_one_le_pos X j
    omega
  have hkj : k ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCj : C ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn1 : 1 ≤ n := one_le_pos X j
  have hx1 : (1 : ℝ) < x :=
    lt_of_lt_of_le (one_lt_two_pow_real (by norm_num))
      (le_trans (two_pow_le_two_pow_of_le (show 144 ≤ 72 * 2 ^ n by
        have h2n : (2 : ℕ) ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
        omega)) hx72)
  have hL : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hxp : (0 : ℝ) < x / Real.log x := div_pos (by linarith) hL
  -- the error is at least `x / (4 · 2ⁿ · log x)`
  have hid : (1 / 2 : ℝ) ^ (n + 2) = 1 / (4 * (2 : ℝ) ^ n) := by
    have h2 : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ n * 4 := by rw [pow_add]; norm_num
    refine Eq.symm ((div_eq_iff (by positivity : (4 * (2 : ℝ) ^ n) ≠ 0)).2 ?_)
    calc (1 : ℝ) = (1 / 2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) := (half_pow_mul _).symm
      _ = (1 / 2 : ℝ) ^ (n + 2) * (4 * (2 : ℝ) ^ n) := by rw [h2]; ring
  have hid2 : (1 / 4 : ℝ) * ((x / Real.log x) / (2 : ℝ) ^ n) =
      (1 / (4 * (2 : ℝ) ^ n)) * (x / Real.log x) := by
    field_simp
  have hpos : (0 : ℝ) < err (theta X)⁻¹ 0 x := by
    have : (0 : ℝ) < (1 / 4 : ℝ) * ((x / Real.log x) / (2 : ℝ) ^ n) := by positivity
    linarith
  -- `f k x` is small at `x`
  have hbound : f k x / (x / Real.log x) < (1 / 2 : ℝ) ^ (n + 2) / ((j : ℝ) + 1) :=
    hΦ n j x (le_trans (by rw [hX n j]; exact le_max_right _ _) hxx) k hkj
  have h1 := (div_lt_iff₀ hxp).1 hbound
  rw [hid] at h1
  refine ⟨x, hx0, ?_⟩
  rw [abs_of_pos hpos]
  rw [hid2] at hW
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · subst hC0
    simp only [Nat.cast_zero, zero_mul]
    exact hpos
  · have hratio : ((C : ℝ)) < (j : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hCj
    have h2 : (C : ℝ) * f k x <
        (C : ℝ) * ((1 / (4 * (2 : ℝ) ^ n) / ((j : ℝ) + 1)) * (x / Real.log x)) :=
      mul_lt_mul_of_pos_left h1 (by exact_mod_cast hCpos)
    have hid3 : (C : ℝ) * ((1 / (4 * (2 : ℝ) ^ n) / ((j : ℝ) + 1)) * (x / Real.log x)) =
        ((C : ℝ) / ((j : ℝ) + 1)) * ((1 / (4 * (2 : ℝ) ^ n)) * (x / Real.log x)) := by
      field_simp
    have hlast : ((C : ℝ) / ((j : ℝ) + 1)) * ((1 / (4 * (2 : ℝ) ^ n)) * (x / Real.log x)) <
        (1 : ℝ) * ((1 / (4 * (2 : ℝ) ^ n)) * (x / Real.log x)) :=
      mul_lt_mul_of_pos_right
        ((div_lt_one₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).2 hratio) (by positivity)
    linarith

/-- The error term with the main term `x / (α log x)` instead of `li x / α`. -/
noncomputable def errX (α β : ℝ) (x : ℝ) : ℝ :=
  (primeCountBeatty α β ⌊x⌋₊ : ℝ) - x / (α * Real.log x)

/-- For `α > 0` and large `x`, `err α 0 x ≤ errX α 0 x`. -/
lemma err_le_errX {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 8192 ≤ x) : err α 0 x ≤ errX α 0 x := by
  have hli := li_ge x hx
  have h1 := mul_le_mul_of_nonneg_right hli (inv_nonneg.2 hα.le)
  unfold err errX
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hid : x * (α * Real.log x)⁻¹ = (x / Real.log x) * α⁻¹ := by
    field_simp
  rw [hid]
  linarith

/-- The conjecture, read with a polylogarithmic error bound and main term `x / (α log x)`. -/
def polylogErrorX (α β : ℝ) : Prop :=
  ∃ (A C : ℕ) (x₀ : ℝ), ∀ x : ℝ, x₀ ≤ x → |errX α β x| ≤ (C : ℝ) * (Real.log x) ^ A

/-- **The conjecture is false with the main term `x / (α log x)` as well.** -/
theorem main_X : ¬ ∀ α : ℝ, 1 < α → Irrational α → ∀ β : ℝ, polylogErrorX α β := by
  intro h
  obtain ⟨X, hthr, hacc⟩ := counterexample
  have hθ0 : (0 : ℝ) < theta X := theta_pos X
  have hθ1 : theta X < 1 := theta_lt_one X
  obtain ⟨A, C, x₀, hC⟩ :=
    h (theta X)⁻¹ (one_lt_inv_iff₀.2 ⟨hθ0, hθ1⟩) (theta_irrational X).inv 0
  have hle : ∀ x : ℝ, (2 : ℝ) ^ 144 ≤ x → err (theta X)⁻¹ 0 x ≤ errX (theta X)⁻¹ 0 x := by
    intro x hx
    refine err_le_errX (inv_pos.2 hθ0) ?_
    linarith [two_pow_13_lt_two_pow_144]
  obtain ⟨x, hx0, hpos, hx⟩ :=
    polylog_violated (e := errX (theta X)⁻¹ 0) X hthr hacc hle A C x₀
  have hbound := hC x hx0
  rw [abs_of_pos hpos] at hbound
  linarith

end TLMC.P00000000002
