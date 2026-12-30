module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Disproof of Conjecture 00000000166: Prime Saturation of the Combinatorial Nullstellensatz

**Conjecture 00000000166.**
If `f ∈ F_p[x_1, …, x_n]` vanishes on the entire grid `[0, p - 1]^n` and has total degree
`< (p - 1)n`, then the annihilating ideal of `f` in the monomial basis of degrees `< (p - 1)n`
contains an explicit polynomial of degree at most `p^{⌈log n⌉}`; the saturation exponent
`⌈log n⌉` is optimal.

We **disprove** this conjecture via an explicit two-variable counterexample over `F_7` (`p = 7`,
`n = 2`, `(p - 1)n = 12`):
`f(x_1, x_2) = (x_1^7 - x_1)(1 + x_1 + x_2^2) + (x_2^7 - x_2) x_1^4`.

At `n = 2`, `⌈log_b 2⌉ = 1` for **every** logarithm base `b ≥ 2` (in particular for `ln`, `log_2`,
and `log_p`), so `p^{⌈log n⌉} = 7^1 = 7` unambiguously. However, `f` vanishes on `[0, 6]^2`, has
total degree `11 < 12`, and its Macaulay inverse-system (apolar) annihilating ideal in the
monomial basis of degrees `< 12` contains **no** nonzero polynomial of total degree `≤ 7`
(the minimal nonzero degree is `8`). Moreover, the same polynomial simultaneously refutes the
alternative truncated-multiplication interpretation `(m^{(p-1)n} : f)` (where the minimal nonzero
degree is `11 > 7`), while the cube-truncated variant `((x_1^p, …, x_n^p) + m^{(p-1)n} : f)`
always contains `x_1^p` of degree `p^1` for every `n ≥ 1`, refuting optimality of `⌈log n⌉`.
-/

@[expose] public noncomputable section

namespace TLMC.P00000000166

/-! ## 1. Coefficient Helpers and Formalization of the Conjecture -/

@[simp] lemma coeff_zero_apply {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := rfl

lemma coeff_add_apply {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := rfl

lemma coeff_sub_apply {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl

/-- A polynomial `f ∈ F_p[x_1, …, x_n]` vanishes on the entire grid `[0, p - 1]^n`. -/
def VanishesOnGrid (p n : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ a : Fin n → ℕ, (∀ i, a i ≤ p - 1) →
    MvPolynomial.eval (fun i => (a i : ZMod p)) f = 0

/-- For `p ≥ 1`, vanishing on `[0, p - 1]^n` is equivalent to vanishing on all of `(ZMod p)^n`. -/
lemma vanishesOnGrid_iff_eval_zero {p n : ℕ} [NeZero p]
    (f : MvPolynomial (Fin n) (ZMod p)) :
    VanishesOnGrid p n f ↔ ∀ x : Fin n → ZMod p, MvPolynomial.eval x f = 0 := by
  constructor
  · intro h x
    have hval : ∀ i : Fin n, (x i).val ≤ p - 1 := by
      intro i
      have hlt : (x i).val < p := ZMod.val_lt (x i)
      omega
    have hx : (fun i => ((x i).val : ZMod p)) = x := by
      funext i
      exact ZMod.natCast_zmod_val (x i)
    rw [← hx]
    exact h (fun i => (x i).val) hval
  · intro h a _
    exact h (fun i => (a i : ZMod p))

/-- The finite set of multi-indices `α : Fin n →₀ ℕ` of total degree `< D`, indexing the
monomial basis `{ x^α : deg(x^α) < D }`. -/
def monomialBasisExponents (n D : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin D)).image
    (fun a => Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ)))).filter
    (fun α => (α.sum fun _ e => e) < D)

lemma mem_monomialBasisExponents {n D : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monomialBasisExponents n D ↔ (α.sum fun _ e => e) < D := by
  simp only [monomialBasisExponents, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  intro hlt
  have hD : ∀ i : Fin n, α i < D := by
    intro i
    by_cases hi : i ∈ α.support
    · exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi) hlt
    · rw [Finsupp.notMem_support_iff.mp hi]
      omega
  refine ⟨fun i => ⟨α i, hD i⟩, ?_⟩
  ext i
  simp

/-- The canonical coordinate pairing `⟨u, v⟩_{<(p-1)n} = ∑_{|α| < (p-1)n} u_α v_α` in the
monomial basis of total degrees `< (p - 1)n`. -/
def monomialBasisPairing (p n : ℕ)
    (u v : MvPolynomial (Fin n) (ZMod p)) : ZMod p :=
  ∑ α ∈ monomialBasisExponents n ((p - 1) * n), u.coeff α * v.coeff α

/-- The Macaulay inverse-system (apolar) annihilating ideal of `f` in the monomial basis of
degrees `< (p - 1)n`:
`Ann(f) = { g ∈ F_p[x_1, …, x_n] | ∀ h ∈ F_p[x_1, …, x_n], ⟨g · h, f⟩_{<(p-1)n} = 0 }`. -/
def annihilatingIdeal (p n : ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    Ideal (MvPolynomial (Fin n) (ZMod p)) where
  carrier := { g | ∀ h : MvPolynomial (Fin n) (ZMod p),
    monomialBasisPairing p n (g * h) f = 0 }
  zero_mem' := by
    intro h
    simp [monomialBasisPairing]
  add_mem' := by
    intro a b ha hb h
    have hlin : monomialBasisPairing p n ((a + b) * h) f =
        monomialBasisPairing p n (a * h) f + monomialBasisPairing p n (b * h) f := by
      simp only [monomialBasisPairing, add_mul, coeff_add_apply,
        Finset.sum_add_distrib]
    rw [hlin, ha h, hb h, add_zero]
  smul_mem' := by
    intro c g hg h
    show monomialBasisPairing p n ((c * g) * h) f = 0
    rw [mul_comm c g, mul_assoc]
    exact hg (c * h)

/-- Upper-bound clause of Conjecture 00000000166: for every prime `p`, every `n ≥ 1`, and every
`f ∈ F_p[x_1, …, x_n]` vanishing on `[0, p - 1]^n` with `deg(f) < (p - 1)n`, the annihilating
ideal of `f` in the monomial basis of degrees `< (p - 1)n` contains a nonzero polynomial of
total degree at most `p^{⌈log n⌉}`. -/
def PrimeSaturationBound : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
    ∀ f : MvPolynomial (Fin n) (ZMod p),
      VanishesOnGrid p n f →
      f.totalDegree < (p - 1) * n →
      ∃ g ∈ annihilatingIdeal p n f, g ≠ 0 ∧ g.totalDegree ≤ p ^ ⌈Real.log (n : ℝ)⌉₊

/-- Optimality clause of Conjecture 00000000166: no smaller integer exponent `k < ⌈log n⌉`
suffices for all primes `p` and all grid-vanishing polynomials `f` of degree `< (p - 1)n`. -/
def SaturationExponentOptimal : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k < ⌈Real.log (n : ℝ)⌉₊ →
    ¬ (∀ p : ℕ, Nat.Prime p →
      ∀ f : MvPolynomial (Fin n) (ZMod p),
        VanishesOnGrid p n f →
        f.totalDegree < (p - 1) * n →
        ∃ g ∈ annihilatingIdeal p n f, g ≠ 0 ∧ g.totalDegree ≤ p ^ k)

/-- Full statement of Conjecture 00000000166. -/
def Conjecture : Prop :=
  PrimeSaturationBound ∧ SaturationExponentOptimal

/-! ## 2. Logarithm Base Invariance at `n = 2` -/

/-- For every logarithm base `b ≥ 2`, `⌈log_b 2⌉ = 1`. -/
lemma ceil_logb_two (b : ℝ) (hb : 2 ≤ b) : ⌈Real.logb b (2 : ℝ)⌉₊ = 1 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb
  have hlogb_pos : 0 < Real.log b := lt_of_lt_of_le hlog2 hlogb
  refine ⟨?_, ?_⟩
  · norm_num [Real.logb]
    exact div_pos hlog2 hlogb_pos
  · norm_num [Real.logb]
    exact (div_le_one hlogb_pos).mpr hlogb

/-- In particular, `⌈ln 2⌉ = 1`. -/
lemma ceil_log_two : ⌈Real.log (2 : ℝ)⌉₊ = 1 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  refine ⟨?_, ?_⟩
  · norm_num
    exact Real.log_pos (by norm_num)
  · norm_num
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (le_of_lt h2e)
      _ = 1 := Real.log_exp 1

/-! ## 3. Two-Variable Exponent Helpers -/

/-- Multi-index `(a, b) : Fin 2 →₀ ℕ` representing the monomial `x_0^a x_1^b`. -/
def e2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] lemma e2_zero (a b : ℕ) : e2 a b 0 = a := by simp [e2]
@[simp] lemma e2_one (a b : ℕ) : e2 a b 1 = b := by simp [e2]

lemma fin2_finsupp_eq (m : Fin 2 →₀ ℕ) : m = e2 (m 0) (m 1) := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

@[simp] lemma e2_eq_iff (a b c d : ℕ) : e2 a b = e2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h,
           by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma e2_add (a b c d : ℕ) : e2 a b + e2 c d = e2 (a + c) (b + d) := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

lemma e2_sum (a b : ℕ) : (e2 a b).sum (fun _ e => e) = a + b := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  simp

lemma e2_mem_basis_twelve {a b : ℕ} (h : a + b < 12) :
    e2 a b ∈ monomialBasisExponents 2 12 := by
  rw [mem_monomialBasisExponents, e2_sum]
  exact h

lemma coeff_mul_monomial_e2 {R : Type*} [CommSemiring R]
    (g : MvPolynomial (Fin 2) R) (γ₁ γ₂ α₁ α₂ : ℕ) :
    (g * MvPolynomial.monomial (e2 γ₁ γ₂) 1).coeff (e2 α₁ α₂) =
      if γ₁ ≤ α₁ ∧ γ₂ ≤ α₂ then g.coeff (e2 (α₁ - γ₁) (α₂ - γ₂)) else 0 := by
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have heq : e2 α₁ α₂ = e2 (α₁ - γ₁) (α₂ - γ₂) + e2 γ₁ γ₂ := by
      rw [e2_add, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    rw [heq, MvPolynomial.coeff_mul_monomial, mul_one]
  · rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hxeq
    · exfalso
      apply h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hx
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
      rw [hxeq] at h0 h1
      simp at h0 h1
      omega
    · simp

lemma coeff_e2_eq_zero_of_gt {R : Type*} [CommSemiring R]
    {g : MvPolynomial (Fin 2) R} {D a b : ℕ}
    (hdeg : g.totalDegree ≤ D) (hab : D < a + b) :
    g.coeff (e2 a b) = 0 := by
  by_contra hne
  have hmem : e2 a b ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (e2 a b).sum (fun _ e => e) ≤ g.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  rw [e2_sum] at hle
  omega

/-! ## 4. Explicit Counterexample over `F_7[x_1, x_2]` -/

/-- The explicit counterexample in `F_7[x_1, x_2]`:
`f(x_1, x_2) = (x_1^7 - x_1)(1 + x_1 + x_2^2) + (x_2^7 - x_2) x_1^4`
`= x_1^7 - x_1 + x_1^8 - x_1^2 + x_1^7 x_2^2 - x_1 x_2^2 + x_1^4 x_2^7 - x_1^4 x_2`. -/
def fCounterexample : MvPolynomial (Fin 2) (ZMod 7) :=
  MvPolynomial.monomial (e2 7 0) 1 - MvPolynomial.monomial (e2 1 0) 1 +
  MvPolynomial.monomial (e2 8 0) 1 - MvPolynomial.monomial (e2 2 0) 1 +
  MvPolynomial.monomial (e2 7 2) 1 - MvPolynomial.monomial (e2 1 2) 1 +
  MvPolynomial.monomial (e2 4 7) 1 - MvPolynomial.monomial (e2 4 1) 1

lemma coeff_fCounterexample_e2 (a b : ℕ) :
    fCounterexample.coeff (e2 a b) =
      (if a = 7 ∧ b = 0 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0) +
      (if a = 8 ∧ b = 0 then 1 else 0) - (if a = 2 ∧ b = 0 then 1 else 0) +
      (if a = 7 ∧ b = 2 then 1 else 0) - (if a = 1 ∧ b = 2 then 1 else 0) +
      (if a = 4 ∧ b = 7 then 1 else 0) - (if a = 4 ∧ b = 1 then 1 else 0) := by
  unfold fCounterexample
  simp only [coeff_add_apply, coeff_sub_apply, MvPolynomial.coeff_monomial, e2_eq_iff]

/-- Factorization of `fCounterexample` into grid generators `x_1^7 - x_1` and `x_2^7 - x_2`. -/
lemma fCounterexample_factored :
    fCounterexample =
      (MvPolynomial.X 0 ^ 7 - MvPolynomial.X 0) *
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) +
      (MvPolynomial.X 1 ^ 7 - MvPolynomial.X 1) * MvPolynomial.X 0 ^ 4 := by
  have hX0 : ∀ k : ℕ, (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 7)) ^ k =
      MvPolynomial.monomial (e2 k 0) 1 := by
    intro k
    rw [MvPolynomial.X_pow_eq_monomial]
    have hs : Finsupp.single (0 : Fin 2) k = e2 k 0 := by
      apply Finsupp.ext
      intro i
      fin_cases i <;> simp [e2]
    rw [hs]
  have hX1 : ∀ k : ℕ, (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 7)) ^ k =
      MvPolynomial.monomial (e2 0 k) 1 := by
    intro k
    rw [MvPolynomial.X_pow_eq_monomial]
    have hs : Finsupp.single (1 : Fin 2) k = e2 0 k := by
      apply Finsupp.ext
      intro i
      fin_cases i <;> simp [e2]
    rw [hs]
  have h1 : (1 : MvPolynomial (Fin 2) (ZMod 7)) = MvPolynomial.monomial (e2 0 0) 1 := by
    change MvPolynomial.monomial 0 1 = MvPolynomial.monomial (e2 0 0) 1
    have hs : (0 : Fin 2 →₀ ℕ) = e2 0 0 := by
      apply Finsupp.ext
      intro i
      fin_cases i <;> simp [e2]
    rw [hs]
  have h01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 7)) =
      MvPolynomial.monomial (e2 1 0) 1 := by simpa using hX0 1
  have h11 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 7)) =
      MvPolynomial.monomial (e2 0 1) 1 := by simpa using hX1 1
  calc fCounterexample
      = (MvPolynomial.monomial (e2 7 0) 1 - MvPolynomial.monomial (e2 1 0) 1) *
          (MvPolynomial.monomial (e2 0 0) 1 + MvPolynomial.monomial (e2 1 0) 1 +
            MvPolynomial.monomial (e2 0 2) 1) +
        (MvPolynomial.monomial (e2 0 7) 1 - MvPolynomial.monomial (e2 0 1) 1) *
          MvPolynomial.monomial (e2 4 0) 1 := by
          simp only [fCounterexample, sub_mul, mul_add, MvPolynomial.monomial_mul_monomial,
            e2_add, one_mul]
          ring
    _ = (MvPolynomial.X 0 ^ 7 - MvPolynomial.X 0) *
          (1 + MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) +
        (MvPolynomial.X 1 ^ 7 - MvPolynomial.X 1) * MvPolynomial.X 0 ^ 4 := by
          rw [hX0 7, hX0 4, hX1 7, hX1 2, h01, h11, h1]

/-- Fermat's Little Theorem in `ZMod 7`: `c^7 = c` for every `c : ZMod 7`. -/
lemma zmod7_pow_seven (c : ZMod 7) : c ^ 7 = c := by
  fin_cases c <;> rfl

/-- `fCounterexample` vanishes on the entire grid `[0, 6]^2`. -/
lemma fCounterexample_vanishesOnGrid : VanishesOnGrid 7 2 fCounterexample := by
  intro a _
  rw [fCounterexample_factored]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, MvPolynomial.eval_X, zmod7_pow_seven,
    sub_self, zero_mul, add_zero]

/-- `fCounterexample` has total degree `< (7 - 1) * 2 = 12` (specifically `11`). -/
lemma fCounterexample_totalDegree_lt : fCounterexample.totalDegree < (7 - 1) * 2 := by
  have hle : fCounterexample.totalDegree ≤ 11 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    have hne : fCounterexample.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [fin2_finsupp_eq m] at hne ⊢
    rw [e2_sum]
    by_contra hgt
    apply hne
    rw [coeff_fCounterexample_e2]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try omega
    norm_num
  omega

/-! ## 5. Unit-Triangular Elimination Proof that `Ann(f)` Has No Nonzero Degree `≤ 7` Element -/

lemma pairing_monomial_e2 (u : MvPolynomial (Fin 2) (ZMod 7)) {a b : ℕ} (hab : a + b < 12) :
    monomialBasisPairing 7 2 u (MvPolynomial.monomial (e2 a b) 1) = u.coeff (e2 a b) := by
  unfold monomialBasisPairing
  have hnorm : (7 - 1) * 2 = 12 := by norm_num
  rw [hnorm]
  rw [Finset.sum_eq_single (e2 a b)]
  · simp [MvPolynomial.coeff_monomial]
  · intro α _ hne
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hnotmem
    exact False.elim (hnotmem (e2_mem_basis_twelve hab))

lemma pairing_v_add (u v₁ v₂ : MvPolynomial (Fin 2) (ZMod 7)) :
    monomialBasisPairing 7 2 u (v₁ + v₂) =
      monomialBasisPairing 7 2 u v₁ + monomialBasisPairing 7 2 u v₂ := by
  simp only [monomialBasisPairing, coeff_add_apply, mul_add, Finset.sum_add_distrib]

lemma pairing_v_sub (u v₁ v₂ : MvPolynomial (Fin 2) (ZMod 7)) :
    monomialBasisPairing 7 2 u (v₁ - v₂) =
      monomialBasisPairing 7 2 u v₁ - monomialBasisPairing 7 2 u v₂ := by
  simp only [monomialBasisPairing, coeff_sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma pairing_fCounterexample (u : MvPolynomial (Fin 2) (ZMod 7)) :
    monomialBasisPairing 7 2 u fCounterexample =
      u.coeff (e2 7 0) - u.coeff (e2 1 0) +
      u.coeff (e2 8 0) - u.coeff (e2 2 0) +
      u.coeff (e2 7 2) - u.coeff (e2 1 2) +
      u.coeff (e2 4 7) - u.coeff (e2 4 1) := by
  dsimp [fCounterexample]
  simp only [pairing_v_add, pairing_v_sub,
    pairing_monomial_e2 u (by omega : 7 + 0 < 12),
    pairing_monomial_e2 u (by omega : 1 + 0 < 12),
    pairing_monomial_e2 u (by omega : 8 + 0 < 12),
    pairing_monomial_e2 u (by omega : 2 + 0 < 12),
    pairing_monomial_e2 u (by omega : 7 + 2 < 12),
    pairing_monomial_e2 u (by omega : 1 + 2 < 12),
    pairing_monomial_e2 u (by omega : 4 + 7 < 12),
    pairing_monomial_e2 u (by omega : 4 + 1 < 12)]

/-- Key core lemma: any polynomial `g ∈ Ann(fCounterexample)` of total degree `≤ 7` is identically
zero. The 36 monomial coefficients of total degree `≤ 7` are eliminated one by one via 36 explicit
shifts `h = x_1^{γ_1} x_2^{γ_2}` forming a unit-triangular system with diagonal entries `±1`. -/
theorem eq_zero_of_mem_annihilatingIdeal_fCounterexample
    {g : MvPolynomial (Fin 2) (ZMod 7)}
    (hg : g ∈ annihilatingIdeal 7 2 fCounterexample)
    (hdeg : g.totalDegree ≤ 7) : g = 0 := by
  have h_eq : ∀ γ₁ γ₂ : ℕ,
      (if γ₁ ≤ 7 ∧ γ₂ ≤ 0 then g.coeff (e2 (7 - γ₁) (0 - γ₂)) else 0) -
      (if γ₁ ≤ 1 ∧ γ₂ ≤ 0 then g.coeff (e2 (1 - γ₁) (0 - γ₂)) else 0) +
      (if γ₁ ≤ 8 ∧ γ₂ ≤ 0 then g.coeff (e2 (8 - γ₁) (0 - γ₂)) else 0) -
      (if γ₁ ≤ 2 ∧ γ₂ ≤ 0 then g.coeff (e2 (2 - γ₁) (0 - γ₂)) else 0) +
      (if γ₁ ≤ 7 ∧ γ₂ ≤ 2 then g.coeff (e2 (7 - γ₁) (2 - γ₂)) else 0) -
      (if γ₁ ≤ 1 ∧ γ₂ ≤ 2 then g.coeff (e2 (1 - γ₁) (2 - γ₂)) else 0) +
      (if γ₁ ≤ 4 ∧ γ₂ ≤ 7 then g.coeff (e2 (4 - γ₁) (7 - γ₂)) else 0) -
      (if γ₁ ≤ 4 ∧ γ₂ ≤ 1 then g.coeff (e2 (4 - γ₁) (1 - γ₂)) else 0) = 0 := by
    intro γ₁ γ₂
    have hmem := hg (MvPolynomial.monomial (e2 γ₁ γ₂) 1)
    rw [pairing_fCounterexample] at hmem
    simpa only [coeff_mul_monomial_e2] using hmem
  have hgt : ∀ {a b : ℕ}, 7 < a + b → g.coeff (e2 a b) = 0 :=
    fun hab => coeff_e2_eq_zero_of_gt hdeg hab
  have hc_3_4 : g.coeff (e2 3 4) = 0 := by simpa [hgt] using h_eq 1 3
  have hc_4_3 : g.coeff (e2 4 3) = 0 := by simpa [hgt] using h_eq 0 4
  have hc_2_4 : g.coeff (e2 2 4) = 0 := by simpa [hgt] using h_eq 2 3
  have hc_3_3 : g.coeff (e2 3 3) = 0 := by simpa [hgt] using h_eq 1 4
  have hc_4_2 : g.coeff (e2 4 2) = 0 := by simpa [hgt] using h_eq 0 5
  have hc_2_1 : g.coeff (e2 2 1) = 0 := by simpa [hgt] using h_eq 5 1
  have hc_1_4 : g.coeff (e2 1 4) = 0 := by simpa [hgt] using h_eq 3 3
  have hc_2_3 : g.coeff (e2 2 3) = 0 := by simpa [hgt] using h_eq 2 4
  have hc_3_2 : g.coeff (e2 3 2) = 0 := by simpa [hgt] using h_eq 1 5
  have hc_4_1 : g.coeff (e2 4 1) = 0 := by simpa [hgt] using h_eq 0 6
  have hc_1_1 : g.coeff (e2 1 1) = 0 := by simpa [hgt] using h_eq 6 1
  have hc_4_0 : g.coeff (e2 4 0) = 0 := by simpa [hgt, hc_1_1] using h_eq 0 1
  have hc_5_0 : g.coeff (e2 5 0) = 0 := by simpa [hgt, hc_1_1, hc_4_0, hc_4_2] using h_eq 3 0
  have hc_2_5 : g.coeff (e2 2 5) = 0 := by simpa [hgt, hc_5_0] using h_eq 2 2
  have hc_1_5 : g.coeff (e2 1 5) = 0 := by simpa [hgt, hc_4_0] using h_eq 3 2
  have hc_2_0 : g.coeff (e2 2 0) = 0 := by simpa [hgt] using h_eq 5 2
  have hc_5_1 : g.coeff (e2 5 1) = 0 := by simpa [hgt, hc_2_0] using h_eq 2 1
  have hc_0_4 : g.coeff (e2 0 4) = 0 := by simpa [hgt] using h_eq 4 3
  have hc_1_3 : g.coeff (e2 1 3) = 0 := by simpa [hgt] using h_eq 3 4
  have hc_2_2 : g.coeff (e2 2 2) = 0 := by simpa [hgt] using h_eq 2 5
  have hc_3_0 : g.coeff (e2 3 0) = 0 := by simpa [hgt, hc_2_0, hc_2_2] using h_eq 5 0
  have hc_0_5 : g.coeff (e2 0 5) = 0 := by simpa [hgt, hc_3_0] using h_eq 4 2
  have hc_3_1 : g.coeff (e2 3 1) = 0 := by simpa [hgt] using h_eq 1 6
  have hc_0_0 : g.coeff (e2 0 0) = 0 := by simpa [hgt] using h_eq 8 0
  have hc_6_0 : g.coeff (e2 6 0) = 0 := by simpa [hgt, hc_0_0] using h_eq 1 2
  have hc_5_2 : g.coeff (e2 5 2) = 0 := by
    simpa [hgt, hc_0_0, hc_2_1, hc_5_0, hc_6_0] using h_eq 2 0
  have hc_0_6 : g.coeff (e2 0 6) = 0 := by simpa [hgt, hc_0_0, hc_3_1] using h_eq 4 1
  have hc_0_1 : g.coeff (e2 0 1) = 0 := by simpa [hgt] using h_eq 7 1
  have hc_6_1 : g.coeff (e2 6 1) = 0 := by simpa [hgt, hc_0_1, hc_3_0] using h_eq 1 1
  have hc_0_7 : g.coeff (e2 0 7) = 0 := by
    simpa [hgt, hc_0_1, hc_3_0, hc_4_0, hc_3_2] using h_eq 4 0
  have hc_1_0 : g.coeff (e2 1 0) = 0 := by simpa [hgt] using h_eq 6 2
  have hc_7_0 : g.coeff (e2 7 0) = 0 := by simpa [hgt, hc_1_0] using h_eq 0 2
  have hc_1_2 : g.coeff (e2 1 2) = 0 := by
    simpa [hgt, hc_1_0, hc_2_0, hc_4_1, hc_7_0] using h_eq 0 0
  have hc_0_2 : g.coeff (e2 0 2) = 0 := by
    simpa [hgt, hc_0_0, hc_1_0, hc_3_1, hc_6_0, hc_7_0] using h_eq 1 0
  have hc_1_6 : g.coeff (e2 1 6) = 0 := by simpa [hgt, hc_1_0, hc_4_1] using h_eq 3 1
  have hc_0_3 : g.coeff (e2 0 3) = 0 := by simpa [hgt] using h_eq 4 4
  ext m
  rw [coeff_zero_apply, fin2_finsupp_eq m]
  by_cases hsum : 7 < m 0 + m 1
  · exact hgt hsum
  · have hm0 : m 0 ≤ 7 := by omega
    have hm1 : m 1 ≤ 7 := by omega
    clear hg hdeg h_eq hgt
    interval_cases m 0 <;> interval_cases m 1 <;> simp_all

/-! ## 6. Main Theorem and Logarithm/Interpretation Robustness Theorems -/

/-- The upper-bound clause `PrimeSaturationBound` of Conjecture 00000000166 is false. -/
theorem not_primeSaturationBound : ¬ PrimeSaturationBound := by
  intro hBound
  have hp : Nat.Prime 7 := by decide
  have hn : 1 ≤ 2 := by decide
  obtain ⟨g, hg_mem, hg_ne, hg_deg⟩ :=
    hBound 7 2 hp hn fCounterexample fCounterexample_vanishesOnGrid fCounterexample_totalDegree_lt
  rw [Nat.cast_ofNat, ceil_log_two, pow_one] at hg_deg
  exact hg_ne (eq_zero_of_mem_annihilatingIdeal_fCounterexample hg_mem hg_deg)

/-- **Main Theorem (`TLMC.P00000000166.main`)**: Disproof of Conjecture 00000000166. -/
theorem main : ¬ Conjecture :=
  fun h => not_primeSaturationBound h.1

/-! ### Robustness across all logarithm bases `b ≥ 2` and integer ceiling logs -/

/-- Upper-bound statement parameterized by an arbitrary real logarithm base `b`. -/
def PrimeSaturationBoundLogb (b : ℝ) : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
    ∀ f : MvPolynomial (Fin n) (ZMod p),
      VanishesOnGrid p n f →
      f.totalDegree < (p - 1) * n →
      ∃ g ∈ annihilatingIdeal p n f, g ≠ 0 ∧ g.totalDegree ≤ p ^ ⌈Real.logb b (n : ℝ)⌉₊

/-- Disproof for **every** real logarithm base `b ≥ 2` (including `b = 2`, `b = e`, `b = p`,
and `b = 10`). -/
theorem not_primeSaturationBoundLogb (b : ℝ) (hb : 2 ≤ b) :
    ¬ PrimeSaturationBoundLogb b := by
  intro hBound
  obtain ⟨g, hg_mem, hg_ne, hg_deg⟩ :=
    hBound 7 2 (by decide) (by decide)
      fCounterexample fCounterexample_vanishesOnGrid fCounterexample_totalDegree_lt
  rw [Nat.cast_ofNat, ceil_logb_two b hb, pow_one] at hg_deg
  exact hg_ne (eq_zero_of_mem_annihilatingIdeal_fCounterexample hg_mem hg_deg)

/-- Disproof using exact integer base-`p` ceiling logarithm `Nat.clog p n = ⌈log_p n⌉`. -/
theorem not_primeSaturationBound_clog_p :
    ¬ (∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      ∀ f : MvPolynomial (Fin n) (ZMod p),
        VanishesOnGrid p n f →
        f.totalDegree < (p - 1) * n →
        ∃ g ∈ annihilatingIdeal p n f, g ≠ 0 ∧ g.totalDegree ≤ p ^ Nat.clog p n) := by
  intro hBound
  obtain ⟨g, hg_mem, hg_ne, hg_deg⟩ :=
    hBound 7 2 (by decide) (by decide)
      fCounterexample fCounterexample_vanishesOnGrid fCounterexample_totalDegree_lt
  have hclog : Nat.clog 7 2 = 1 := by decide
  rw [hclog, pow_one] at hg_deg
  exact hg_ne (eq_zero_of_mem_annihilatingIdeal_fCounterexample hg_mem hg_deg)

/-! ### Robustness under the alternative truncated-multiplication ideal `(m^{(p-1)n} : f)` -/

/-- Alternative interpretation: module annihilator of `f` in the truncated polynomial ring
`F_p[x_1, …, x_n] / m^{(p-1)n}`, whose basis is the monomial basis of degrees `< (p - 1)n`. -/
def truncatedAnnihilatingIdeal (p n : ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    Ideal (MvPolynomial (Fin n) (ZMod p)) where
  carrier := { g | ∀ α ∈ monomialBasisExponents n ((p - 1) * n), (g * f).coeff α = 0 }
  zero_mem' := by
    intro α _
    change (0 * f).coeff α = 0
    rw [zero_mul]
    rfl
  add_mem' := by
    intro a b ha hb α hα
    rw [add_mul, coeff_add_apply, ha α hα, hb α hα, add_zero]
  smul_mem' := by
    intro c g hg α hα
    show ((c * g) * f).coeff α = 0
    rw [mul_assoc, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hdeg_α : (α.sum fun _ e => e) < (p - 1) * n := mem_monomialBasisExponents.mp hα
    have hdeg_x2 : (x.2.sum fun _ e => e) < (p - 1) * n := by
      have hle : (x.2.sum fun _ e => e) ≤ (α.sum fun _ e => e) := by
        rw [← hx, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        omega
      exact lt_of_le_of_lt hle hdeg_α
    rw [hg x.2 (mem_monomialBasisExponents.mpr hdeg_x2), mul_zero]

/-- The same counterexample `fCounterexample` over `F_7[x_1, x_2]` has no nonzero element of
total degree `≤ 10` (in particular, none of total degree `≤ 7`) in `truncatedAnnihilatingIdeal`. -/
theorem eq_zero_of_mem_truncatedAnnihilatingIdeal_fCounterexample
    {g : MvPolynomial (Fin 2) (ZMod 7)}
    (hg : g ∈ truncatedAnnihilatingIdeal 7 2 fCounterexample)
    (hdeg : g.totalDegree ≤ 10) : g = 0 := by
  have hf_low : ∀ v : Fin 2 →₀ ℕ, (v.sum fun _ e => e) ≤ 1 →
      fCounterexample.coeff v = if v = e2 1 0 then -1 else 0 := by
    intro v hv
    rw [fin2_finsupp_eq v] at hv ⊢
    rw [e2_sum] at hv
    have hv0 : v 0 ≤ 1 := by omega
    have hv1 : v 1 ≤ 1 := by omega
    rw [coeff_fCounterexample_e2]
    simp only [e2_eq_iff]
    interval_cases v 0 <;> interval_cases v 1 <;> simp at hv ⊢
  have hall : ∀ k : ℕ, k ≤ 10 → ∀ a b : ℕ, a + b = k → g.coeff (e2 a b) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk a b hab
      have hmem : e2 (a + 1) b ∈ monomialBasisExponents 2 ((7 - 1) * 2) := by
        rw [mem_monomialBasisExponents, e2_sum]
        omega
      have hzero := hg (e2 (a + 1) b) hmem
      rw [MvPolynomial.coeff_mul] at hzero
      have hsingle : ∑ x ∈ Finset.antidiagonal (e2 (a + 1) b),
          g.coeff x.1 * fCounterexample.coeff x.2 =
          g.coeff (e2 a b) * fCounterexample.coeff (e2 1 0) := by
        apply Finset.sum_eq_single (e2 a b, e2 1 0)
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have hsum_eq : (x.1.sum fun _ e => e) + (x.2.sum fun _ e => e) = k + 1 := by
            have := congrArg (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hx
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), e2_sum] at this
            omega
          by_cases hx2 : (x.2.sum fun _ e => e) ≤ 1
          · rw [hf_low x.2 hx2]
            split_ifs with hv
            · exfalso
              apply hne
              apply Prod.ext
              · apply Finsupp.ext
                intro i
                have hi := congrArg (fun s : Fin 2 →₀ ℕ => s i) hx
                rw [hv] at hi
                fin_cases i <;> simp at hi ⊢ <;> omega
              · exact hv
            · simp
          · have hx1_lt : (x.1.sum fun _ e => e) < k := by omega
            have hx1_eq := fin2_finsupp_eq x.1
            have hx1_sum : x.1 0 + x.1 1 = (x.1.sum fun _ e => e) := by
              conv_rhs => rw [hx1_eq, e2_sum]
            rw [hx1_eq, ih (x.1 0 + x.1 1) (by omega) (by omega) (x.1 0) (x.1 1) rfl, zero_mul]
        · intro hnotmem
          exfalso
          apply hnotmem
          rw [Finset.mem_antidiagonal, e2_add]
          simp
      rw [hsingle, hf_low (e2 1 0) (by rw [e2_sum])] at hzero
      simpa using hzero
  ext m
  rw [coeff_zero_apply, fin2_finsupp_eq m]
  by_cases hsum : 10 < m 0 + m 1
  · exact coeff_e2_eq_zero_of_gt hdeg hsum
  · exact hall (m 0 + m 1) (by omega) (m 0) (m 1) rfl

/-- Disproof of the upper-bound clause under the truncated-multiplication annihilating ideal
`(m^{(p-1)n} : f)` for every logarithm base `b ≥ 2`. -/
theorem not_truncatedPrimeSaturationBound (b : ℝ) (hb : 2 ≤ b) :
    ¬ (∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      ∀ f : MvPolynomial (Fin n) (ZMod p),
        VanishesOnGrid p n f →
        f.totalDegree < (p - 1) * n →
        ∃ g ∈ truncatedAnnihilatingIdeal p n f,
          g ≠ 0 ∧ g.totalDegree ≤ p ^ ⌈Real.logb b (n : ℝ)⌉₊) := by
  intro hBound
  obtain ⟨g, hg_mem, hg_ne, hg_deg⟩ :=
    hBound 7 2 (by decide) (by decide)
      fCounterexample fCounterexample_vanishesOnGrid fCounterexample_totalDegree_lt
  rw [Nat.cast_ofNat, ceil_logb_two b hb, pow_one] at hg_deg
  exact hg_ne (eq_zero_of_mem_truncatedAnnihilatingIdeal_fCounterexample hg_mem (by omega))

end TLMC.P00000000166

end
