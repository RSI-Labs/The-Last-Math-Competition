/-
The Ellenberg–Gijswijt bound: a cap set `A ⊆ F₃ⁿ` has at most `3 · m_d` elements, where
`m_d` is the number of monomials `x^α` (`α ∈ {0,1,2}ⁿ`) of total degree at most `d`.

The argument is the slice-rank / polynomial method:
* the function `T(x,y,z) = [x + y + z = 0]` on `F₃ⁿ` is a polynomial of total degree `2n`;
* its monomials `x^α y^β z^γ` satisfy `|α| + |β| + |γ| ≤ 2n`, so at least one of
  `|α|, |β|, |γ|` is at most `d = ⌊2n/3⌋`;
* for `φ : A → F₃` annihilating the monomials of degree `≤ d`, the matrix
  `M^φ_{a,b} = ∑_{c ∈ A} T(a,b,c) φ(c) = diag(φ)` has rank at most `2 m_d`;
* the annihilator has dimension at least `|A| - m_d`, and contains a vector whose support
  has at least that size.
-/
import Mathlib
import TLMC.P00000000029.Cap

namespace TLMC.P00000000029

open scoped BigOperators

noncomputable section

section EG

variable (n : ℕ)

/-- The monomial `x ↦ ∏ x_i ^ α_i` on `F₃ⁿ`, indexed by `α : Fin n → Fin 3`. -/
def mon (α : Fin n → Fin 3) (x : G n) : ZMod 3 := ∏ i, (x i) ^ (α i : ℕ)

/-- The total degree of the monomial index `α`. -/
def deg (α : Fin n → Fin 3) : ℕ := ∑ i, (α i : ℕ)

/-- The monomial indices of total degree at most `d`. -/
def Mons (d : ℕ) : Finset (Fin n → Fin 3) := Finset.univ.filter fun α => deg n α ≤ d

/-- Membership in `Mons n d` is a degree bound. -/
lemma mem_Mons {d : ℕ} {α : Fin n → Fin 3} : α ∈ Mons n d ↔ deg n α ≤ d := by
  simp [Mons]

/-- `tensor x y z` is the polynomial `∏ (1 - (x_i + y_i + z_i)²)`, which equals `1` when
`x + y + z = 0` and `0` otherwise. -/
def tensor (x y z : G n) : ZMod 3 := ∏ i, (1 - (x i + y i + z i) ^ 2)

/-- Coefficients of the seven monomials of `1 - (x + y + z)² = 1 - x² - y² - z² + xy + yz + zx`
(over `F₃`), in the order `1, x², y², z², xy, yz, zx`. -/
def cf : Fin 7 → ZMod 3 := fun j => if j = 0 then 1 else if 1 ≤ j ∧ j ≤ 3 then -1 else 1

/-- Exponents of `x` in the monomials `1, x², y², z², xy, yz, zx`. -/
def exX : Fin 7 → Fin 3 := fun j => if j = 1 then 2 else if j = 4 ∨ j = 6 then 1 else 0

/-- Exponents of `y` in the monomials `1, x², y², z², xy, yz, zx`. -/
def exY : Fin 7 → Fin 3 := fun j => if j = 2 then 2 else if j = 4 ∨ j = 5 then 1 else 0

/-- Exponents of `z` in the monomials `1, x², y², z², xy, yz, zx`. -/
def exZ : Fin 7 → Fin 3 := fun j => if j = 3 then 2 else if j = 5 ∨ j = 6 then 1 else 0

/-- Each of the seven monomials has total degree at most `2`. -/
lemma exp_sum_le_two : ∀ j : Fin 7, (exX j : ℕ) + (exY j : ℕ) + (exZ j : ℕ) ≤ 2 := by
  decide

/-- One coordinate of the tensor, expanded into monomials. -/
lemma one_sub_sq (x y z : ZMod 3) :
    1 - (x + y + z) ^ 2 =
      ∑ j : Fin 7, cf j * x ^ (exX j : ℕ) * y ^ (exY j : ℕ) * z ^ (exZ j : ℕ) := by
  rw [Fin.sum_univ_seven]
  simp [cf, exX, exY, exZ]
  have h2 : (2 : ZMod 3) = -1 := by decide
  have expand : (x + y + z) ^ 2 =
      x ^ 2 + y ^ 2 + z ^ 2 + (2 : ZMod 3) * (x * y) + (2 : ZMod 3) * (x * z) +
        (2 : ZMod 3) * (y * z) := by ring
  rw [expand, h2]
  ring

/-- A nonzero element of `F₃` has square `1`. -/
lemma sq_eq_one {a : ZMod 3} (h : a ≠ 0) : a ^ 2 = 1 := by
  have h3 : a ^ 3 = a := ZMod.pow_card a
  rw [pow_succ] at h3
  exact mul_right_cancel₀ h (h3.trans (one_mul a).symm)

/-- The tensor is the indicator function of `x + y + z = 0`. -/
lemma tensor_eq (x y z : G n) : tensor n x y z = if x + y + z = 0 then 1 else 0 := by
  by_cases h : x + y + z = 0
  · simp only [tensor, h, ite_true]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi := congrFun h i
    simp only [Pi.zero_apply, Pi.add_apply] at hi
    rw [hi, zero_pow two_ne_zero, sub_zero]
  · simp only [tensor, h, ite_false]
    have hex : ∃ i, x i + y i + z i ≠ 0 := by
      by_contra hall
      apply h
      funext i
      simp only [Pi.zero_apply, Pi.add_apply]
      by_contra hi
      exact hall ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [sq_eq_one hi, sub_self])

/-- For a multi-index `s ∈ (Fin 7)ⁿ` choosing one monomial per coordinate, the coefficient
and the exponent vectors of the resulting monomial in `(x, y, z)`. -/
def coef (s : Fin n → Fin 7) : ZMod 3 := ∏ i, cf (s i)

/-- The `x`-exponent of the monomial selected by `s`. -/
def Xexp (s : Fin n → Fin 7) : Fin n → Fin 3 := fun i => exX (s i)

/-- The `y`-exponent of the monomial selected by `s`. -/
def Yexp (s : Fin n → Fin 7) : Fin n → Fin 3 := fun i => exY (s i)

/-- The `z`-exponent of the monomial selected by `s`. -/
def Zexp (s : Fin n → Fin 7) : Fin n → Fin 3 := fun i => exZ (s i)

/-- Expansion of the tensor into monomials. -/
lemma tensor_expand (x y z : G n) :
    tensor n x y z =
      ∑ s : Fin n → Fin 7,
        coef n s * mon n (Xexp n s) x * mon n (Yexp n s) y * mon n (Zexp n s) z := by
  simp only [tensor, one_sub_sq]
  rw [Fintype.prod_sum (fun (i : Fin n) (j : Fin 7) =>
    cf j * x i ^ (exX j : ℕ) * y i ^ (exY j : ℕ) * z i ^ (exZ j : ℕ))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [coef, Xexp, Yexp, Zexp, mon, Finset.prod_mul_distrib]

/-- Every monomial of the tensor has total degree at most `2n`. -/
lemma deg_sum_le (s : Fin n → Fin 7) :
    deg n (Xexp n s) + deg n (Yexp n s) + deg n (Zexp n s) ≤ 2 * n := by
  simp only [deg, Xexp, Yexp, Zexp, ← Finset.sum_add_distrib]
  calc
    ∑ i : Fin n, ((exX (s i) : ℕ) + (exY (s i) : ℕ) + (exZ (s i) : ℕ)) ≤
        ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => exp_sum_le_two (s i)
    _ = 2 * n := by simp [mul_comm]

section Rank

/-- The rank of a sum of matrices is at most the sum of the ranks. -/
lemma rank_sum_le {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Field K]
    (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : Submodule.span K (Set.range (A + B).col) ≤
      Submodule.span K (Set.range A.col) ⊔ Submodule.span K (Set.range B.col) := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := Set.mem_range.mp hx
    have hA : A.col j ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span (Set.mem_range_self j)
    have hB : B.col j ∈ Submodule.span K (Set.range B.col) := Submodule.subset_span (Set.mem_range_self j)
    show (A + B).col j ∈ _
    rw [Matrix.col_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hA) (Submodule.mem_sup_right hB)
  calc
    (A + B).rank = Module.finrank K ↥(Submodule.span K (Set.range (A + B).col)) :=
      (Matrix.finrank_span_range_col _).symm
    _ ≤ Module.finrank K ↥(Submodule.span K (Set.range A.col) ⊔ Submodule.span K (Set.range B.col)) :=
      Submodule.finrank_mono h
    _ ≤ Module.finrank K ↥(Submodule.span K (Set.range A.col)) +
        Module.finrank K ↥(Submodule.span K (Set.range B.col)) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    _ = A.rank + B.rank := by
        rw [Matrix.finrank_span_range_col A, Matrix.finrank_span_range_col B]

/-- The size of a subtype `{a // ψ a ≠ 0}`, as a `Finset` cardinality. -/
lemma card_subtype_ne {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] (ψ : ι → K) :
    Fintype.card {a : ι // ψ a ≠ 0} = (Finset.univ.filter fun a => ψ a ≠ 0).card := by
  classical
  rw [Fintype.card_subtype]

/-- A subspace of `ι → K` (over a finite field) contains a vector whose support has at least
`finrank U` elements. -/
lemma exists_large_support {K ι : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype ι]
    (U : Submodule K (ι → K)) :
    ∃ φ ∈ U, Module.finrank K U ≤ (Finset.univ.filter fun a => φ a ≠ 0).card := by
  classical
  have : Fintype ↥U := Fintype.ofFinite ↥U
  -- pick `φ` maximizing the support size
  obtain ⟨φ, hφU, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ↥U)
    (fun ψ : ↥U => (Finset.univ.filter fun a : ι => (ψ : ι → K) a ≠ 0).card) Finset.univ_nonempty
  have hmax' : ∀ ψ : ι → K, ψ ∈ U →
      (Finset.univ.filter fun a => ψ a ≠ 0).card ≤
        (Finset.univ.filter fun a => (φ : ι → K) a ≠ 0).card := fun ψ hψ =>
    hmax ⟨ψ, hψ⟩ (Finset.mem_univ _)
  refine ⟨(φ : ι → K), φ.2, ?_⟩
  by_contra hlt
  -- membership in the support of `φ`
  have hmem : ∀ a : ι, ((φ : ι → K) a ≠ 0) →
      a ∈ Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0 := fun a ha => by simp [ha]
  -- restriction of `U` to the support of `φ`
  let R : ↥U →ₗ[K] ((Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0) → K) :=
    LinearMap.pi fun s => (LinearMap.proj (s : ι)).comp U.subtype
  have hRle : Module.finrank K (LinearMap.range R) ≤
      (Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0).card := by
    have h1 := Submodule.finrank_le (LinearMap.range R)
    rw [Module.finrank_fintype_fun_eq_card K, Fintype.card_coe] at h1
    exact h1
  have hRsum := LinearMap.finrank_range_add_finrank_ker (K := K) R
  have hkerpos : 0 < Module.finrank K (LinearMap.ker R) := by
    omega
  have hkerne : LinearMap.ker R ≠ ⊥ := by
    intro h
    rw [h] at hkerpos
    simp at hkerpos
  obtain ⟨⟨ψ, hψU⟩, hψker, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerne
  have hψ0' : ψ ≠ 0 := by simpa using hψ0
  have hψval : ∀ s : (Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0), ψ s = 0 := by
    intro s
    have h0 : R ⟨ψ, hψU⟩ = 0 := LinearMap.mem_ker.mp hψker
    have := congrFun h0 s
    simpa [R, LinearMap.pi_apply] using this
  -- `φ + ψ` has strictly larger support than `φ`
  obtain ⟨a0, ha0⟩ := Function.ne_iff.mp hψ0'
  simp only [Pi.zero_apply] at ha0
  have hψS : a0 ∈ Finset.univ.filter fun a : ι => ψ a ≠ 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ha0
  have hsub : (Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0) ∪
      (Finset.univ.filter fun a : ι => ψ a ≠ 0) ⊆
      Finset.univ.filter fun a : ι => ((φ : ι → K) + ψ) a ≠ 0 := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with ha | ha
    · rw [Pi.add_apply, hψval ⟨a, hmem a ha⟩, add_zero]
      exact ha
    · have hφa : (φ : ι → K) a = 0 := by
        by_contra hφa
        exact ha (hψval ⟨a, hmem a hφa⟩)
      rw [Pi.add_apply, hφa, zero_add]
      exact ha
  have hdisj : Disjoint (Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0)
      (Finset.univ.filter fun a : ι => ψ a ≠ 0) := by
    rw [Finset.disjoint_right]
    intro a ha haS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha haS
    exact ha (hψval ⟨a, hmem a haS⟩)
  have hmax'' := hmax' ((φ : ι → K) + ψ) (U.add_mem φ.2 hψU)
  have hcard : (Finset.univ.filter fun a : ι => (φ : ι → K) a ≠ 0).card + 1 ≤
      (Finset.univ.filter fun a : ι => ((φ : ι → K) + ψ) a ≠ 0).card := by
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h2
    have h3 : 1 ≤ (Finset.univ.filter fun a : ι => ψ a ≠ 0).card :=
      Finset.one_le_card.2 ⟨a0, hψS⟩
    omega
  omega

/-- Multi-indices whose `x`-monomial has degree at most `d`. -/
def P1 (d : ℕ) : Finset (Fin n → Fin 7) :=
  Finset.univ.filter fun s => deg n (Xexp n s) ≤ d

/-- Multi-indices whose `x`-monomial has degree more than `d` but whose `y`-monomial has
degree at most `d`. -/
def P2 (d : ℕ) : Finset (Fin n → Fin 7) :=
  Finset.univ.filter fun s => ¬ (deg n (Xexp n s) ≤ d) ∧ deg n (Yexp n s) ≤ d

variable {n : ℕ} (A : Finset (G n))

/-- The moments of `φ : A → F₃`: `φ̂(γ) = ∑_{c ∈ A} φ(c) · γ(c)`. -/
def hat (φ : ↥A → ZMod 3) (γ : Fin n → Fin 3) : ZMod 3 := ∑ c : ↥A, φ c * mon n γ ↑c

/-- The span of the monomials of degree at most `d`, restricted to `A`. -/
def monSpan (d : ℕ) : Submodule (ZMod 3) (↥A → ZMod 3) :=
  Submodule.span _ (Set.range fun γ : ↥(Mons n d) => fun a : ↥A => mon n (↑γ) ↑a)

/-- The span of the `m_d` monomials of degree at most `d` has dimension at most `m_d`. -/
lemma finrank_monSpan_le (d : ℕ) : Module.finrank (ZMod 3) (monSpan A d) ≤ (Mons n d).card := by
  refine le_trans (finrank_span_le_card _) ?_
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans_eq (Fintype.card_coe _)

/-- A monomial of degree at most `d`, restricted to `A`, lies in `monSpan A d`. -/
lemma mon_mem_monSpan {d : ℕ} {γ : Fin n → Fin 3} (hγ : γ ∈ Mons n d) :
    (fun a : ↥A => mon n γ ↑a) ∈ monSpan A d :=
  Submodule.subset_span (Set.mem_range_self (⟨γ, hγ⟩ : ↥(Mons n d)))

/-- One summand of the expanded matrix. -/
def term (φ : ↥A → ZMod 3) (s : Fin n → Fin 7) (a b : ↥A) : ZMod 3 :=
  coef n s * hat A φ (Zexp n s) * mon n (Xexp n s) ↑a * mon n (Yexp n s) ↑b

/-- The matrix `M^φ_{a,b} = ∑_{c ∈ A} T(a,b,c) φ(c)`. -/
def Mmat (φ : ↥A → ZMod 3) : Matrix ↥A ↥A (ZMod 3) :=
  Matrix.of fun a b => ∑ c : ↥A, tensor n ↑a ↑b ↑c * φ c

/-- The part of `M^φ` coming from the multi-indices in `P₁`. -/
def M1 (φ : ↥A → ZMod 3) (d : ℕ) : Matrix ↥A ↥A (ZMod 3) :=
  Matrix.of fun a b => ∑ s ∈ P1 n d, term A φ s a b

/-- The part of `M^φ` coming from the multi-indices in `P₂`. -/
def M2 (φ : ↥A → ZMod 3) (d : ℕ) : Matrix ↥A ↥A (ZMod 3) :=
  Matrix.of fun a b => ∑ s ∈ P2 n d, term A φ s a b

/-- For a cap set `A`, `M^φ` is the diagonal matrix with entries `φ`. -/
lemma Mmat_eq_diagonal (hA : IsCapSet A) (φ : ↥A → ZMod 3) :
    Mmat A φ = Matrix.diagonal φ := by
  have hA' := (isCapSet_iff_sum A).mp hA
  funext a b
  by_cases hab : a = b
  · subst hab
    have hsum : ∑ c : ↥A, tensor n ↑a ↑a ↑c * φ c = φ a := by
      refine (Finset.sum_eq_single a ?_ ?_).trans ?_
      · intro c _ hca
        have h : tensor n ↑a ↑a ↑c = 0 := by
          rw [tensor_eq, ite_eq_right]
          intro hsum
          exact hca (Subtype.ext (hA' _ a.2 _ a.2 _ c.2 hsum).2.symm)
        rw [h, zero_mul]
      · simp
      · have h : tensor n ↑a ↑a ↑a = 1 := by
          rw [tensor_eq, ite_eq_left (three_add_eq_zero ((a : G n)))]
        rw [h, one_mul]
    simp only [Mmat, Matrix.of_apply, hsum, Matrix.diagonal_apply, ite_true]
  · have hzero : ∑ c : ↥A, tensor n ↑a ↑b ↑c * φ c = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have h : tensor n ↑a ↑b ↑c = 0 := by
        rw [tensor_eq, ite_eq_right]
        intro hsum
        exact hab (Subtype.ext (hA' _ a.2 _ b.2 _ c.2 hsum).1)
      rw [h, zero_mul]
    simp only [Mmat, Matrix.of_apply, hzero, Matrix.diagonal_apply, ite_eq_right hab]

/-- Expansion of the entries of `M^φ`: `M^φ_{a,b} = ∑_s term A φ s a b`. -/
lemma Mmat_eq_sum (φ : ↥A → ZMod 3) (a b : ↥A) :
    Mmat A φ a b = ∑ s : Fin n → Fin 7, term A φ s a b := by
  simp only [Mmat, Matrix.of_apply, tensor_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [term, hat, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- If `φ` annihilates the monomials of degree at most `d`, then `M^φ = M₁ + M₂`. -/
lemma Mmat_eq_add (φ : ↥A → ZMod 3) (d : ℕ)
    (hφ : ∀ γ : Fin n → Fin 3, deg n γ ≤ d → hat A φ γ = 0) (hd : 3 * d + 2 ≥ 2 * n) :
    Mmat A φ = M1 A φ d + M2 A φ d := by
  have hz : ∀ s : Fin n → Fin 7, ¬ (deg n (Xexp n s) ≤ d) → ¬ (deg n (Yexp n s) ≤ d) →
      hat A φ (Zexp n s) = 0 := by
    intro s h1 h2
    have hdeg := deg_sum_le n s
    exact hφ _ (by omega)
  have hsplit (a b : ↥A) : ∑ s : Fin n → Fin 7, term A φ s a b =
      (∑ s ∈ P1 n d, term A φ s a b) + ∑ s ∈ P2 n d, term A φ s a b := by
    have hterm : ∀ s : Fin n → Fin 7, term A φ s a b =
        if deg n (Xexp n s) ≤ d then term A φ s a b
        else if deg n (Yexp n s) ≤ d then term A φ s a b else 0 := by
      intro s
      split_ifs with h1 h2
      · rfl
      · rfl
      · rw [term, hz s h1 h2]
        ring
    rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    simp only [P1, P2]
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  funext a b
  rw [Mmat_eq_sum, Matrix.add_apply]
  simp only [M1, M2, Matrix.of_apply, hsplit a b]

/-- The columns of `M₁` lie in the span of the monomials of degree at most `d`. -/
lemma span_col_M1_le (φ : ↥A → ZMod 3) (d : ℕ) :
    Submodule.span (ZMod 3) (Set.range (M1 A φ d).col) ≤ monSpan A d := by
  rw [Submodule.span_le]
  intro x hx
  obtain ⟨b, rfl⟩ := Set.mem_range.mp hx
  have h : (M1 A φ d).col b = ∑ s ∈ P1 n d,
      (coef n s * hat A φ (Zexp n s) * mon n (Yexp n s) ↑b) •
        (fun a : ↥A => mon n (Xexp n s) ↑a) := by
    funext a
    simp only [M1, Matrix.col_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, term]
    exact Finset.sum_congr rfl fun s _ => by ring
  show (M1 A φ d).col b ∈ monSpan A d
  rw [h]
  refine Submodule.sum_mem _ fun s hs => ?_
  simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact Submodule.smul_mem _ _ (mon_mem_monSpan A ((mem_Mons n).mpr hs))

/-- The rows of `M₂` lie in the span of the monomials of degree at most `d`. -/
lemma span_col_M2_le (φ : ↥A → ZMod 3) (d : ℕ) :
    Submodule.span (ZMod 3) (Set.range (M2 A φ d).transpose.col) ≤ monSpan A d := by
  rw [Submodule.span_le]
  intro x hx
  obtain ⟨a, rfl⟩ := Set.mem_range.mp hx
  have h : (M2 A φ d).transpose.col a = ∑ s ∈ P2 n d,
      (coef n s * hat A φ (Zexp n s) * mon n (Xexp n s) ↑a) •
        (fun b : ↥A => mon n (Yexp n s) ↑b) := by
    funext b
    simp only [M2, Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, term]
  show (M2 A φ d).transpose.col a ∈ monSpan A d
  rw [h]
  refine Submodule.sum_mem _ fun s hs => ?_
  simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact Submodule.smul_mem _ _ (mon_mem_monSpan A ((mem_Mons n).mpr hs.2))

/-- `M₁ + M₂` has rank at most `2 m_d`. -/
lemma rank_add_le (φ : ↥A → ZMod 3) (d : ℕ) :
    (M1 A φ d + M2 A φ d).rank ≤ 2 * (Mons n d).card := by
  refine le_trans (rank_sum_le _ _) ?_
  have h1 : (M1 A φ d).rank ≤ (Mons n d).card := by
    rw [← Matrix.finrank_span_range_col]
    exact le_trans (Submodule.finrank_mono (span_col_M1_le A φ d)) (finrank_monSpan_le A d)
  have h2 : (M2 A φ d).rank ≤ (Mons n d).card := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
    exact le_trans (Submodule.finrank_mono (span_col_M2_le A φ d)) (finrank_monSpan_le A d)
  omega

/-- The linear map `φ ↦ (γ ↦ φ̂(γ))`, for `γ` ranging over the monomials of degree at most `d`. -/
def Lmom (d : ℕ) : (↥A → ZMod 3) →ₗ[ZMod 3] (↥(Mons n d) → ZMod 3) :=
  LinearMap.pi fun γ : ↥(Mons n d) => ∑ c : ↥A, (mon n (↑γ) ↑c) • LinearMap.proj c

/-- `Lmom` records the moments `φ̂(γ)` for the monomials `γ` of degree at most `d`. -/
lemma Lmom_apply (φ : ↥A → ZMod 3) (d : ℕ) (γ : ↥(Mons n d)) :
    Lmom A d φ γ = hat A φ ↑γ := by
  simp [Lmom, hat, LinearMap.pi_apply, Finset.sum_apply, mul_comm]

/-- The space of `φ` annihilating the monomials of degree at most `d` is large. -/
lemma finrank_ker_ge (d : ℕ) :
    A.card ≤ (Mons n d).card + Module.finrank (ZMod 3) (LinearMap.ker (Lmom A d)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Lmom A d)
  have h2 := Submodule.finrank_le (LinearMap.range (Lmom A d))
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2
  omega

/-- **Ellenberg–Gijswijt**: a cap set in `F₃ⁿ` has at most `3 m_d` elements, where `m_d` is the
number of monomials of degree at most `d`, provided `3d + 2 ≥ 2n`. -/
theorem card_le_three_mul_mons (hA : IsCapSet A) (d : ℕ) (hd : 3 * d + 2 ≥ 2 * n) :
    A.card ≤ 3 * (Mons n d).card := by
  obtain ⟨φ, hφU, hφ⟩ := exists_large_support (LinearMap.ker (Lmom A d))
  have hφ0 : ∀ γ : Fin n → Fin 3, deg n γ ≤ d → hat A φ γ = 0 := by
    intro γ hγ
    have h : Lmom A d φ ⟨γ, (mem_Mons n).mpr hγ⟩ = 0 := by
      have := LinearMap.mem_ker.mp hφU
      exact congrFun this ⟨γ, (mem_Mons n).mpr hγ⟩
    rwa [Lmom_apply] at h
  have hM : M1 A φ d + M2 A φ d = Matrix.diagonal φ :=
    (Mmat_eq_add A φ d hφ0 hd).symm.trans (Mmat_eq_diagonal A hA φ)
  have hrank : Fintype.card {a : ↥A // φ a ≠ 0} ≤ 2 * (Mons n d).card := by
    rw [← Matrix.rank_diagonal, ← hM]
    exact rank_add_le A φ d
  have hdim := finrank_ker_ge A d
  rw [card_subtype_ne] at hrank
  omega

end Rank

section Counting

/-- Counting monomials with a generating function: for `0 ≤ x ≤ 1`,
`m_d · x^d ≤ (1 + x + x²)ⁿ`. -/
lemma mons_card_mul_pow_le (n d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((Mons n d).card : ℝ) * x ^ d ≤ (1 + x + x ^ 2) ^ n := by
  classical
  calc
    ((Mons n d).card : ℝ) * x ^ d = ∑ _γ ∈ Mons n d, x ^ d := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
    _ ≤ ∑ γ ∈ Mons n d, x ^ deg n γ :=
        Finset.sum_le_sum fun γ hγ => pow_le_pow_of_le_one hx0 hx1 ((mem_Mons n).mp hγ)
    _ ≤ ∑ γ : Fin n → Fin 3, x ^ deg n γ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro γ _ _
        exact pow_nonneg hx0 _
    _ = ∏ _i : Fin n, (∑ j : Fin 3, x ^ (j : ℕ)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        simp only [deg, Finset.prod_pow_eq_pow_sum]
    _ = (1 + x + x ^ 2) ^ n := by
        simp [Fin.sum_univ_three]

/-- The Ellenberg–Gijswijt bound with `d = ⌊2n/3⌋`: `cap (F₃ⁿ) ≤ 3 m_{⌊2n/3⌋}`. -/
lemma cap_le_three_mul_mons (n : ℕ) : cap n ≤ 3 * (Mons n (2 * n / 3)).card := by
  obtain ⟨A, hA, hAc⟩ := exists_capSet n
  have hd : 3 * (2 * n / 3) + 2 ≥ 2 * n := by
    have h1 := Nat.div_add_mod (2 * n) 3
    have h2 : 2 * n % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  rw [← hAc]
  exact card_le_three_mul_mons A hA _ hd

/-- The exponential form of the bound: `cap (F₃ⁿ) ≤ 3 (49/25)ⁿ (5/3)^⌊2n/3⌋`. -/
lemma cap_le_exp (n : ℕ) :
    (cap n : ℝ) ≤ 3 * ((49 : ℝ) / 25) ^ n * ((5 : ℝ) / 3) ^ (2 * n / 3) := by
  have hx0 : (0 : ℝ) ≤ (3 : ℝ) / 5 := by norm_num
  have hx1 : (3 : ℝ) / 5 ≤ 1 := by norm_num
  have hgen := mons_card_mul_pow_le n (2 * n / 3) hx0 hx1
  have h49 : (1 : ℝ) + (3 : ℝ) / 5 + ((3 : ℝ) / 5) ^ 2 = (49 : ℝ) / 25 := by norm_num
  rw [h49] at hgen
  have hinv : ((3 : ℝ) / 5) ^ (2 * n / 3) * ((5 : ℝ) / 3) ^ (2 * n / 3) = 1 := by
    rw [← mul_pow]
    norm_num
  have hcard : ((Mons n (2 * n / 3)).card : ℝ) ≤
      ((49 : ℝ) / 25) ^ n * ((5 : ℝ) / 3) ^ (2 * n / 3) := by
    calc
      ((Mons n (2 * n / 3)).card : ℝ) =
          ((Mons n (2 * n / 3)).card : ℝ) * ((3 : ℝ) / 5) ^ (2 * n / 3) *
            ((5 : ℝ) / 3) ^ (2 * n / 3) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ ((49 : ℝ) / 25) ^ n * ((5 : ℝ) / 3) ^ (2 * n / 3) := by
          exact mul_le_mul_of_nonneg_right hgen (pow_nonneg (by norm_num) _)
  calc
    (cap n : ℝ) ≤ ((3 * (Mons n (2 * n / 3)).card : ℕ) : ℝ) :=
      Nat.cast_le.2 (cap_le_three_mul_mons n)
    _ = 3 * ((Mons n (2 * n / 3)).card : ℝ) := by push_cast; ring
    _ ≤ 3 * (((49 : ℝ) / 25) ^ n * ((5 : ℝ) / 3) ^ (2 * n / 3)) :=
        mul_le_mul_of_nonneg_left hcard (by norm_num)
    _ = 3 * ((49 : ℝ) / 25) ^ n * ((5 : ℝ) / 3) ^ (2 * n / 3) := by ring

/-- The exponential constant in the bound: `ρ = (49/25)^15 (5/3)^10 = 7^30 / (3^10 5^20)`. -/
noncomputable def ρ : ℝ := (7 : ℝ) ^ 30 / ((3 : ℝ) ^ 10 * (5 : ℝ) ^ 20)

/-- `(49/25)^15 (5/3)^10 = ρ`. -/
lemma rho_val : ((49 : ℝ) / 25) ^ 15 * ((5 : ℝ) / 3) ^ 10 = ρ := by
  have h49 : (49 : ℝ) ^ 15 = (7 : ℝ) ^ 30 := by
    rw [show (30 : ℕ) = 2 * 15 from rfl, pow_mul]
    norm_num
  have h25 : (25 : ℝ) ^ 15 = (5 : ℝ) ^ 30 := by
    rw [show (30 : ℕ) = 2 * 15 from rfl, pow_mul]
    norm_num
  have h5 : (5 : ℝ) ^ 30 = (5 : ℝ) ^ 10 * (5 : ℝ) ^ 20 := by
    rw [← pow_add]
  unfold ρ
  rw [div_pow, div_pow, h49, h25, h5]
  field_simp

/-- `ρⁿ = (49/25)^(15n) (5/3)^(10n)`. -/
lemma rho_pow (n : ℕ) :
    ρ ^ n = ((49 : ℝ) / 25) ^ (15 * n) * ((5 : ℝ) / 3) ^ (10 * n) := by
  rw [pow_mul, pow_mul, ← mul_pow, rho_val]

/-- `cap (F₃¹⁵ⁿ) ≤ 3 ρⁿ` with `ρ = 7^30 / (3^10 5^20) ≈ 4.0 · 10^6 < 3^14`. -/
lemma cap_15 (n : ℕ) : (cap (15 * n) : ℝ) ≤ 3 * ρ ^ n := by
  have h := cap_le_exp (15 * n)
  have hd : 2 * (15 * n) / 3 = 10 * n := by omega
  rw [hd, mul_assoc, ← rho_pow] at h
  exact h

/-- `ρ < 3^14`, equivalently `7^30 < 3^24 5^20`. -/
lemma rho_lt : ρ < (3 : ℝ) ^ 14 := by
  have h : (7 : ℕ) ^ 30 < 3 ^ 24 * 5 ^ 20 := by decide
  unfold ρ
  rw [div_lt_iff₀ (by positivity)]
  norm_num

end Counting

end EG

end

end TLMC.P00000000029
