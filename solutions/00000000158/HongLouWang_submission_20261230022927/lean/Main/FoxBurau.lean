import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Main.Braid

namespace TLMC.P00000000158

open LaurentPolynomial

/-- Ring of Laurent polynomials `ℤ[T, T⁻¹]` over the integers. -/
abbrev LPoly := LaurentPolynomial ℤ

/-- Monomial unit `T^k ∈ ℤ[T, T⁻¹]ˣ`. -/
noncomputable def unitT (k : ℤ) : LPolyˣ where
  val := T k
  inv := T (-k)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

@[simp]
theorem unitT_val (k : ℤ) : (unitT k).val = T k := rfl

@[simp]
theorem unitT_inv_val (k : ℤ) : ((unitT k)⁻¹).val = T (-k) := rfl

/-- Meridian abelianization homomorphism `ε : Fₙ → (ℤ[T, T⁻¹])ˣ` sending every meridian generator
`xₖ` of Artin's knot group presentation to `T`. -/
noncomputable def meridianAug {n : ℕ} : FreeGroup (Fin n) →* LPolyˣ :=
  FreeGroup.lift (fun _ => unitT 1)

@[simp]
theorem meridianAug_of {n : ℕ} (k : Fin n) :
    meridianAug (FreeGroup.of k) = unitT 1 :=
  FreeGroup.lift_apply_of

/-- Semidirect product group `LPolyˣ ltimes LPoly` encoding Fox derivations `(ε(u), ∂ⱼ(u))`. -/
@[ext]
structure FoxPair where
  aug : LPolyˣ
  deriv : LPoly

namespace FoxPair

noncomputable instance : One FoxPair where
  one := ⟨1, 0⟩

noncomputable instance : Mul FoxPair where
  mul a b := ⟨a.aug * b.aug, a.deriv + a.aug.val * b.deriv⟩

noncomputable instance : Inv FoxPair where
  inv a := ⟨a.aug⁻¹, -(a.aug⁻¹.val * a.deriv)⟩

@[simp] theorem one_aug : (1 : FoxPair).aug = 1 := rfl
@[simp] theorem one_deriv : (1 : FoxPair).deriv = 0 := rfl
@[simp] theorem mul_aug (a b : FoxPair) : (a * b).aug = a.aug * b.aug := rfl
@[simp] theorem mul_deriv (a b : FoxPair) : (a * b).deriv = a.deriv + a.aug.val * b.deriv := rfl
@[simp] theorem inv_aug (a : FoxPair) : a⁻¹.aug = a.aug⁻¹ := rfl
@[simp] theorem inv_deriv (a : FoxPair) : a⁻¹.deriv = -(a.aug⁻¹.val * a.deriv) := rfl

noncomputable instance : Group FoxPair where
  mul_assoc a b c := by
    refine FoxPair.ext ?_ ?_
    · exact mul_assoc a.aug b.aug c.aug
    · simp only [mul_deriv, mul_aug, Units.val_mul]
      ring
  one_mul a := FoxPair.ext (one_mul a.aug) (by simp)
  mul_one a := FoxPair.ext (mul_one a.aug) (by simp)
  inv_mul_cancel a := by
    refine FoxPair.ext ?_ ?_
    · exact inv_mul_cancel a.aug
    · simp only [mul_deriv, inv_deriv, inv_aug, one_deriv]
      ring

/-- Projection onto the augmentation component as a group homomorphism. -/
noncomputable def augHom : FoxPair →* LPolyˣ where
  toFun := FoxPair.aug
  map_one' := rfl
  map_mul' _ _ := rfl

end FoxPair

theorem freeGroup_hom_ext {G : Type*} [Group G] {n : ℕ}
    {f g : FreeGroup (Fin n) →* G}
    (h : ∀ k : Fin n, f (FreeGroup.of k) = g (FreeGroup.of k)) : f = g :=
  FreeGroup.lift.symm.injective (funext h)

/-- Group homomorphism lifting the `j`-th Fox free derivative to `FreeGroup (Fin n)`. -/
noncomputable def foxHom {n : ℕ} (j : Fin n) : FreeGroup (Fin n) →* FoxPair :=
  FreeGroup.lift (fun k => ⟨unitT 1, if k = j then 1 else 0⟩)

theorem foxHom_aug {n : ℕ} (j : Fin n) (u : FreeGroup (Fin n)) :
    (foxHom j u).aug = meridianAug u := by
  have h : FoxPair.augHom.comp (foxHom j) = meridianAug := by
    apply freeGroup_hom_ext
    intro k
    simp [foxHom, meridianAug, FoxPair.augHom]
  exact congrFun (congrArg DFunLike.coe h) u

/-- Abelianized Fox free derivative `∂/∂xⱼ : FreeGroup (Fin n) → ℤ[T, T⁻¹]` (Fox 1953),
satisfying `∂ⱼ(xₖ) = δ_{k,j}` and `∂ⱼ(u · v) = ∂ⱼ(u) + ε(u) · ∂ⱼ(v)`. -/
noncomputable def foxDeriv {n : ℕ} (j : Fin n) (u : FreeGroup (Fin n)) : LPoly :=
  (foxHom j u).deriv

@[simp]
theorem foxDeriv_one {n : ℕ} (j : Fin n) : foxDeriv j (1 : FreeGroup (Fin n)) = 0 :=
  congrArg FoxPair.deriv (foxHom j).map_one

@[simp]
theorem foxDeriv_of {n : ℕ} (j k : Fin n) :
    foxDeriv j (FreeGroup.of k) = if k = j then 1 else 0 := by
  simp [foxDeriv, foxHom]

theorem foxDeriv_mul {n : ℕ} (j : Fin n) (u v : FreeGroup (Fin n)) :
    foxDeriv j (u * v) = foxDeriv j u + (meridianAug u).val * foxDeriv j v := by
  unfold foxDeriv
  rw [(foxHom j).map_mul, FoxPair.mul_deriv, foxHom_aug]

theorem foxDeriv_inv {n : ℕ} (j : Fin n) (u : FreeGroup (Fin n)) :
    foxDeriv j u⁻¹ = -(((meridianAug u)⁻¹).val * foxDeriv j u) := by
  unfold foxDeriv
  rw [(foxHom j).map_inv, FoxPair.inv_deriv, foxHom_aug]

/-- Fox Chain Rule: for any endomorphism `φ : Fₙ →* Fₙ` preserving meridian augmentation,
`∂ⱼ(φ(u)) = ∑ₖ ∂ₖ(u) · ∂ⱼ(φ(xₖ))`. -/
theorem foxDeriv_comp {n : ℕ} (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ k : Fin n, meridianAug (φ (FreeGroup.of k)) = unitT 1)
    (j : Fin n) (u : FreeGroup (Fin n)) :
    foxDeriv j (φ u) = ∑ k : Fin n, foxDeriv k u * foxDeriv j (φ (FreeGroup.of k)) := by
  have haug_all : ∀ w : FreeGroup (Fin n), meridianAug (φ w) = meridianAug w := by
    have hcomp : meridianAug.comp φ = meridianAug := by
      apply freeGroup_hom_ext
      intro k
      simpa using hφ k
    exact fun w => congrFun (congrArg DFunLike.coe hcomp) w
  let rhs : FreeGroup (Fin n) →* FoxPair :=
    { toFun := fun w => ⟨meridianAug w, ∑ k : Fin n, foxDeriv k w * foxDeriv j (φ (FreeGroup.of k))⟩
      map_one' := FoxPair.ext meridianAug.map_one (by simp)
      map_mul' := fun a b => by
        refine FoxPair.ext (meridianAug.map_mul a b) ?_
        simp only [FoxPair.mul_deriv, foxDeriv_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum] }
  have heq : (foxHom j).comp φ = rhs := by
    apply freeGroup_hom_ext
    intro i
    refine FoxPair.ext ?_ ?_
    · simp [rhs, foxHom_aug, haug_all]
    · change foxDeriv j (φ (FreeGroup.of i)) =
        ∑ k : Fin n, foxDeriv k (FreeGroup.of i) * foxDeriv j (φ (FreeGroup.of k))
      simp [foxDeriv_of]
  exact congrArg FoxPair.deriv (congrFun (congrArg DFunLike.coe heq) u)

/-- Lower strand index `i` of an elementary braid generator `g` on `n` strands. -/
def BraidGen.i0 {n : ℕ} (g : BraidGen n) : Fin n :=
  ⟨g.idx, Nat.lt_of_succ_lt g.h_idx⟩

/-- Upper strand index `i + 1` of an elementary braid generator `g` on `n` strands. -/
def BraidGen.i1 {n : ℕ} (g : BraidGen n) : Fin n :=
  ⟨g.idx + 1, g.h_idx⟩

theorem BraidGen.i0_ne_i1 {n : ℕ} (g : BraidGen n) : g.i0 ≠ g.i1 := by
  intro h; have := congrArg Fin.val h; dsimp [BraidGen.i0, BraidGen.i1] at this; omega

/-- Artin's action of an elementary braid generator `g ∈ Bₙ` as an automorphism of the free group
`Fₙ` generated by the `n` meridian loops around the braid strands (Artin 1925). -/
def artinGen {n : ℕ} (g : BraidGen n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  if g.pos then
    FreeGroup.lift fun k =>
      if k = g.i0 then FreeGroup.of g.i0 * FreeGroup.of g.i1 * (FreeGroup.of g.i0)⁻¹
      else if k = g.i1 then FreeGroup.of g.i0
      else FreeGroup.of k
  else
    FreeGroup.lift fun k =>
      if k = g.i0 then FreeGroup.of g.i1
      else if k = g.i1 then (FreeGroup.of g.i1)⁻¹ * FreeGroup.of g.i0 * FreeGroup.of g.i1
      else FreeGroup.of k

theorem meridianAug_artinGen {n : ℕ} (g : BraidGen n) (k : Fin n) :
    meridianAug (artinGen g (FreeGroup.of k)) = unitT 1 := by
  dsimp only [artinGen]
  cases hpos : g.pos <;> simp only [Bool.false_eq_true, ↓reduceIte, FreeGroup.lift_apply_of]
  · split_ifs <;> simp [meridianAug]
  · split_ifs <;> simp [meridianAug]

/-- Artin's action of an `n`-strand braid word `w` on `FreeGroup (Fin n)` (applying generators
from top to bottom along the braid). -/
def artinWord {n : ℕ} : BraidWord n → (FreeGroup (Fin n) →* FreeGroup (Fin n))
  | [] => MonoidHom.id _
  | g :: w => (artinWord w).comp (artinGen g)

theorem meridianAug_artinWord {n : ℕ} (w : BraidWord n) (k : Fin n) :
    meridianAug (artinWord w (FreeGroup.of k)) = unitT 1 := by
  induction w generalizing k with
  | nil => simp [artinWord]
  | cons g w ih =>
    have hcomp : meridianAug.comp (artinWord w) = meridianAug := by
      apply freeGroup_hom_ext
      intro i
      simpa using ih i
    simpa [artinWord] using
      (congrFun (congrArg DFunLike.coe hcomp) (artinGen g (FreeGroup.of k))).trans
        (meridianAug_artinGen g k)

/-- The `i`-th relator `xᵢ · (β(xᵢ))⁻¹` of Artin's presentation
`π₁(ℝ³ \ ŵ) ≅ ⟨x₀, …, x_{n-1} | xᵢ = β(xᵢ)⟩` of the knot/link group of the closed braid `ŵ`. -/
def knotRelator {n : ℕ} (w : BraidWord n) (i : Fin n) : FreeGroup (Fin n) :=
  FreeGroup.of i * (artinWord w (FreeGroup.of i))⁻¹

/-- The Alexander matrix of the closed braid `ŵ`, defined directly via Fox's free differential
calculus on Artin's knot group presentation: `A(w)_{i, j} = ∂(xᵢ · β(xᵢ)⁻¹) / ∂xⱼ`. -/
noncomputable def alexanderMatrix {n : ℕ} (w : BraidWord n) : Matrix (Fin n) (Fin n) LPoly :=
  fun i j => foxDeriv j (knotRelator w i)

/-- Unreduced Burau matrix `Ψₙ(g) ∈ Mₙ(ℤ[T, T⁻¹])` of an elementary braid generator `g`. -/
noncomputable def burauGen {n : ℕ} (g : BraidGen n) : Matrix (Fin n) (Fin n) LPoly :=
  if g.pos then
    fun r c =>
      if r = g.i0 then (if c = g.i0 then 1 - T 1 else if c = g.i1 then T 1 else 0)
      else if r = g.i1 then (if c = g.i0 then 1 else 0)
      else (if r = c then 1 else 0)
  else
    fun r c =>
      if r = g.i0 then (if c = g.i1 then 1 else 0)
      else if r = g.i1 then (if c = g.i0 then T (-1) else if c = g.i1 then 1 - T (-1) else 0)
      else (if r = c then 1 else 0)

/-- Unreduced Burau matrix `Ψₙ(w) ∈ Mₙ(ℤ[T, T⁻¹])` of a braid word `w`. -/
noncomputable def burauWord {n : ℕ} : BraidWord n → Matrix (Fin n) (Fin n) LPoly
  | [] => 1
  | g :: w => burauGen g * burauWord w

@[simp]
theorem burauWord_nil {n : ℕ} : burauWord ([] : BraidWord n) = 1 := rfl

@[simp]
theorem burauWord_cons {n : ℕ} (g : BraidGen n) (w : BraidWord n) :
    burauWord (g :: w) = burauGen g * burauWord w := rfl

@[simp]
theorem burauWord_append {n : ℕ} (u v : BraidWord n) :
    burauWord (u ++ v) = burauWord u * burauWord v := by
  induction u with
  | nil => simp
  | cons g u ih => simp [ih, Matrix.mul_assoc]

/-- The abelianized Fox Jacobian of Artin's generator action equals the unreduced Burau generator. -/
theorem foxDeriv_artinGen {n : ℕ} (g : BraidGen n) (r c : Fin n) :
    foxDeriv c (artinGen g (FreeGroup.of r)) = burauGen g r c := by
  have hne : g.i0 ≠ g.i1 := g.i0_ne_i1
  have hT_cancel : T 1 * T (-1) = (1 : LPoly) := by
    rw [← T_add, add_neg_cancel, T_zero]
  have hT_cancel' : T (-1) * T 1 = (1 : LPoly) := by
    rw [← T_add, neg_add_cancel, T_zero]
  unfold artinGen burauGen
  cases hpos : g.pos
  · simp only [Bool.false_eq_true, ↓reduceIte, FreeGroup.lift_apply_of]
    by_cases hr0 : r = g.i0
    · simp only [hr0, ↓reduceIte, foxDeriv_of]
      by_cases hc : g.i1 = c
      · simp [hc]
      · have hc' : c ≠ g.i1 := Ne.symm hc
        simp [hc, hc']
    · simp only [hr0, ↓reduceIte]
      by_cases hr1 : r = g.i1
      · simp only [hr1, ↓reduceIte, foxDeriv_mul, foxDeriv_inv, foxDeriv_of, map_mul, map_inv,
          meridianAug_of, Units.val_mul, unitT_val, unitT_inv_val, hT_cancel']
        by_cases hc0 : c = g.i0
        · subst hc0; simp [Ne.symm hne]
        · by_cases hc1 : c = g.i1
          · subst hc1; simp [hne, Ne.symm hne]; ring
          · have h1 : g.i1 ≠ c := Ne.symm hc1
            have h0 : g.i0 ≠ c := Ne.symm hc0
            simp [h0, h1, hc0, hc1]
      · simp only [hr1, ↓reduceIte, foxDeriv_of]
  · simp only [↓reduceIte, FreeGroup.lift_apply_of]
    by_cases hr0 : r = g.i0
    · simp only [hr0, ↓reduceIte, foxDeriv_mul, foxDeriv_inv, foxDeriv_of, map_mul,
        meridianAug_of, Units.val_mul, unitT_val, unitT_inv_val]
      by_cases hc0 : c = g.i0
      · subst hc0
        simp only [↓reduceIte, hne, Ne.symm hne, mul_zero, add_zero, mul_one]
        calc
          (1 : LPoly) + T 1 * T 1 * -T (-1)
            = 1 - T 1 * (T 1 * T (-1)) := by ring
          _ = 1 - T 1 := by rw [hT_cancel, mul_one]
      · by_cases hc1 : c = g.i1
        · subst hc1; simp [hne, Ne.symm hne]
        · have h0 : g.i0 ≠ c := Ne.symm hc0
          have h1 : g.i1 ≠ c := Ne.symm hc1
          simp [h0, h1, hc0, hc1]
    · simp only [hr0, ↓reduceIte]
      by_cases hr1 : r = g.i1
      · simp only [hr1, ↓reduceIte, foxDeriv_of]
        by_cases hc : g.i0 = c
        · simp [hc]
        · have hc' : c ≠ g.i0 := Ne.symm hc
          simp [hc, hc']
      · simp only [hr1, ↓reduceIte, foxDeriv_of]

/-- By the Fox Chain Rule, the abelianized Fox Jacobian of Artin's braid word action equals
the unreduced Burau matrix `Ψₙ(w)`. -/
theorem foxDeriv_artinWord {n : ℕ} (w : BraidWord n) (r c : Fin n) :
    foxDeriv c (artinWord w (FreeGroup.of r)) = burauWord w r c := by
  induction w generalizing r c with
  | nil =>
    simp [artinWord, burauWord, Matrix.one_apply]
  | cons g w ih =>
    simp only [artinWord, MonoidHom.comp_apply, burauWord_cons, Matrix.mul_apply]
    rw [foxDeriv_comp (artinWord w) (meridianAug_artinWord w) c (artinGen g (FreeGroup.of r))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [foxDeriv_artinGen, ih]

/-- Fundamental Fox–Burau Identity: the Alexander matrix of Artin's knot group presentation
`⟨x₀, …, x_{n-1} | xᵢ · β(xᵢ)⁻¹ = 1⟩` equals `Iₙ - Ψₙ(w)`. -/
theorem alexanderMatrix_eq_one_sub_burau {n : ℕ} (w : BraidWord n) :
    alexanderMatrix w = 1 - burauWord w := by
  apply Matrix.ext; intro i j
  simp only [alexanderMatrix, knotRelator, foxDeriv_mul, foxDeriv_inv, foxDeriv_of,
    meridianAug_of, meridianAug_artinWord, unitT_val, unitT_inv_val, foxDeriv_artinWord,
    Matrix.sub_apply, Matrix.one_apply]
  have hT : T 1 * T (-1) = (1 : LPoly) := by rw [← T_add, add_neg_cancel, T_zero]
  calc
    (if i = j then (1 : LPoly) else 0) + T 1 * -(T (-1) * burauWord w i j)
      = (if i = j then 1 else 0) - (T 1 * T (-1)) * burauWord w i j := by ring
    _ = (if i = j then 1 else 0) - burauWord w i j := by rw [hT, one_mul]

end TLMC.P00000000158
