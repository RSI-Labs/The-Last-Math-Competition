import Mathlib.Tactic.FinCases
import Coordinates82
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
open scoped UpperHalfPlane
open Matrix
namespace Length82
noncomputable section
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def vec (w : ℍ) : Fin 3 → ℝ := ![X w,Y w,Z w]

theorem vec_inj : Function.Injective vec := by
  intro v w h
  have a : X v = X w := congrFun h 0
  have b : Y v = Y w := congrFun h 1
  have c : Z v = Z w := congrFun h 2
  have e := lorentz_distance v w
  rw [a,b,c] at e
  apply dist_eq_zero.mp
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [Real.cosh_zero]
  linarith [(on_sheet w).1]

def act (m : Mat) (v : Fin 3 → ℝ) := (m.map (Int.castRingHom ℝ)).mulVec v

@[simp] theorem act_one (v : Fin 3 → ℝ) : act 1 v = v := by
  simp [act, Matrix.map_one]

theorem act_mul (m n : Mat) (v : Fin 3 → ℝ) :
    act (m*n) v = act m (act n v) := by
  unfold act
  rw [Matrix.mulVec_mulVec]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

abbrev Ambient := Matˣ × (ℍ ≃ᵢ ℍ)
def integral : Subgroup Ambient where
  carrier := {p | ∀ w, vec (p.2 w) = act p.1.val (vec w)}
  one_mem' := by intro w; change vec w = act 1 (vec w); simp
  mul_mem' := by
    intro p q hp hq w
    change vec (p.2 (q.2 w)) = act (p.1.val * q.1.val) (vec w)
    rw [hp, hq, act_mul]
  inv_mem' := by
    intro p hp w
    change vec (p.2.symm w) = act (↑p.1⁻¹) (vec w)
    have e := hp (p.2.symm w)
    rw [p.2.apply_symm_apply] at e
    rw [e, ← act_mul, Units.inv_mul, act_one]

abbrev Deck := ↥integral

instance : MulAction Deck ℍ where
  smul g w := g.val.2 w
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem deck_iso (g : Deck) : Isometry (fun w : ℍ => g • w) := g.val.2.isometry

theorem deck_vec (g : Deck) (w : ℍ) :
    vec (g • w) = act g.val.1.val (vec w) := g.property w

theorem deck_ext {g h : Deck} (e : g.val.1.val = h.val.1.val) : g = h := by
  apply Subtype.ext
  apply Prod.ext (Units.ext e)
  ext1 w
  apply vec_inj
  exact (deck_vec g w).trans (by rw [e]; exact (deck_vec h w).symm)

def form (u v : Fin 3 → ℝ) := 3*u 2*v 2 - u 0*v 0 - u 1*v 1

theorem realize (m : Matˣ)
    (pres : ∀ w, Sheet (act m.val (vec w) 0) (act m.val (vec w) 1) (act m.val (vec w) 2))
    (back : ∀ w, Sheet (act (↑m⁻¹) (vec w) 0) (act (↑m⁻¹) (vec w) 1) (act (↑m⁻¹) (vec w) 2))
    (iso : ∀ u v, form (act m.val u) (act m.val v) = form u v) :
    ∃ g : Deck, g.val.1 = m := by
  have lift (a : Mat) (w : ℍ)
      (h : Sheet (act a (vec w) 0) (act a (vec w) 1) (act a (vec w) 2)) :
      ∃ z, vec z = act a (vec w) := by
    obtain ⟨z,hx,hy,hz⟩ := sheet_surj _ _ _ h
    refine ⟨z,?_⟩
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  choose f hf using fun w => lift m.val w (pres w)
  choose t ht using fun w => lift (↑m⁻¹) w (back w)
  have l : Function.LeftInverse t f := by
    intro w; apply vec_inj; rw [ht,hf,← act_mul,Units.inv_mul,act_one]
  have r : Function.RightInverse t f := by
    intro w; apply vec_inj; rw [hf,ht,← act_mul,Units.mul_inv,act_one]
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro u v
    apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    have he : form (vec (f u)) (vec (f v)) = form (vec u) (vec v) := by rw [hf,hf,iso]
    change 3*Z (f u)*Z (f v)-X (f u)*X (f v)-Y (f u)*Y (f v) =
      3*Z u*Z v-X u*X v-Y u*Y v at he
    linarith [lorentz_distance (f u) (f v),lorentz_distance u v]
  exact ⟨⟨(m,⟨⟨f,t,l,r⟩,hi⟩),hf⟩,rfl⟩
end
end Length82
#print axioms Length82.realize
