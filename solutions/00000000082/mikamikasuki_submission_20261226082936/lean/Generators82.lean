import Action82
open scoped UpperHalfPlane
open Matrix
namespace Length82
def A : Matˣ where
  val := !![2,0,-3;0,1,0;-1,0,2]
  inv := !![2,0,3;0,1,0;1,0,2]
  val_inv := by decide
  inv_val := by decide

def B : Matˣ where
  val := !![1,0,0;0,2,-3;0,-1,2]
  inv := !![1,0,0;0,2,3;0,1,2]
  val_inv := by decide
  inv_val := by decide

theorem actA (u : Fin 3 → ℝ) : act A.val u =
    ![2*u 0-3*u 2,u 1,2*u 2-u 0] := by
  funext i; fin_cases i <;> norm_num [act,A,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem actAi (u : Fin 3 → ℝ) : act (↑A⁻¹) u =
    ![2*u 0+3*u 2,u 1,2*u 2+u 0] := by
  funext i; fin_cases i <;> norm_num [act,A,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem actB (u : Fin 3 → ℝ) : act B.val u =
    ![u 0,2*u 1-3*u 2,2*u 2-u 1] := by
  funext i; fin_cases i <;> norm_num [act,B,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem actBi (u : Fin 3 → ℝ) : act (↑B⁻¹) u =
    ![u 0,2*u 1+3*u 2,2*u 2+u 1] := by
  funext i; fin_cases i <;> norm_num [act,B,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem genA : ∃ g : Deck, g.val.1 = A := by
  apply realize
  · intro w; rw [actA]; exact boost _ _ _ (on_sheet w)
  · intro w; rw [actAi]; exact boost_inverse _ _ _ (on_sheet w)
  · intro u v; rw [actA,actA]; simp [form]; ring

theorem genB : ∃ g : Deck, g.val.1 = B := by
  apply realize
  · intro w; rw [actB]; exact sheet_symm (boost _ _ _ (sheet_symm (on_sheet w)))
  · intro w; rw [actBi]; exact sheet_symm (boost_inverse _ _ _ (sheet_symm (on_sheet w)))
  · intro u v; rw [actB,actB]; simp [form]; ring
end Length82
#print axioms Length82.genA

namespace Length82
theorem reduce_orbit (w : ℍ) : ∃ g : Deck, Z (g • w) ≤ 2 := by
  obtain ⟨a,ha⟩ := genA
  obtain ⟨b,hb⟩ := genB
  let S := fun x y z : ℝ => ∃ g : Deck, vec (g • w) = ![x,y,z]
  have step (g : Deck) (m : Matˣ) (hm : g.val.1 = m)
      (x y z : ℝ) (h : S x y z) :
      ∃ t : Deck, vec (t • w) = act m.val ![x,y,z] := by
    obtain ⟨s,hs⟩ := h
    exact ⟨g*s,by rw [mul_smul,deck_vec,hm,hs]⟩
  have h₁ : ∀ x y z, S x y z → S (2*x-3*z) y (2*z-x) := by
    intro x y z h
    have e := step a A ha x y z h
    rw [actA] at e
    exact e
  have h₂ : ∀ x y z, S x y z → S (2*x+3*z) y (2*z+x) := by
    intro x y z h
    have e := step a⁻¹ A⁻¹ (congrArg Inv.inv ha) x y z h
    rw [actAi] at e
    exact e
  have h₃ : ∀ x y z, S x y z → S x (2*y-3*z) (2*z-y) := by
    intro x y z h
    have e := step b B hb x y z h
    rw [actB] at e
    exact e
  have h₄ : ∀ x y z, S x y z → S x (2*y+3*z) (2*z+y) := by
    intro x y z h
    have e := step b⁻¹ B⁻¹ (congrArg Inv.inv hb) x y z h
    rw [actBi] at e
    exact e
  obtain ⟨x,y,z,⟨g,hg⟩,_,hz⟩ :=
    reduction S h₁ h₂ h₃ h₄ _ _ _ ⟨1,rfl⟩ (on_sheet w)
  exact ⟨g,(show Z (g • w) = z from congrFun hg 2).le.trans hz.le⟩
end Length82
#print axioms Length82.reduce_orbit
