import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Recovery3174
open Matrix Module
noncomputable section
variable {n m : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ
abbrev Params (n : ℕ) := (Fin (n+1) → ℝ) × (Fin n → ℝ)
def e (i : Fin (n+1)) : ℝ := if i = 0 then 1 else 0
def crossMap (n : ℕ) : Params n →ₗ[ℝ] Mat n where
  toFun p := vecMulVec p.1 e - vecMulVec e (Fin.cons 0 p.2)
  map_add' p q := by
    ext i j
    cases j using Fin.cases <;> simp [vecMulVec_apply] <;> ring
  map_smul' a p := by
    ext i j
    cases j using Fin.cases <;> simp [vecMulVec_apply]; ring

def Recovers (A : Mat n →ₗ[ℝ] (Fin m → ℝ)) :=
  ∃ D : (Fin m → ℝ) → Mat n, ∀ X : Mat n, X.rank ≤ 1 → D (A X) = X

theorem lower (A : Mat n →ₗ[ℝ] (Fin m → ℝ)) (h : Recovers A) :
    n+1+n ≤ m := by
  obtain ⟨D,hD⟩ := h
  have hi : Function.Injective (A.comp (crossMap n)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    change A (vecMulVec p.1 e - vecMulVec e (Fin.cons 0 p.2)) = 0 at hp
    rw [map_sub, sub_eq_zero] at hp
    have he := congrArg D hp
    rw [hD _ (rank_vecMulVec_le _ _), hD _ (rank_vecMulVec_le _ _)] at he
    apply Prod.ext
    · funext i
      simpa [vecMulVec_apply,e] using congrArg (fun M : Mat n => M i 0) he
    · funext j
      simpa [vecMulVec_apply,e] using (congrArg (fun M : Mat n => M 0 j.succ) he).symm
  simpa [Params,finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi
#print axioms lower
end
end Recovery3174
