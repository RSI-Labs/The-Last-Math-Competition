import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Orbit985
namespace Orbit985
open scoped ComplexConjugate
noncomputable section

def coord (v : V) (i : Fin 3) := if i = 0 then v.1 else if i = 1 then v.2.1 else v.2.2

def entry (p : ℂ) (i j : Fin 3) :=
  ∑ a : Fin 3, coord (row a p) i * conj (coord (row a p) j)

theorem frame (w z : ℂ) (hw : ‖w‖ = 1) (hs : 1+w+w^2=0) (hz : ‖z‖ = 1)
    (i j : Fin 3) :
    (∑ b : Fin 3, entry (z*w^b.val) i j) = if i=j then 6 else 0 := by
  have hu (p : ℂ) (h : ‖p‖ = 1) : p * conj p = 1 := by rw [mul_comm,unit p h]
  have h0 : z + z*w + z*w^2 = 0 := by
    simpa [mul_add] using congrArg (fun x => z*x) hs
  have h1 := congrArg (starRingEnd ℂ) h0
  simp only [map_add,map_zero] at h1
  have aux (p : ℂ) (h : ‖p‖ = 1) (a b : Fin 3) :
      entry p a b = if a=b then 2 else
        if (a,b) ∈ ([(0,1),(1,2),(2,0)] : List (Fin 3 × Fin 3)) then -conj p else -p := by
    fin_cases a <;> fin_cases b <;>
      norm_num [entry, Fin.sum_univ_three, coord,row,show (2:Fin 3) ≠ 0 by decide,
        show (2:Fin 3) ≠ 1 by decide, hu p h] <;> simp +decide
  rw [Fin.sum_univ_three, aux _ (by simp [hz]) i j, aux _ (by simp [hw,hz]) i j, aux _ (by simp [norm_pow,hw,hz]) i j]
  simp only [map_mul,map_pow] at h1
  split_ifs <;> norm_num <;> first | linear_combination -h0 | linear_combination -h1
end
end Orbit985
