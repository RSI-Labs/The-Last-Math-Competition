import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Star3166
open Finset
noncomputable section
variable {n : ℕ}

def starQ (c : ℝ) (x : Fin n → ℝ) := ∑ i, (c - x i)^2
def approxQ (w : Fin n → ℝ) (E : (Fin n → ℝ) → ℝ) (c : ℝ) (x : Fin n → ℝ) :=
  (∑ i, w i * (c - x i)^2) + E x

def Spectral (w : Fin n → ℝ) (E : (Fin n → ℝ) → ℝ) (ε : ℝ) :=
  ∀ c x, (1-ε)*starQ c x ≤ approxQ w E c x ∧ approxQ w E c x ≤ (1+ε)*starQ c x

def neighbors (w : Fin n → ℝ) := univ.filter (fun i => w i ≠ 0)

theorem bound (w : Fin n → ℝ) (E : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (h0 : E 0 = 0) (hn : ∀ x, 0 ≤ E x) (h : Spectral w E ε) :
    (1-ε)*n ≤ (neighbors w).card * (1+ε) := by
  have hc : (1-ε)*n ≤ ∑ i, w i := by
    simpa [starQ,approxQ,h0] using (h 1 0).1
  have hw (i : Fin n) : w i ≤ 1+ε := by
    let x : Fin n → ℝ := fun j => if j=i then 1 else 0
    have hx : starQ 0 x = 1 := by simp [starQ,x,ite_pow]
    have hy : approxQ w E 0 x = w i + E x := by simp [approxQ,x,ite_pow,mul_ite]
    have he := (h 0 x).2
    rw [hx,hy,mul_one] at he
    linarith [hn x]
  calc
    _ ≤ ∑ i, w i := hc
    _ = ∑ i ∈ neighbors w, w i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      simpa [neighbors] using hni
    _ ≤ ∑ _i ∈ neighbors w, (1+ε) := sum_le_sum fun i _ => hw i
    _ = _ := by simp

theorem disproof (d : ℕ) (w : Fin (3*d+1) → ℝ)
    (E : (Fin (3*d+1) → ℝ) → ℝ) (h0 : E 0 = 0) (hn : ∀ x, 0 ≤ E x)
    (h : Spectral w E (1/2)) : d < (neighbors w).card := by
  have b := bound w E (1/2) h0 hn h
  push_cast at b
  exact_mod_cast (show (d : ℝ) < (neighbors w).card by linarith)

theorem subgraph (w : Fin n → ℝ) (ε : ℝ) (he : ε < 1)
    (h : Spectral w 0 ε) (i : Fin n) : 0 < w i := by
  let x : Fin n → ℝ := fun j => if j=i then 1 else 0
  have hx : starQ 0 x = 1 := by simp [starQ,x,ite_pow]
  have hy : approxQ w 0 0 x = w i := by simp [approxQ,x,ite_pow,mul_ite]
  have hi := (h 0 x).1
  rw [hx,hy,mul_one] at hi
  linarith

#print axioms bound
#print axioms subgraph
#print axioms disproof
end
end Star3166
