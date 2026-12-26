import Isolate9497
import Mathlib.Data.Nat.Choose.Sum

namespace Warning9497
open Finset MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K] [Fintype K] [DecidableEq K]

theorem support_bound (power : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card K →
    Fintype.card K ^ (k - 1) ≤ k ^ (Fintype.card K - 1))
    (T : Finset (σ → K)) (ht : T.Nonempty) (Q : MvPolynomial σ K)
    (hs : ∀ x, x ∈ T ↔ eval x Q ≠ 0) (D : ℕ)
    (hd : Q.totalDegree ≤ (Fintype.card K - 1) * D) :
    Fintype.card K ^ (Fintype.card σ - D) ≤ T.card := by
  classical
  let q := Fintype.card K
  let n := Fintype.card σ
  obtain ⟨u,hu,P,hp,hz,hcost⟩ := isolate power T ht
  have hlo : n * (q - 1) ≤ (P * Q).totalDegree := by
    have h := Grid9492.grid_bound (fun _ : σ => (univ : Finset K)) u
      (fun _ => mem_univ _) (P * Q) (by rw [map_mul]; exact mul_ne_zero hp ((hs u).mp hu))
      (by
        intro x _ hx
        rw [map_mul]
        by_cases h : x ∈ T
        · rw [hz x h hx,zero_mul]
        · rw [not_ne_iff.mp (fun e => h ((hs x).mpr e)),mul_zero])
    simpa [n,q] using h
  have hdeg : (n - D) * (q - 1) ≤ P.totalDegree := by
    rw [Nat.sub_mul]
    apply Nat.sub_le_iff_le_add.mpr
    exact hlo.trans ((totalDegree_mul _ _).trans
      (Nat.add_le_add_left (hd.trans_eq (Nat.mul_comm _ _)) _))
  have hq : 1 < q := Fintype.one_lt_card
  by_contra! hn
  have hlt := Nat.pow_lt_pow_left hn (show q - 1 ≠ 0 by omega)
  rw [← pow_mul] at hlt
  exact hlt.not_ge ((Nat.pow_le_pow_right hq.le hdeg).trans hcost)

theorem binomial_count (q m : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ range (m + 1), (q - 1)^k * Nat.choose m k = q^m := by
  simpa [Nat.sub_add_cancel hq] using (add_pow (q-1) 1 m).symm

end Warning9497
