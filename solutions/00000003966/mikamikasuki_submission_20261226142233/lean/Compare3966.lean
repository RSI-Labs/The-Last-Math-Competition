import Graph3966
namespace Graph3966
open Planar3966

def spine : Fin 6 ≃ Bool × Fin 3 where
  toFun i := (decide (3 ≤ i.val), ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
  invFun p := ⟨if p.1 then 3 + p.2.val else p.2.val, by split <;> omega⟩
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by rintro ⟨b,j⟩; cases b <;> fin_cases j <;> decide

theorem bipartite_upper : Fits K33 6 3 := by
  refine ⟨spine, fun i _ => (spine i).2, ?_⟩
  intro a b c d hab hbc hcd hac hbd he
  change (spine b).1 ≠ (spine d).1 at hbd
  change (spine a).2 = (spine b).2 at he
  apply hab.ne
  apply spine.injective
  refine Prod.ext ?_ he
  change decide (3 ≤ b.val) ≠ decide (3 ≤ d.val) at hbd
  change decide (3 ≤ a.val) = decide (3 ≤ b.val)
  simp only [Fin.lt_def] at hab hbc hcd
  by_cases hb : 3 ≤ b.val
  · exact (hbd ((decide_eq_true hb).trans (decide_eq_true (by omega)).symm)).elim
  · rw [decide_eq_false hb, decide_eq_false (by omega : ¬ 3 ≤ a.val)]
end Graph3966
