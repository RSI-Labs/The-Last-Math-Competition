import BridgeCount
import Mathlib.Data.List.Nodup
import CrossSum
import Family
namespace Rings157

theorem coverage_of_forward {n : ℕ}
    (hf : ∀ (i : Fin n) (a b : Site (n+1)), (forward i).count (a,b) =
      if a.1 = i.castSucc ∧ b.1 = i.succ ∧ across a.2 b.2 then 1 else 0)
    (a b : Site (n+1)) :
    (faceDarts (faces (n+1))).count (a,b) = if b ∈ neighbors a then 1 else 0 := by
  rw [assembly (a,b) _ (fun i => lateral_count_split i a b), row_total,
    Finset.sum_add_distrib]
  simp only [hf, sum_cross]
  have hn := (neighbors_iff a b).trans (graph_iff a b)
  unfold Adj at hn
  by_cases h : a.1 = b.1 ∧ TLMC157.adjacent a.2 b.2
  · have e := congrArg Fin.val h.1
    rw [if_pos h, if_pos (hn.mpr (.inl h)), if_neg (by omega), if_neg (by omega)]; decide
  · rw [if_neg h]
    by_cases l : a.1.val + 1 = b.1.val ∧ across a.2 b.2
    · rw [if_pos l, if_pos (hn.mpr (.inr (.inl l))), if_neg (by omega)]; decide
    · rw [if_neg l]
      by_cases r : b.1.val + 1 = a.1.val ∧ across b.2 a.2
      · rw [if_pos r, if_pos (hn.mpr (.inr (.inr r)))]; decide
      · have no : b ∉ neighbors a := fun m => (hn.mp m).elim h (fun e => e.elim l r)
        rw [if_neg r, if_neg no]; decide
end Rings157

namespace Rings157
theorem dart_coverage {k : ℕ} (a b : Site k) :
    (faceDarts (faces k)).count (a,b) = if b ∈ neighbors a then 1 else 0 := by
  cases k with
  | zero => exact Fin.elim0 a.1
  | succ n => exact coverage_of_forward forward_count a b

theorem darts_nodup (k : ℕ) : (faceDarts (faces k)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  rintro ⟨a,b⟩
  rw [dart_coverage]
  split <;> decide

theorem dart_mem {k : ℕ} (a b : Site k) :
    (a,b) ∈ faceDarts (faces k) ↔ b ∈ neighbors a := by
  rw [← List.count_pos_iff, dart_coverage]
  split <;> simp_all
end Rings157
#print axioms Rings157.dart_coverage
