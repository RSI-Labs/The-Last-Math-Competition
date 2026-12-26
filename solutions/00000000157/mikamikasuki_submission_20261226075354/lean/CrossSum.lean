import Assembly
import SeamPerm
namespace Rings157
variable {n : ℕ}

def forward (i : Fin n) :=
  bridges.map (Prod.map (seamVertex (k := n+1) i) (seamVertex (k := n+1) i))

theorem lateral_count_split (i : Fin n) (a b : Site (n+1)) :
    (faceDarts (lateralFaces.map (List.map (seamVertex (k := n+1) i)))).count (a,b) =
      (capBottom i.castSucc).count (a,b) + (capTop i.succ).count (a,b) +
        ((forward i).count (a,b) + (forward i).count (b,a)) := by
  have hp := mapped_seam_parts (k := n+1) i
  rw [hp.count_eq (a,b), List.count_append, List.count_append, List.count_append,
    Nat.add_assoc (_ + _)]
  have h : (forward i |>.map Prod.swap).count (a,b) = (forward i).count (b,a) :=
    List.count_map_of_injective (forward i) Prod.swap Prod.swap_injective (b,a)
  rw [← h]
  rfl

theorem sum_cross (a b : Site (n+1)) :
    (∑ i : Fin n, if a.1 = i.castSucc ∧ b.1 = i.succ ∧ across a.2 b.2 then 1 else 0) =
    if a.1.val + 1 = b.1.val ∧ across a.2 b.2 then 1 else (0 : ℕ) := by
  by_cases ha : a.1.val < n
  · let j : Fin n := ⟨a.1.val,ha⟩
    rw [Finset.sum_eq_single j]
    · have h : a.1 = j.castSucc := Fin.ext rfl
      have he : b.1 = j.succ ↔ a.1.val + 1 = b.1.val := by
        rw [Fin.ext_iff, Fin.val_succ]; exact eq_comm
      simp only [h, true_and, he]
    · intro i _ hi
      have h : a.1 ≠ i.castSucc := fun e => hi (Fin.ext (congrArg Fin.val e).symm)
      simp [h]
    · simp
  · have h : ∀ i : Fin n, a.1 ≠ i.castSucc := by
      intro i; rw [Ne, Fin.ext_iff, Fin.val_castSucc]; omega
    have he : a.1.val + 1 ≠ b.1.val := by omega
    simp [h, he]
end Rings157
