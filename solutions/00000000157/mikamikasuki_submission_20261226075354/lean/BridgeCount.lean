import SeamPerm
import SimpleFaces

namespace Rings157

def localBridges : List (Fin 12 × Fin 12) :=
  [(9, 0), (9, 2), (10, 0), (10, 1), (11, 1), (11, 2)]

theorem local_bridge_count (u v : Fin 12) :
    localBridges.count (u, v) = if across u v then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> decide

def rowBridge {n : ℕ} (i : Fin n) (p : Fin 12 × Fin 12) : Site (n + 1) × Site (n + 1) :=
  ((i.castSucc, p.1), (i.succ, p.2))

theorem mapped_bridges_eq {n : ℕ} (i : Fin n) :
    bridges.map (Prod.map (seamVertex (k := n + 1) i)
      (seamVertex (k := n + 1) i)) = localBridges.map (rowBridge i) := by
  simp [bridges, localBridges, rowBridge, seamVertex, Fin.ext_iff]

theorem rowBridge_injective {n : ℕ} (i : Fin n) : Function.Injective (rowBridge i) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hu : u = u' := congrArg (fun x : Site (n + 1) × Site (n + 1) => x.1.2) h
  have hv : v = v' := congrArg (fun x : Site (n + 1) × Site (n + 1) => x.2.2) h
  exact Prod.ext hu hv

theorem forward_count {n : ℕ} (i : Fin n) (a b : Site (n + 1)) :
    (bridges.map (Prod.map (seamVertex (k := n + 1) i)
      (seamVertex (k := n + 1) i))).count (a, b) =
      if a.1 = i.castSucc ∧ b.1 = i.succ ∧ across a.2 b.2 then 1 else 0 := by
  rw [mapped_bridges_eq]
  by_cases ha : a.1 = i.castSucc
  · by_cases hb : b.1 = i.succ
    · have hpair : (a, b) = rowBridge i (a.2, b.2) := by
        apply Prod.ext
        · exact Prod.ext ha rfl
        · exact Prod.ext hb rfl
      rw [hpair, List.count_map_of_injective localBridges (rowBridge i)
        (rowBridge_injective i) (a.2, b.2)]
      simp [local_bridge_count, ha, hb]
    · have hnot : (a, b) ∉ localBridges.map (rowBridge i) := by
        intro hm
        rcases List.mem_map.mp hm with ⟨p, hp, heq⟩
        have hrow := congrArg (fun x : Site (n + 1) × Site (n + 1) => x.2.1) heq
        exact hb hrow.symm
      rw [List.count_eq_zero_of_not_mem hnot]
      simp [ha, hb]
  · have hnot : (a, b) ∉ localBridges.map (rowBridge i) := by
      intro hm
      rcases List.mem_map.mp hm with ⟨p, hp, heq⟩
      have hrow := congrArg (fun x : Site (n + 1) × Site (n + 1) => x.1.1) heq
      exact ha hrow.symm
    rw [List.count_eq_zero_of_not_mem hnot]
    simp [ha]

end Rings157
