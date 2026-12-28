import Gap.Graph
import Gap.Counting
import Gap.Bounds

namespace DPGap

open Sum
abbrev Vert (m t : Nat) := Sum (Fin m) (Fin t)

def cross {m t : Nat} : Vert m t → Vert m t → Prop
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False

/-- The simple complete bipartite graph with part sizes m and t. -/
def bip (m t : Nat) : Graph (Vert m t) where
  adj := cross
  symm := by intro x y; cases x <;> cases y <;> exact id
  loopless := by intro x; cases x <;> exact id

variable {m t q : Nat}

theorem bipOrder (m t : Nat) : HasOrder (Vert m t) (m+t) := by
  let f : Vert m t → Fin (m+t) := Sum.elim
    (fun x => ⟨x.val, by omega⟩) (fun y => ⟨m+y.val, by omega⟩)
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    have eq := congrArg Fin.val h
    cases x <;> cases y <;> simp [f] at eq ⊢ <;> first | apply Fin.ext; omega | omega
  · intro i
    by_cases h : i.val < m
    · exact ⟨inl ⟨i.val, h⟩, Fin.ext rfl⟩
    refine ⟨inr ⟨i.val-m, by omega⟩, Fin.ext ?_⟩
    change m + (i.val - m) = i.val
    omega

theorem bipChromatic (hm : 0 < m) (ht : 0 < t) : Chromatic (bip m t) 2 := by
  constructor
  · refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
    intro x y
    cases x <;> cases y <;> simp [bip, cross]
  · rintro r ⟨c, hc⟩
    have ne := hc (inl ⟨0,hm⟩) (inr ⟨0,ht⟩) trivial
    omega

private theorem addCancel (a b s : Fin q) (h : a + s = b + s) : a = b := by
  have reduce (x : Fin q) : (x + s).val = x.val + s.val ∨
      (x + s).val + q = x.val + s.val := by
    rw [Fin.val_add]
    by_cases lt : x.val + s.val < q
    · exact .inl (Nat.mod_eq_of_lt lt)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have ha := reduce a
  have hb := reduce b
  omega

/-- On edge ij the color a on the left conflicts with a+s(i,j) on the right. -/
def shifted (s : Fin m → Fin t → Fin q) : Cover (bip m t) q where
  ban x y a b := match x,y with
    | .inl i, .inr j => b = a + s i j
    | .inr j, .inl i => a = b + s i j
    | _, _ => False
  edge := by
    intro x y a b h
    cases x <;> cases y <;> first | exact h | trivial
  symm := by
    intro x y a b h
    cases x <;> cases y <;> exact h
  matching := by
    intro x y a b b' h h'
    cases x <;> cases y
    · exact False.elim h
    · exact Eq.trans h (Eq.symm h')
    · exact addCancel _ _ _ (Eq.trans (Eq.symm h) h')
    · exact False.elim h

theorem obstruct (q : Nat) (hq : 0 < q) :
    ¬ DPColorable (bip (side q) (side q)) q := by
  intro h
  by_cases large : 2 ≤ q
  · obtain ⟨s, block⟩ := badShift q (side q) large (countBound q large)
    obtain ⟨c, hc⟩ := h (shifted s)
    obtain ⟨i, j, conflict⟩ := block (fun i => c (inl i)) (fun j => c (inr j))
    exact hc (inl i) (inr j) conflict
  have pos := sidePositive hq
  exact large ((bipChromatic pos pos).2 q (ordinary_of_dp h))

/-- When the second part is empty there are no constraints. -/
theorem emptyRight (m : Nat) (hq : 0 < q) : DPColorable (bip m 0) q := by
  intro C
  refine ⟨fun _ => ⟨0, hq⟩, ?_⟩
  intro x y h
  have e := C.edge h
  cases x with
  | inr u => exact Fin.elim0 u
  | inl _ =>
    cases y with
    | inr v => exact Fin.elim0 v
    | inl _ => exact e

def keep : Vert m t → Vert m (t+1)
  | .inl i => .inl i
  | .inr j => .inr j.succ

/-- Delete right vertex zero. A q-color guarantee on the remainder
gives a (q+1)-color guarantee on the original graph. -/
theorem addRight (h : DPColorable (bip m t) q) : DPColorable (bip m (t+1)) (q+1) := by
  intro C
  let z : Vert m (t+1) := inr 0
  let E (x : Vert m t) := available C z (keep x) 0
  let e (x : Vert m t) := Classical.choose (E x)
  have spec (x : Vert m t) := Classical.choose_spec (E x)
  have induced (x y : Vert m t) : (bip m (t+1)).adj (keep x) (keep y) →
      (bip m t).adj x y := by cases x <;> cases y <;> exact id
  obtain ⟨c, hc⟩ := restrictLists h C keep induced e (fun x => (spec x).1)
  let d := fun x => e x (c x)
  let f : Vert m (t+1) → Fin (q+1) :=
    Sum.elim (fun i => d (inl i)) (Fin.cases (motive := fun _ => Fin (q+1)) 0
      (fun j => d (inr j)))
  have old (x : Vert m t) : f (keep x) = d x := by
    cases x <;> simp [keep, f]
  have casesV (x : Vert m (t+1)) : x = z ∨ ∃ u : Vert m t, x = keep u := by
    cases x with
    | inl i => exact .inr ⟨inl i, rfl⟩
    | inr j =>
      cases j using Fin.cases with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨inr i, rfl⟩
  refine ⟨f, ?_⟩
  intro x y bad
  rcases casesV x with rfl | ⟨u, rfl⟩ <;> rcases casesV y with rfl | ⟨v, rfl⟩
  · exact (bip m (t+1)).loopless _ (C.edge bad)
  · rw [old] at bad
    exact (spec v).2 (c v) bad
  · rw [old] at bad
    exact (spec u).2 (c u) (C.symm bad)
  · rw [old, old] at bad
    exact hc u v bad

end DPGap
