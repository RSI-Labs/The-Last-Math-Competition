import Family
import Lean.Elab.Tactic.Omega

namespace Rings157

/-- Residue class modulo three of the local block vertex. -/
def residue3 {k : ℕ} (v : Site k) : Fin 3 :=
  ⟨v.2.val % 3, Nat.mod_lt _ (by omega)⟩

def bottomMatch {k : ℕ} (i : Fin k) (t : Fin 3) : Site k :=
  (i, ⟨9 + t.val, by omega⟩)

def topMatch {k : ℕ} (i : Fin k) (hi : i.val + 1 < k) (t : Fin 3) : Site k :=
  (⟨i.val + 1, hi⟩, ⟨t.val, by omega⟩)

theorem bottomMatch_residue {k : ℕ} (i : Fin k) (t : Fin 3) :
    residue3 (bottomMatch i t) = t := by
  apply Fin.ext
  simp [residue3, bottomMatch]
  omega

theorem topMatch_residue {k : ℕ} (i : Fin k) (hi : i.val + 1 < k) (t : Fin 3) :
    residue3 (topMatch i hi t) = t := by
  apply Fin.ext
  simp [residue3, topMatch]

theorem matching_edge_adjacent {k : ℕ} (i : Fin k)
    (hi : i.val + 1 < k) (t : Fin 3) :
    Adj (bottomMatch i t) (topMatch i hi t) := by
  apply Or.inr
  apply Or.inl
  constructor
  · rfl
  · unfold across bottomMatch topMatch
    have ht : t.val < 3 := t.isLt
    have hbval : (bottomMatch i t).2.val = 9 + t.val := rfl
    have htval : (topMatch i hi t).2.val = t.val := rfl
    constructor
    · change 9 ≤ 9 + t.val
      omega
    · constructor
      · change t.val < 3
        omega
      · left
        simp

theorem exists_surviving_matching_edge {k : ℕ} (i : Fin k)
    (hi : i.val + 1 < k) (D : Finset (Site k)) (hD : D.card ≤ 2) :
    ∃ t : Fin 3,
      Adj (bottomMatch i t) (topMatch i hi t) ∧
        bottomMatch i t ∉ D ∧ topMatch i hi t ∉ D := by
  let bad : Finset (Fin 3) := D.image residue3
  have hbad : bad.card ≤ 2 := by
    dsimp [bad]
    exact (Finset.card_image_le).trans hD
  have hmiss : ∃ t : Fin 3, t ∉ bad := by
    by_contra h
    push_neg at h
    have hEq : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    have hcard : bad.card = 3 := by rw [hEq]; simp
    omega
  obtain ⟨t, ht⟩ := hmiss
  refine ⟨t, matching_edge_adjacent i hi t, ?_, ?_⟩
  · intro hleft
    have hmem : residue3 (bottomMatch i t) ∈ bad := by
      dsimp [bad]
      exact Finset.mem_image.mpr ⟨bottomMatch i t, hleft, rfl⟩
    exact ht (bottomMatch_residue i t ▸ hmem)
  · intro hright
    have hmem : residue3 (topMatch i hi t) ∈ bad := by
      dsimp [bad]
      exact Finset.mem_image.mpr ⟨topMatch i hi t, hright, rfl⟩
    exact ht (topMatch_residue i hi t ▸ hmem)

end Rings157
