import Mathlib

open scoped BigOperators

namespace TLMC.P00000000068

abbrev Idx (n r : ℕ) := {i : Fin n → ℕ // ∑ j, i j < r}

noncomputable instance (n r : ℕ) : Fintype (Idx n r) :=
  Fintype.ofInjective
    (fun i j ↦ (⟨i.val j, (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (i.val k))
      (Finset.mem_univ j)).trans_lt i.property⟩ : Fin r))
    (fun _ _ h ↦ Subtype.ext (funext (fun j ↦ congrArg Fin.val (congrFun h j))))

abbrev W (n r D : ℕ) := Σ i : Idx n r, Fin (D - ∑ j, i.val j)

private noncomputable def idxExact (n r : ℕ) (hr : 0 < r) :
    Idx n r ≃ {a : Fin (n + 1) → ℕ // ∑ j, a j = r - 1} where
  toFun i := ⟨Fin.cons (r - 1 - ∑ j, i.val j) i.val, by
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using
      Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.property)⟩
  invFun a := ⟨Fin.tail a.val, by
    have h := a.property
    rw [Fin.sum_univ_succ] at h
    change (∑ j : Fin n, a.val j.succ) < r
    omega⟩
  left_inv i := by
    apply Subtype.ext
    exact Fin.tail_cons (α := fun _ : Fin (n + 1) ↦ ℕ) (r - 1 - ∑ j, i.val j) i.val
  right_inv a := by
    apply Subtype.ext
    change Fin.cons (r - 1 - ∑ j : Fin n, a.val j.succ) (Fin.tail a.val) = a.val
    have h := a.property
    rw [Fin.sum_univ_succ] at h
    rw [show r - 1 - (∑ j : Fin n, a.val j.succ) = a.val 0 by omega]
    exact Fin.cons_self_tail _

/-- Stars and bars, with a slack coordinate to turn the inequality into an equality. -/
theorem card_idx (n r : ℕ) (hr : 0 < r) : Fintype.card (Idx n r) = (r - 1 + n).choose n := by
  calc
    Fintype.card (Idx n r) = Fintype.card (Sym (Fin (n + 1)) (r - 1)) :=
      Fintype.card_congr ((idxExact n r hr).trans (Sym.equivNatSumOfFintype _ _).symm)
    _ = (r - 1 + n).choose (r - 1) := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      congr 1
      omega
    _ = (r - 1 + n).choose n := Nat.choose_symm_add

private def wDiagEquiv (n r : ℕ) : W n r r ≃ Idx (n + 1) r where
  toFun x := ⟨Fin.cons x.2.val x.1.val, by
    have hi := x.1.property
    have hk := x.2.isLt
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    omega⟩
  invFun a :=
    have h : a.val 0 + (∑ j : Fin n, a.val j.succ) < r := by
      simpa only [Fin.sum_univ_succ] using a.property
    ⟨⟨Fin.tail a.val, show (∑ j : Fin n, a.val j.succ) < r by omega⟩,
      ⟨a.val 0, show a.val 0 < r - ∑ j : Fin n, a.val j.succ by omega⟩⟩
  left_inv x := by
    obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := x
    apply Sigma.ext
    · apply Subtype.ext
      exact Fin.tail_cons (α := fun _ : Fin (n + 1) ↦ ℕ) k i
    · have h := Fin.tail_cons (α := fun _ : Fin (n + 1) ↦ ℕ) k i
      apply (Fin.heq_ext_iff (congrArg (fun a : Fin n → ℕ ↦ r - ∑ j, a j) h)).2
      exact Fin.cons_zero (α := fun _ : Fin (n + 1) ↦ ℕ) k i
  right_inv a := by
    apply Subtype.ext
    exact Fin.cons_self_tail a.val

/-- The extra bounded coordinate is equivalent to adding another index coordinate. -/
theorem card_W_diag (n r : ℕ) (hr : 0 < r) : Fintype.card (W n r r) = (r + n).choose (n + 1) := by
  rw [Fintype.card_congr (wDiagEquiv n r), card_idx (n + 1) r hr]
  congr 1
  omega

private theorem card_add (n r D : ℕ) (hrD : r ≤ D) :
    Fintype.card (W n r D) + Fintype.card (Σ i : Idx n r, Fin (∑ j, i.val j)) =
      Fintype.card (Idx n r) * D := by
  simp only [W, Fintype.card_sigma, Fintype.card_fin, ← Finset.sum_add_distrib]
  apply Finset.sum_const_nat
  intro i _
  exact Nat.sub_add_cancel (i.property.le.trans hrD)

end TLMC.P00000000068
