import Main.Count
import Main.Grid

namespace TLMC.P00000000068
noncomputable section
open MvPolynomial Finset

variable {n r q : ℕ} {F : Type} [Field F] [Fintype F]

abbrev Slots (n r q : ℕ) :=
  (Σ i : Idx n r, Fin (2 * q * (r - gridWeight i.val))) × (Fin n → Fin q)

theorem slots_card (n r q : ℕ) (hr : 0 < r) :
    Fintype.card (Slots n r q) = 2 * q^(n+1) * (r+n).choose (n+1) := by
  rw [← card_W_diag n r hr]
  unfold Slots W
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.mul_sum]
  unfold gridWeight
  ring

def Good (r q d : ℕ) (i : Fin n → ℕ) : Prop :=
  gridWeight i < r ∧ q * (gridWeight i + n) ≤ d ∧
    d - q * (gridWeight i + n) < 2 * q * (r - gridWeight i)

open scoped Classical in
def rows (n r q d : ℕ) : Finset (Fin n → ℕ) :=
  (univ.image fun i : Idx n r ↦ i.val).filter (Good r q d)

lemma mem_rows {d : ℕ} {i : Fin n → ℕ} : i ∈ rows n r q d ↔ Good r q d i := by
  classical
  exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr
    ⟨mem_image.mpr ⟨⟨i, h.1⟩, mem_univ _, rfl⟩, h⟩⟩

def slot (d : ℕ) (i : Fin n → ℕ) (b : Fin n → Fin q) (h : Good r q d i) : Slots n r q :=
  (⟨⟨i, h.1⟩, ⟨d - q * (gridWeight i + n), h.2.2⟩⟩, b)

open scoped Classical in
def readAt (c : Slots n r q → F) (d : ℕ) (i : Fin n → ℕ) (b : Fin n → Fin q) : F :=
  if h : Good r q d i then c (slot d i b h) else 0

def level (x : Slots n r q) := q * (gridWeight x.1.1.val + n) + x.1.2.val

lemma level_spec (x : Slots n r q) : Good r q (level x) x.1.1.val := by
  refine ⟨x.1.1.property, Nat.le_add_right _ _, ?_⟩
  simp [level]

lemma good_lt {d : ℕ} {i : Fin n → ℕ} (h : Good r q d i) :
    d < q * (2*r+n-gridWeight i) := by
  obtain ⟨hi, ha, hb⟩ := h
  have he : q * (2*r+n-gridWeight i) =
      q * (gridWeight i+n) + 2*q*(r-gridWeight i) := by
    rw [show 2*r+n-gridWeight i = (gridWeight i+n) + 2*(r-gridWeight i) by omega]
    ring
  omega

omit [Fintype F] in
lemma readAt_level (c : Slots n r q → F) (x : Slots n r q) :
    readAt c (level x) x.1.1.val x.2 = c x := by
  rw [readAt, dite_eq_left (level_spec x)]
  congr 1
  rcases x with ⟨⟨i, z⟩, b⟩
  simp [slot, level]

lemma basis_deg (i : Fin n → ℕ) (b : Fin n → Fin (Fintype.card F)) :
    (gridBasis (F := F) i b).totalDegree ≤ Fintype.card F * (gridWeight i + n) := by
  have hq := Fintype.card_pos (α := F)
  unfold gridBasis
  rw [mul_add, mul_comm _ (gridWeight i), gridWeight, Finset.sum_mul]
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ ↦ ?_)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_sub _ _).trans ?_))
    simp
    exact hq
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa [mul_comm] using
      (sum_le_sum (s := univ) fun j _ ↦ (b j).isLt.le)

def block (c : Slots n r (Fintype.card F) → F) (d : ℕ) : MvPolynomial (Fin n) F :=
  ∑ i ∈ rows n r (Fintype.card F) d, ∑ b, C (readAt c d i b) * gridBasis i b

lemma block_deg (c : Slots n r (Fintype.card F) → F) (d : ℕ) : (block c d).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun i hi ↦ totalDegree_finsetSum_le fun b _ ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (basis_deg i b).trans (mem_rows.mp hi).2.1

lemma block_sub (c e : Slots n r (Fintype.card F) → F) (d : ℕ) :
    block (c - e) d = block c d - block e d := by
  classical
  have hh (i : Fin n → ℕ) (b : Fin n → Fin (Fintype.card F)) :
      readAt (c-e) d i b = readAt c d i b - readAt e d i b := by
    unfold readAt
    split <;> simp
  simp only [block, hh, map_sub, sub_mul, Finset.sum_sub_distrib]


lemma block_zero_above (c : Slots n r (Fintype.card F) → F) (D : ℕ)
    (hc : ∀ x, c x ≠ 0 → level x ≤ D) (d : ℕ) (hd : D < d) : block c d = 0 := by
  classical
  refine sum_eq_zero fun i hi ↦ sum_eq_zero fun b _ ↦ ?_
  have h := mem_rows.mp hi
  have hz : c (slot d i b h) = 0 := by
    by_contra hn
    have he : level (slot d i b h) = d := Nat.add_sub_of_le h.2.1
    exact hd.not_ge (he ▸ hc _ hn)
  simp [readAt, h, hz]

lemma good_order {i : Fin n → ℕ} {d : ℕ} (h : Good r q d i) (hq : 0 < q) :
    gridWeight i < min (d+1) (2*r+n-d/q) := by
  have hl : gridWeight i + n ≤ d := le_trans (Nat.le_mul_of_pos_left _ hq) h.2.1
  have hu : d / q < 2*r+n-gridWeight i := by
    rw [Nat.div_lt_iff_lt_mul hq, mul_comm]
    exact good_lt h
  generalize d / q = a at hu ⊢
  omega

end
end TLMC.P00000000068
