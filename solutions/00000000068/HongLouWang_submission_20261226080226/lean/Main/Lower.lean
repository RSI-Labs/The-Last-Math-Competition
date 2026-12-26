import Main.Blocks
import Main.Jet
import Main.Lift
import Main.RootCount
import Main.Ratio
import Main.Upper

namespace TLMC.P00000000068
noncomputable section
open Finset MvPolynomial

variable {F : Type} [Field F] [Fintype F] {n r : ℕ}

omit [Fintype F] in
lemma graph_line {S : Finset ((Fin n → F) × F)} (hS : Kakeya S) (v : Fin n → F) :
    ∃ a : Fin n → F, ∀ t : F, (a + t • v, t) ∈ S := by
  obtain ⟨⟨b, z⟩, hb⟩ := hS (v, 1) (by simp)
  refine ⟨b - z • v, fun t ↦ ?_⟩
  convert hb (t - z) using 1
  ext j
  · simp [sub_smul]
    abel
  · simp

def poly (c : Slots n r (Fintype.card F) → F) : MP F n :=
  ∑ d ∈ range (Fintype.card F * (2*r+n)), lift d (block c d)

lemma poly_sub (c e : Slots n r (Fintype.card F) → F) : poly (c-e) = poly c - poly e := by
  have ls (d : ℕ) (g h : MvPolynomial (Fin n) F) : lift d (g-h) = lift d g - lift d h := by
    rw [eq_sub_iff_add_eq, ← lift_add, sub_add_cancel]
  simp only [poly, block_sub, ls, sum_sub_distrib]

lemma truncate_poly (c : Slots n r (Fintype.card F) → F) (x : Slots n r (Fintype.card F))
    (hc : ∀ y, c y ≠ 0 → level y ≤ level x) :
    poly c = ∑ d ∈ range (level x + 1), lift d (block c d) := by
  have hd := (good_lt (level_spec x)).trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine (sum_subset (range_mono hd) ?_).symm
  intro d _ h
  rw [block_zero_above c _ hc d (by simp only [mem_range] at h; omega)]
  ext1 k
  simp [coeff_lift]

/-- The line coefficient has the expected highest term coming from the last block. -/
lemma top_on_line (c : Slots n r (Fintype.card F) → F) (x : Slots n r (Fintype.card F))
    (hc : ∀ y, c y ≠ 0 → level y ≤ level x) (a v : Fin n → F) (k : Fin n → ℕ)
    (hk : gridWeight k ≤ level x) :
    let p := (line (poly c) a v).coeff (Finsupp.equivFunOnFinite.symm k)
    p.natDegree ≤ level x - gridWeight k ∧
      p.coeff (level x - gridWeight k) =
        (gridShift v (block c (level x))).coeff (Finsupp.equivFunOnFinite.symm k) := by
  let u := Finsupp.equivFunOnFinite.symm k
  let b (d : ℕ) := (line (lift d (block c d)) a v).coeff u
  have he : (line (poly c) a v).coeff u = ∑ d ∈ range (level x + 1), b d := by
    rw [truncate_poly c x hc]
    simp only [line, map_sum, coeff_sum, b]
  have ht (d : ℕ) (h : gridWeight k ≤ d) :
      (b d).natDegree ≤ d - gridWeight k ∧
        (b d).coeff (d - gridWeight k) = (gridShift v (block c d)).coeff u :=
    lift_line_top d _ a v u (block_deg c d) h
  have hz (d : ℕ) (h : d < gridWeight k) : b d = 0 :=
    lift_line_zero d _ a v u (block_deg c d) h
  change ((line (poly c) a v).coeff u).natDegree ≤ _ ∧
    ((line (poly c) a v).coeff u).coeff _ = _
  rw [he]
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
    rw [mem_range] at hd
    rcases lt_or_ge d (gridWeight k) with h|h
    · simp [hz d h]
    exact (ht d h).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem (level x) (mem_range.mpr (by omega))]
    · exact (ht _ hk).2
    intro d hd hne
    rw [mem_range] at hd
    rcases lt_or_ge d (gridWeight k) with h|h
    · simp [hz d h]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((ht d h).1.trans_lt (by omega))

/-- The jet map records all Taylor coefficients of order strictly less than `2*r+n`. -/
def jets (S : Finset ((Fin n → F) × F)) (r : ℕ) (c : Slots n r (Fintype.card F) → F) :
    (S × W n (2*r+n) (2*r+n)) → F := fun z ↦
  ((translate (poly c) z.1.val.1 z.1.val.2).coeff
    (Finsupp.equivFunOnFinite.symm z.2.1.val)).coeff z.2.2.val

lemma jets_sub (S : Finset ((Fin n → F) × F)) (c e : Slots n r (Fintype.card F) → F) :
    jets S r (c-e) = jets S r c - jets S r e := by
  funext z
  simp [jets, poly_sub, translate]

lemma order_bound {k D m q : ℕ} (hq : 0 < q) (hk : k < m - D / q) : D < q * (m-k) := by
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul hq]
  generalize D / q = a at hk ⊢
  omega

lemma jets_kernel {S : Finset ((Fin n → F) × F)} (hS : Kakeya S)
    (c : Slots n r (Fintype.card F) → F) (hc : jets S r c = 0) : c = 0 := by
  classical
  by_contra hn
  let s := univ.filter fun y ↦ c y ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hn
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  obtain ⟨x, hx, hmax⟩ := exists_max_image s level hs
  have htop (y) (hy : c y ≠ 0) := hmax y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  have hq := Fintype.card_pos (α := F)
  let h := min (level x + 1) (2*r+n-level x / Fintype.card F)
  have hz (v : Fin n → F) (k : Fin n → ℕ) (hk : gridWeight k < h) :
      (gridShift v (block c (level x))).coeff (Finsupp.equivFunOnFinite.symm k) = 0 := by
    obtain ⟨a, ha⟩ := graph_line hS v
    obtain ⟨hk₁, hk₂⟩ := lt_min_iff.mp hk
    obtain ⟨hdeg, hcoeff⟩ := top_on_line c x htop a v k (Nat.le_of_lt_succ hk₁)
    have hdeg' := (hdeg.trans (Nat.sub_le _ _)).trans_lt (order_bound hq hk₂)
    have he : (line (poly c) a v).coeff (Finsupp.equivFunOnFinite.symm k) = 0 := by
      apply zero_of_jets _ _ hdeg'
      intro t l hl
      refine line_comp_low (poly c) a v t (2*r+n) ?_ k l ?_
      · intro i j hij
        exact congrFun hc (⟨(a + t • v, t), ha t⟩, ⟨⟨i, by omega⟩, ⟨j, by change j < 2*r+n - ∑ l, i l; omega⟩⟩)
      · unfold gridWeight at hl
        omega
    rw [← hcoeff, he, Polynomial.coeff_zero]
  have hrows (i) (hi : i ∈ rows n r (Fintype.card F) (level x)) : gridWeight i < h :=
    good_order (mem_rows.mp hi) hq
  have hz' := grid_detect h _ hrows (readAt c (level x)) hz x.1.1.val
    (mem_rows.mpr (level_spec x)) x.2
  exact (mem_filter.mp hx).2 ((readAt_level c x).symm.trans hz')

/-- Count the coefficients at a fixed auxiliary multiplicity. -/
lemma finite_bound {S : Finset ((Fin n → F) × F)} (hS : Kakeya S) (r : ℕ) (hr : 0 < r) :
    2 * Fintype.card F ^ (n + 1) * (r + n).choose (n + 1) ≤
      S.card * (2 * r + 2 * n).choose (n + 1) := by
  classical
  have hinj : Function.Injective (jets S r) := by
    intro c e he
    exact sub_eq_zero.mp (jets_kernel hS (c-e) ((jets_sub S c e).trans (sub_eq_zero.mpr he)))
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fun, Nat.pow_le_pow_iff_right Fintype.one_lt_card,
    slots_card n r _ hr, Fintype.card_prod, Fintype.card_coe, card_W_diag _ _ (by omega),
    show 2*r+n+n = 2*r+2*n by omega] at hh
  exact hh

theorem lower (n : ℕ) (F : Type) [Field F] [Fintype F] (S : Finset ((Fin n → F) × F))
    (hS : Kakeya S) : (Fintype.card F : ℝ)^(n+1) / 2^n ≤ S.card :=
  ratio_lower n _ _ (finite_bound hS)

end
end TLMC.P00000000068
