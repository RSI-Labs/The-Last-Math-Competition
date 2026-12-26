import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
namespace Packing325

def BoxBound (s : ℝ) (E : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∃ F : Finset ℝ,
    E ⊆ (⋃ x ∈ F, Set.Icc (x-r) (x+r)) ∧ (F.card : ℝ) * r ^ s ≤ C

/-- Critical exponent formulation of modified upper box dimension. -/
def exponents (A : Set ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ E : ℕ → Set ℝ, A ⊆ ⋃ i, E i ∧ ∀ i, BoxBound s (E i)}

noncomputable def packingDim (A : Set ℝ) : ℝ := sInf (exponents A)

theorem thin {E : Set ℝ} {s : ℝ} (hs : s < 1) (hE : BoxBound s E)
    (length_bound : ∀ {a b r : ℝ}, 0 < r → ∀ F : Finset ℝ,
      Set.Icc a b ⊆ (⋃ x ∈ F, Set.Icc (x-r) (x+r)) → b-a ≤ (F.card : ℝ) * (2*r)) :
    IsNowhereDense E := by
  obtain ⟨C,hC,h⟩ := hE
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rw [Real.ball_eq_Ioo] at hsub
  let t := min (1/2 : ℝ) (δ / (4*C))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hpos : 0 < 1-s := sub_pos.mpr hs
  let r := t ^ (1-s)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr1 : r < 1 := Real.rpow_lt_one ht.le ht1 (inv_pos.mpr hpos)
  have he : r ^ (1-s) = t := Real.rpow_inv_rpow ht.le hpos.ne'
  obtain ⟨F,hF,hcard⟩ := h r hr hr1
  have hc := closure_minimal hF (isClosed_biUnion_finset fun _ _ => isClosed_Icc)
  have hI : Set.Icc (x-δ/2) (x+δ/2) ⊆ Set.Ioo (x-δ) (x+δ) := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl := length_bound hr F (hI.trans (hsub.trans (interior_subset.trans hc)))
  have hprod : r ^ s * t = r := by
    rw [← he,← Real.rpow_add hr,show s+(1-s) = 1 by ring,Real.rpow_one]
  have hct := mul_le_mul_of_nonneg_right hcard ht.le
  rw [mul_assoc,hprod] at hct
  have htδ : t * (4*C) ≤ δ := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right _ _)
  nlinarith

theorem full_of_residual {A : Set ℝ} (hA : A ∈ residual ℝ)
    (length_bound : ∀ {a b r : ℝ}, 0 < r → ∀ F : Finset ℝ,
      Set.Icc a b ⊆ (⋃ x ∈ F, Set.Icc (x-r) (x+r)) → b-a ≤ (F.card : ℝ) * (2*r))
    (intervals : ∀ a b : ℝ, BoxBound 1 (Set.Icc a b)) :
    packingDim A = 1 := by
  have hi : (1 : ℝ) ∈ exponents A := by
    refine ⟨zero_le_one,fun i => Set.Icc (-(i : ℝ)) i,?_,fun _ => intervals _ _⟩
    intro x _
    obtain ⟨i,hi⟩ := exists_nat_gt |x|
    exact Set.mem_iUnion.mpr ⟨i,abs_le.mp hi.le⟩
  have hl : ∀ s ∈ exponents A, 1 ≤ s := by
    rintro s ⟨_,E,hsub,hE⟩
    by_contra! hs
    exact not_isMeagre_of_mem_residual hA ((isMeagre_iUnion fun i =>
      (thin hs (hE i) length_bound).isMeagre).mono hsub)
  exact le_antisymm (csInf_le ⟨1,hl⟩ hi) (le_csInf ⟨1,hi⟩ hl)
end Packing325
