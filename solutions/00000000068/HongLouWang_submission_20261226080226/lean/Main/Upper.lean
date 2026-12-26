import Mathlib

namespace TLMC.P00000000068

/-- A finite set containing an affine line in every nonzero direction. -/
def Kakeya {n : ℕ} {F : Type} [Field F] (S : Finset ((Fin n → F) × F)) : Prop :=
  ∀ v : (Fin n → F) × F, v ≠ 0 → ∃ a : (Fin n → F) × F, ∀ t : F, a + t • v ∈ S

open Finset

/-- Each value of the quadratic has a paired preimage, except possibly at its fixed point. -/
private theorem quadratic_card {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (t : F) (ht : t ≠ 0) :
    (univ.image (fun x : F ↦ x ^ 2 + t * x)).card * 2 ≤ Fintype.card F + 1 := by
  classical
  let f (x : F) := x ^ 2 + t * x
  let g (x : F) := -t - x
  have hfg (x : F) : f (g x) = f x := by
    dsimp [f, g]
    ring
  have hg : Function.Injective g := sub_right_injective
  have hs : Set.SurjOn f Set.univ ↑((univ : Finset F).image f) := by
    simpa only [coe_image, coe_univ] using Set.surjOn_image f Set.univ
  obtain ⟨r, -, hi, hr⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hc : ((univ : Finset F).image f).card = r.card :=
    hr ▸ Finset.card_image_iff.mpr hi
  have hfix {x : F} (hx : g x = x) : (2 : F) * x = -t := by
    dsimp [g] at hx
    linear_combination -hx
  have hInter : (r ∩ r.image g).card ≤ 1 := by
    have hmem {x : F} (hx : x ∈ r ∩ r.image g) : g x = x := by
      obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      obtain ⟨y, hy, hgy⟩ := mem_image.mp hx'
      have hxy : x = y := hi hx hy (hgy ▸ hfg y)
      simpa only [hxy] using hgy
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have h2 : (2 : F) ≠ 0 := by
      intro h
      apply ht
      simpa [h] using (hfix (hmem hx)).symm
    exact mul_left_cancel₀ h2 ((hfix (hmem hx)).trans (hfix (hmem hy)).symm)
  have hu := Finset.card_union_add_card_inter r (r.image g)
  rw [Finset.card_image_of_injective _ hg] at hu
  change ((univ : Finset F).image f).card * 2 ≤ Fintype.card F + 1
  rw [hc]
  have hU := Finset.card_le_univ (r ∪ r.image g)
  omega

/-- Quadratic slices at nonzero heights, together with the entire horizontal hyperplane. -/
theorem upper (n : ℕ) (F : Type) [Field F] [Fintype F] :
    ∃ S : Finset ((Fin n → F) × F), Kakeya S ∧
      S.card * 2 ^ n ≤ Fintype.card F * (Fintype.card F + 1) ^ n +
        2 ^ n * (Fintype.card F) ^ n := by
  classical
  let q := Fintype.card F
  let values (t : F) := univ.image (fun x : F ↦ x ^ 2 + t * x)
  let slice (t : F) := (Fintype.piFinset fun _ : Fin n ↦ values t) ×ˢ {t}
  let heights := (univ : Finset F).erase 0
  let base : Finset ((Fin n → F) × F) := univ ×ˢ {0}
  refine ⟨heights.biUnion slice ∪ base, ?_, ?_⟩
  · intro v _
    refine ⟨(fun i ↦ (v.1 i / v.2) ^ 2, 0), fun t ↦ ?_⟩
    by_cases h : t * v.2 = 0
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, by simpa using h⟩)
    have hv : v.2 ≠ 0 := right_ne_zero_of_mul h
    refine mem_union_left _ (mem_biUnion.mpr ⟨t * v.2, by simp [heights, h], ?_⟩)
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, by simp⟩
    refine mem_image.mpr ⟨v.1 i / v.2, mem_univ _, ?_⟩
    change (v.1 i / v.2) ^ 2 + t * v.2 * (v.1 i / v.2) =
      (v.1 i / v.2) ^ 2 + t * v.1 i
    rw [mul_assoc, mul_div_cancel₀ _ hv]
  · have hs (t : F) (ht : t ∈ heights) : (slice t).card * 2 ^ n ≤ (q + 1) ^ n := by
      rw [show slice t = _ from rfl, card_product, card_singleton, mul_one,
        Fintype.card_piFinset_const, ← mul_pow]
      exact Nat.pow_le_pow_left (quadratic_card t (mem_erase.mp ht).1) n
    have hu : (heights.biUnion slice).card * 2 ^ n ≤ q * (q + 1) ^ n := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ _t ∈ heights, (q + 1) ^ n := Finset.sum_le_sum hs
        _ = heights.card * (q + 1) ^ n := by rw [sum_const, smul_eq_mul]
        _ ≤ q * (q + 1) ^ n := Nat.mul_le_mul_right _ (card_le_univ heights)
    have hb : base.card * 2 ^ n = 2 ^ n * q ^ n := by
      simp [base, q, Nat.mul_comm]
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [Nat.add_mul, hb]
    exact Nat.add_le_add_right hu _

end TLMC.P00000000068
