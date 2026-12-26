module

public import Mathlib

@[expose] public section

/-! # Affine Hermitian unital over a finite field of square order -/

namespace TLMC.P00000000053

open scoped Classical
open Finset Polynomial

namespace HermitianUnital

variable {F : Type} [Field F] [Fintype F] {q : ℕ} {s : F →+* F}

omit [Fintype F] in
private theorem root_bound (p : F[X]) (hp : p.natDegree = q) (hq : 0 < q)
    (S : Finset F) (h : ∀ x ∈ S, p.eval x = 0) : S.card ≤ q :=
  have hp' : p ≠ 0 := ne_zero_of_natDegree_gt (hp.symm ▸ hq : 0 < p.natDegree)
  (card_le_degree_of_subset_roots (Z := S) (p := p)
    (fun x hx ↦ (mem_roots hp').mpr (h x (mem_val.mp hx)))).trans_eq hp

/-- Every nonzero fixed value has a full fiber: all the root bounds must be sharp
because the nonzero elements of the field already exhaust their total capacity. -/
private theorem norm_bound (hq : 1 < q) (hc : Fintype.card F = q ^ 2)
    (hs : ∀ x, s x = x ^ q) (hi : ∀ x, s (s x) = x) (c : F) (hfix : s c = c)
    (hne : c ≠ 0) :
    q ≤ (((univ : Finset F).erase 0).filter fun x ↦ x * s x = c).card := by
  let A := (univ : Finset F).erase 0
  let T := (univ : Finset F).filter fun x ↦ s x = x
  let N : F → F := fun x ↦ x * s x
  have hT : T.card ≤ q := root_bound (X ^ q - X) (natDegree_X_pow_sub_X hq)
    (by omega) T fun x hx ↦ by
      simpa using sub_eq_zero.mpr ((hs x).symm.trans (mem_filter.mp hx).2)
  have h0 : (0 : F) ∈ T := mem_filter.mpr ⟨mem_univ _, map_zero s⟩
  have hmaps : Set.MapsTo N (↑A) (↑(T.erase 0)) := fun x hx ↦
    have hx' := (mem_erase.mp (mem_coe.mp hx)).1
    mem_coe.mpr (mem_erase.mpr ⟨mul_ne_zero hx' (by rw [hs]; exact pow_ne_zero _ hx'),
      mem_filter.mpr ⟨mem_univ _, by simp [N, hi, mul_comm]⟩⟩)
  have hbound : ∀ b ∈ T.erase 0, (A.filter fun x ↦ N x = b).card ≤ q + 1 :=
    fun b _ ↦ root_bound (X ^ (q + 1) - C b) (natDegree_X_pow_sub_C b) (by omega)
      _ fun x hx ↦ by
        simpa [pow_succ, mul_comm] using sub_eq_zero.mpr
          (show x * x ^ q = b by simpa only [N, hs] using (mem_filter.mp hx).2)
  have hcap : (T.erase 0).card * (q + 1) ≤ A.card := by
    rw [card_erase_of_mem h0, show A.card = q ^ 2 - 1 by
      simp [A, card_erase_of_mem, hc]]
    calc
      _ ≤ (q - 1) * (q + 1) := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hT _)
      _ = _ := by rw [Nat.sub_one_mul, Nat.mul_add, Nat.mul_one, sq]; omega
  by_contra h
  have hlt : A.card < (T.erase 0).card * (q + 1) := calc
    _ = ∑ b ∈ T.erase 0, (A.filter fun x ↦ N x = b).card := card_eq_sum_card_fiberwise hmaps
    _ < ∑ _b ∈ T.erase 0, (q + 1) := sum_lt_sum hbound
      ⟨c, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hfix⟩⟩,
        lt_trans (lt_of_not_ge h) (Nat.lt_succ_self q)⟩
    _ = _ := sum_const_nat fun _ _ ↦ rfl
  exact hlt.not_ge hcap

/-- The trace polynomial bounds both the number of points over a given abscissa
and the number of tangent intercepts for a given slope. -/
private theorem trace_bound (hq : 1 < q) (hs : ∀ x, s x = x ^ q) (f : F → F) :
    ((univ : Finset (F × F)).filter fun p ↦ p.2 + s p.2 = f p.1).card ≤
      q * Fintype.card F := by
  have hf (x : F) : ((univ : Finset F).filter fun y ↦ y + s y = f x).card ≤ q := by
    have hd : (X ^ q + X : F[X]).natDegree = q :=
      (natDegree_add_eq_left_of_natDegree_lt (by simpa using hq)).trans (natDegree_X_pow _)
    have hd' : (X ^ q + X - C (f x)).natDegree = q :=
      (natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hd]; omega)).trans hd
    exact root_bound _ hd' (by omega) _ fun y hy ↦ by
      simpa [hs, add_comm] using sub_eq_zero.mpr (mem_filter.mp hy).2
  rw [← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ ↦ mem_univ _) q ?_
  intro x _
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (hf x)
  · intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, he ▸ (mem_filter.mp hp').2⟩
  · exact fun p hp r hr h ↦ Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) h

/-- Completing the norm turns a secant intersection into a nonzero norm fiber. -/
private theorem secants (hq : 1 < q) (hc : Fintype.card F = q ^ 2)
    (hs : ∀ x, s x = x ^ q) (hi : ∀ x, s (s x) = x)
    (a b : F) (h : ¬ b + s b = -(a * s a)) :
    q ≤ (((univ : Finset (F × F)).filter fun p ↦ p.2 + s p.2 = p.1 * s p.1).filter
      fun p ↦ a * p.1 + b = p.2).card := by
  let c := a * s a + (b + s b)
  have hfix : s c = c := by simp [c, hi, mul_comm, add_comm]
  have hne : c ≠ 0 := fun he ↦ h (neg_eq_iff_add_eq_zero.mpr he).symm
  refine (norm_bound hq hc hs hi c hfix hne).trans
    (card_le_card_of_injOn (fun x ↦ (x + s a, a * (x + s a) + b)) ?_ ?_)
  · intro x hx
    have he : x * s x = a * s a + (b + s b) := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [map_add, map_mul, hi]
    linear_combination -he
  · exact fun _ _ _ _ he ↦ add_right_cancel (congrArg Prod.fst he)

private theorem configuration (hq : 1 < q) (hc : Fintype.card F = q ^ 2)
    (hs : ∀ x, s x = x ^ q) (hi : ∀ x, s (s x) = x) :
    ∃ V P : Finset (F × F), (∀ x, s (s x) = x) ∧ q ^ 4 ≤ 2 * V.card ∧
      V.card ≤ q ^ 4 ∧ P.card ≤ q ^ 3 ∧ (∀ p ∈ P, p.2 + s p.2 = p.1 * s p.1) ∧
      ∀ a ∈ V, q ≤ (P.filter fun p ↦ a.1 * p.1 + a.2 = p.2).card := by
  let tangent : F × F → Prop := fun a ↦ a.2 + s a.2 = -(a.1 * s a.1)
  let V := (univ : Finset (F × F)).filter fun a ↦ ¬ tangent a
  let P := (univ : Finset (F × F)).filter fun p ↦ p.2 + s p.2 = p.1 * s p.1
  have hall : (univ : Finset (F × F)).card = q ^ 4 := by
    rw [card_univ, Fintype.card_prod, hc]; ring
  have hbound (f : F → F) :
      ((univ : Finset (F × F)).filter fun p ↦ p.2 + s p.2 = f p.1).card ≤ q ^ 3 :=
    (trace_bound hq hs f).trans_eq (by rw [hc]; ring)
  refine ⟨V, P, hi, ?_, (card_filter_le _ _).trans_eq hall, hbound (fun x ↦ x * s x),
    fun _ hp ↦ (mem_filter.mp hp).2,
    fun a ha ↦ secants hq hc hs hi a.1 a.2 (mem_filter.mp ha).2⟩
  have hpart : (univ.filter tangent).card + V.card = q ^ 4 :=
    (card_filter_add_card_filter_not tangent).trans hall
  have ht : (univ.filter tangent).card ≤ q ^ 3 := hbound (fun x ↦ -(x * s x))
  have hhalf : 2 * q ^ 3 ≤ q ^ 4 := by
    rw [pow_succ q 3, mul_comm 2]; exact Nat.mul_le_mul_left _ hq
  omega

end HermitianUnital

/-- A family of affine Hermitian unitals and their nonvertical secants. -/
theorem unital (n : ℕ) (hn : 0 < n) :
    let q := 2 ^ n
    ∃ (F : Type) (_ : Field F) (s : F →+* F) (V P : Finset (F × F)),
      (∀ x, s (s x) = x) ∧ q ^ 4 ≤ 2 * V.card ∧ V.card ≤ q ^ 4 ∧ P.card ≤ q ^ 3 ∧
      (∀ p ∈ P, p.2 + s p.2 = p.1 * s p.1) ∧
      ∀ a ∈ V, q ≤ (P.filter fun p ↦ a.1 * p.1 + a.2 = p.2).card := by
  let F := GaloisField 2 (2 * n)
  let _ : Fintype F := Fintype.ofFinite F
  let s := iterateFrobenius F 2 n
  have hc : Fintype.card F = (2 ^ n) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2 * n) (by omega),
      mul_comm 2 n, pow_mul]
  have hs : ∀ x, s x = x ^ 2 ^ n := iterateFrobenius_def 2 n
  have hi (x : F) : s (s x) = x := by
    rw [hs, hs, ← pow_mul, ← sq, ← hc, FiniteField.pow_card]
  exact ⟨F, inferInstance, s, HermitianUnital.configuration (Nat.one_lt_two_pow hn.ne') hc hs hi⟩

end TLMC.P00000000053
