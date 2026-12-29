module

public import Basic
public import Bose

public section

namespace TLMC.P00000000110

private theorem bounded_powers (K : Type) [Field K] [Finite K] :
    ∃ g : K, ∀ x : K, x ≠ 0 → ∃ n : ℕ, n < Nat.card K ∧ g ^ n = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨↑g, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx)))
  refine ⟨n % orderOf g, ?_, ?_⟩
  · have h : orderOf g ≤ Nat.card Kˣ := orderOf_le_card
    rw [Nat.card_units] at h
    have := Nat.mod_lt n (orderOf_pos g)
    omega
  · rw [← Units.val_pow_eq_pow_val, pow_mod_orderOf, hn]
    rfl

private theorem prod_powers {K : Type} [Field K] (g : K) (s : Multiset ℕ) :
    (s.map (fun n ↦ g ^ n)).prod = g ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private theorem construct (F K : Type) [Field F] [Field K] [Finite F] [Finite K]
    [Algebra F K] (h : ℕ) (hh : 2 ≤ h) (hr : Module.finrank F K = h) :
    ∃ A : Finset ℕ, A.card = Nat.card F ∧ (∀ a ∈ A, a < Nat.card K) ∧ IsBh h A := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F K
  have hi : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hd : (minpoly F θ).natDegree = h := by
    rw [← IntermediateField.adjoin.finrank hi, hθ, IntermediateField.finrank_top', hr]
  obtain ⟨g, hg⟩ := bounded_powers K
  have hex (a : F) : ∃ n : ℕ, n < Nat.card K ∧ g ^ n = θ - algebraMap F K a := by
    apply hg
    intro he
    rw [sub_eq_zero.mp he, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hd
    omega
  choose e hlt he using hex
  have hinj : Function.Injective e := by
    intro a b hab
    apply (algebraMap F K).injective
    have heq : θ - algebraMap F K a = θ - algebraMap F K b := by
      rw [← he a, ← he b, hab]
    linear_combination -heq
  let A := Finset.univ.image e
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hlt x
  · let d := Function.invFun e
    have recover (n : ℕ) (hn : n ∈ A) : e (d n) = n := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
      exact congrArg e (Function.leftInverse_invFun hinj x)
    have decode (s : Multiset ℕ) (hs : ∀ x ∈ s, x ∈ A) : (s.map d).map e = s := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl (fun x hx ↦ recover x (hs x hx))).trans (Multiset.map_id s)
    have eval (s : Multiset ℕ) (hs : ∀ x ∈ s, x ∈ A) :
        ((s.map d).map (fun a ↦ θ - algebraMap F K a)).prod = g ^ s.sum := by
      simp_rw [← he]
      rw [← Function.comp_def (fun n ↦ g ^ n) e, ← Multiset.map_map, decode s hs, prod_powers]
    intro s t hsc htc hs ht hsum
    have heq : s.map d = t.map d := poly_unique hi _ _
      (by rw [Multiset.card_map, hsc, hd]) (by rw [Multiset.card_map, htc, hd])
      (by rw [eval s hs, eval t ht, hsum])
    exact (decode s hs).symm.trans ((congrArg (Multiset.map e) heq).trans (decode t ht))

theorem bose (h k : ℕ) (hh : 2 ≤ h) (hk : 0 < k) :
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧ (∀ a ∈ A, a < (2 ^ k) ^ h) ∧ IsBh h A := by
  let : NeZero h := ⟨by omega⟩
  have hc := construct (GaloisField 2 k) (FiniteField.Extension (GaloisField 2 k) 2 h)
    h hh (FiniteField.finrank_extension _ _ _)
  rwa [FiniteField.natCard_extension, GaloisField.card 2 k hk.ne'] at hc

end TLMC.P00000000110
