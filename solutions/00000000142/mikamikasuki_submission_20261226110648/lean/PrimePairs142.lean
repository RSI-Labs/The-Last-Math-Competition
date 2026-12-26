import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

namespace Prime142

theorem many_prime_sums (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    Fintype.card {z : Fin (p-1) × Fin (p-1) //
      Nat.Prime (z.1.val + z.2.val + 2)} ≥ (p-1) + (p-1)/3 := by
  classical
  let n := p - 1
  let m := p / 2
  have hpne : p ≠ 2 := by omega
  have hodd := hp.odd_of_ne_two hpne
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hpm : p = 2 * m + 1 := by
    have hdiv := Nat.div_add_mod p 2
    omega
  have hmpos : m ≠ 0 := by omega
  obtain ⟨q, hq, hmq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul m hmpos
  have hqn : q ≤ n := by dsimp [n]; omega
  have hqbig : n / 3 ≤ q - 1 := by
    dsimp [n] at *
    omega
  let f : Fin n ⊕ Fin (q-1) →
      {z : Fin n × Fin n // Nat.Prime (z.1.val + z.2.val + 2)} := fun z =>
    match z with
    | Sum.inl i =>
        let j : Fin n := ⟨n - 1 - i.val, by omega⟩
        ⟨(i, j), by
          change Nat.Prime (i.val + j.val + 2)
          change Nat.Prime (i.val + (n - 1 - i.val) + 2)
          rw [show i.val + (n - 1 - i.val) + 2 = p by dsimp [n]; omega]
          exact hp⟩
    | Sum.inr i =>
        let j : Fin n := ⟨q - 2 - i.val, by omega⟩
        let a : Fin n := ⟨i.val, by omega⟩
        ⟨(a, j), by
          change Nat.Prime (a.val + j.val + 2)
          change Nat.Prime (i.val + (q - 2 - i.val) + 2)
          rw [show i.val + (q - 2 - i.val) + 2 = q by omega]
          exact hq⟩
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hval := congrArg Subtype.val hab
        have hfst := congrArg Prod.fst hval
        exact congrArg Sum.inl (Fin.ext (congrArg Fin.val hfst))
      | inr b =>
        have hval := congrArg Subtype.val hab
        have hsumA : (f (Sum.inl a)).val.1.val + (f (Sum.inl a)).val.2.val + 2 = p := by
          simp only [f]
          dsimp [n]
          omega
        have hsumB : (f (Sum.inr b)).val.1.val + (f (Sum.inr b)).val.2.val + 2 = q := by
          simp only [f]
          omega
        have hsum : p = q := by
          have hh := congrArg (fun z : Fin n × Fin n => z.1.val + z.2.val + 2) hval
          exact hsumA.symm.trans (hh.trans hsumB)
        have hqp : q ≤ p - 1 := by dsimp [n] at hqn ⊢; exact hqn
        omega
    | inr a =>
      cases b with
      | inl b =>
        have hval := congrArg Subtype.val hab
        have hsumA : (f (Sum.inr a)).val.1.val + (f (Sum.inr a)).val.2.val + 2 = q := by
          simp only [f]
          omega
        have hsumB : (f (Sum.inl b)).val.1.val + (f (Sum.inl b)).val.2.val + 2 = p := by
          simp only [f]
          dsimp [n]
          omega
        have hsum : p = q := by
          have hh := congrArg (fun z : Fin n × Fin n => z.1.val + z.2.val + 2) hval
          exact hsumB.symm.trans (hh.symm.trans hsumA)
        have hqp : q ≤ p - 1 := by dsimp [n] at hqn ⊢; exact hqn
        omega
      | inr b =>
        have hval := congrArg Subtype.val hab
        have hfst := congrArg Prod.fst hval
        have habval : a.val = b.val := by simpa [f] using congrArg Fin.val hfst
        exact congrArg Sum.inr (Fin.ext habval)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum] at hcard
  simp only [Fintype.card_fin] at hcard
  dsimp [n] at hcard ⊢
  omega

end Prime142
