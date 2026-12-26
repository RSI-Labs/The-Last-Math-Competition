import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic

namespace Fiber3219

abbrev A := ZMod 4
abbrev K := ZMod 2

def quotient : A →+* K := ZMod.castHom (by norm_num : 2 ∣ 4) K

lemma two_sq_zero : (2 : A) * 2 = 0 := by decide

theorem prime_contains_two (I : Ideal A) (hI : I.IsPrime) : (2 : A) ∈ I := by
  rcases hI.mem_or_mem (x := (2 : A)) (y := 2) (by rw [two_sq_zero]; exact I.zero_mem) with hi | hi
  · exact hi
  · exact hi

lemma quotient_surjective : Function.Surjective quotient := by
  exact ZMod.castHom_surjective (by norm_num : 2 ∣ 4)

def p : Ideal A := RingHom.ker quotient

instance p_isPrime : p.IsPrime := by
  dsimp [p, quotient]
  exact RingHom.ker_isPrime _

theorem p_contains_two : (2 : A) ∈ p := prime_contains_two p p_isPrime

lemma p_eq_comap_bot : p = (⊥ : Ideal K).comap quotient := rfl

noncomputable def residueFieldMap : p.ResidueField →+* (⊥ : Ideal K).ResidueField :=
  Ideal.ResidueField.map p (⊥ : Ideal K) quotient p_eq_comap_bot

noncomputable instance residueFieldAlgebra : Algebra p.ResidueField (⊥ : Ideal K).ResidueField :=
  residueFieldMap.toAlgebra

theorem residue_field_degree_one :
    Module.finrank p.ResidueField (⊥ : Ideal K).ResidueField = 1 := by
  have hsurj : quotient.SurjectiveOnStalks :=
    RingHom.surjectiveOnStalks_of_surjective quotient_surjective
  have hbij : Function.Bijective residueFieldMap :=
    hsurj.residueFieldMap_bijective p (⊥ : Ideal K) p_eq_comap_bot
  apply (Algebra.finrank_eq_one_iff_bijective_algebraMap).2
  change Function.Bijective (algebraMap p.ResidueField (⊥ : Ideal K).ResidueField) at hbij
  exact hbij

end Fiber3219
