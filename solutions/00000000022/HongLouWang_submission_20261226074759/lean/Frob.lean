import Mathlib

open NumberField

namespace TLMC.P00000000022

/-- Arithmetic Frobenius at some prime of the ring of integers over `(q)`. -/
def HasFrob (F : Type) [Field F] [NumberField F] (q : ℕ) (σ : Gal(F/ℚ)) : Prop :=
  ∃ P : Ideal (𝓞 F), P.IsPrime ∧ P.LiesOver (Ideal.span {(q : ℤ)}) ∧ IsArithFrobAt ℤ σ P

variable {q a : ℕ}

/-- Existence of a Frobenius lift, without asserting uniqueness at ramified primes. -/
theorem exists_frob (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (hq : q.Prime) : ∃ σ : Gal(F/ℚ), HasFrob F q σ :=
  let p := Ideal.span {(q : ℤ)}
  have h := Nat.prime_iff_prime_int.mp hq
  have : p.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h.ne_zero
  (inferInstance : Nonempty (p.primesOver (𝓞 F))).elim fun ⟨P, hP, hPp⟩ ↦
    have : Finite (𝓞 F ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.ne_bot_of_liesOver_of_ne_bot hp P)
    (IsArithFrobAt.exists_of_isInvariant ℤ Gal(F/ℚ) P).elim fun σ hs ↦ ⟨σ, P, hP, hPp, hs⟩

variable {F : Type} [Field F]

private lemma not_mem_of_not_dvd (P : Ideal (𝓞 F)) [P.LiesOver (Ideal.span {(q : ℤ)})]
    (ha : ¬ q ∣ a) : (a : 𝓞 F) ∉ P :=
  fun h ↦ ha (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver P (Ideal.span {(q : ℤ)}) (a : ℤ)).mpr (by simpa using h))))

variable [NumberField F]

/-- The action on a primitive cube root is raising to the rational prime. -/
theorem frob_z {z : F} (hz : IsPrimitiveRoot z 3) (hq : q.Prime) (hq3 : q ≠ 3)
    {σ : Gal(F/ℚ)} (hs : HasFrob F q σ) : σ z = z ^ q :=
  let Z : 𝓞 F := ⟨z, hz.isIntegral (by decide)⟩
  have hZ : Z ^ 3 = 1 := RingOfIntegers.ext
    (show algebraMap (𝓞 F) F (Z ^ 3) = algebraMap (𝓞 F) F 1 by
      rw [map_pow, map_one]; exact hz.pow_eq_one)
  have : NeZero q := ⟨hq.ne_zero⟩
  hs.elim fun P h ↦
    have hP := h.2.1
    have hcard : Nat.card (ℤ ⧸ P.under ℤ) = q := by
      rw [← hP.over, Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card]
    have he := h.2.2.apply_of_pow_eq_one hZ (not_mem_of_not_dvd P (q := q)
      (fun h ↦ ((Nat.dvd_prime Nat.prime_three).mp h).elim hq.ne_one hq3))
    have e := congrArg (algebraMap (𝓞 F) F) he
    by rw [map_pow, hcard] at e; exact e

end TLMC.P00000000022
