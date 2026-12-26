import Flat3219
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic

open scoped TensorProduct

namespace Flat3219

local instance : Algebra (ZMod 4) (ZMod 2) :=
  ZMod.algebra' (R := ZMod 2) 2 (by norm_num : 2 ∣ 4)

private theorem charP_two_of_zmod_four_algebra (K : Type*) [Field K]
    [Algebra (ZMod 4) K] : CharP K 2 := by
  have hdiv : ringChar K ∣ 4 :=
    CharP.dvd_of_ringHom (algebraMap (ZMod 4) K) 4 (ringChar K)
  have hchar0 : ringChar K ≠ 0 := by
    intro h
    rw [h] at hdiv
    simp at hdiv
  have hp : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hchar0
  have hdiv2 : ringChar K ∣ 2 := by
    have hdiv' : ringChar K ∣ 2 * 2 := by
      simpa only [show (4 : ℕ) = 2 * 2 by norm_num] using hdiv
    rcases (Nat.Prime.dvd_mul hp).mp hdiv' with h | h
    · exact h
    · exact h
  have hcases := (Nat.dvd_prime Nat.prime_two).mp hdiv2
  have hchar : ringChar K = 2 := hcases.resolve_left hp.ne_one
  exact CharP.congr (ringChar K) hchar

private theorem quotient_surjective :
    Function.Surjective (algebraMap (ZMod 4) (ZMod 2)) := by
  change Function.Surjective (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2))
  exact ZMod.castHom_surjective (by norm_num)

private noncomputable def quotientAlgHom (K : Type*) [Field K]
    [Algebra (ZMod 4) K] [CharP K 2] : (ZMod 2) →ₐ[ZMod 4] K := by
  letI : Algebra (ZMod 4) (ZMod 2) := ZMod.algebra' (R := ZMod 2) 2 (by norm_num)
  refine { toRingHom := ZMod.castHom (dvd_refl 2) K, commutes' := ?_ }
  intro r
  have hcomp : (ZMod.castHom (dvd_refl 2) K).comp
      (algebraMap (ZMod 4) (ZMod 2)) = algebraMap (ZMod 4) K := by
    apply RingHom.ext_zmod
  exact congrArg (fun g : ZMod 4 →+* K => g r) hcomp

theorem tensor_fiber_finrank_one (K : Type*) [Field K]
    [Algebra (ZMod 4) K] :
    Module.finrank K (K ⊗[ZMod 4] ZMod 2) = 1 := by
  letI : CharP K 2 := charP_two_of_zmod_four_algebra K
  letI : Algebra (ZMod 4) (ZMod 2) :=
    ZMod.algebra' (R := ZMod 2) 2 (by norm_num : 2 ∣ 4)
  let f : (ZMod 2) →ₐ[ZMod 4] K := quotientAlgHom K
  let μ : (K ⊗[ZMod 4] ZMod 2) →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) f (fun _ _ => Commute.all _ _)
  let inc : K →ₐ[K] K ⊗[ZMod 4] ZMod 2 := Algebra.TensorProduct.includeLeft
  have hleft : μ.comp inc = AlgHom.id K K := by
    ext
  have hinj : Function.Injective inc := by
    intro x y hxy
    have h := congrArg μ hxy
    change μ (inc x) = μ (inc y) at h
    have hx : μ (inc x) = x := congrArg (fun g : K →ₐ[K] K => g x) hleft
    have hy : μ (inc y) = y := congrArg (fun g : K →ₐ[K] K => g y) hleft
    rw [hx, hy] at h
    exact h
  have hsurj : Function.Surjective inc :=
    Algebra.TensorProduct.includeLeft_surjective K K quotient_surjective
  have hbij : Function.Bijective (algebraMap K (K ⊗[ZMod 4] ZMod 2)) := by
    have hmap : (algebraMap K (K ⊗[ZMod 4] ZMod 2)) = inc := by
      ext x
      simp [Algebra.TensorProduct.algebraMap_apply, inc]
    rw [hmap]
    exact ⟨hinj, hsurj⟩
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap).2 hbij

end Flat3219
