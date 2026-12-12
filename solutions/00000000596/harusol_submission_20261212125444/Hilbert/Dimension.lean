import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.HopkinsLevitzki

/-!
The coefficient ring is finite local with maximal ideal (2). Adding one
formal series variable raises Krull dimension by exactly one.
-/

namespace TLMC596

open IsLocalRing PowerSeries
open scoped PowerSeries

local instance : Fact (1 < (16 : ℕ)) := ⟨by decide⟩

instance local16 : IsLocalRing (ZMod 16) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  simp only [isUnit_iff_exists_inv]
  decide

theorem maximalIdeal16 : maximalIdeal (ZMod 16) = Ideal.span {(2 : ZMod 16)} := by
  apply Ideal.ext
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv,
    Ideal.mem_span_singleton, dvd_def]
  decide

theorem dim_base : ringKrullDim (ZMod 16) = 0 := by
  have h : IsArtinianRing (ZMod 16) := isArtinian_of_finite
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
    (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp h).2

theorem dim_series (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim R⟦X⟧ = ringKrullDim R + 1 := by
  have reg : IsSMulRegular R⟦X⟧ (X : R⟦X⟧) := PowerSeries.X_mul_injective
  have hx : (X : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ := by
    simp [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
  have hk : RingHom.ker (constantCoeff (R := R)) = Ideal.span {X} := by
    exact Ideal.ext fun f ↦ by
      rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim reg hx, ← hk,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective constantCoeff_surj)]

theorem dim_example :
    ringKrullDim (PowerSeries (PowerSeries (PowerSeries (ZMod 16)))) = 3 := by
  rw [dim_series, dim_series, dim_series, dim_base]
  norm_num

end TLMC596
#print axioms TLMC596.local16
#print axioms TLMC596.maximalIdeal16
#print axioms TLMC596.dim_example
