import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Adding one power series variable

The short exact sequence is over the new power series ring, including the
constant term quotient on the right, whose action factors through the old ring.
No regularity of the coefficient ring or of its maximal ideal is required.
-/

namespace TLMC596
open IsLocalRing PowerSeries
noncomputable section

/-- Length at exponent n; the Hilbert–Samuel function at n uses exponent n+1. -/
def L (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) : ℕ∞ :=
  Module.length R (R ⧸ (maximalIdeal R)^n)

theorem L_zero (R : Type) [CommRing R] [IsLocalRing R] : L R 0 = 0 := by
  unfold L
  rw [pow_zero, Ideal.one_eq_top, Module.length_eq_zero_iff]
  infer_instance

/-- A presentation of the short exact sequence by multiplication on the left
and a surjective ring map on the right. -/
theorem length_divisor {S R : Type} [CommRing S] [CommRing R]
    (x : S) (I J : Ideal S) (φ : S →+* R) (K : Ideal R)
    (hsur : Function.Surjective φ)
    (hiff : ∀ a : S, x * a ∈ J ↔ a ∈ I)
    (hex : ∀ a : S, φ a ∈ K ↔ ∃ b : S, a - x * b ∈ J) :
    Module.length S (S ⧸ J) = Module.length S (S ⧸ I) + Module.length R (R ⧸ K) := by
  letI : Algebra S R := φ.toAlgebra
  let f : (S ⧸ I) →ₗ[S] S ⧸ J :=
    I.mapQ J (LinearMap.mul S S x) (fun a ha ↦ (hiff a).mpr ha)
  have fmk (a : S) : f (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (x * a) := rfl
  have hf : Function.Injective f := by
    intro a b h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rwa [fmk, fmk, Ideal.Quotient.eq, ← mul_sub, hiff, ← Ideal.Quotient.eq] at h
  let g : (S ⧸ J) →ₗ[S] R ⧸ K :=
    J.liftQ ((K.mkQ.restrictScalars S).comp (Algebra.linearMap S R)) (by
      intro a ha
      change Ideal.Quotient.mk K (φ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hex]
      exact ⟨0, by simpa using ha⟩)
  have gmk (a : S) : g (Ideal.Quotient.mk J a) = Ideal.Quotient.mk K (φ a) := rfl
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, rfl⟩ := hsur a
    exact ⟨_, gmk b⟩
  have he : Function.Exact f g := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [gmk, Ideal.Quotient.eq_zero_iff_mem, hex]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨Ideal.Quotient.mk I b, (Ideal.Quotient.eq.mpr hb).symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨b, Ideal.Quotient.eq.mp hb.symm⟩
  rw [Module.length_eq_add_of_exact f g hf hg he,
    Module.length_eq_of_surjective (S := S) (R := R) (M := R ⧸ K) hsur]

section PowerSeriesStep

variable {R : Type} [CommRing R] [IsLocalRing R]

private theorem mem_series (a : PowerSeries R) :
    a ∈ maximalIdeal (PowerSeries R) ↔ constantCoeff a ∈ maximalIdeal R := by
  change ¬ IsUnit a ↔ ¬ IsUnit (constantCoeff a)
  rw [PowerSeries.isUnit_iff_constantCoeff]

private theorem C_mem {a : R} (h : a ∈ maximalIdeal R) : C a ∈ maximalIdeal (PowerSeries R) := by
  rwa [mem_series, constantCoeff_C]

private theorem C_mem_pow {n : ℕ} {a : R} (h : a ∈ (maximalIdeal R)^n) :
    C a ∈ (maximalIdeal (PowerSeries R))^n := by
  have hl : maximalIdeal R ≤ (maximalIdeal (PowerSeries R)).comap C :=
    fun _ ha ↦ C_mem ha
  exact (Ideal.le_comap_pow C n) (Ideal.pow_right_mono hl n h)

private theorem coeff_mem_pow {n : ℕ} {a : PowerSeries R}
    (h : a ∈ (maximalIdeal (PowerSeries R))^n) :
    constantCoeff a ∈ (maximalIdeal R)^n := by
  have hl : maximalIdeal (PowerSeries R) ≤ (maximalIdeal R).comap constantCoeff :=
    fun _ ha ↦ (mem_series _).mp ha
  exact (Ideal.le_comap_pow constantCoeff n) (Ideal.pow_right_mono hl n h)

/-- Remove the constant coefficient and divide by X. -/
private def dropX (a : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun p ↦ coeff (p+1) a

omit [IsLocalRing R] in
private theorem X_dropX (a : PowerSeries R) :
    X * dropX a = a - C (constantCoeff a) := (a.sub_const_eq_X_mul_shift).symm

omit [IsLocalRing R] in
private theorem dropX_mul (a b : PowerSeries R) :
    dropX (a*b) = a * dropX b + dropX a * C (constantCoeff b) := by
  apply X_mul_cancel
  rw [X_dropX, mul_add, mul_left_comm X a, ← mul_assoc X, X_dropX, X_dropX, map_mul, map_mul]
  ring

omit [IsLocalRing R] in
private theorem dropX_add (a b : PowerSeries R) :
    dropX (a+b) = dropX a + dropX b := by
  apply X_mul_cancel
  rw [X_dropX, mul_add, X_dropX, X_dropX, map_add, map_add]
  ring

private theorem dropX_mem_pow (n : ℕ) (a : PowerSeries R)
    (ha : a ∈ (maximalIdeal (PowerSeries R))^(n+1)) :
    dropX a ∈ (maximalIdeal (PowerSeries R))^n := by
  induction n generalizing a with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro f hf g hg
      rw [dropX_mul]
      apply add_mem
      · exact Ideal.mul_mem_right _ _ hf
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih _ hf) (C_mem ((mem_series _).mp hg))
    · intro f g hf hg
      rw [dropX_add]
      exact add_mem hf hg

private theorem mul_X_colon (n : ℕ) (a : PowerSeries R) :
    X*a ∈ (maximalIdeal (PowerSeries R))^(n+1) ↔
    a ∈ (maximalIdeal (PowerSeries R))^n := by
  constructor
  · intro ha
    have h : dropX (X * a) = a := X_mul_cancel (by rw [X_dropX]; simp)
    exact h ▸ dropX_mem_pow n _ ha
  · intro ha
    have hx : (X : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
      rw [mem_series, constantCoeff_X]
      exact zero_mem _
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx ha

private theorem coeff_preimage (n : ℕ) (a : PowerSeries R) :
    constantCoeff a ∈ (maximalIdeal R)^n ↔
    ∃ b : PowerSeries R, a - X*b ∈ (maximalIdeal (PowerSeries R))^n := by
  constructor
  · intro h
    exact ⟨dropX a, by rw [X_dropX, sub_sub_cancel]; exact C_mem_pow h⟩
  · rintro ⟨b, hb⟩
    simpa using coeff_mem_pow hb

/-- Adjoining a power series variable takes partial sums of colengths. -/
theorem L_succ (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) :
    L (PowerSeries R) (n+1) = L (PowerSeries R) n + L R (n+1) :=
  length_divisor X _ _ constantCoeff _ constantCoeff_surj
    (mul_X_colon n) (coeff_preimage (n+1))

end PowerSeriesStep
end
end TLMC596
