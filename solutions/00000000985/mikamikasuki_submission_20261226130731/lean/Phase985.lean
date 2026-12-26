import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic

namespace Phase985

noncomputable def cayley (x : ℝ) : ℂ :=
  (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)

lemma cayley_den_ne_zero (x : ℝ) : (1 - (x : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr

lemma cayley_norm (x : ℝ) : ‖cayley x‖ = 1 := by
  have hn : ‖(1 : ℂ) + (x : ℂ) * Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
    simpa using Complex.norm_add_mul_I 1 x
  have hd : ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
    convert Complex.norm_add_mul_I 1 (-x) using 1 <;> simp [sub_eq_add_neg]
  rw [cayley, Complex.norm_div, hn, hd, div_self]
  positivity

lemma cayley_injective : Function.Injective cayley := by
  intro x y h
  have hxy := (div_eq_div_iff (cayley_den_ne_zero x) (cayley_den_ne_zero y)).mp h
  have him := congrArg Complex.im hxy
  simp [Complex.mul_im] at him
  linarith

lemma exists_transcendental_unit : ∃ z : ℂ, ‖z‖ = 1 ∧ Transcendental ℚ z := by
  have hnot : ∃ x : ℝ, ¬ IsAlgebraic ℚ (cayley x) := by
    by_contra hall
    push Not at hall
    let : Countable {z : ℂ // IsAlgebraic ℚ z} := (Algebraic.countable ℚ ℂ).to_subtype
    let f : ℝ → {z : ℂ // IsAlgebraic ℚ z} := fun x => ⟨cayley x, hall x⟩
    have hf : Function.Injective f := by
      intro x y hxy
      exact cayley_injective (Subtype.ext_iff.mp hxy)
    have hcount : Countable ℝ := hf.countable
    exact (not_countable (α := ℝ)) hcount
  obtain ⟨x, hx⟩ := hnot
  exact ⟨cayley x, cayley_norm x, hx⟩

lemma transcendental_neg_cube_of_transcendental {z : ℂ}
    (hz : Transcendental ℚ z) : Transcendental ℚ (-z ^ 3) := by
  intro halg
  have hnegcube : IsAlgebraic ℚ ((-z) ^ 3) := by
    rw [show (-z) ^ 3 = -(z ^ 3) by ring]
    exact halg
  have hneg : IsAlgebraic ℚ (-z) := hnegcube.of_pow (by norm_num)
  have hzalg : IsAlgebraic ℚ z :=
    IsAlgebraic.of_mul (y := (-1 : ℂ)) (z := z) (by simp)
      (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))) (by simpa using hneg)
  exact hz hzalg

theorem exists_phase : ∃ z : ℂ, ‖z‖ = 1 ∧ Transcendental ℚ z ∧
    Transcendental ℚ (-z ^ 3) := by
  obtain ⟨z, hn, ht⟩ := exists_transcendental_unit
  exact ⟨z, hn, ht, transcendental_neg_cube_of_transcendental ht⟩

theorem neg_cube_not_mem_finite_intermediate
    (z : ℂ) (hz : Transcendental ℚ (-z ^ 3))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : -z ^ 3 ∉ K := by
  intro hmem
  have hK : IsAlgebraic ℚ (⟨-z ^ 3, hmem⟩ : K) :=
    IsAlgebraic.of_finite ℚ (⟨-z ^ 3, hmem⟩ : K)
  have hc : IsAlgebraic ℚ (-z ^ 3) := by
    change IsAlgebraic ℚ ((⟨-z ^ 3, hmem⟩ : K) : ℂ)
    exact hK.algebraMap
  exact hz hc

end Phase985
