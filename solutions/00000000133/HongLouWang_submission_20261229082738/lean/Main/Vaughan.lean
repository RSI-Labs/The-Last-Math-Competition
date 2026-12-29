import Mathlib

/-! Vaughan's identity with simultaneous support and coefficient bounds. -/

namespace TLMC.P00000000133

open Finset
open scoped ArithmeticFunction
open ArithmeticFunction

private def vCut (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m ↦ if m ≤ U then f m else 0, by simp⟩

private lemma vCut_small {U m : ℕ} (f : ArithmeticFunction ℝ) (hm : m ≤ U) :
    vCut U f m = f m := ite_eq_left hm

private lemma vCut_large {U m : ℕ} (f : ArithmeticFunction ℝ) (hm : U < m) :
    vCut U f m = 0 := ite_eq_right (not_le.mpr hm)

private lemma vCut_abs (U : ℕ) (f : ArithmeticFunction ℝ) (m : ℕ) :
    |vCut U f m| ≤ |f m| := by
  rcases le_or_gt m U with h | h
  · rw [vCut_small _ h]
  · simp [vCut_large _ h]

private lemma vCut_mul_zero {U m : ℕ} (f g : ArithmeticFunction ℝ) (hm : U * U < m) :
    (vCut U f * vCut U g) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp ↦ ?_
  rcases le_or_gt p.1 U with h | h
  · have h' : U < p.2 := lt_of_not_ge fun h₂ ↦
      hm.not_ge ((Nat.mem_divisorsAntidiagonal.mp hp).1.ge.trans (Nat.mul_le_mul h h₂))
    rw [vCut_large _ h', mul_zero]
  · rw [vCut_large _ h, zero_mul]

private lemma vAbsSum (m : ℕ) (f : ℕ → ℝ) (B : ℝ) (hf : ∀ k ∈ m.divisors, |f k| ≤ B) :
    |∑ k ∈ m.divisors, f k| ≤ m.divisors.card * B := by
  simpa only [nsmul_eq_mul] using
    (abs_sum_le_sum_abs f m.divisors).trans (sum_le_card_nsmul _ _ B hf)

private lemma vMoebius (U m : ℕ) : |vCut U moebius m| ≤ 1 := by
  refine (vCut_abs _ _ _).trans ?_
  simpa only [intCoe_apply, Int.cast_abs, Int.cast_one] using
    (Int.cast_le (R := ℝ)).mpr (abs_moebius_le_one (n := m))

private lemma vCancel {U m : ℕ} (hm : m ≤ U) : (1 - vCut U moebius * zeta) m = 0 := by
  rw [sub_apply, sub_eq_zero, ← coe_moebius_mul_coe_zeta (R := ℝ), coe_mul_zeta_apply,
    coe_mul_zeta_apply]
  exact sum_congr rfl fun _ hi ↦ (vCut_small _ ((Nat.divisor_le hi).trans hm)).symm

private lemma vBoundB {U m T : ℕ} (hcard : (m.divisors.card : ℝ) ≤ T)
    (hΛ : ∀ i ∈ m.divisors, |Λ i| ≤ T) :
    |(vCut U moebius * vCut U Λ) m| ≤ (T : ℝ) ^ 2 := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun i j ↦ vCut U moebius i * vCut U Λ j), sq]
  refine (vAbsSum m _ T fun i hi ↦ ?_).trans (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg T))
  exact (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (vMoebius U _)).trans
    ((vCut_abs U Λ i).trans (hΛ i hi)))

private lemma vBoundC {U m T : ℕ} (hcard : (m.divisors.card : ℝ) + 1 ≤ T) :
    |(1 - vCut U moebius * zeta) m| ≤ (T : ℝ) := by
  rw [sub_apply, coe_mul_zeta_apply]
  refine (abs_sub _ _).trans ((add_comm _ _).le.trans ((add_le_add ?_ ?_).trans hcard))
  · simpa only [mul_one] using vAbsSum m (vCut U moebius) 1 fun i _ ↦ vMoebius U i
  · by_cases h : m = 1 <;> simp [h]

private lemma vBoundΛ {T m : ℕ} (hl : Real.log ((T : ℝ) ^ 200) ≤ T)
    (hpos : 1 ≤ m) (hm : m ≤ T ^ 200) : |Λ m| ≤ (T : ℝ) := by
  rw [abs_of_nonneg vonMangoldt_nonneg]
  refine vonMangoldt_le_log.trans ((Real.log_le_log ?_ ?_).trans hl)
  · exact Nat.cast_pos.mpr hpos
  · exact_mod_cast hm

private lemma vIdentity (a e : ArithmeticFunction ℝ) :
    Λ = e + a * ArithmeticFunction.log - a * e * zeta + (1 - a * zeta) * (Λ - e) := by
  rw [← vonMangoldt_mul_zeta]
  ring

/-- Vaughan's decomposition with both cutoffs at `T ^ 44`. The short coefficients in
`a` and `b` are supported up to `T ^ 88`, while both `c` and `d` vanish up to `T ^ 44`. -/
theorem vaughan (T : ℕ) (ht : 1000 ≤ T)
    (hd : ∀ m ∈ Icc 1 (T ^ 200), ((m.divisors.card : ℝ) + 1) ≤ T)
    (hl : Real.log ((T : ℝ) ^ 200) ≤ T) :
    ∃ a b c d e : ArithmeticFunction ℝ,
      Λ = e + a * ArithmeticFunction.log - b * ArithmeticFunction.zeta + c * d ∧
      (∀ m : ℕ, T ^ 44 < m → e m = 0) ∧
      (∀ m ∈ Icc 1 (T ^ 44), |e m| ≤ (T : ℝ)) ∧
      (∀ m : ℕ, T ^ 88 < m → a m = 0 ∧ b m = 0) ∧
      (∀ m ∈ Icc 1 (T ^ 88), |a m| ≤ (T : ℝ) ^ 2 ∧ |b m| ≤ (T : ℝ) ^ 2) ∧
      (∀ m : ℕ, m ≤ T ^ 44 → c m = 0 ∧ d m = 0) ∧
      (∀ m ∈ Ioc (T ^ 44) (T ^ 200), |c m| ≤ (T : ℝ) ∧ |d m| ≤ (T : ℝ)) := by
  let a := vCut (T ^ 44) moebius
  let e := vCut (T ^ 44) Λ
  have hT : 0 < T := lt_of_lt_of_le (by decide : 0 < 1000) ht
  have h₁ : T ^ 44 ≤ T ^ 88 := Nat.pow_le_pow_right hT (by decide)
  have h₂ : T ^ 88 ≤ T ^ 200 := Nat.pow_le_pow_right hT (by decide)
  refine ⟨a, a * e, 1 - a * zeta, Λ - e, e, vIdentity a e, fun _ hm ↦ vCut_large Λ hm,
    fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ⟨vCancel hm, ?_⟩, fun m hm ↦ ?_⟩
  · exact (vCut_abs _ Λ m).trans (vBoundΛ hl (mem_Icc.mp hm).1
      ((mem_Icc.mp hm).2.trans (h₁.trans h₂)))
  · exact ⟨vCut_large moebius (h₁.trans_lt hm),
      vCut_mul_zero moebius Λ ((pow_add T 44 44).ge.trans_lt hm)⟩
  · have hm' := (mem_Icc.mp hm).2.trans h₂
    have hc := hd m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, hm'⟩)
    refine ⟨(vMoebius _ m).trans (one_le_pow₀ (Nat.one_le_cast.mpr hT)),
      vBoundB ((le_add_of_nonneg_right zero_le_one).trans hc) (fun i hi ↦ ?_)⟩
    exact vBoundΛ hl (Nat.pos_of_mem_divisors hi) ((Nat.divisor_le hi).trans hm')
  · rw [sub_apply, show e m = Λ m from vCut_small Λ hm, sub_self]
  · have hp : 1 ≤ m := Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
    refine ⟨vBoundC (hd m (mem_Icc.mpr ⟨hp, (mem_Ioc.mp hm).2⟩)), ?_⟩
    simpa only [sub_apply, show e m = 0 from vCut_large Λ (mem_Ioc.mp hm).1, sub_zero] using
      vBoundΛ hl hp (mem_Ioc.mp hm).2

end TLMC.P00000000133
