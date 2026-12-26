import Mathlib

namespace TLMC.P00000000076

open Finset ArithmeticFunction

noncomputable section

namespace Vaughan

private abbrev AF := ArithmeticFunction ℝ
private abbrev Z : AF := zeta
private abbrev M : AF := moebius

private def cut (U : ℕ) (f : AF) : AF :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

private lemma cut_eq {U n : ℕ} (f : AF) (h : n ≤ U) : cut U f n = f n := ite_eq_left h

private lemma cut_zero {U n : ℕ} (f : AF) (h : U < n) : cut U f n = 0 := ite_eq_right h.not_ge

private def S (X : ℕ) (z : ℂ) : AF →+ ℂ where
  toFun f := ∑ n ∈ Icc 1 X, (f n : ℂ) * z ^ n
  map_zero' := by simp
  map_add' f g := by simp [add_mul, sum_add_distrib]

private lemma S_apply (X : ℕ) (z : ℂ) (f : AF) :
    S X z f = ∑ n ∈ Icc 1 X, (f n : ℂ) * z ^ n := rfl

/-- Reindex Dirichlet convolution over the positive lattice points under a hyperbola. -/
private lemma S_mul (X : ℕ) (z : ℂ) (f g : AF) :
    S X z (f * g) = ∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 (X / m),
      (f m : ℂ) * (g n : ℂ) * z ^ (m * n) := by
  simp only [S_apply, ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    sum_mul, sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨a.2.1, a.2.2⟩) (fun b _ ↦ ⟨b.1 * b.2, b.1, b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, m, n⟩ ha
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at ha ⊢
    rcases ha with ⟨⟨h, h'⟩, e, _⟩
    subst k
    have hm := Nat.pos_of_mul_pos_right h
    have hn := Nat.pos_of_mul_pos_left h
    exact ⟨⟨hm, (Nat.le_mul_of_pos_right m hn).trans h'⟩, hn,
      (Nat.le_div_iff_mul_le hm).2 ((mul_comm n m).le.trans h')⟩
  · rintro ⟨m, n⟩ hb
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hb ⊢
    rcases hb with ⟨⟨hm, _⟩, hn, h⟩
    exact ⟨⟨Nat.mul_pos hm hn, (mul_comm m n).le.trans ((Nat.le_div_iff_mul_le hm).1 h)⟩,
      trivial, (Nat.mul_pos hm hn).ne'⟩
  · rintro ⟨k, m, n⟩ ha
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at ha
    rw [ha.2.1]
  · intros; rfl
  · rintro ⟨k, m, n⟩ ha
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at ha
    simp only [ha.2.1]

/-- In the final term the first coefficient vanishes up to U by Möbius inversion. -/
private lemma identity (a b : AF) :
    vonMangoldt = a * log + b - a * b * Z - (a * Z - 1) * (vonMangoldt - b) := by
  rw [← zeta_mul_vonMangoldt]
  change vonMangoldt = a * (Z * vonMangoldt) + b - a * b * Z -
    (a * Z - 1) * (vonMangoldt - b)
  ring

private lemma mu_le (U n : ℕ) : |cut U M n| ≤ 1 := by
  by_cases h : n ≤ U
  · rw [cut_eq _ h]
    change |((moebius n : ℤ) : ℝ)| ≤ 1
    exact_mod_cast (abs_moebius_le_one (n := n))
  · rw [cut_zero _ (lt_of_not_ge h), abs_zero]; exact zero_le_one

private lemma co_zero {U n : ℕ} (h : n ≤ U) : (cut U M * Z - 1 : AF) n = 0 := by
  change (cut U M * Z) n - (1 : AF) n = 0
  apply sub_eq_zero.mpr
  have hi : M * Z = 1 := coe_moebius_mul_coe_zeta
  rw [← hi, coe_mul_zeta_apply, coe_mul_zeta_apply]
  exact sum_congr rfl fun i hi ↦ cut_eq _ ((Nat.divisor_le hi).trans h)

private lemma co_le {U n : ℕ} (hU : 1 ≤ U) (h : U < n) :
    |(cut U M * Z - 1 : AF) n| ≤ n.divisors.card := by
  change |(cut U M * Z) n - (1 : AF) n| ≤ _
  rw [ArithmeticFunction.one_apply, ite_eq_right (ne_of_gt (hU.trans_lt h)), sub_zero,
    coe_mul_zeta_apply]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := n.divisors)
    (fun i _ ↦ mu_le U i)).trans (by simp))

private lemma pair_zero {U n : ℕ} (h : U * U < n) :
    (cut U M * cut U vonMangoldt) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  by_cases hx1 : x.1 ≤ U
  · have hx2 : U < x.2 := by
      by_contra! hn
      exact h.not_ge ((Nat.mem_divisorsAntidiagonal.mp hx).1.ge.trans (Nat.mul_le_mul hx1 hn))
    rw [cut_zero _ hx2, mul_zero]
  · rw [cut_zero _ (lt_of_not_ge hx1), zero_mul]

private lemma small_le (U n : ℕ) : |cut U vonMangoldt n| ≤ vonMangoldt n := by
  by_cases h : n ≤ U
  · rw [cut_eq _ h, abs_of_nonneg vonMangoldt_nonneg]
  · rw [cut_zero _ (lt_of_not_ge h), abs_zero]; exact vonMangoldt_nonneg

private lemma pair_le (U n : ℕ) : |(cut U M * cut U vonMangoldt) n| ≤ Real.log n := by
  change _ ≤ log n
  rw [← zeta_mul_vonMangoldt, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  have h := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : x.1 ≠ 0 := fun e ↦ h.2 (by rw [← h.1, e, zero_mul])
  rw [abs_mul, natCoe_apply, zeta_apply_ne hx1, Nat.cast_one]
  exact mul_le_mul (mu_le U x.1) (small_le U x.2) (abs_nonneg _) zero_le_one

/-- Finite partial summation, with increasing logarithmic weights. -/
private lemma log_sum (f : ℕ → ℂ) (C : ℝ) (hf : ∀ L, ‖∑ n ∈ Icc 1 L, f n‖ ≤ C)
    (L : ℕ) : ‖∑ n ∈ Icc 1 L, (Real.log n : ℂ) * f n‖ ≤ 2 * Real.log L * C := by
  let P (l : ℕ) := ∑ n ∈ Icc 1 l, f n
  let W (l : ℕ) := ∑ n ∈ Icc 1 l, (Real.log n : ℂ) * f n
  have step (l : ℕ) : ‖W l - (Real.log l : ℂ) * P l‖ ≤ Real.log l * C := by
    induction l with
    | zero => simp [W, P]
    | succ l ih =>
      have hlog : Real.log l ≤ Real.log (↑(l + 1 : ℕ)) := by
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp
        · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ l)
      have e : W (l + 1) - (Real.log (↑(l + 1 : ℕ)) : ℂ) * P (l + 1) =
          W l - (Real.log l : ℂ) * P l -
            ((Real.log (↑(l + 1 : ℕ)) : ℂ) - (Real.log l : ℂ)) * P l := by
        unfold W P
        rw [sum_Icc_succ_top (Nat.succ_pos l), sum_Icc_succ_top (Nat.succ_pos l)]
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add
        (d := (Real.log (↑(l + 1 : ℕ)) - Real.log l) * C) ih ?_).trans ?_)
      · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hlog)]
        exact mul_le_mul_of_nonneg_left (hf l) (sub_nonneg.mpr hlog)
      · exact le_of_eq (by ring)
  change ‖W L‖ ≤ _
  have hp : ‖(Real.log L : ℂ) * P L‖ ≤ Real.log L * C := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg L)]
    exact mul_le_mul_of_nonneg_left (hf L) (Real.log_natCast_nonneg L)
  calc
    _ = ‖W L - (Real.log L : ℂ) * P L + (Real.log L : ℂ) * P L‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (step L) hp).trans (le_of_eq (by ring)))

private lemma short_sum (X U : ℕ) (f : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ m, U < m → f m = 0) (hb : ∀ m, 1 ≤ m → m ≤ X → m ≤ U → ‖f m‖ ≤ C) :
    ‖∑ m ∈ Icc 1 X, f m‖ ≤ U * C := by
  have e : ∑ m ∈ Icc 1 (min X U), f m = ∑ m ∈ Icc 1 X, f m := by
    refine sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _)) ?_
    intro m hm h
    exact hz m (lt_of_not_ge fun h' ↦ h (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      le_min (mem_Icc.mp hm).2 h'⟩))
  rw [← e]
  calc
    _ ≤ ∑ _m ∈ Icc 1 (min X U), C := by
      refine norm_sum_le_of_le _ ?_
      intro m hm
      simp only [mem_Icc, le_min_iff] at hm
      exact hb m hm.1 hm.2.1 hm.2.2
    _ = (min X U : ℕ) * C := by simp [Nat.card_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hC

private lemma tail_eq (f : ℕ → ℂ) (U X : ℕ) (hf : ∀ m, m ≤ U → f m = 0) :
    ∑ m ∈ Icc 1 X, f m = ∑ m ∈ Icc (U + 1) X, f m := by
  refine (sum_subset (Icc_subset_Icc (Nat.succ_pos U) le_rfl) ?_).symm
  intro m hm h
  exact hf m (Nat.le_of_not_gt fun h' ↦ h (mem_Icc.mpr ⟨h', (mem_Icc.mp hm).2⟩))

private lemma large_sum (X U : ℕ) (z : ℂ) (f g : AF) (C D : ℝ) (hC : 0 ≤ C)
    (hf : ∀ m, m ≤ U → f m = 0) (hg : ∀ n, n ≤ U → g n = 0)
    (hfb : ∀ m, U < m → m ≤ X → |f m| ≤ C) (hgb : ∀ n, U < n → n ≤ X → |g n| ≤ C)
    (bil : ∀ A B : ℕ → ℂ, (∀ m, ‖A m‖ ≤ C) → (∀ n, ‖B n‖ ≤ C) →
      ‖∑ m ∈ Icc (U + 1) X, ∑ n ∈ Icc (U + 1) (X / m), A m * B n * z^(m*n)‖ ≤ D) :
    ‖S X z (f * g)‖ ≤ D := by
  have aux (a : AF) (ha : ∀ n, n ≤ U → a n = 0) (hb : ∀ n, U < n → n ≤ X → |a n| ≤ C)
      (n : ℕ) : ‖(cut X a n : ℂ)‖ ≤ C := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hn : n ≤ X
    · rw [cut_eq _ hn]
      rcases le_or_gt n U with h | h
      · rw [ha n h, abs_zero]; exact hC
      · exact hb n h hn
    · rw [cut_zero _ (lt_of_not_ge hn), abs_zero]; exact hC
  have e : S X z (f * g) = ∑ m ∈ Icc (U + 1) X, ∑ n ∈ Icc (U + 1) (X / m),
      (cut X f m : ℂ) * (cut X g n : ℂ) * z ^ (m * n) := by
    rw [S_mul, tail_eq _ U X (by intro m hm; simp [hf m hm])]
    refine sum_congr rfl ?_
    intro m hm
    rw [tail_eq _ U (X / m) (by intro n hn; simp [hg n hn])]
    refine sum_congr rfl ?_
    intro n hn
    rw [cut_eq _ (mem_Icc.mp hm).2, cut_eq _ ((mem_Icc.mp hn).2.trans (Nat.div_le_self X m))]
  rw [e]
  exact bil (fun m ↦ cut X f m) (fun n ↦ cut X g n) (aux f hf hfb) (aux g hg hgb)

private lemma typeI (X U : ℕ) (z : ℂ) (f g : AF) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ m, U < m → f m = 0) (hb : ∀ m, m ≤ X → |f m| ≤ C)
    (hg : ∀ m, 1 ≤ m → m ≤ U → ‖∑ n ∈ Icc 1 (X / m), (g n : ℂ) * z ^ (m * n)‖ ≤ D) :
    ‖S X z (f * g)‖ ≤ U * (C * D) := by
  rw [S_mul]
  refine short_sum X U _ _ (mul_nonneg hC hD) ?_ ?_
  · intro m hm
    simp [hf m hm]
  · intro m hm hX hU
    simp only [mul_assoc, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hb m hX) (hg m hm hU) (norm_nonneg _) hC

end Vaughan

open Vaughan

/-- Vaughan's decomposition with equal cutoffs, for a bounded geometric phase. -/
theorem vaughan (T X : ℕ) (hT : 2 ≤ T) (hX : X ≤ T^1000)
    (hlog : Real.log ((T : ℝ)^1000) ≤ (T : ℝ)^2)
    (htau : ∀ m : ℕ, m ≤ T^1000 → (m.divisors.card : ℝ) ≤ (T : ℝ)^2)
    (z : ℂ) (hz : ‖z‖ = 1)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ T^200 → ∀ L : ℕ,
      ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ (T : ℝ)^204)
    (bil : ∀ A B : ℕ → ℂ, (∀ m, ‖A m‖ ≤ (T : ℝ)^2) → (∀ n, ‖B n‖ ≤ (T : ℝ)^2) →
      ‖∑ m ∈ Icc (T^100+1) X, ∑ n ∈ Icc (T^100+1) (X/m),
        A m * B n * z^(m*n)‖ ≤ 10000 * (T : ℝ)^982) :
    ‖∑ n ∈ Icc 1 X, (vonMangoldt n : ℂ) * z^n‖ ≤ 20000 * (T : ℝ)^982 := by
  let U := T ^ 100
  let a := cut U M
  let b := cut U vonMangoldt
  have ht : 1 ≤ T := le_trans (by decide) hT
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hu : 1 ≤ U := Nat.one_le_pow _ _ ht
  have hu2 : U * U = T ^ 200 := (pow_add T 100 100).symm
  have hlog' (n : ℕ) (hn : n ≤ X) : Real.log n ≤ (T : ℝ)^2 := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · exact (Real.log_le_log (by positivity) (by exact_mod_cast hn.trans hX)).trans hlog
  have h1 : ‖S X z (a * log)‖ ≤ 2 * (T : ℝ)^982 := by
    refine (typeI X U z a log 1 (2 * (T : ℝ)^2 * (T : ℝ)^204) zero_le_one (by positivity)
      (fun _ hm ↦ cut_zero _ hm) (fun m _ ↦ mu_le U m) ?_).trans ?_
    · intro m hm hmu
      have hmg : m ≤ T ^ 200 := hmu.trans ((Nat.le_mul_of_pos_right U hu).trans hu2.le)
      simp only [log_apply]
      exact (log_sum (fun n ↦ z ^ (m * n)) _ (geo m hm hmg) (X / m)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hlog' _ (Nat.div_le_self X m)) (by norm_num)) (by positivity))
    · calc
        _ = 2 * (T : ℝ)^306 := by unfold U; rw [Nat.cast_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (by decide)) (by norm_num)
  have h2 : ‖S X z b‖ ≤ (T : ℝ)^982 := by
    rw [S_apply]
    refine (short_sum X U _ ((T : ℝ)^2) (by positivity) ?_ ?_).trans ?_
    · intro m hm
      simp [b, cut_zero _ hm]
    · intro m _ hm hmu
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (small_le U m).trans (vonMangoldt_le_log.trans (hlog' m hm))
    · unfold U
      rw [Nat.cast_pow, ← pow_add]
      exact pow_le_pow_right₀ ht' (by decide)
  have h3 : ‖S X z (a * b * Z)‖ ≤ (T : ℝ)^982 := by
    refine (typeI X (U * U) z (a * b) Z ((T : ℝ)^2) ((T : ℝ)^204) (by positivity)
      (by positivity) (fun _ hm ↦ pair_zero hm) (fun m hm ↦ (pair_le U m).trans (hlog' m hm))
      ?_).trans ?_
    · intro m hm hmu
      have e : ∑ n ∈ Icc 1 (X / m), (Z n : ℂ) * z ^ (m * n) =
          ∑ n ∈ Icc 1 (X / m), z ^ (m * n) := by
        refine sum_congr rfl ?_
        intro n hn
        have hn' : 0 < n := (mem_Icc.mp hn).1
        simp [Z, zeta_apply_ne hn'.ne']
      rw [e]
      exact geo m hm (hmu.trans hu2.le) _
    · rw [hu2, Nat.cast_pow, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ ht' (by decide)
  have h4 : ‖S X z ((a * Z - 1) * (vonMangoldt - b))‖ ≤ 10000 * (T : ℝ)^982 := by
    refine large_sum X U z _ _ ((T : ℝ)^2) _ (by positivity) (fun _ hm ↦ co_zero hm)
      ?_ (fun m hm hx ↦ (co_le hu hm).trans (htau m (hx.trans hX))) ?_ bil
    · intro n hn
      change vonMangoldt n - cut U vonMangoldt n = 0
      rw [cut_eq _ hn, sub_self]
    · intro n hn hx
      change |vonMangoldt n - cut U vonMangoldt n| ≤ _
      rw [cut_zero _ hn, sub_zero, abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (hlog' n hx)
  change ‖S X z vonMangoldt‖ ≤ _
  rw [Vaughan.identity a b, map_sub, map_sub, map_add]
  have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h123 := (norm_sub_le _ _).trans (add_le_add h12 h3)
  exact ((norm_sub_le _ _).trans (add_le_add h123 h4)).trans (by
    linarith only [show 0 ≤ (T : ℝ)^982 by positivity])

end

end TLMC.P00000000076
