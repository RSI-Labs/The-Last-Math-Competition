import Main.GaussMeasure

namespace TLMC.P00000000137

open MeasureTheory Measure Filter Set
open scoped ENNReal Topology

/-- Clamping map onto `[0, 1]`. -/
noncomputable def gaussClamp (y : ℝ) : ℝ :=
  max 0 (min 1 y)

/-- Auxiliary partial-sum term `u_n(y) = n / (n + 1 + y)` so `w_n(y) = u_{n+1}(y) - u_n(y)`. -/
noncomputable def gaussU (n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 1 + y)

/-- Clamped initial cylinder transfer density `f_j(y) = w_j(clamp(y))` for branch `J_{j+1}`. -/
noncomputable def gaussInitWeight (j : ℕ) (y : ℝ) : ℝ :=
  gaussWeight j (gaussClamp y)

/-- Normalized Perron–Frobenius transfer operator of the Gauss map with respect to `gaussMeasure`,
clamped outside `[0, 1]`. -/
noncomputable def gaussTransfer (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, gaussWeight n (gaussClamp y) * g (gaussInvBranch (n + 1) (gaussClamp y))

/-- Contraction factor `θ = 191 / 216 < 1` of `gaussTransfer` in the Lipschitz seminorm on `[0, 1]`. -/
noncomputable def gaussContraction : ℝ :=
  191 / 216

/-- Predicate that `g` is `L`-Lipschitz on `[0, 1]`. -/
def IsLipOnUnit (L : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, |g x₁ - g x₂| ≤ L * |x₁ - x₂|

lemma gaussContraction_nonneg : 0 ≤ gaussContraction := by
  unfold gaussContraction; norm_num

lemma gaussContraction_lt_one : gaussContraction < 1 := by
  unfold gaussContraction; norm_num

lemma gaussClamp_mem_Icc (y : ℝ) : gaussClamp y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gaussClamp
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma gaussClamp_eq_self {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : gaussClamp y = y := by
  unfold gaussClamp
  rw [min_eq_right hy.2, max_eq_right hy.1]

lemma abs_gaussClamp_sub_le (y₁ y₂ : ℝ) : |gaussClamp y₁ - gaussClamp y₂| ≤ |y₁ - y₂| := by
  have h1 := le_abs_self (y₁ - y₂)
  have h2 := neg_le_abs (y₁ - y₂)
  unfold gaussClamp
  rcases le_total 1 y₁ with h1a | h1a <;> rcases le_total 1 y₂ with h2a | h2a
  · simp [min_eq_left h1a, min_eq_left h2a]
  · simp only [min_eq_left h1a, min_eq_right h2a, max_eq_right zero_le_one]
    rcases le_total 0 y₂ with h2b | h2b
    · rw [max_eq_right h2b, abs_le]; constructor <;> linarith
    · rw [max_eq_left h2b, abs_le]; constructor <;> linarith
  · simp only [min_eq_right h1a, min_eq_left h2a, max_eq_right zero_le_one]
    rcases le_total 0 y₁ with h1b | h1b
    · rw [max_eq_right h1b, abs_le]; constructor <;> linarith
    · rw [max_eq_left h1b, abs_le]; constructor <;> linarith
  · simp only [min_eq_right h1a, min_eq_right h2a]
    rcases le_total 0 y₁ with h1b | h1b <;> rcases le_total 0 y₂ with h2b | h2b
    · rw [max_eq_right h1b, max_eq_right h2b]
    · rw [max_eq_right h1b, max_eq_left h2b, abs_le]; constructor <;> linarith
    · rw [max_eq_left h1b, max_eq_right h2b, abs_le]; constructor <;> linarith
    · simp [max_eq_left h1b, max_eq_left h2b]

lemma continuous_of_global_lip {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : ∀ x₁ x₂ : ℝ, |g x₁ - g x₂| ≤ L * |x₁ - x₂|) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  calc
    |g y - g x| ≤ L * |y - x| := hg y x
    _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma gaussInvBranch_mem_Icc (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    gaussInvBranch (n + 1) y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gaussInvBranch
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + y := by
    push_cast; linarith [hy.1]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma IsLipOnUnit.abs_le {L : ℝ} {g : ℝ → ℝ} (hg : IsLipOnUnit L g)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L) :
    |g x| ≤ |g 0| + L := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub := hg x hx 0 h0
  rw [sub_zero, abs_of_nonneg hx.1] at hsub
  have htri : |g x| - |g 0| ≤ |g x - g 0| := abs_sub_abs_le_abs_sub (g x) (g 0)
  nlinarith [hx.2]

lemma summable_gaussTransfer_term {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg : IsLipOnUnit L g)
    (y : ℝ) :
    Summable (fun n : ℕ =>
      gaussWeight n (gaussClamp y) * g (gaussInvBranch (n + 1) (gaussClamp y))) := by
  have hy := gaussClamp_mem_Icc y
  refine Summable.of_norm_bounded ((hasSum_gaussWeight hy.1).summable.mul_left (|g 0| + L)) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussWeight_nonneg n hy.1), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hg.abs_le (gaussInvBranch_mem_Icc n hy) hL) (gaussWeight_nonneg n hy.1)

/-- Finite Abel summation identity for sequences with `d 0 = 0`. -/
lemma abel_sum_range (d a : ℕ → ℝ) (hd0 : d 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (d (n + 1) - d n) * a n =
      (∑ n ∈ Finset.range N, d (n + 1) * (a n - a (n + 1))) + d (N + 1) * a N := by
  induction N with
  | zero =>
    simp [hd0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => d (n + 1) * (a n - a (n + 1))) N]
    ring

lemma sum_inv_cube_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 2) ^ 3 ≤ 53 / 216 := by
  rcases N with _ | _ | N
  · norm_num
  · norm_num
  · have hsplit : ∑ n ∈ Finset.range (N + 2), (1 : ℝ) / ((n : ℝ) + 2) ^ 3 =
        (∑ n ∈ Finset.range 2, (1 : ℝ) / ((n : ℝ) + 2) ^ 3) +
        ∑ m ∈ Finset.range N, (1 : ℝ) / (((2 + m : ℕ) : ℝ) + 2) ^ 3 := by
      rw [add_comm N 2, Finset.sum_range_add]
    rw [hsplit]
    have hhead : ∑ n ∈ Finset.range 2, (1 : ℝ) / ((n : ℝ) + 2) ^ 3 = 35 / 216 := by
      simp [Finset.sum_range_succ]
      norm_num
    rw [hhead]
    have hterm : ∀ m : ℕ, (1 : ℝ) / (((2 + m : ℕ) : ℝ) + 2) ^ 3 ≤
        (1 / 4 : ℝ) * (1 / ((m : ℝ) + 3) - 1 / ((m : ℝ) + 4)) := by
      intro m
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h3 : (0 : ℝ) < (m : ℝ) + 3 := by linarith
      have h4 : (0 : ℝ) < (m : ℝ) + 4 := by linarith
      push_cast
      have heq : (2 : ℝ) + (m : ℝ) + 2 = (m : ℝ) + 4 := by ring
      rw [heq]
      have hdiff : (1 / 4 : ℝ) * (1 / ((m : ℝ) + 3) - 1 / ((m : ℝ) + 4)) =
          1 / (4 * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
        field_simp [h3.ne', h4.ne']
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : 4 * ((m : ℝ) + 3) ≤ ((m : ℝ) + 4) ^ 2 := by nlinarith
      calc
        4 * ((m : ℝ) + 3) * ((m : ℝ) + 4)
          ≤ ((m : ℝ) + 4) ^ 2 * ((m : ℝ) + 4) := mul_le_mul_of_nonneg_right hsq h4.le
        _ = ((m : ℝ) + 4) ^ 3 := by ring
    have htail_le : ∑ m ∈ Finset.range N, (1 : ℝ) / (((2 + m : ℕ) : ℝ) + 2) ^ 3 ≤
        ∑ m ∈ Finset.range N, (1 / 4 : ℝ) * (1 / ((m : ℝ) + 3) - 1 / ((m : ℝ) + 4)) :=
      Finset.sum_le_sum (fun m _ => hterm m)
    have htele : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, (1 / 4 : ℝ) * (1 / ((m : ℝ) + 3) - 1 / ((m : ℝ) + 4)) =
        (1 / 4 : ℝ) * (1 / 3 - 1 / ((M : ℝ) + 3)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [htele N] at htail_le
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 3) := by positivity
    linarith

lemma sum_second_lip_bound {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      gaussWeight n y₂ / (((n : ℝ) + 1 + y₁) * ((n : ℝ) + 1 + y₂)) ≤ 138 / 216 := by
  let term : ℕ → ℝ := fun n =>
    gaussWeight n y₂ / (((n : ℝ) + 1 + y₁) * ((n : ℝ) + 1 + y₂))
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := by
    intro n
    dsimp [term]
    have hw := gaussWeight_nonneg n hy₂.1
    have h1 : (0 : ℝ) < (n : ℝ) + 1 + y₁ := by linarith [hy₁.1, Nat.cast_nonneg (α := ℝ) n]
    have h2 : (0 : ℝ) < (n : ℝ) + 1 + y₂ := by linarith [hy₂.1, Nat.cast_nonneg (α := ℝ) n]
    exact div_nonneg hw (mul_pos h1 h2).le
  have ht0 : term 0 ≤ 1 / 2 := by
    dsimp [term, gaussWeight]
    simp only [Nat.cast_zero, zero_add]
    have h1 : (0 : ℝ) < 1 + y₂ := by linarith [hy₂.1]
    have h2 : (0 : ℝ) < 2 + y₂ := by linarith [hy₂.1]
    have h3 : (0 : ℝ) < 1 + y₁ := by linarith [hy₁.1]
    have heq : (1 + y₂) / ((1 + y₂) * (2 + y₂)) / ((1 + y₁) * (1 + y₂)) =
        1 / ((2 + y₂) * ((1 + y₁) * (1 + y₂))) := by
      field_simp [h1.ne', h2.ne', h3.ne']
    rw [heq]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hp : (1 : ℝ) ≤ (1 + y₁) * (1 + y₂) := by nlinarith [hy₁.1, hy₂.1]
    nlinarith [hy₂.1, hp]
  have ht1 : term 1 ≤ 1 / 18 := by
    dsimp [term, gaussWeight]
    norm_num
    have hfrac1 : (1 + y₂) / (2 + y₂) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by linarith [hy₂.1]) (by norm_num)]
      linarith [hy₂.2]
    have hprod2 : (4 : ℝ) ≤ (2 + y₁) * (2 + y₂) := by nlinarith [hy₁.1, hy₂.1]
    have hprod3 : (12 : ℝ) ≤ (3 + y₂) * ((2 + y₁) * (2 + y₂)) := by
      nlinarith [hy₂.1, hprod2]
    have hfrac2 : 1 / ((3 + y₂) * ((2 + y₁) * (2 + y₂))) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) hprod3
    have hrew : (1 + y₂) / ((2 + y₂) * (3 + y₂)) / ((2 + y₁) * (2 + y₂)) =
        ((1 + y₂) / (2 + y₂)) * (1 / ((3 + y₂) * ((2 + y₁) * (2 + y₂)))) := by
      have hp1 : (2 : ℝ) + y₂ ≠ 0 := by linarith [hy₂.1]
      have hp2 : (3 : ℝ) + y₂ ≠ 0 := by linarith [hy₂.1]
      have hp3 : (2 : ℝ) + y₁ ≠ 0 := by linarith [hy₁.1]
      field_simp [hp1, hp2, hp3]
    rw [hrew]
    calc
      ((1 + y₂) / (2 + y₂)) * (1 / ((3 + y₂) * ((2 + y₁) * (2 + y₂))))
        ≤ (2 / 3 : ℝ) * (1 / 12) :=
          mul_le_mul hfrac1 hfrac2 (by positivity) (by norm_num)
      _ = 1 / 18 := by norm_num
  have htm : ∀ m : ℕ, term (m + 2) ≤
      (1 / 2 : ℝ) * (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) -
        1 / (((m : ℝ) + 3) * ((m : ℝ) + 4))) := by
    intro m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by linarith
    have hm4 : (0 : ℝ) < (m : ℝ) + 4 := by linarith
    have hrhs : (1 / 2 : ℝ) * (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) -
        1 / (((m : ℝ) + 3) * ((m : ℝ) + 4))) =
        1 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
      field_simp [hm2.ne', hm3.ne', hm4.ne']
      ring
    rw [hrhs]
    dsimp [term, gaussWeight]
    push_cast
    rw [div_div]
    have hden_pos : (0 : ℝ) <
        (((m : ℝ) + 2 + 1 + y₂) * ((m : ℝ) + 2 + 2 + y₂)) *
        (((m : ℝ) + 2 + 1 + y₁) * ((m : ℝ) + 2 + 1 + y₂)) := by
      have : 0 ≤ y₁ := hy₁.1
      have : 0 ≤ y₂ := hy₂.1
      positivity
    rw [div_le_div_iff₀ hden_pos (mul_pos (mul_pos hm2 hm3) hm4)]
    have hy2_le : 1 + y₂ ≤ 2 := by linarith [hy₂.2]
    have h1 : (m : ℝ) + 3 ≤ (m : ℝ) + 2 + 1 + y₂ := by linarith [hy₂.1]
    have h2 : (m : ℝ) + 4 ≤ (m : ℝ) + 2 + 2 + y₂ := by linarith [hy₂.1]
    have h3 : (m : ℝ) + 3 ≤ (m : ℝ) + 2 + 1 + y₁ := by linarith [hy₁.1]
    have hprod1 : ((m : ℝ) + 3) * ((m : ℝ) + 4) ≤
        ((m : ℝ) + 2 + 1 + y₂) * ((m : ℝ) + 2 + 2 + y₂) :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    have hprod2 : ((m : ℝ) + 3) * ((m : ℝ) + 3) ≤
        ((m : ℝ) + 2 + 1 + y₁) * ((m : ℝ) + 2 + 1 + y₂) :=
      mul_le_mul h3 h1 (by positivity) (by linarith)
    have hprod : ((m : ℝ) + 3) ^ 3 * ((m : ℝ) + 4) ≤
        (((m : ℝ) + 2 + 1 + y₂) * ((m : ℝ) + 2 + 2 + y₂)) *
        (((m : ℝ) + 2 + 1 + y₁) * ((m : ℝ) + 2 + 1 + y₂)) := by
      calc
        ((m : ℝ) + 3) ^ 3 * ((m : ℝ) + 4) =
          (((m : ℝ) + 3) * ((m : ℝ) + 4)) * (((m : ℝ) + 3) * ((m : ℝ) + 3)) := by ring
        _ ≤ _ := mul_le_mul hprod1 hprod2 (mul_pos hm3 hm3).le
          (le_trans (mul_pos hm3 hm4).le hprod1)
    have hsq : 2 * ((m : ℝ) + 2) ≤ ((m : ℝ) + 3) ^ 2 := by nlinarith
    have hpoly : 2 * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) ≤
        ((m : ℝ) + 3) ^ 3 * ((m : ℝ) + 4) := by
      calc
        2 * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) =
          (2 * ((m : ℝ) + 2)) * (((m : ℝ) + 3) * ((m : ℝ) + 4)) := by ring
        _ ≤ ((m : ℝ) + 3) ^ 2 * (((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_right hsq (mul_pos hm3 hm4).le
        _ = ((m : ℝ) + 3) ^ 3 * ((m : ℝ) + 4) := by ring
    have h1y : (1 + y₂) * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) ≤
        2 * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
      mul_le_mul_of_nonneg_right hy2_le (mul_pos (mul_pos hm2 hm3) hm4).le
    linarith
  rcases N with _ | N
  · simp only [zero_add, Finset.sum_range_one]
    exact le_trans ht0 (by norm_num)
  · have hsplit : ∑ n ∈ Finset.range (N + 2), term n =
        term 0 + term 1 + ∑ m ∈ Finset.range N, term (m + 2) := by
      rw [add_comm N 2, Finset.sum_range_add]
      simp [Finset.sum_range_succ, add_assoc, add_comm 2]
    change ∑ n ∈ Finset.range (N + 2), term n ≤ 138 / 216
    rw [hsplit]
    have htail : ∑ m ∈ Finset.range N, term (m + 2) ≤
        ∑ m ∈ Finset.range N, (1 / 2 : ℝ) *
          (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) - 1 / (((m : ℝ) + 3) * ((m : ℝ) + 4))) :=
      Finset.sum_le_sum (fun m _ => htm m)
    have htele : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, (1 / 2 : ℝ) *
          (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) - 1 / (((m : ℝ) + 3) * ((m : ℝ) + 4))) =
        (1 / 2 : ℝ) * (1 / 6 - 1 / (((M : ℝ) + 2) * ((M : ℝ) + 3))) := by
      intro M
      induction M with
      | zero => norm_num
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [htele N] at htail
    have hpos : (0 : ℝ) ≤ 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by positivity
    linarith

/-- Key Kuzmin–Lévy Lipschitz contraction: `gaussTransfer` contracts the Lipschitz constant
on `[0, 1]` by `gaussContraction = 191 / 216 < 1`. -/
theorem abs_gaussTransfer_sub_le {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg : IsLipOnUnit L g)
    (y₁ y₂ : ℝ) :
    |gaussTransfer g y₁ - gaussTransfer g y₂| ≤
      (gaussContraction * L) * |y₁ - y₂| := by
  set z₁ := gaussClamp y₁
  set z₂ := gaussClamp y₂
  have hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1 := gaussClamp_mem_Icc y₁
  have hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1 := gaussClamp_mem_Icc y₂
  suffices hunit :
      |(∑' n : ℕ, gaussWeight n z₁ * g (gaussInvBranch (n + 1) z₁)) -
        (∑' n : ℕ, gaussWeight n z₂ * g (gaussInvBranch (n + 1) z₂))| ≤
      (gaussContraction * L) * |z₁ - z₂| by
    calc
      |gaussTransfer g y₁ - gaussTransfer g y₂|
        ≤ (gaussContraction * L) * |z₁ - z₂| := hunit
      _ ≤ (gaussContraction * L) * |y₁ - y₂| :=
        mul_le_mul_of_nonneg_left (abs_gaussClamp_sub_le y₁ y₂)
          (mul_nonneg gaussContraction_nonneg hL)
  let B : ℝ := |g 0| + L
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _) hL
  let d : ℕ → ℝ := fun n => gaussU n z₁ - gaussU n z₂
  let a : ℕ → ℝ := fun n => g (gaussInvBranch (n + 1) z₁)
  let b : ℕ → ℝ := fun n => g (gaussInvBranch (n + 1) z₂)
  have hd0 : d 0 = 0 := by simp [d, gaussU]
  have hpartial_bound : ∀ N : ℕ,
      |∑ n ∈ Finset.range (N + 1), (gaussWeight n z₁ * a n - gaussWeight n z₂ * b n)| ≤
        (gaussContraction * L) * |z₁ - z₂| + B / ((N : ℝ) + 1) := by
    intro N
    have hsplit : ∑ n ∈ Finset.range (N + 1), (gaussWeight n z₁ * a n - gaussWeight n z₂ * b n) =
        (∑ n ∈ Finset.range (N + 1), (d (n + 1) - d n) * a n) +
        (∑ n ∈ Finset.range (N + 1), gaussWeight n z₂ * (a n - b n)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hw1 := gaussWeight_eq_sub n hz₁.1
      have hw2 := gaussWeight_eq_sub n hz₂.1
      dsimp [d, gaussU]
      rw [hw1, hw2]
      push_cast
      ring
    rw [hsplit, abel_sum_range d a hd0 N]
    have htri1 :
        |((∑ n ∈ Finset.range N, d (n + 1) * (a n - a (n + 1))) + d (N + 1) * a N) +
          ∑ n ∈ Finset.range (N + 1), gaussWeight n z₂ * (a n - b n)| ≤
        (∑ n ∈ Finset.range N, |d (n + 1) * (a n - a (n + 1))|) +
        |d (N + 1) * a N| +
        (∑ n ∈ Finset.range (N + 1), |gaussWeight n z₂ * (a n - b n)|) := by
      calc
        |((∑ n ∈ Finset.range N, d (n + 1) * (a n - a (n + 1))) + d (N + 1) * a N) +
            ∑ n ∈ Finset.range (N + 1), gaussWeight n z₂ * (a n - b n)|
          ≤ |(∑ n ∈ Finset.range N, d (n + 1) * (a n - a (n + 1))) + d (N + 1) * a N| +
            |∑ n ∈ Finset.range (N + 1), gaussWeight n z₂ * (a n - b n)| := abs_add_le _ _
        _ ≤ |∑ n ∈ Finset.range N, d (n + 1) * (a n - a (n + 1))| + |d (N + 1) * a N| +
            |∑ n ∈ Finset.range (N + 1), gaussWeight n z₂ * (a n - b n)| := by
            linarith [abs_add_le (∑ n ∈ Finset.range N, d (n + 1) * (a n - a (n + 1)))
              (d (N + 1) * a N)]
        _ ≤ _ := by
            linarith [Finset.abs_sum_le_sum_abs (fun n => d (n + 1) * (a n - a (n + 1)))
              (Finset.range N),
              Finset.abs_sum_le_sum_abs (fun n => gaussWeight n z₂ * (a n - b n))
              (Finset.range (N + 1))]
    have hd_bound : ∀ n : ℕ, |d (n + 1)| ≤
        (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2) * |z₁ - z₂| := by
      intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 1 + z₁ := by push_cast; linarith [hz₁.1]
      have h2 : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 1 + z₂ := by push_cast; linarith [hz₂.1]
      have hp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 + z₁ := by linarith
      have hp2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 + z₂ := by linarith
      have heq : d (n + 1) =
          (((n + 1 : ℕ) : ℝ) * (z₂ - z₁)) /
          ((((n + 1 : ℕ) : ℝ) + 1 + z₁) * (((n + 1 : ℕ) : ℝ) + 1 + z₂)) := by
        dsimp [d, gaussU]
        field_simp [hp1.ne', hp2.ne']
        ring
      rw [heq, abs_div, abs_mul, abs_sub_comm z₂ z₁,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
        abs_of_pos (mul_pos hp1 hp2), mul_div_right_comm]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc
        ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) * ((n : ℝ) + 2) := sq _
        _ ≤ _ := by
          have h1' : (n : ℝ) + 2 ≤ (n : ℝ) + 1 + 1 + z₁ := by linarith [hz₁.1]
          have h2' : (n : ℝ) + 2 ≤ (n : ℝ) + 1 + 1 + z₂ := by linarith [hz₂.1]
          exact mul_le_mul h1' h2' (by positivity) (by linarith)
    have hsum1 : ∑ n ∈ Finset.range N, |d (n + 1) * (a n - a (n + 1))| ≤
        (53 / 216 : ℝ) * L * |z₁ - z₂| := by
      have hterm1 : ∀ n : ℕ, |d (n + 1) * (a n - a (n + 1))| ≤
          (L * |z₁ - z₂|) * ((1 : ℝ) / ((n : ℝ) + 2) ^ 3) := by
        intro n
        rw [abs_mul]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have ha_diff : |a n - a (n + 1)| ≤ L / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          have hlip := hg (gaussInvBranch (n + 1) z₁) (gaussInvBranch_mem_Icc n hz₁)
            (gaussInvBranch (n + 2) z₁) (gaussInvBranch_mem_Icc (n + 1) hz₁)
          have hp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + z₁ := by push_cast; linarith [hz₁.1]
          have hp2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + z₁ := by push_cast; linarith [hz₁.1]
          have hdiff_inv : gaussInvBranch (n + 1) z₁ - gaussInvBranch (n + 2) z₁ =
              1 / ((((n + 1 : ℕ) : ℝ) + z₁) * (((n + 2 : ℕ) : ℝ) + z₁)) := by
            unfold gaussInvBranch
            field_simp [hp1.ne', hp2.ne']
            push_cast
            ring
          have hrhs_abs : |1 / ((((n + 1 : ℕ) : ℝ) + z₁) * (((n + 2 : ℕ) : ℝ) + z₁))| =
              1 / ((((n + 1 : ℕ) : ℝ) + z₁) * (((n + 2 : ℕ) : ℝ) + z₁)) :=
            abs_of_pos (div_pos one_pos (mul_pos hp1 hp2))
          rw [hdiff_inv, hrhs_abs] at hlip
          calc
            |a n - a (n + 1)| ≤
              L * (1 / ((((n + 1 : ℕ) : ℝ) + z₁) * (((n + 2 : ℕ) : ℝ) + z₁))) := hlip
            _ ≤ L * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ hL
              refine one_div_le_one_div_of_le (by positivity) ?_
              push_cast
              exact mul_le_mul (by linarith [hz₁.1]) (by linarith [hz₁.1])
                (by positivity) (by linarith [hz₁.1])
            _ = L / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := mul_one_div _ _
        calc
          |d (n + 1)| * |a n - a (n + 1)|
            ≤ ((((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2) * |z₁ - z₂|) *
              (L / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
              mul_le_mul (hd_bound n) ha_diff (abs_nonneg _) (by positivity)
          _ = (L * |z₁ - z₂|) * ((1 : ℝ) / ((n : ℝ) + 2) ^ 3) := by
              have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
              have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
              field_simp [h1, h2]
      calc
        ∑ n ∈ Finset.range N, |d (n + 1) * (a n - a (n + 1))|
          ≤ ∑ n ∈ Finset.range N, (L * |z₁ - z₂|) * ((1 : ℝ) / ((n : ℝ) + 2) ^ 3) :=
            Finset.sum_le_sum (fun n _ => hterm1 n)
        _ = (L * |z₁ - z₂|) * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 2) ^ 3 := by
            rw [← Finset.mul_sum]
        _ ≤ (L * |z₁ - z₂|) * (53 / 216) :=
            mul_le_mul_of_nonneg_left (sum_inv_cube_le N) (mul_nonneg hL (abs_nonneg _))
        _ = (53 / 216 : ℝ) * L * |z₁ - z₂| := by ring
    have hbdry : |d (N + 1) * a N| ≤ B / ((N : ℝ) + 1) := by
      rw [abs_mul]
      have haN : |a N| ≤ B := hg.abs_le (gaussInvBranch_mem_Icc N hz₁) hL
      have hz_diff : |z₁ - z₂| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
      have hdN : |d (N + 1)| ≤ 1 / ((N : ℝ) + 1) := by
        calc
          |d (N + 1)| ≤ (((N : ℝ) + 1) / ((N : ℝ) + 2) ^ 2) * |z₁ - z₂| := hd_bound N
          _ ≤ (((N : ℝ) + 1) / ((N : ℝ) + 2) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hz_diff (by positivity)
          _ ≤ 1 / ((N : ℝ) + 1) := by
            rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
      calc
        |d (N + 1)| * |a N| ≤ (1 / ((N : ℝ) + 1)) * B :=
          mul_le_mul hdN haN (abs_nonneg _) (by positivity)
        _ = B / ((N : ℝ) + 1) := by ring
    have hsum2 : ∑ n ∈ Finset.range (N + 1), |gaussWeight n z₂ * (a n - b n)| ≤
        (138 / 216 : ℝ) * L * |z₁ - z₂| := by
      have hterm2 : ∀ n : ℕ, |gaussWeight n z₂ * (a n - b n)| ≤
          (L * |z₁ - z₂|) *
          (gaussWeight n z₂ / (((n : ℝ) + 1 + z₁) * ((n : ℝ) + 1 + z₂))) := by
        intro n
        rw [abs_mul, abs_of_nonneg (gaussWeight_nonneg n hz₂.1)]
        have hlip := hg (gaussInvBranch (n + 1) z₁) (gaussInvBranch_mem_Icc n hz₁)
          (gaussInvBranch (n + 1) z₂) (gaussInvBranch_mem_Icc n hz₂)
        have hp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + z₁ := by
          push_cast; linarith [hz₁.1, Nat.cast_nonneg (α := ℝ) n]
        have hp2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + z₂ := by
          push_cast; linarith [hz₂.1, Nat.cast_nonneg (α := ℝ) n]
        have hdiff_inv : |gaussInvBranch (n + 1) z₁ - gaussInvBranch (n + 1) z₂| =
            |z₁ - z₂| / (((n : ℝ) + 1 + z₁) * ((n : ℝ) + 1 + z₂)) := by
          have heq : gaussInvBranch (n + 1) z₁ - gaussInvBranch (n + 1) z₂ =
              (z₂ - z₁) / ((((n + 1 : ℕ) : ℝ) + z₁) * (((n + 1 : ℕ) : ℝ) + z₂)) := by
            unfold gaussInvBranch
            field_simp [hp1.ne', hp2.ne']
            ring
          rw [heq, abs_div, abs_sub_comm z₂ z₁, abs_of_pos (mul_pos hp1 hp2)]
          push_cast
          rfl
        rw [hdiff_inv] at hlip
        calc
          gaussWeight n z₂ * |a n - b n|
            ≤ gaussWeight n z₂ * (L * (|z₁ - z₂| / (((n : ℝ) + 1 + z₁) * ((n : ℝ) + 1 + z₂)))) :=
              mul_le_mul_of_nonneg_left hlip (gaussWeight_nonneg n hz₂.1)
          _ = (L * |z₁ - z₂|) *
              (gaussWeight n z₂ / (((n : ℝ) + 1 + z₁) * ((n : ℝ) + 1 + z₂))) := by ring
      calc
        ∑ n ∈ Finset.range (N + 1), |gaussWeight n z₂ * (a n - b n)|
          ≤ ∑ n ∈ Finset.range (N + 1), (L * |z₁ - z₂|) *
              (gaussWeight n z₂ / (((n : ℝ) + 1 + z₁) * ((n : ℝ) + 1 + z₂))) :=
            Finset.sum_le_sum (fun n _ => hterm2 n)
        _ = (L * |z₁ - z₂|) * ∑ n ∈ Finset.range (N + 1),
              gaussWeight n z₂ / (((n : ℝ) + 1 + z₁) * ((n : ℝ) + 1 + z₂)) := by
            rw [← Finset.mul_sum]
        _ ≤ (L * |z₁ - z₂|) * (138 / 216) :=
            mul_le_mul_of_nonneg_left (sum_second_lip_bound hz₁ hz₂ N)
              (mul_nonneg hL (abs_nonneg _))
        _ = (138 / 216 : ℝ) * L * |z₁ - z₂| := by ring
    unfold gaussContraction
    linarith
  have hs1 := summable_gaussTransfer_term hL hg y₁
  have hs2 := summable_gaussTransfer_term hL hg y₂
  have ht1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), gaussWeight n z₁ * a n)
      atTop (𝓝 (∑' n : ℕ, gaussWeight n z₁ * a n)) :=
    (hs1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), gaussWeight n z₂ * b n)
      atTop (𝓝 (∑' n : ℕ, gaussWeight n z₂ * b n)) :=
    (hs2.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have htlhs : Tendsto
      (fun N : ℕ => |∑ n ∈ Finset.range (N + 1), (gaussWeight n z₁ * a n - gaussWeight n z₂ * b n)|)
      atTop (𝓝 |(∑' n : ℕ, gaussWeight n z₁ * a n) - (∑' n : ℕ, gaussWeight n z₂ * b n)|) := by
    simpa only [Finset.sum_sub_distrib] using (ht1.sub ht2).abs
  have htrhs : Tendsto
      (fun N : ℕ => (gaussContraction * L) * |z₁ - z₂| + B / ((N : ℝ) + 1))
      atTop (𝓝 ((gaussContraction * L) * |z₁ - z₂| + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [add_zero] at htrhs
  exact le_of_tendsto_of_tendsto htlhs htrhs (Filter.Eventually.of_forall hpartial_bound)

lemma isLipOnUnit_gaussTransfer {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg : IsLipOnUnit L g) :
    IsLipOnUnit (gaussContraction * L) (gaussTransfer g) :=
  fun x₁ _ x₂ _ => abs_gaussTransfer_sub_le hL hg x₁ x₂

lemma abs_gaussInitWeight_sub_le (j : ℕ) (y₁ y₂ : ℝ) :
    |gaussInitWeight j y₁ - gaussInitWeight j y₂| ≤
      (4 * gaussKuzminMeasure (j + 1)) * |y₁ - y₂| := by
  set z₁ := gaussClamp y₁
  set z₂ := gaussClamp y₂
  have hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1 := gaussClamp_mem_Icc y₁
  have hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1 := gaussClamp_mem_Icc y₂
  set k : ℝ := (j : ℝ) + 1
  have hk1 : (1 : ℝ) ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp1 : 0 < (k + z₁) * (k + 1 + z₁) := by
    have : 0 ≤ z₁ := hz₁.1; positivity
  have hp2 : 0 < (k + z₂) * (k + 1 + z₂) := by
    have : 0 ≤ z₂ := hz₂.1; positivity
  have hdiff : gaussInitWeight j y₁ - gaussInitWeight j y₂ =
      ((z₁ - z₂) * (k ^ 2 - k - 1 - z₁ - z₂ - z₁ * z₂)) /
      (((k + z₁) * (k + 1 + z₁)) * ((k + z₂) * (k + 1 + z₂))) := by
    unfold gaussInitWeight gaussWeight
    change (1 + z₁) / ((k + z₁) * ((j : ℝ) + 2 + z₁)) -
        (1 + z₂) / ((k + z₂) * ((j : ℝ) + 2 + z₂)) = _
    have hk2 : (j : ℝ) + 2 = k + 1 := by dsimp [k]; ring
    rw [hk2, div_sub_div _ _ hp1.ne' hp2.ne']
    congr 1
    ring
  have hnum : |k ^ 2 - k - 1 - z₁ - z₂ - z₁ * z₂| ≤ 2 * k * (k + 1) := by
    have hprod : 0 ≤ z₁ * z₂ ∧ z₁ * z₂ ≤ 1 :=
      ⟨mul_nonneg hz₁.1 hz₂.1, by nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]⟩
    rw [abs_le]
    constructor <;> nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2, hprod.1, hprod.2, hk1]
  have hden : (k * (k + 1)) * (k * (k + 1)) ≤
      ((k + z₁) * (k + 1 + z₁)) * ((k + z₂) * (k + 1 + z₂)) := by
    have h1 : k * (k + 1) ≤ (k + z₁) * (k + 1 + z₁) :=
      mul_le_mul (by linarith [hz₁.1]) (by linarith [hz₁.1]) (by positivity) (by linarith [hz₁.1])
    have h2 : k * (k + 1) ≤ (k + z₂) * (k + 1 + z₂) :=
      mul_le_mul (by linarith [hz₂.1]) (by linarith [hz₂.1]) (by positivity) (by linarith [hz₂.1])
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hstep1 : |gaussInitWeight j y₁ - gaussInitWeight j y₂| ≤
      (2 / (k * (k + 1))) * |z₁ - z₂| := by
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hp1 hp2)]
    calc
      |z₁ - z₂| * |k ^ 2 - k - 1 - z₁ - z₂ - z₁ * z₂| /
          (((k + z₁) * (k + 1 + z₁)) * ((k + z₂) * (k + 1 + z₂)))
        ≤ |z₁ - z₂| * (2 * k * (k + 1)) / ((k * (k + 1)) * (k * (k + 1))) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
            (by positivity) hden
      _ = (2 / (k * (k + 1))) * |z₁ - z₂| := by
          have hk0 : k ≠ 0 := by linarith
          have hk10 : k + 1 ≠ 0 := by linarith
          field_simp [hk0, hk10]
  have hgk_ge := gaussKuzminMeasure_ge (k := j + 1) (by omega)
  have hk_cast : ((j + 1 : ℕ) : ℝ) = k := by push_cast; rfl
  rw [hk_cast] at hgk_ge
  have hcoef : 2 / (k * (k + 1)) ≤ 4 * gaussKuzminMeasure (j + 1) := by
    have : 2 / (k * (k + 1)) = 4 * (1 / (2 * k * (k + 1))) := by
      have hk0 : k ≠ 0 := by linarith
      have hk10 : k + 1 ≠ 0 := by linarith
      field_simp [hk0, hk10]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hgk_ge (by norm_num)
  calc
    |gaussInitWeight j y₁ - gaussInitWeight j y₂|
      ≤ (2 / (k * (k + 1))) * |z₁ - z₂| := hstep1
    _ ≤ (4 * gaussKuzminMeasure (j + 1)) * |z₁ - z₂| :=
      mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    _ ≤ (4 * gaussKuzminMeasure (j + 1)) * |y₁ - y₂| :=
      mul_le_mul_of_nonneg_left (abs_gaussClamp_sub_le y₁ y₂)
        (mul_nonneg (by norm_num) (gaussKuzminMeasure_nonneg _))

lemma gaussTransfer_iterate_nonneg (j m : ℕ) (y : ℝ) :
    0 ≤ (gaussTransfer^[m] (gaussInitWeight j)) y := by
  induction m generalizing y with
  | zero =>
    exact gaussWeight_nonneg j (gaussClamp_mem_Icc y).1
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold gaussTransfer
    exact tsum_nonneg fun n =>
      mul_nonneg (gaussWeight_nonneg n (gaussClamp_mem_Icc y).1) (ih _)

lemma gaussTransfer_iterate_global_lip (j m : ℕ) :
    ∀ y₁ y₂ : ℝ,
      |(gaussTransfer^[m] (gaussInitWeight j)) y₁ -
        (gaussTransfer^[m] (gaussInitWeight j)) y₂| ≤
      (4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1)) * |y₁ - y₂| := by
  induction m with
  | zero =>
    intro y₁ y₂
    simpa using abs_gaussInitWeight_sub_le j y₁ y₂
  | succ m ih =>
    intro y₁ y₂
    rw [Function.iterate_succ_apply']
    have hL : 0 ≤ 4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg gaussContraction_nonneg m))
        (gaussKuzminMeasure_nonneg _)
    have hlip : IsLipOnUnit (4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1))
        (gaussTransfer^[m] (gaussInitWeight j)) :=
      fun x₁ _ x₂ _ => ih x₁ x₂
    calc
      |gaussTransfer (gaussTransfer^[m] (gaussInitWeight j)) y₁ -
          gaussTransfer (gaussTransfer^[m] (gaussInitWeight j)) y₂|
        ≤ (gaussContraction * (4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1))) *
          |y₁ - y₂| := abs_gaussTransfer_sub_le hL hlip y₁ y₂
      _ = (4 * gaussContraction ^ (m + 1) * gaussKuzminMeasure (j + 1)) * |y₁ - y₂| := by
          ring

lemma continuous_gaussTransfer_iterate (j m : ℕ) :
    Continuous (gaussTransfer^[m] (gaussInitWeight j)) := by
  refine continuous_of_global_lip ?_ (gaussTransfer_iterate_global_lip j m)
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg gaussContraction_nonneg m))
    (gaussKuzminMeasure_nonneg _)

/-- Adjoint `lintegral` property of `gaussTransfer` against `(E.indicator 1) ∘ gaussMap`. -/
lemma lintegral_gaussTransfer_indicator {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_lip : IsLipOnUnit L g) (hg_cont : Continuous g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ x, ENNReal.ofReal (g x) * (E.indicator (1 : ℝ → ℝ≥0∞)) (gaussMap x) ∂gaussMeasure =
      ∫⁻ y, ENNReal.ofReal (gaussTransfer g y) * E.indicator 1 y ∂gaussMeasure := by
  rw [lintegral_gaussMeasure_eq_tsum]
  have hae_Ioo : ∀ᵐ y ∂gaussMeasure, y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact gaussMeasure_compl_Ioo
  have hterm : ∀ n : ℕ,
      ∫⁻ y, ENNReal.ofReal (gaussWeight n y) *
          (ENNReal.ofReal (g (gaussInvBranch (n + 1) y)) *
            (E.indicator 1) (gaussMap (gaussInvBranch (n + 1) y))) ∂gaussMeasure =
      ∫⁻ y, ENNReal.ofReal (gaussWeight n (gaussClamp y) *
          g (gaussInvBranch (n + 1) (gaussClamp y))) * E.indicator 1 y ∂gaussMeasure := by
    intro n
    refine lintegral_congr_ae ?_
    filter_upwards [hae_Ioo] with y hy
    have hclamp : gaussClamp y = y := gaussClamp_eq_self ⟨hy.1.le, hy.2.le⟩
    rw [hclamp, gaussMap_gaussInvBranch hy,
      ENNReal.ofReal_mul (gaussWeight_nonneg n hy.1.le), mul_assoc]
  simp_rw [hterm]
  have hmeas_clamp : Measurable gaussClamp :=
    measurable_const.max (measurable_const.min measurable_id)
  have hmeas_term : ∀ n : ℕ,
      AEMeasurable (fun y =>
        ENNReal.ofReal (gaussWeight n (gaussClamp y) *
          g (gaussInvBranch (n + 1) (gaussClamp y))) * E.indicator 1 y) gaussMeasure := by
    intro n
    have hmw : Measurable (fun y => gaussWeight n (gaussClamp y)) := by
      unfold gaussWeight
      exact (measurable_const.add hmeas_clamp).div
        ((measurable_const.add hmeas_clamp).mul (measurable_const.add hmeas_clamp))
    have hmg : Measurable (fun y => g (gaussInvBranch (n + 1) (gaussClamp y))) := by
      refine hg_cont.measurable.comp ?_
      unfold gaussInvBranch
      exact measurable_const.div (measurable_const.add hmeas_clamp)
    exact ((ENNReal.measurable_ofReal.comp (hmw.mul hmg)).mul
      (measurable_const.indicator hE)).aemeasurable
  rw [← lintegral_tsum hmeas_term]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_Ioo] with y hy
  simp_rw [ENNReal.tsum_mul_right]
  congr 1
  unfold gaussTransfer
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (gaussWeight_nonneg n (gaussClamp_mem_Icc y).1) (hg_nn _))
    (summable_gaussTransfer_term hL hg_lip y)]

/-- Exact transfer representation of `μ_G(J_{j+1} ∩ T^{-(m+1)}(E))`. -/
lemma gaussMeasure_inter_preimage_iterate_eq (j m : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    gaussMeasure (gaussBranch (j + 1) ∩ (gaussMap^[m + 1]) ⁻¹' E) =
      ∫⁻ y in E, ENNReal.ofReal ((gaussTransfer^[m] (gaussInitWeight j)) y) ∂gaussMeasure := by
  induction m generalizing E with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq]
    have hlhs : gaussMeasure (gaussBranch (j + 1) ∩ gaussMap ⁻¹' E) =
        ∫⁻ x in gaussBranch (j + 1), (E.indicator (1 : ℝ → ℝ≥0∞)) (gaussMap x) ∂gaussMeasure := by
      rw [Set.inter_comm, ← Measure.restrict_apply (measurable_gaussMap hE),
        ← lintegral_indicator_one (measurable_gaussMap hE)]
      rfl
    rw [hlhs, setLIntegral_gaussBranch_eq j]
    have hae_Ioo : ∀ᵐ y ∂gaussMeasure, y ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact gaussMeasure_compl_Ioo
    have hcongr :
        ∫⁻ y, ENNReal.ofReal (gaussWeight j y) *
            (E.indicator 1) (gaussMap (gaussInvBranch (j + 1) y)) ∂gaussMeasure =
        ∫⁻ y, E.indicator (fun y => ENNReal.ofReal (gaussInitWeight j y)) y ∂gaussMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_Ioo] with y hy
      have hclamp : gaussClamp y = y := gaussClamp_eq_self ⟨hy.1.le, hy.2.le⟩
      rw [gaussMap_gaussInvBranch hy]
      by_cases hyE : y ∈ E <;> simp [hyE, gaussInitWeight, hclamp]
    rw [hcongr, lintegral_indicator hE]
  | succ m ih =>
    have hpre : (gaussMap^[m + 2]) ⁻¹' E = (gaussMap^[m + 1]) ⁻¹' (gaussMap ⁻¹' E) := by
      ext x
      simp only [Set.mem_preimage, Function.iterate_succ_apply']
    rw [hpre, ih (measurable_gaussMap hE)]
    have hlhs :
        ∫⁻ x in gaussMap ⁻¹' E,
          ENNReal.ofReal ((gaussTransfer^[m] (gaussInitWeight j)) x) ∂gaussMeasure =
        ∫⁻ x, ENNReal.ofReal ((gaussTransfer^[m] (gaussInitWeight j)) x) *
          (E.indicator 1) (gaussMap x) ∂gaussMeasure := by
      rw [← lintegral_indicator (measurable_gaussMap hE)]
      refine lintegral_congr fun x => ?_
      by_cases hx : gaussMap x ∈ E <;> simp [hx]
    rw [hlhs]
    have hL : 0 ≤ 4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg gaussContraction_nonneg m))
        (gaussKuzminMeasure_nonneg _)
    have hlip : IsLipOnUnit (4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1))
        (gaussTransfer^[m] (gaussInitWeight j)) :=
      fun x₁ _ x₂ _ => gaussTransfer_iterate_global_lip j m x₁ x₂
    rw [lintegral_gaussTransfer_indicator hL hlip (continuous_gaussTransfer_iterate j m)
      (gaussTransfer_iterate_nonneg j m) hE]
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun y => ?_
    rw [Function.iterate_succ_apply']
    by_cases hy : y ∈ E <;> simp [hy]

/-- Uniform pointwise exponential convergence of `P^m f_j` to `gaussKuzminMeasure (j + 1)`
on `[0, 1]`. -/
lemma abs_gaussTransfer_iterate_sub_measure_le (j m : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(gaussTransfer^[m] (gaussInitWeight j)) y - gaussKuzminMeasure (j + 1)| ≤
      4 * gaussContraction ^ m * gaussKuzminMeasure (j + 1) := by
  set g := gaussTransfer^[m] (gaussInitWeight j)
  set p := gaussKuzminMeasure (j + 1)
  set δ := 4 * gaussContraction ^ m * p
  have hδ_nn : 0 ≤ δ :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg gaussContraction_nonneg m))
      (gaussKuzminMeasure_nonneg _)
  have hint : ∫⁻ z, ENNReal.ofReal (g z) ∂gaussMeasure = ENNReal.ofReal p := by
    have hu := gaussMeasure_inter_preimage_iterate_eq j m MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ, Measure.restrict_univ] at hu
    rw [← hu, gaussMeasure_gaussBranch (by omega)]
  have hae_Ioo : ∀ᵐ z ∂gaussMeasure, z ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact gaussMeasure_compl_Ioo
  have hlip_bound : ∀ z ∈ Set.Ioo (0 : ℝ) 1, |g y - g z| ≤ δ := by
    intro z hz
    have hz_diff : |y - z| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
    calc
      |g y - g z| ≤ δ * |y - z| := gaussTransfer_iterate_global_lip j m y z
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hz_diff hδ_nn
      _ = δ := mul_one δ
  have hupper : g y - δ ≤ p := by
    have hle_int : ∫⁻ _ : ℝ, ENNReal.ofReal (g y - δ) ∂gaussMeasure ≤
        ∫⁻ z : ℝ, ENNReal.ofReal (g z) ∂gaussMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_Ioo] with z hz
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [(abs_le.mp (hlip_bound z hz)).2]
    rw [lintegral_const, measure_univ, mul_one, hint] at hle_int
    by_cases hpos : 0 ≤ g y - δ
    · exact (ENNReal.ofReal_le_ofReal_iff (gaussKuzminMeasure_nonneg _)).mp hle_int
    · linarith [gaussKuzminMeasure_nonneg (j + 1)]
  have hlower : p ≤ g y + δ := by
    have hle_int : ∫⁻ z : ℝ, ENNReal.ofReal (g z) ∂gaussMeasure ≤
        ∫⁻ _ : ℝ, ENNReal.ofReal (g y + δ) ∂gaussMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_Ioo] with z hz
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [(abs_le.mp (hlip_bound z hz)).1]
    rw [lintegral_const, measure_univ, mul_one, hint] at hle_int
    have hgy_nn : 0 ≤ g y + δ := add_nonneg (gaussTransfer_iterate_nonneg j m y) hδ_nn
    exact (ENNReal.ofReal_le_ofReal_iff hgy_nn).mp hle_int
  rw [abs_le]
  constructor <;> linarith

/-- **Exponential `ψ`-mixing of the Gauss map on branches**:
for all `j, l ≥ 1` and `d ≥ 1`,
`|μ_G(J_j ∩ T^{-d}(J_l)) - μ_G(J_j) μ_G(J_l)| ≤ 4 θ^{d-1} μ_G(J_j) μ_G(J_l)`. -/
theorem abs_gaussMeasure_real_inter_preimage_sub_le {j l d : ℕ}
    (hj : 1 ≤ j) (hl : 1 ≤ l) (hd : 1 ≤ d) :
    |gaussMeasure.real (gaussBranch j ∩ (gaussMap^[d]) ⁻¹' gaussBranch l) -
        gaussKuzminMeasure j * gaussKuzminMeasure l| ≤
      4 * gaussContraction ^ (d - 1) * gaussKuzminMeasure j * gaussKuzminMeasure l := by
  obtain ⟨j₀, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨l₀, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  set g := gaussTransfer^[m] (gaussInitWeight j₀)
  set pj := gaussKuzminMeasure (j₀ + 1)
  set pl := gaussKuzminMeasure (l₀ + 1)
  set δ := 4 * gaussContraction ^ m * pj
  have hpj_nn : 0 ≤ pj := gaussKuzminMeasure_nonneg _
  have hpl_nn : 0 ≤ pl := gaussKuzminMeasure_nonneg _
  have hδ_nn : 0 ≤ δ :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg gaussContraction_nonneg m)) hpj_nn
  have hrep := gaussMeasure_inter_preimage_iterate_eq j₀ m (measurableSet_gaussBranch (l₀ + 1))
  have hup_enn :
      gaussMeasure (gaussBranch (j₀ + 1) ∩ (gaussMap^[m + 1]) ⁻¹' gaussBranch (l₀ + 1)) ≤
      ENNReal.ofReal ((pj + δ) * pl) := by
    rw [hrep]
    calc
      ∫⁻ y in gaussBranch (l₀ + 1), ENNReal.ofReal (g y) ∂gaussMeasure
        ≤ ∫⁻ _ in gaussBranch (l₀ + 1), ENNReal.ofReal (pj + δ) ∂gaussMeasure := by
          refine setLIntegral_mono' (measurableSet_gaussBranch (l₀ + 1)) ?_
          intro y hy
          have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
            have h := gaussBranch_subset_Ioo (by omega) hy
            exact ⟨h.1.le, h.2.le⟩
          have hbd := abs_gaussTransfer_iterate_sub_measure_le j₀ m hy01
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [(abs_le.mp hbd).2]
      _ = ENNReal.ofReal (pj + δ) * gaussMeasure (gaussBranch (l₀ + 1)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((pj + δ) * pl) := by
          rw [gaussMeasure_gaussBranch (by omega),
            ← ENNReal.ofReal_mul (add_nonneg hpj_nn hδ_nn)]
  have hup :
      gaussMeasure.real (gaussBranch (j₀ + 1) ∩ (gaussMap^[m + 1]) ⁻¹' gaussBranch (l₀ + 1)) ≤
      (pj + δ) * pl := by
    rw [Measure.real]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hpj_nn hδ_nn) hpl_nn)] at this
  have hlow :
      (pj - δ) * pl ≤
      gaussMeasure.real (gaussBranch (j₀ + 1) ∩ (gaussMap^[m + 1]) ⁻¹' gaussBranch (l₀ + 1)) := by
    by_cases hpos : 0 ≤ pj - δ
    · have hlow_enn :
          ENNReal.ofReal ((pj - δ) * pl) ≤
          gaussMeasure (gaussBranch (j₀ + 1) ∩ (gaussMap^[m + 1]) ⁻¹' gaussBranch (l₀ + 1)) := by
        rw [hrep, ENNReal.ofReal_mul hpos, ← gaussMeasure_gaussBranch (by omega),
          ← setLIntegral_const]
        refine setLIntegral_mono' (measurableSet_gaussBranch (l₀ + 1)) ?_
        intro y hy
        have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
          have h := gaussBranch_subset_Ioo (by omega) hy
          exact ⟨h.1.le, h.2.le⟩
        have hbd := abs_gaussTransfer_iterate_sub_measure_le j₀ m hy01
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [(abs_le.mp hbd).1]
      rw [Measure.real]
      have hfin :
          gaussMeasure (gaussBranch (j₀ + 1) ∩ (gaussMap^[m + 1]) ⁻¹' gaussBranch (l₀ + 1)) ≠ ∞ :=
        measure_ne_top gaussMeasure _
      have := ENNReal.toReal_mono hfin hlow_enn
      rwa [ENNReal.toReal_ofReal (mul_nonneg hpos hpl_nn)] at this
    · have hneg : (pj - δ) * pl ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hpl_nn
      exact le_trans hneg ENNReal.toReal_nonneg
  rw [abs_le]
  constructor
  · change -(δ * pl) ≤ _
    linarith
  · change _ ≤ δ * pl
    linarith

end TLMC.P00000000137
