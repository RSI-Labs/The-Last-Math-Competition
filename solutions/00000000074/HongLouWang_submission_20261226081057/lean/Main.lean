import Mathlib

open MeasureTheory Filter Finset Topology
noncomputable section
namespace TLMC.P00000000074

/-- Coordinates at nonprimes are unused. -/
abbrev Ω := ℕ → Circle

def whole : TopologicalSpace.PositiveCompacts Ω := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

abbrev law : Measure Ω := Measure.haarMeasure whole

instance : IsProbabilityMeasure law := ⟨Measure.haarMeasure_self (K₀ := whole)⟩

/-- Product with multiplicity on positive integers. -/
def f (w : Ω) (n : ℕ) : ℂ := (n.primeFactorsList.map fun p ↦ (w p : ℂ)).prod

def S (n : ℕ) (w : Ω) : ℂ := ∑ i ∈ Icc 1 n, f w i

def Upper (w : Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n : ℕ in atTop, ‖S n w‖ ≤ C * (n : ℝ) ^ (1 / 4 + ε)

def Lower (w : Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
  ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 4 - ε) ≤ ‖S n w‖

def block (n : ℕ) := n.primesLE \ (n / 2).primesLE

def Z (s : Finset ℕ) (w : Ω) : ℂ := ∑ p ∈ s, (w p : ℂ)

def flipAt (s : Finset ℕ) : Ω := fun p ↦ if p ∈ s then -1 else 1

theorem mem_block {p n : ℕ} : p ∈ block n ↔ p ≤ n ∧ p.Prime ∧ n / 2 < p := by
  simp only [block, Finset.mem_sdiff, Nat.mem_primesLE, ← not_le]; tauto

lemma flip_difference (n : ℕ) (w : Ω) :
    S n w - S n (flipAt (block n) * w) = 2 * Z (block n) w :=
  let s := block n
  have hsub : s ⊆ Icc 1 n := fun p hp ↦
    let h := mem_block.mp hp
    mem_Icc.mpr ⟨h.2.1.pos, h.1⟩
  have same (i : ℕ) (hi : i ∈ Icc 1 n) (ho : i ∉ s) :
      f w i - f (flipAt s * w) i = 0 :=
    have h := mem_Icc.mp hi
    have hn : i ≠ 0 := Nat.ne_of_gt h.1
    have aux (p : ℕ) (hp : p ∈ i.primeFactorsList) : p ∉ s := fun hs ↦
      have he : i = p := Nat.eq_of_dvd_of_lt_two_mul hn
        ((Nat.mem_primeFactorsList hn).mp hp).2 (by have := (mem_block.mp hs).2.2; omega)
      ho (he.symm ▸ hs)
    sub_eq_zero.mpr (congrArg List.prod (List.map_congr_left fun p hp ↦ by
      simp [flipAt, aux p hp]))
  calc
    _ = ∑ i ∈ Icc 1 n, (f w i - f (flipAt s * w) i) := (sum_sub_distrib ..).symm
    _ = ∑ i ∈ s, (f w i - f (flipAt s * w) i) := (sum_subset hsub same).symm
    _ = ∑ i ∈ s, 2 * (w i : ℂ) := sum_congr rfl fun i hi ↦ by
      simp [f, Nat.primeFactorsList_prime (mem_block.mp hi).2.1, flipAt, hi, two_mul]
    _ = _ := (mul_sum ..).symm

lemma cont_coord (i : ℕ) : Continuous fun w : Ω ↦ (w i : ℂ) :=
  continuous_subtypeVal.comp (continuous_apply i)

lemma cont_prod (l : List ℕ) : Continuous fun w : Ω ↦ (l.map fun p ↦ (w p : ℂ)).prod :=
  match l with
  | [] => continuous_const
  | a :: t => (cont_coord a).mul (cont_prod t)

lemma cont_S (n : ℕ) : Continuous (S n) :=
  continuous_finsetSum _ fun i _ ↦ cont_prod i.primeFactorsList

lemma cont_Z (s : Finset ℕ) : Continuous (Z s) :=
  continuous_finsetSum _ fun i _ ↦ cont_coord i

lemma intC {g : Ω → ℝ} (h : Continuous g) : Integrable g law :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fourth_pair (a b : ℂ) (hb : ‖b‖ = 1) :
    ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4 ≤ 2 * ‖a‖ ^ 4 + 12 * ‖a‖ ^ 2 + 2 :=
  have h : |inner ℝ a b| ≤ ‖a‖ := by simpa [hb] using abs_real_inner_le_norm a b
  have h' : (inner ℝ a b) ^ 2 ≤ ‖a‖ ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  calc
    _ = (‖a‖ ^ 2 + 2 * inner ℝ a b + 1) ^ 2 + (‖a‖ ^ 2 - 2 * inner ℝ a b + 1) ^ 2 := by
      simp only [show 4 = 2 * 2 by rfl, pow_mul, norm_add_sq_real, norm_sub_sq_real, hb, one_pow]
    _ ≤ _ := by nlinarith

lemma symm_integral (g : Ω → ℝ) (h : Continuous g) (u : Ω) :
    (∫ w, g w + g (u * w) ∂law) = 2 * ∫ w, g w ∂law := by
  rw [integral_add (intC h) (intC (g := fun w ↦ g (u * w))
    (h.comp (continuous_const.mul continuous_id))),
    integral_mul_left_eq_self, two_mul]

lemma flip_insert {i : ℕ} {s : Finset ℕ} (hi : i ∉ s) (w : Ω) :
    Z (insert i s) (flipAt {i} * w) = Z s w - (w i : ℂ) :=
  have he : Z s (flipAt {i} * w) = Z s w := sum_congr rfl fun p hp ↦ by
    simp [flipAt, show p ≠ i from fun h ↦ hi (h ▸ hp)]
  calc
    _ = ((flipAt {i} * w) i : ℂ) + Z s (flipAt {i} * w) := sum_insert hi
    _ = _ := by simp [he, flipAt, sub_eq_add_neg, add_comm]

lemma moments (s : Finset ℕ) :
    (∫ w, ‖Z s w‖ ^ 2 ∂law) = s.card ∧
    (∫ w, ‖Z s w‖ ^ 4 ∂law) ≤ 3 * (s.card : ℝ) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Z]
  | @insert i s hi ih =>
    have ins (w : Ω) : Z (insert i s) w = Z s w + (w i : ℂ) :=
      (sum_insert hi).trans (add_comm _ _)
    have h2 := (symm_integral (fun w ↦ ‖Z (insert i s) w‖ ^ 2)
      ((cont_Z (insert i s)).norm.pow 2) (flipAt {i})).symm
    have h4 := (symm_integral (fun w ↦ ‖Z (insert i s) w‖ ^ 4)
      ((cont_Z (insert i s)).norm.pow 4) (flipAt {i})).symm
    have hsmall : 2 * (∫ w, ‖Z (insert i s) w‖ ^ 2 ∂law) =
        ∫ w, 2 * (‖Z s w‖ ^ 2 + 1) ∂law :=
      h2.trans (integral_congr_ae (Eventually.of_forall fun w ↦ by
        dsimp only; rw [flip_insert hi, ins, parallelogram_law_with_norm ℝ, Circle.norm_coe, one_pow]))
    have hbig : 2 * (∫ w, ‖Z (insert i s) w‖ ^ 4 ∂law) ≤
        ∫ w, 2 * ‖Z s w‖ ^ 4 + 12 * ‖Z s w‖ ^ 2 + 2 ∂law :=
      h4.le.trans (integral_mono_of_nonneg (Eventually.of_forall fun w ↦ by
        exact add_nonneg (by positivity) (by positivity))
        (intC (((continuous_const.mul ((cont_Z s).norm.pow 4)).add
          (continuous_const.mul ((cont_Z s).norm.pow 2))).add continuous_const))
        (Eventually.of_forall fun w ↦ by
          dsimp only; rw [flip_insert hi, ins]; exact fourth_pair (Z s w) (w i) (Circle.norm_coe _)))
    have a : Integrable (fun w ↦ ‖Z s w‖ ^ 2) law := intC ((cont_Z s).norm.pow 2)
    have b : Integrable (fun w ↦ ‖Z s w‖ ^ 4) law := intC ((cont_Z s).norm.pow 4)
    rw [integral_const_mul, integral_add a (integrable_const _), ih.1] at hsmall
    have ab : Integrable (fun w ↦ 2 * ‖Z s w‖ ^ 4 + 12 * ‖Z s w‖ ^ 2) law :=
      (b.const_mul 2).add (a.const_mul 12)
    rw [integral_add ab (integrable_const _),
      integral_add (b.const_mul 2) (a.const_mul 12), integral_const_mul, integral_const_mul,
      ih.1] at hbig
    simp only [integral_const, probReal_univ, one_smul, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one] at hsmall hbig ⊢
    exact ⟨by linarith, by nlinarith [ih.2]⟩

/-- A bounded test for exceeding the proposed scale. -/
def test (n : ℕ) : Ω → ℝ :=
  {w | (n : ℝ) ^ (3 / 8 : ℝ) < ‖S n w‖}.indicator (fun _ ↦ 1)

lemma int_test (n : ℕ) : Integrable (test n) law :=
  (integrable_const (1 : ℝ)).indicator
    (measurableSet_lt measurable_const (cont_S n).norm.measurable)

lemma test_bounds (n : ℕ) (w : Ω) : 0 ≤ test n w ∧ test n w ≤ 1 := by
  unfold test Set.indicator; split <;> simp

lemma test_pair (n : ℕ) (hn : 2 * (n : ℝ) ^ (3 / 4 : ℝ) < ((block n).card : ℝ))
    (w : Ω) :
    let m : ℝ := (block n).card
    let x := ‖Z (block n) w‖
    12 * m * x ^ 2 ≤ 6 * m ^ 2 + x ^ 4 +
      36 * m ^ 2 * (test n w + test n (flipAt (block n) * w)) :=
  let u := flipAt (block n)
  let m : ℝ := (block n).card
  let x := ‖Z (block n) w‖
  let r := (n : ℝ) ^ (3 / 8 : ℝ)
  have small (a : Ω) (ha : ‖S n a‖ ≤ r) : test n a = 0 :=
    Set.indicator_of_notMem (not_lt.mpr ha) _
  have big (a : Ω) (ha : r < ‖S n a‖) : test n a = 1 := Set.indicator_of_mem ha _
  have good (h : 1 ≤ test n w + test n (u * w)) :
      12 * m * x ^ 2 ≤ 6 * m ^ 2 + x ^ 4 + 36 * m ^ 2 * (test n w + test n (u * w)) := by
    nlinarith [sq_nonneg (x ^ 2 - 6 * m), mul_le_mul_of_nonneg_left h (sq_nonneg m)]
  if h : r < ‖S n w‖ then good (by rw [big w h]; exact le_add_of_nonneg_right (test_bounds n _).1)
  else if k : r < ‖S n (u * w)‖ then
    good (by rw [big _ k]; exact le_add_of_nonneg_left (test_bounds n _).1)
  else
    have he : 2 * x ≤ ‖S n w‖ + ‖S n (u * w)‖ := by
      simpa only [flip_difference, norm_mul, Complex.norm_ofNat, u, x] using
        norm_sub_le (S n w) (S n (flipAt (block n) * w))
    have hr : r ^ 2 = (n : ℝ) ^ (3 / 4 : ℝ) := by
      unfold r; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
    have hx : x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hm : 2 * x ^ 2 ≤ m := by linarith
    have h0 : 0 ≤ m := Nat.cast_nonneg _
    show 12 * m * x ^ 2 ≤ 6 * m ^ 2 + x ^ 4 + 36 * m ^ 2 * (test n w + test n (u * w)) by
      rw [small _ (le_of_not_gt h), small _ (le_of_not_gt k)]
      nlinarith [mul_le_mul_of_nonneg_left hm h0, sq_nonneg (x ^ 2)]

lemma test_lower (n : ℕ) (hn : 2 * (n : ℝ) ^ (3 / 4 : ℝ) < ((block n).card : ℝ)) :
    1 / 24 ≤ ∫ w, test n w ∂law := by
  let s := block n
  let m : ℝ := s.card
  let u := flipAt s
  have a : Integrable (fun w ↦ ‖Z s w‖ ^ 2) law := intC ((cont_Z s).norm.pow 2)
  have b : Integrable (fun w ↦ ‖Z s w‖ ^ 4) law := intC ((cont_Z s).norm.pow 4)
  have c : Integrable (fun w ↦ test n (u * w)) law :=
    (measurePreserving_mul_left law u).integrable_comp_of_integrable (int_test n)
  have d : Integrable (fun w ↦ test n w + test n (u * w)) law := (int_test n).add c
  have e : Integrable (fun w ↦ 6 * m ^ 2 + ‖Z s w‖ ^ 4) law := (integrable_const _).add b
  have H := integral_mono (a.const_mul (12 * m))
    (e.add (d.const_mul (36 * m ^ 2)) : Integrable (fun w ↦ 6 * m ^ 2 + ‖Z s w‖ ^ 4 +
      36 * m ^ 2 * (test n w + test n (u * w))) law) (test_pair n hn)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, (moments s).1, integral_add e (d.const_mul _),
    integral_add (integrable_const _) b, integral_const_mul (36 * m ^ 2), integral_add (int_test n) c,
    integral_mul_left_eq_self, integral_const, probReal_univ, one_smul] at H
  have hm : 0 < m := lt_of_le_of_lt (by positivity) hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  dsimp [m] at *
  linarith [(moments s).2]

lemma half_power (n : ℕ) : ((n / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
    (n : ℝ) ^ (3 / 4 : ℝ) * (3 / 4) :=
  have a : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) * (1 / 2) := by
    have h : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    linarith
  have b : (1 / 2 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 / 4 := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num))
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_iff.mpr (by norm_num))
  calc
    _ ≤ ((n : ℝ) * (1 / 2)) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) a (by norm_num)
    _ = _ := Real.mul_rpow (Nat.cast_nonneg n) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

lemma counting_bound (N : ℕ) (h : ∀ n ≥ N, ((block n).card : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ))
    (n : ℕ) : (n.primeCounting : ℝ) ≤ N.primeCounting + 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · exact le_add_of_le_of_nonneg (by exact_mod_cast Nat.monotone_primeCounting hn) (by positivity)
    have sub : (n / 2).primesLE ⊆ n.primesLE := fun p hp ↦
      let hp' := Nat.mem_primesLE.mp hp
      Nat.mem_primesLE.mpr ⟨hp'.1.trans (Nat.div_le_self n 2), hp'.2⟩
    have eq := card_sdiff_add_card_eq_card sub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at eq
    have eq' : ((block n).card : ℝ) + (n / 2).primeCounting = n.primeCounting := by
      exact_mod_cast eq
    linarith [ih (n / 2) (by omega), h n (by omega), half_power n]

lemma power_grows {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < (n : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C)

lemma many_primes : ∃ᶠ n : ℕ in atTop,
    2 * (n : ℝ) ^ (3 / 4 : ℝ) < ((block n).card : ℝ) := by
  by_contra hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hf)
  let C : ℝ := N.primeCounting + 8
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop 4).and
    (power_grows (show (0 : ℝ) < 1 / 8 by norm_num) (8 * C / Real.log 2))).exists
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have upper : (n.primeCounting : ℝ) ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := Real.one_le_rpow hn'.le (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    dsimp [C]
    nlinarith [counting_bound N (fun k hk ↦ le_of_not_gt (hN k hk)) n,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N.primeCounting (α := ℝ))]
  have hlog := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 8 by norm_num)
  have lower := (div_le_iff₀ (Real.log_pos hn')).mp (Chebyshev.pi_ge_of_four_le hn)
  have e : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = n := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  have bound := mul_le_mul upper hlog (Real.log_pos hn').le
    (show 0 ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) from (Nat.cast_nonneg _).trans upper)
  have strict := mul_lt_mul_of_pos_left ((div_lt_iff₀ log2).mp hlarge)
    (show 0 < (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
  linarith [congrArg (fun t : ℝ ↦ t * Real.log 2) e]

lemma eventually_small (w : Ω) (hw : Upper w) : ∀ᶠ n : ℕ in atTop, test n w = 0 := by
  obtain ⟨C, _, hC⟩ := hw (1 / 16) (by norm_num)
  filter_upwards [hC, power_grows (show (0 : ℝ) < 1 / 16 by norm_num) C,
    eventually_gt_atTop 0] with n h h' hn
  have small : ‖S n w‖ ≤ (n : ℝ) ^ (3 / 8 : ℝ) := calc
    _ ≤ C * (n : ℝ) ^ (1 / 4 + 1 / 16 : ℝ) := h
    _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 + 1 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_right h'.le (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (n : ℝ))]; norm_num
  exact Set.indicator_of_notMem (not_lt.mpr small) _

/-- Even the upper estimate alone fails to hold almost surely. -/
theorem not_upper : ¬ (∀ᵐ w ∂law, Upper w) := by
  intro h
  have ht : Tendsto (fun n ↦ ∫ w, test n w ∂law) atTop (𝓝 0) := by
    have t := tendsto_integral_of_dominated_convergence (μ := law) (F := test)
      (f := fun _ ↦ 0) (fun _ ↦ 1) (fun n ↦ (int_test n).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ Eventually.of_forall fun w ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (test_bounds n w).1] using (test_bounds n w).2)
      (h.mono fun w hw ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr'
        ((eventually_small w hw).mono fun _ hn ↦ hn.symm))
    simpa using t
  obtain ⟨n, hn, hs⟩ := (many_primes.and_eventually
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num)))).exists
  exact (not_lt.mpr (test_lower n hn)) hs

/-- Negation of the two-sided almost sure order assertion. -/
theorem main : ¬ (∀ᵐ w ∂law, Upper w ∧ Lower w) :=
  fun h ↦ not_upper (h.mono fun _ hw ↦ hw.1)

end TLMC.P00000000074
