module

public import Mathlib

public section

open MeasureTheory Filter Finset
open scoped ComplexConjugate Real Topology

noncomputable section
namespace TLMC.P00000000152

abbrev T := UnitAddCircle
abbrev μ : Measure T := AddCircle.haarAddCircle

def radius (n : ℕ) : ℝ :=
  min (1 / 2) (2 / ((n.primeCounting' : ℝ) + 1) ^ (1 / 8 : ℝ))

def Hits (ψ : ℕ → ℝ) (x : T) : Prop :=
  {p : ℕ | p.Prime ∧ ‖p • x‖ < ψ p}.Infinite

def Converges (ψ : ℕ → ℝ) : Prop := Summable fun p : Nat.Primes ↦ ψ p.val / p.val

/-- Integrals of characters over a putative exceptional set. -/
def coeff (s : Set T) (k : ℤ) : ℂ := ∫ x in s, AddCircle.fourier k x ∂μ

lemma energy {s : Set T} (hs : MeasurableSet s) :
    Summable (fun k : ℤ ↦ ‖coeff s k‖ ^ 2) :=
  let f : T → ℂ := s.indicator fun _ ↦ 1
  have hf : MemLp f 2 μ := (memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet
  have he : AddCircle.fourierCoeff (hf.toLp f) = AddCircle.fourierCoeff f :=
    AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp
  have hid (k : ℤ) : AddCircle.fourierCoeff f (-k) = coeff s k := by
    simp [AddCircle.fourierCoeff, coeff, f, ← Set.indicator_mul_right, integral_indicator hs,
      -AddCircle.fourier_apply]
  ((AddCircle.hasSum_sq_fourierCoeff (hf.toLp f)).summable.comp_injective
    (neg_injective (G := ℤ))).congr fun k ↦ by simp only [he, Function.comp_apply, hid]

lemma coeff_zero (s : Set T) : coeff s 0 = (μ.real s : ℂ) := by
  simp [coeff, AddCircle.fourier_zero, -AddCircle.fourier_apply, Complex.real_smul]

lemma chordReal (t : ℝ) (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖AddCircle.fourier 1 (t : T) - 1‖ :=
  have he : AddCircle.fourier 1 (t : T) = Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ)) := by
    simp only [AddCircle.fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_one, Int.cast_one,
      Complex.ofReal_ofNat, div_one, one_mul, mul_comm, mul_left_comm]
  have hπ : |π * t| ≤ π / 2 := by
    simpa only [abs_mul, abs_of_pos Real.pi_pos, ← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have hl := Real.mul_abs_le_abs_sin hπ
  have heq : 2 / π * |π * t| = 2 * |t| := by
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hx : 2 * π * t / 2 = π * t := by ring
  calc
    4 * |t| ≤ 2 * |Real.sin (π * t)| := by linarith only [hl, heq]
    _ = _ := by rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), hx]

lemma chord (x : T) : 4 * ‖x‖ ≤ ‖AddCircle.fourier 1 x - 1‖ :=
  QuotientAddGroup.induction_on x fun t : ℝ ↦
    have hr : ((t - (round t : ℝ) : ℝ) : T) = (t : T) :=
      have hi : ((round t : ℝ) : T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr
        ⟨round t, by simp⟩
      by rw [AddCircle.coe_sub, hi, sub_zero]
    have ht : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    show _ by simpa only [hr, UnitAddCircle.norm_eq] using chordReal _ ht

/-- A geometric sum is small if its argument misses the target. -/
lemma geomBound (x : T) (m : ℕ) (hm : 0 < (m : ℝ)) (hx : 1 / (m : ℝ) ≤ ‖x‖) :
    ‖∑ i ∈ range (m ^ 2), AddCircle.fourier (i : ℤ) x‖ ≤ (m : ℝ) / 2 :=
  let z := AddCircle.fourier 1 x
  have hz : ‖z‖ = 1 := Circle.norm_coe (AddCircle.toCircle ((1 : ℤ) • x))
  have hp (i : ℕ) : AddCircle.fourier (i : ℤ) x = z ^ i := by
    simp only [z, AddCircle.fourier_apply, natCast_zsmul, one_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow]
  have hc : 4 * (1 / (m : ℝ)) ≤ ‖z - 1‖ :=
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 4)).trans (chord x)
  have hb : ‖∑ i ∈ range (m ^ 2), z ^ i‖ * ‖z - 1‖ ≤ 2 := by
    simpa only [← norm_mul, geom_sum_mul, norm_pow, hz, one_pow, norm_one, one_add_one_eq_two]
      using (show ‖(∑ i ∈ range (m ^ 2), z ^ i) * (z - 1)‖ ≤ ‖z ^ (m ^ 2)‖ + ‖(1 : ℂ)‖ by
        simpa only [geom_sum_mul] using norm_sub_le (z ^ (m ^ 2)) 1)
  have hd : (m : ℝ) / 2 * (4 * (1 / (m : ℝ))) = 2 := by field_simp; norm_num
  show _ by
    simpa only [hp] using (le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ i ∈ range (m ^ 2), z ^ i))).trans
        (hb.trans_eq hd.symm)) (by positivity : 0 < 4 * (1 / (m : ℝ))))

lemma intSum {s : Set T} (r : Finset ℕ) (g : ℕ → T → ℂ) (hg : ∀ i, Continuous (g i)) :
    (∫ x in s, ∑ i ∈ r, g i x ∂μ) = ∑ i ∈ r, ∫ x in s, g i x ∂μ :=
  integral_finsetSum r fun i _ ↦ (hg i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Expand the square before integrating, including the diagonal. -/
lemma expand (s : Set T) (p : ℕ) (r : Finset ℕ) :
    (∫ x in s, ((‖∑ i ∈ r, AddCircle.fourier i (p • x)‖ : ℂ) ^ 2) ∂μ) =
    ∑ i ∈ r, ∑ j ∈ r, coeff s (((i : ℤ) - j) * p) :=
  let g (i j : ℕ) (x : T) := AddCircle.fourier (((i : ℤ) - j) * p) x
  have hg (i j : ℕ) : Continuous (g i j) := (AddCircle.fourier _).continuous
  have he (i j : ℕ) (x : T) : AddCircle.fourier i (p • x) *
      conj (AddCircle.fourier j (p • x)) = g i j x := by
    rw [← AddCircle.fourier_sub]; simp only [g, AddCircle.fourier_apply,
      mul_smul, natCast_zsmul]
  have hex (x : T) : ((‖∑ i ∈ r, AddCircle.fourier i (p • x)‖ : ℂ) ^ 2) =
      ∑ i ∈ r, ∑ j ∈ r, g i j x := by
    simpa only [← Complex.mul_conj', map_sum, sum_mul, mul_sum, he] using
      (sum_comm (s := r) (t := r) (f := fun i j ↦ g j i x))
  calc
    _ = ∫ x in s, ∑ i ∈ r, ∑ j ∈ r, g i j x ∂μ := integral_congr_ae (.of_forall hex)
    _ = _ := (intSum r (fun i x ↦ ∑ j ∈ r, g i j x)
      (fun i ↦ continuous_finsetSum _ fun j _ ↦ hg i j)).trans
      (sum_congr rfl fun i _ ↦ intSum r (g i) (hg i))

lemma largeCoeff (s : Set T) (hd : 0 < μ.real s) (p m : ℕ) (hm : 0 < (m : ℝ))
    (hmiss : ∀ x ∈ s, 1 / (m : ℝ) ≤ ‖p • x‖) :
    ∃ a : ℤ, a ≠ 0 ∧ a.natAbs < m ^ 2 ∧ μ.real s / (2 * (m : ℝ) ^ 2) < ‖coeff s (a * p)‖ :=
  let r := range (m ^ 2)
  let F (i j : ℕ) := coeff s (((i : ℤ) - j) * p)
  let D (i j : ℕ) := if i = j then (μ.real s : ℂ) else 0
  let b := μ.real s / (2 * (m : ℝ) ^ 2)
  have h₁ : ‖∑ i ∈ r, ∑ j ∈ r, F i j‖ ≤ ((m : ℝ) / 2) ^ 2 * μ.real s :=
    calc
      _ = _ := congrArg norm (expand s p r).symm
      _ ≤ _ := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ s) fun x hx ↦ by
        simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] using
          pow_le_pow_left₀ (norm_nonneg _) (geomBound _ m hm (hmiss x hx)) 2
  have h₂ : ‖∑ i ∈ r, ∑ j ∈ r, D i j‖ = (m : ℝ) ^ 2 * μ.real s :=
    have hi (i) (h : i ∈ r) : ∑ j ∈ r, D i j = (μ.real s : ℂ) := by simp [D, h]
    by rw [sum_congr rfl hi, sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, card_range, Nat.cast_pow]
  Classical.byContradiction fun hn ↦
    have hb (i : ℕ) (hi : i ∈ r) (j : ℕ) (hj : j ∈ r) : ‖F i j - D i j‖ ≤ b :=
      if h : i = j then by simp [F, D, h, coeff_zero, b, hd.le, div_nonneg, hm.le]
      else
        have hij : (i : ℤ) - j ≠ 0 := by omega
        have ha : ((i : ℤ) - j).natAbs < m ^ 2 :=
          have := mem_range.mp hi
          have := mem_range.mp hj
          by omega
        by simpa only [D, ite_eq_right h, sub_zero, F] using
          (le_of_not_gt fun hlt ↦ hn ⟨_, hij, ha, hlt⟩ : ‖F i j‖ ≤ b)
    have hr : ‖(∑ i ∈ r, ∑ j ∈ r, F i j) - ∑ i ∈ r, ∑ j ∈ r, D i j‖ ≤
        (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * b) :=
      have hrow (i) (hi : i ∈ r) : ‖(∑ j ∈ r, F i j) - ∑ j ∈ r, D i j‖ ≤ (m : ℝ) ^ 2 * b := by
        simpa only [sum_sub_distrib, nsmul_eq_mul, r, card_range, Nat.cast_pow] using
          (norm_sum_le r (fun j ↦ F i j - D i j)).trans (sum_le_card_nsmul r _ b (hb i hi))
      by simpa only [sum_sub_distrib, nsmul_eq_mul, r, card_range, Nat.cast_pow] using
        (norm_sum_le r (fun i ↦ (∑ j ∈ r, F i j) - ∑ j ∈ r, D i j)).trans
          (sum_le_card_nsmul r _ _ hrow)
    have hb' : (m : ℝ) ^ 2 * b = μ.real s / 2 := by unfold b; field_simp
    have hh := h₂.ge.trans ((norm_le_norm_add_norm_sub _ _).trans (add_le_add h₁ hr))
    by linarith only [hh, congrArg (fun t ↦ (m : ℝ) ^ 2 * t) hb',
      mul_pos (sq_pos_of_pos hm) hd]

lemma distinctPrime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {a b : ℤ}
    (hb : b ≠ 0) (hlt : b.natAbs < p) (he : a * p = b * (q : ℤ)) : p = q :=
  have he' : a.natAbs * p = b.natAbs * q := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he
  have hd : p ∣ b.natAbs * q := he' ▸ dvd_mul_left p a.natAbs
  (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd).resolve_left
    (fun h ↦ hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) h)))

lemma blockRadius {m i : ℕ} (hm : 2 ≤ m) (hi : i < m ^ 5) :
    1 / (m : ℝ) ≤ radius (Nat.nth Nat.Prime (m ^ 5 + i)) :=
  have hm' : 0 < m := by omega
  have h : m ^ 5 + i + 1 ≤ m ^ 8 := calc
    _ ≤ m ^ 5 * m := by nlinarith [Nat.mul_le_mul_left (m ^ 5) hm]
    _ = m ^ 6 := (pow_succ m 5).symm
    _ ≤ m ^ 8 := Nat.pow_le_pow_right hm' (by decide)
  have hc : ((↑(m ^ 5 + i) : ℝ) + 1) ≤ (m : ℝ) ^ 8 := by exact_mod_cast h
  have he : ((m : ℝ) ^ 8) ^ (1 / 8 : ℝ) = m := by
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num,
      Real.rpow_one]
  have ht := (Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans_eq he
  le_min (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm))
    (by simpa only [Nat.primeCounting'_nth_eq] using
      div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) one_le_two (by positivity) ht)

/-- A tail of missed targets cannot have positive measure. -/
lemma nullTail {s : Set T} (hs : MeasurableSet s) (N : ℕ)
    (h : ∀ x ∈ s, ∀ p : ℕ, N ≤ p → p.Prime → radius p ≤ ‖p • x‖) : μ s = 0 :=
  Classical.byContradiction fun hn ↦
    have hd : 0 < μ.real s := ENNReal.toReal_pos hn (measure_ne_top _ _)
    let E := ∑' k : ℤ, ‖coeff s k‖ ^ 2
    let d : ℝ := μ.real s ^ 2 / 4
    have hd' : 0 < d := by unfold d; positivity
    let ⟨m, hm⟩ := exists_nat_gt (max (max (N : ℝ) 2) (E / d))
    have hN : N < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left (N : ℝ) 2)
      (lt_of_le_of_lt (le_max_left _ _) hm))
    have hm2 : 2 ≤ m := by exact_mod_cast (le_trans (le_max_right (N : ℝ) 2)
      (le_trans (le_max_left _ _) hm.le))
    have hm0 : 0 < m := by omega
    have hm' : 0 < (m : ℝ) := by positivity
    have hE : E < (m : ℝ) * d := (div_lt_iff₀ hd').mp ((le_max_right _ _).trans_lt hm)
    let P (i : ℕ) := Nat.nth Nat.Prime (m ^ 5 + i)
    have hp (i) : (P i).Prime := Nat.prime_nth_prime _
    have hP (i) : m ^ 5 ≤ P i := le_trans (by omega : m ^ 5 ≤ m ^ 5 + i + 2)
      (Nat.add_two_le_nth_prime _)
    let b := μ.real s / (2 * (m : ℝ) ^ 2)
    have he (i : ℕ) (hi : i ∈ range (m ^ 5)) :
        ∃ a : ℤ, a ≠ 0 ∧ a.natAbs < m ^ 2 ∧ b < ‖coeff s (a * P i)‖ :=
      largeCoeff s hd (P i) m hm' fun x hx ↦ (blockRadius hm2 (mem_range.mp hi)).trans
        (h x hx (P i) (hN.le.trans ((Nat.le_self_pow (by decide : 5 ≠ 0) m).trans (hP i))) (hp i))
    let a (i : ℕ) := if hi : i ∈ range (m ^ 5) then (he i hi).choose else 0
    have ha (i) (hi : i ∈ range (m ^ 5)) :
        a i ≠ 0 ∧ (a i).natAbs < m ^ 2 ∧ b < ‖coeff s (a i * P i)‖ := by
      simpa only [a, dite_eq_left hi] using (he i hi).choose_spec
    let k (i : ℕ) := a i * (P i : ℤ)
    have hk : Set.InjOn k ↑(range (m ^ 5)) := fun i _ j hj hij ↦
      have heq := distinctPrime (hp i) (hp j) (ha j hj).1
        ((ha j hj).2.1.trans_le ((Nat.pow_le_pow_right hm0 (by decide : 2 ≤ 5)).trans (hP i)))
        (a := a i) hij
      by simpa only [P, Nat.primeCounting'_nth_eq, add_right_inj] using
        congrArg Nat.primeCounting' heq
    have heq : (m : ℝ) * d = (m : ℝ) ^ 5 * b ^ 2 := by unfold d b; field_simp; ring
    have bound : (m : ℝ) * d ≤ E := calc
      _ = ∑ _i ∈ range (m ^ 5), b ^ 2 := by
        rw [heq, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ i ∈ range (m ^ 5), ‖coeff s (k i)‖ ^ 2 :=
        sum_le_sum fun i hi ↦ pow_le_pow_left₀ (by unfold b; positivity) (ha i hi).2.2.le 2
      _ = ∑ t ∈ (range (m ^ 5)).image k, ‖coeff s t‖ ^ 2 :=
        (sum_image (f := fun t ↦ ‖coeff s t‖ ^ 2) hk).symm
      _ ≤ E := (energy hs).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    hE.not_ge bound

lemma fullCircle : ∀ᵐ x ∂μ, Hits radius x :=
  have tail (N : ℕ) : ∀ᵐ x ∂μ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ‖p • x‖ < radius p :=
    let s := {x : T | ¬ ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ‖p • x‖ < radius p}
    have hs : MeasurableSet s :=
      have ho : IsOpen {x : T | ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ‖p • x‖ < radius p} :=
        isOpen_iff_forall_mem_open.mpr fun _ ⟨p, hn, hp, hx⟩ ↦
          ⟨{y | ‖p • y‖ < radius p}, fun _ hy ↦ ⟨p, hn, hp, hy⟩,
            isOpen_lt (continuous_id.nsmul p).norm continuous_const, hx⟩
      ho.measurableSet.compl
    ae_iff.mpr (nullTail hs N fun _ hx p hN hp ↦ le_of_not_gt fun hl ↦ hx ⟨p, hN, hp, hl⟩)
  (ae_all_iff.mpr tail).mono fun _ hx ↦ Nat.frequently_atTop_iff_infinite.mp
    (frequently_atTop.mpr hx)

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma radius_anti : Antitone radius := fun _ _ h ↦
  min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.rpow_le_rpow (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (Nat.monotone_primeCounting' h)) _) (by norm_num)))

lemma radius_limit : Tendsto radius atTop (𝓝 0) :=
  have ht : Tendsto (fun n : ℕ ↦ (n.primeCounting' : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting')
  have hd := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp ht)
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun n ↦ (radius_pos n).le) (fun _ ↦ min_le_right _ _)

lemma radius_conv : Converges radius :=
  let rank (p : Nat.Primes) := p.val.primeCounting'
  have hi : Function.Injective rank := fun p q h ↦
    Subtype.ext (Nat.count_injective p.property q.property h)
  have hs := (((Real.summable_one_div_nat_add_rpow 1 (1 / 8 + 1)).mpr
    (by norm_num)).mul_left 2).comp_injective hi
  have bound (p : Nat.Primes) : radius p.val / p.val ≤ 2 * (1 / |(rank p : ℝ) + 1| ^
      (1 / 8 + 1 : ℝ)) :=
    have h : rank p + 1 ≤ p.val := by
      simpa only [rank, Nat.primeCounting', Nat.nth_count p.property] using
        (Nat.le_trans (by omega : rank p + 1 ≤ rank p + 2) (Nat.add_two_le_nth_prime (rank p)))
    have h' : (rank p : ℝ) + 1 ≤ p.val := by exact_mod_cast h
    calc
      _ ≤ (2 / ((rank p : ℝ) + 1) ^ (1 / 8 : ℝ)) / ((rank p : ℝ) + 1) :=
        div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) h'
      _ = _ := by rw [abs_of_pos (by positivity), Real.rpow_add_one (by positivity),
        div_div, ← mul_div_assoc, mul_one]
  hs.of_nonneg_of_le (fun p ↦ div_nonneg (radius_pos _).le (Nat.cast_nonneg _)) bound

/-- A second positive radius with the same series behavior. -/
def small (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma small_sum : Summable small := summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma small_conv : Converges small :=
  (small_sum.comp_injective Nat.Primes.coe_nat_injective).of_nonneg_of_le
    (fun _ ↦ by unfold small; positivity) fun p ↦
    div_le_self (by unfold small; positivity) (by exact_mod_cast p.property.one_lt.le)

def event (n : ℕ) := {x : T | n.Prime ∧ ‖n • x‖ < small n}

lemma measure_mul (n : ℕ) (hn : n.Prime) :
    MeasurePreserving (fun y : T ↦ n • y) volume volume :=
  (AddCircle.ergodic_nsmul (T := 1) hn.one_lt).toMeasurePreserving

lemma event_sub (n : ℕ) : event n ⊆ (fun y : T ↦ n • y) ⁻¹' Metric.closedBall 0 (small n) :=
  fun x hx ↦ (mem_closedBall_zero_iff (a := n • x)).mpr hx.2.le

lemma ball_bound (r : ℝ) : volume (Metric.closedBall (0 : T) r) ≤ ENNReal.ofReal (2 * r) :=
  (AddCircle.volume_closedBall 1 (x := 0) r).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))

lemma event_bound (n : ℕ) : volume (event n) ≤ ENNReal.ofReal (2 * small n) :=
  if hn : n.Prime then
    (measure_mono (event_sub n)).trans (((measure_mul n hn).measure_preimage
      (s := Metric.closedBall (0 : T) (small n))
        measurableSet_closedBall.nullMeasurableSet).le.trans
        (ball_bound _))
  else by simp [event, hn]

lemma event_sum : ∑' n, volume (event n) ≠ ⊤ :=
  have ht : Summable (fun n ↦ 2 * small n) := small_sum.mul_left 2
  have ht' := ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by unfold small; positivity) ht
  ((tsum_le_tsum (f := fun n ↦ volume (event n))
    (g := fun n ↦ ENNReal.ofReal (2 * small n)) event_bound).trans_eq ht'.symm).trans_lt
      ENNReal.ofReal_lt_top |>.ne

lemma small_null : ∀ᵐ x : T, ¬ Hits small x :=
  have h : ∀ᵐ x : T, ∀ᶠ n in atTop, x ∉ event n := ae_eventually_notMem event_sum
  h.mono fun x hx hi ↦ (Nat.frequently_atTop_iff_infinite (p := fun n ↦ x ∈ event n)).mpr hi hx

/-- Lift through the quotient on each unit interval. -/
lemma lift_ae {P : T → Prop} (h : ∀ᵐ x : T, P x) : ∀ᵐ α : ℝ, P (α : T) :=
  have hh := (ae_restrict_iUnion_iff (fun n : ℤ ↦ Set.Ioc (n : ℝ) (n + 1))
    (fun α : ℝ ↦ P (α : T))).mpr fun n ↦
      (AddCircle.measurePreserving_mk 1 n).quasiMeasurePreserving.ae h
  by simpa only [iUnion_Ioc_intCast, Measure.restrict_univ] using hh

def Solvable (ψ : ℕ → ℝ) (α : ℝ) : Prop :=
  {p : ℕ | p.Prime ∧ |α * p - (round (α * p) : ℝ)| < ψ p}.Infinite

lemma hits_iff (ψ : ℕ → ℝ) (α : ℝ) : Hits ψ (α : T) ↔ Solvable ψ α := by
  simp only [Hits, Solvable, ← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq,
    mul_comm α]

lemma radius_full : ∀ᵐ α : ℝ, Solvable radius α :=
  have hv : (volume : Measure T) = μ := by simp [AddCircle.volume_eq_smul_haarAddCircle, μ]
  (lift_ae (P := Hits radius) (hv.symm ▸ fullCircle)).mono fun α h ↦ (hits_iff _ α).mp h

lemma small_fails : ∀ᵐ α : ℝ, ¬ Solvable small α :=
  (lift_ae (P := fun x ↦ ¬ Hits small x) small_null).mono fun α h ↦ mt (hits_iff _ α).mpr h

def Admissible (ψ : ℕ → ℝ) : Prop :=
  Antitone ψ ∧ (∀ n, 0 < ψ n) ∧ Tendsto ψ atTop (𝓝 0)

lemma examples : ∃ ψ φ : ℕ → ℝ, Admissible ψ ∧ Admissible φ ∧ Converges ψ ∧ Converges φ ∧
    (∀ᵐ α : ℝ, Solvable ψ α) ∧ (∀ᵐ α : ℝ, ¬ Solvable φ α) :=
  ⟨radius, small, ⟨radius_anti, radius_pos, radius_limit⟩,
    ⟨fun _ _ h ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
      fun _ ↦ by unfold small; positivity, small_sum.tendsto_atTop_zero⟩,
    radius_conv, small_conv, radius_full, small_fails⟩

/-- No rule depending just on the summability status determines a.e. solvability. -/
theorem main : ¬ (∀ ψ φ : ℕ → ℝ, Admissible ψ → Admissible φ →
    (Converges ψ ↔ Converges φ) →
    ((∀ᵐ α : ℝ, Solvable ψ α) ↔ (∀ᵐ α : ℝ, Solvable φ α))) :=
  fun law ↦
    let ⟨ψ, φ, hψ, hφ, cψ, cφ, hfull, hnull⟩ := examples
    let ⟨_, hy, hn⟩ := (((law ψ φ hψ hφ (iff_of_true cψ cφ)).mp hfull).and hnull).exists
    hn hy

end TLMC.P00000000152
