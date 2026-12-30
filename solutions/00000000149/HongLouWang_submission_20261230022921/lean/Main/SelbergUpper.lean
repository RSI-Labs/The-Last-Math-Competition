module

public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General Selberg Upper Bound Theorem & Shifted Prime-Tuple Sieve

Building on `Mathlib.NumberTheory.SelbergSieve` (`BoundingSieve`), we complete the optimal
Selberg weight choice `w` up to level `y ≥ 1`, prove `w 1 = 1`, `|w d| ≤ 1`, and obtain the
explicit Selberg upper bound:
`s.siftedSum ≤ s.totalMass / J + ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)|`,
where `D = { l ∈ divisors s.prodPrimes | (l : ℝ) ≤ y }` and `J = ∑ l ∈ D, s.selbergTerms l`.
-/

@[expose] public section

noncomputable section

open scoped ArithmeticFunction.Moebius
open Finset Real Nat ArithmeticFunction BoundingSieve

namespace TLMC.P00000000149

section GeneralSelbergBound

variable (s : BoundingSieve) (y : ℝ)

/-- The divisor-closed subset of divisors of `s.prodPrimes` bounded by `y`. -/
def selbergDivisors : Finset ℕ :=
  (divisors s.prodPrimes).filter fun l : ℕ ↦ (l : ℝ) ≤ y

/-- The Selberg denominator `J = ∑_{l ∣ P, l ≤ y} g(l)`. -/
def selbergJ : ℝ :=
  ∑ l ∈ selbergDivisors s y, s.selbergTerms l

lemma one_mem_selbergDivisors (hy : 1 ≤ y) : 1 ∈ selbergDivisors s y := by
  rw [selbergDivisors, mem_filter, mem_divisors]
  exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, by simpa using hy⟩

lemma mem_selbergDivisors_of_dvd {l d : ℕ} (hl : l ∈ selbergDivisors s y) (hd : d ∣ l) :
    d ∈ selbergDivisors s y := by
  rw [selbergDivisors, mem_filter, mem_divisors] at hl ⊢
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hl.1.2 hl.1.1)
  refine ⟨⟨hd.trans hl.1.1, hl.1.2⟩, ?_⟩
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hl_pos hd)).trans hl.2

lemma selbergJ_pos (hy : 1 ≤ y) : 0 < selbergJ s y := by
  refine sum_pos' (fun l hl ↦ ?_) ⟨1, one_mem_selbergDivisors s y hy, ?_⟩
  · rw [selbergDivisors, mem_filter, mem_divisors] at hl
    exact (s.selbergTerms_pos hl.1.1).le
  · exact s.selbergTerms_pos (one_dvd _)

/-- Optimal Selberg weights `w(d)` minimizing the quadratic form subject to `w(1) = 1`. -/
def selbergWeights (d : ℕ) : ℝ :=
  if d ∈ selbergDivisors s y then
    (selbergJ s y * s.nu d)⁻¹ *
      ∑ l ∈ (selbergDivisors s y).filter (d ∣ ·),
        (μ (l / d) : ℝ) * (μ l : ℝ) * s.selbergTerms l
  else 0

lemma moebius_sq_eq_one_of_squarefree {l : ℕ} (hl : Squarefree l) :
    (μ l : ℝ) * (μ l : ℝ) = 1 := by
  have h1 : μ l ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_sq]
    simp [hl]
  have h2 : ((μ l ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast h1
  simpa [sq] using h2

lemma selbergWeights_one (hy : 1 ≤ y) : selbergWeights s y 1 = 1 := by
  have h1 : 1 ∈ selbergDivisors s y := one_mem_selbergDivisors s y hy
  have hJ : selbergJ s y ≠ 0 := (selbergJ_pos s y hy).ne'
  have hnu1 : s.nu 1 = 1 := s.nu_mult.map_one
  rw [selbergWeights]
  simp only [h1, ↓reduceIte, hnu1, mul_one]
  have hfilt : (selbergDivisors s y).filter (1 ∣ ·) = selbergDivisors s y := by
    ext l; simp
  rw [hfilt]
  have hsum : (∑ l ∈ selbergDivisors s y, (μ (l / 1) : ℝ) * (μ l : ℝ) * s.selbergTerms l) =
      selbergJ s y := by
    rw [selbergJ]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [Nat.div_one]
    have hsq : Squarefree l := by
      rw [selbergDivisors, mem_filter, mem_divisors] at hl
      exact s.squarefree_of_dvd_prodPrimes hl.1.1
    rw [moebius_sq_eq_one_of_squarefree hsq, one_mul]
  rw [hsum, inv_mul_cancel₀ hJ]

/-- Möbius inversion identity for `selbergWeights`: for every `l₀ ∣ s.prodPrimes`,
`∑_{d ∣ P, l₀ ∣ d} ν(d) w(d) = 1_{l₀ ∈ D} μ(l₀) g(l₀) / J`. -/
lemma sum_nu_mul_selbergWeights (hy : 1 ≤ y) {l₀ : ℕ} (hl₀ : l₀ ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l₀ ∣ d then s.nu d * selbergWeights s y d else 0) =
      if l₀ ∈ selbergDivisors s y then
        (μ l₀ : ℝ) * s.selbergTerms l₀ / selbergJ s y
      else 0 := by
  have hJ : selbergJ s y ≠ 0 := (selbergJ_pos s y hy).ne'
  -- Restrict outer sum to `d ∈ selbergDivisors s y` with `l₀ ∣ d`
  have h_outer :
      (∑ d ∈ divisors s.prodPrimes, if l₀ ∣ d then s.nu d * selbergWeights s y d else 0) =
      ∑ d ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
        (selbergJ s y)⁻¹ *
          ∑ l ∈ (selbergDivisors s y).filter (d ∣ ·),
            (μ (l / d) : ℝ) * (μ l : ℝ) * s.selbergTerms l := by
    rw [← sum_filter]
    have hsub : (selbergDivisors s y).filter (l₀ ∣ ·) ⊆ (divisors s.prodPrimes).filter (l₀ ∣ ·) := by
      intro d hd
      rw [mem_filter, selbergDivisors, mem_filter] at hd
      exact mem_filter.mpr ⟨hd.1.1, hd.2⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun d hd ↦ ?_
      rw [mem_filter] at hd
      have hd_div : d ∣ s.prodPrimes := by
        rw [selbergDivisors, mem_filter, mem_divisors] at hd
        exact hd.1.1.1
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hd_div
      rw [selbergWeights]
      simp only [hd.1, ↓reduceIte]
      rw [mul_inv, ← mul_assoc, mul_comm (s.nu d), mul_assoc (selbergJ s y)⁻¹,
        inv_mul_cancel₀ hnu, mul_one]
    · intro d hd hnot
      rw [mem_filter] at hd
      have hd_not : d ∉ selbergDivisors s y := fun h ↦ hnot (mem_filter.mpr ⟨h, hd.2⟩)
      simp [selbergWeights, hd_not]
  rw [h_outer]
  by_cases hl₀D : l₀ ∈ selbergDivisors s y
  · simp only [hl₀D, ↓reduceIte]
    rw [← mul_sum]
    -- Swap sums over `l₀ ∣ d ∣ l` with `l ∈ D`
    have hswap :
        (∑ d ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
          ∑ l ∈ (selbergDivisors s y).filter (d ∣ ·),
            (μ (l / d) : ℝ) * (μ l : ℝ) * s.selbergTerms l) =
        ∑ l ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
          ((μ l : ℝ) * s.selbergTerms l) *
            ∑ d ∈ l.divisors.filter (l₀ ∣ ·), (μ (l / d) : ℝ) := by
      trans ∑ d ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
        ∑ l ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
          if d ∣ l then (μ (l / d) : ℝ) * (μ l : ℝ) * s.selbergTerms l else 0
      · refine sum_congr rfl fun d hd ↦ ?_
        rw [mem_filter] at hd
        rw [← sum_filter]
        congr 1
        ext l
        simp only [mem_filter]
        exact ⟨fun ⟨hl, hdl⟩ ↦ ⟨⟨hl, hd.2.trans hdl⟩, hdl⟩, fun ⟨⟨hl, _⟩, hdl⟩ ↦ ⟨hl, hdl⟩⟩
      · rw [sum_comm]
        refine sum_congr rfl fun l hl ↦ ?_
        rw [← sum_filter, mul_sum]
        have hset : ((selbergDivisors s y).filter (l₀ ∣ ·)).filter (· ∣ l) =
            l.divisors.filter (l₀ ∣ ·) := by
          rw [mem_filter] at hl
          have hl_ne : l ≠ 0 := by
            rw [selbergDivisors, mem_filter, mem_divisors] at hl
            exact ne_zero_of_dvd_ne_zero hl.1.1.2 hl.1.1.1
          ext d
          simp only [mem_filter, mem_divisors]
          refine ⟨fun ⟨⟨_, hl₀d⟩, hdl⟩ ↦ ⟨⟨hdl, hl_ne⟩, hl₀d⟩, fun ⟨⟨hdl, _⟩, hl₀d⟩ ↦ ?_⟩
          exact ⟨⟨mem_selbergDivisors_of_dvd s y hl.1 hdl, hl₀d⟩, hdl⟩
        rw [hset]
        refine sum_congr rfl fun d _ ↦ ?_
        ring
    rw [hswap]
    -- Evaluate inner Möbius sum `∑_{l₀ ∣ d ∣ l} μ(l / d) = if l = l₀ then 1 else 0`
    have hinner : ∀ l ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
        (∑ d ∈ l.divisors.filter (l₀ ∣ ·), (μ (l / d) : ℝ)) = if l = l₀ then 1 else 0 := by
      intro l hl
      rw [mem_filter] at hl
      have hl_ne : l ≠ 0 := by
        rw [selbergDivisors, mem_filter, mem_divisors] at hl
        exact ne_zero_of_dvd_ne_zero hl.1.1.2 hl.1.1.1
      have hl₀_pos : 0 < l₀ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hl_ne hl.2)
      -- Reindex `d = l₀ * k` for `k ∈ (l / l₀).divisors`
      have hbij : (∑ d ∈ l.divisors.filter (l₀ ∣ ·), (μ (l / d) : ℝ)) =
          ∑ k ∈ (l / l₀).divisors, (μ ((l / l₀) / k) : ℝ) := by
        refine sum_bij (fun d _ ↦ d / l₀) ?_ ?_ ?_ ?_
        · intro d hd
          rw [mem_filter, mem_divisors] at hd
          rw [mem_divisors]
          have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hl_ne hd.1.1
          refine ⟨?_, ?_⟩
          · rcases hd.2 with ⟨k, rfl⟩
            rw [Nat.mul_div_cancel_left k hl₀_pos]
            rcases hd.1.1 with ⟨u, hu⟩
            rw [hu, mul_assoc, Nat.mul_div_cancel_left _ hl₀_pos]
            exact dvd_mul_right k u
          · rcases hl.2 with ⟨c, hc⟩
            rw [hc, Nat.mul_div_cancel_left c hl₀_pos]
            intro hc0
            rw [hc0, mul_zero] at hc
            exact hl_ne hc
        · intro d₁ hd₁ d₂ hd₂ hdiv
          rw [mem_filter] at hd₁ hd₂
          rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, hdiv]
        · intro k hk
          rw [mem_divisors] at hk
          refine ⟨l₀ * k, ?_, Nat.mul_div_cancel_left k hl₀_pos⟩
          rw [mem_filter, mem_divisors]
          refine ⟨⟨?_, hl_ne⟩, dvd_mul_right l₀ k⟩
          have hlk : l₀ * (l / l₀) = l := Nat.mul_div_cancel' hl.2
          calc l₀ * k ∣ l₀ * (l / l₀) := Nat.mul_dvd_mul_left l₀ hk.1
            _ = l := hlk
        · intro d hd
          rw [mem_filter] at hd
          rcases hd.2 with ⟨k, rfl⟩
          rw [Nat.mul_div_cancel_left k hl₀_pos, Nat.div_div_eq_div_mul]
      rw [hbij, Nat.sum_div_divisors (l / l₀) (fun k ↦ (μ k : ℝ))]
      -- Now `∑ k ∈ (l / l₀).divisors, (μ k : ℝ)`
      have hm : (∑ k ∈ (l / l₀).divisors, (μ k : ℝ)) =
          ((∑ k ∈ (l / l₀).divisors, μ k : ℤ) : ℝ) := by push_cast; rfl
      rw [hm]
      have hzeta : (∑ k ∈ (l / l₀).divisors, μ k) = (if l / l₀ = 1 then (1 : ℤ) else 0) := by
        have h2 : ((μ : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
            (l / l₀) = ∑ k ∈ (l / l₀).divisors, μ k := by
          rw [ArithmeticFunction.coe_mul_zeta_apply]
        rw [← h2, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      rw [hzeta]
      have h_eq_iff : l / l₀ = 1 ↔ l = l₀ := by
        constructor
        · intro hdiv
          rcases hl.2 with ⟨c, rfl⟩
          rw [Nat.mul_div_cancel_left c hl₀_pos] at hdiv
          rw [hdiv, mul_one]
        · rintro rfl
          exact Nat.div_self hl₀_pos
      split_ifs with hA hB hB
      · norm_num
      · exfalso; exact hB (h_eq_iff.mp hA)
      · exfalso; exact hA (h_eq_iff.mpr hB)
      · norm_num
    have hsum_collapse :
        (∑ l ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
          ((μ l : ℝ) * s.selbergTerms l) *
            ∑ d ∈ l.divisors.filter (l₀ ∣ ·), (μ (l / d) : ℝ)) =
        (μ l₀ : ℝ) * s.selbergTerms l₀ := by
      trans ∑ l ∈ (selbergDivisors s y).filter (l₀ ∣ ·),
        if l = l₀ then (μ l : ℝ) * s.selbergTerms l else 0
      · refine sum_congr rfl fun l hl ↦ ?_
        rw [hinner l hl]
        split_ifs <;> ring
      · rw [sum_ite_eq']
        have hmem : l₀ ∈ (selbergDivisors s y).filter (l₀ ∣ ·) :=
          mem_filter.mpr ⟨hl₀D, dvd_rfl⟩
        simp only [hmem, ↓reduceIte]
    rw [hsum_collapse, div_eq_inv_mul]
  · simp only [hl₀D, ↓reduceIte]
    apply sum_eq_zero
    intro d hd
    exfalso
    rw [mem_filter] at hd
    exact hl₀D (mem_selbergDivisors_of_dvd s y hd.1 hd.2)

lemma mainSum_selbergWeights (hy : 1 ≤ y) :
    s.mainSum (lambdaSquared (selbergWeights s y)) = (selbergJ s y)⁻¹ := by
  have hJ : selbergJ s y ≠ 0 := (selbergJ_pos s y hy).ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  trans ∑ l ∈ divisors s.prodPrimes,
    if l ∈ selbergDivisors s y then s.selbergTerms l / (selbergJ s y) ^ 2 else 0
  · refine sum_congr rfl fun l hl ↦ ?_
    rw [sum_nu_mul_selbergWeights s y hy hl]
    split_ifs with hlD
    · have hsq : Squarefree l := s.squarefree_of_mem_divisors_prodPrimes hl
      have hterm_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (dvd_of_mem_divisors hl)).ne'
      have hmu2 : (μ l : ℝ) ^ 2 = 1 := by
        rw [sq]; exact moebius_sq_eq_one_of_squarefree hsq
      rw [div_pow, mul_pow, hmu2, one_mul]
      field_simp
    · simp
  · rw [← sum_filter]
    have hfilt : (divisors s.prodPrimes).filter (· ∈ selbergDivisors s y) = selbergDivisors s y := by
      ext l; simp [selbergDivisors]
    rw [hfilt]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← selbergJ, sq]
    field_simp

lemma abs_selbergWeights_le_one (hy : 1 ≤ y) (d : ℕ) :
    |selbergWeights s y d| ≤ 1 := by
  by_cases hd : d ∈ selbergDivisors s y
  · have hJ_pos : 0 < selbergJ s y := selbergJ_pos s y hy
    have hd_div : d ∣ s.prodPrimes := by
      rw [selbergDivisors, mem_filter, mem_divisors] at hd
      exact hd.1.1
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd_div
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd_div
    rw [selbergWeights]
    simp only [hd, ↓reduceIte]
    -- Factor each `l ∈ D` with `d ∣ l` as `l = d * k` where `Coprime d k`
    let K : Finset ℕ := ((selbergDivisors s y).filter (d ∣ ·)).image (· / d)
    have hrew :
        (∑ l ∈ (selbergDivisors s y).filter (d ∣ ·),
          (μ (l / d) : ℝ) * (μ l : ℝ) * s.selbergTerms l) =
        (μ d : ℝ) * s.selbergTerms d * ∑ k ∈ K, s.selbergTerms k := by
      rw [mul_sum]
      refine sum_bij (fun l _ ↦ l / d) ?_ ?_ ?_ ?_
      · intro l hl
        exact mem_image_of_mem _ hl
      · intro l₁ hl₁ l₂ hl₂ hq
        rw [mem_filter] at hl₁ hl₂
        rw [← Nat.mul_div_cancel' hl₁.2, ← Nat.mul_div_cancel' hl₂.2, hq]
      · intro k hk
        rcases mem_image.mp hk with ⟨l, hl, rfl⟩
        exact ⟨l, hl, rfl⟩
      · intro l hl
        rw [mem_filter] at hl
        have hl_div : l ∣ s.prodPrimes := by
          have hl1 := hl.1
          rw [selbergDivisors, mem_filter, mem_divisors] at hl1
          exact hl1.1.1
        have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl_div
        set k := l / d
        have hdk : d * k = l := Nat.mul_div_cancel' hl.2
        have hcop : d.Coprime k :=
          coprime_of_squarefree_mul (hdk.symm ▸ hl_sq)
        have hk_sq : Squarefree k :=
          hl_sq.squarefree_of_dvd (hdk ▸ dvd_mul_left k d)
        have hmu_mul : (μ l : ℝ) = (μ d : ℝ) * (μ k : ℝ) := by
          rw [← hdk]
          have hm := ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
            ArithmeticFunction.isMultiplicative_moebius hcop
          exact_mod_cast hm
        have hst_mul : s.selbergTerms l = s.selbergTerms d * s.selbergTerms k := by
          rw [← hdk]
          exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        rw [hmu_mul, hst_mul]
        have hmk2 : (μ k : ℝ) * (μ k : ℝ) = 1 := moebius_sq_eq_one_of_squarefree hk_sq
        calc (μ k : ℝ) * ((μ d : ℝ) * (μ k : ℝ)) * (s.selbergTerms d * s.selbergTerms k)
            = (μ d : ℝ) * ((μ k : ℝ) * (μ k : ℝ)) * s.selbergTerms d * s.selbergTerms k := by ring
          _ = (μ d : ℝ) * s.selbergTerms d * s.selbergTerms k := by rw [hmk2]; ring
    rw [hrew, abs_mul, abs_inv, abs_mul, abs_of_pos hJ_pos, abs_of_pos hnu_pos]
    have hmu_abs : |(μ d : ℝ)| = 1 := by
      have hsq := moebius_sq_eq_one_of_squarefree hd_sq
      have : |(μ d : ℝ)| ^ 2 = 1 := by rw [sq_abs, sq]; exact hsq
      nlinarith [abs_nonneg (μ d : ℝ)]
    have hst_nonneg : 0 ≤ s.selbergTerms d := (s.selbergTerms_pos hd_div).le
    have hsumK_nonneg : 0 ≤ ∑ k ∈ K, s.selbergTerms k := by
      refine sum_nonneg fun k hk ↦ ?_
      rcases mem_image.mp hk with ⟨l, hl, rfl⟩
      rw [mem_filter] at hl
      have hl_div : l ∣ s.prodPrimes := by
        have hl1 := hl.1
        rw [selbergDivisors, mem_filter, mem_divisors] at hl1
        exact hl1.1.1
      have hk_div : l / d ∣ s.prodPrimes :=
        (Nat.div_dvd_of_dvd hl.2).trans hl_div
      exact (s.selbergTerms_pos hk_div).le
    rw [abs_mul, abs_mul, hmu_abs, one_mul, abs_of_nonneg hst_nonneg, abs_of_nonneg hsumK_nonneg]
    -- Show `s.selbergTerms d * (s.nu d)⁻¹ * ∑ k ∈ K, s.selbergTerms k ≤ selbergJ s y`
    rw [show (selbergJ s y * s.nu d)⁻¹ * (s.selbergTerms d * ∑ k ∈ K, s.selbergTerms k) =
        (s.selbergTerms d * (s.nu d)⁻¹ * ∑ k ∈ K, s.selbergTerms k) / selbergJ s y by ring]
    rw [div_le_one hJ_pos]
    -- Use `sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv`
    have hdiv_d : s.selbergTerms d * (s.nu d)⁻¹ = ∑ u ∈ d.divisors, s.selbergTerms u := by
      rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd_div, ← sum_filter,
        Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd_div]
    rw [hdiv_d, sum_mul]
    simp_rw [mul_sum]
    -- Map `(u, k) ∈ d.divisors ×ˢ K` injectively to `u * k ∈ selbergDivisors s y`
    rw [← sum_product', selbergJ]
    have hinj : ∀ p₁ ∈ d.divisors ×ˢ K, ∀ p₂ ∈ d.divisors ×ˢ K,
        p₁.1 * p₁.2 = p₂.1 * p₂.2 → p₁ = p₂ := by
      rintro ⟨u₁, k₁⟩ hp₁ ⟨u₂, k₂⟩ hp₂ heq
      rw [mem_product, mem_divisors] at hp₁ hp₂
      rcases mem_image.mp hp₁.2 with ⟨l₁, hl₁, hk₁_eq⟩
      rcases mem_image.mp hp₂.2 with ⟨l₂, hl₂, hk₂_eq⟩
      rw [mem_filter] at hl₁ hl₂
      have hl₁_sq : Squarefree l₁ := by
        have h1 := hl₁.1
        rw [selbergDivisors, mem_filter, mem_divisors] at h1
        exact s.squarefree_of_dvd_prodPrimes h1.1.1
      have hl₂_sq : Squarefree l₂ := by
        have h2 := hl₂.1
        rw [selbergDivisors, mem_filter, mem_divisors] at h2
        exact s.squarefree_of_dvd_prodPrimes h2.1.1
      have hcop₁ : d.Coprime k₁ :=
        coprime_of_squarefree_mul ((hk₁_eq ▸ Nat.mul_div_cancel' hl₁.2).symm ▸ hl₁_sq)
      have hcop₂ : d.Coprime k₂ :=
        coprime_of_squarefree_mul ((hk₂_eq ▸ Nat.mul_div_cancel' hl₂.2).symm ▸ hl₂_sq)
      -- `gcd(u_i * k_i, d) = u_i` since `u_i ∣ d` and `Coprime k_i d`
      have hgcd₁ : (u₁ * k₁).gcd d = u₁ := by
        rcases hp₁.1.1 with ⟨v₁, hv₁⟩
        have hdv₁ : v₁ ∣ d := ⟨u₁, by rw [hv₁, mul_comm]⟩
        have hc : k₁.Coprime v₁ := hcop₁.symm.coprime_dvd_right hdv₁
        calc (u₁ * k₁).gcd d = (u₁ * k₁).gcd (u₁ * v₁) := by rw [hv₁]
          _ = u₁ * k₁.gcd v₁ := Nat.gcd_mul_left u₁ k₁ v₁
          _ = u₁ := by rw [hc.gcd_eq_one, mul_one]
      have hgcd₂ : (u₂ * k₂).gcd d = u₂ := by
        rcases hp₂.1.1 with ⟨v₂, hv₂⟩
        have hdv₂ : v₂ ∣ d := ⟨u₂, by rw [hv₂, mul_comm]⟩
        have hc : k₂.Coprime v₂ := hcop₂.symm.coprime_dvd_right hdv₂
        calc (u₂ * k₂).gcd d = (u₂ * k₂).gcd (u₂ * v₂) := by rw [hv₂]
          _ = u₂ * k₂.gcd v₂ := Nat.gcd_mul_left u₂ k₂ v₂
          _ = u₂ := by rw [hc.gcd_eq_one, mul_one]
      have hu : u₁ = u₂ := by rw [← hgcd₁, ← hgcd₂, heq]
      subst hu
      have hu_pos : 0 < u₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hp₁.1.2 hp₁.1.1)
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu_pos heq)
    have himg_sub : (d.divisors ×ˢ K).image (fun p ↦ p.1 * p.2) ⊆ selbergDivisors s y := by
      intro n hn
      rcases mem_image.mp hn with ⟨⟨u, k⟩, hmem, rfl⟩
      rw [mem_product, mem_divisors] at hmem
      rcases mem_image.mp hmem.2 with ⟨l, hl, rfl⟩
      rw [mem_filter] at hl
      have hud : u ∣ d := hmem.1.1
      have hdl : d * (l / d) = l := Nat.mul_div_cancel' hl.2
      have hul : u * (l / d) ∣ l := by
        calc u * (l / d) ∣ d * (l / d) := Nat.mul_dvd_mul_right hud (l / d)
          _ = l := hdl
      exact mem_selbergDivisors_of_dvd s y hl.1 hul
    calc (∑ p ∈ d.divisors ×ˢ K, s.selbergTerms p.1 * s.selbergTerms p.2)
        = ∑ p ∈ d.divisors ×ˢ K, s.selbergTerms (p.1 * p.2) := by
          refine sum_congr rfl fun ⟨u, k⟩ hmem ↦ ?_
          rw [mem_product, mem_divisors] at hmem
          rcases mem_image.mp hmem.2 with ⟨l, hl, hk_eq⟩
          rw [mem_filter] at hl
          have hl_sq : Squarefree l := by
            have hl1 := hl.1
            rw [selbergDivisors, mem_filter, mem_divisors] at hl1
            exact s.squarefree_of_dvd_prodPrimes hl1.1.1
          have hcop_dk : d.Coprime k :=
            coprime_of_squarefree_mul ((hk_eq ▸ Nat.mul_div_cancel' hl.2).symm ▸ hl_sq)
          have hcop_uk : u.Coprime k := hcop_dk.coprime_dvd_left hmem.1.1
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_uk).symm
      _ = ∑ n ∈ (d.divisors ×ˢ K).image (fun p ↦ p.1 * p.2), s.selbergTerms n :=
          (sum_image hinj).symm
      _ ≤ ∑ n ∈ selbergDivisors s y, s.selbergTerms n := by
          refine sum_le_sum_of_subset_of_nonneg himg_sub fun n hn _ ↦ ?_
          rw [selbergDivisors, mem_filter, mem_divisors] at hn
          exact (s.selbergTerms_pos hn.1.1).le
  · simp [selbergWeights, hd]

lemma selbergWeights_eq_zero_of_notMem {d : ℕ} (hd : d ∉ selbergDivisors s y) :
    selbergWeights s y d = 0 := by
  simp [selbergWeights, hd]

lemma errSum_selbergWeights_le (hy : 1 ≤ y) :
    s.errSum (lambdaSquared (selbergWeights s y)) ≤
      ∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)| := by
  rw [BoundingSieve.errSum]
  calc ∑ d ∈ divisors s.prodPrimes, |lambdaSquared (selbergWeights s y) d| * |s.rem d|
      ≤ ∑ d ∈ divisors s.prodPrimes,
          (∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
            if d = d₁.lcm d₂ then |selbergWeights s y d₁| * |selbergWeights s y d₂| else 0) *
          |s.rem d| := by
        gcongr with d hd
        rw [lambdaSquared]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₁ _ ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₂ _ ↦ ?_)
        split_ifs
        · rw [abs_mul]
        · simp
    _ = ∑ d ∈ divisors s.prodPrimes, ∑ d₁ ∈ divisors s.prodPrimes, ∑ d₂ ∈ divisors s.prodPrimes,
          if d = d₁.lcm d₂ then
            |selbergWeights s y d₁| * |selbergWeights s y d₂| * |s.rem d|
          else 0 := by
        trans ∑ d ∈ divisors s.prodPrimes, ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          if d = d₁.lcm d₂ then
            |selbergWeights s y d₁| * |selbergWeights s y d₂| * |s.rem d|
          else 0
        · refine sum_congr rfl fun d _ ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun d₁ _ ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun d₂ _ ↦ ?_
          split_ifs <;> ring
        · refine sum_congr rfl fun d hd ↦ ?_
          rw [mem_divisors] at hd
          have hsub : d.divisors ⊆ divisors s.prodPrimes := fun x hx ↦ by
            rw [mem_divisors] at hx ⊢
            exact ⟨hx.1.trans hd.1, hd.2⟩
          refine sum_subset hsub (fun d₁ hd₁ hnot₁ ↦ ?_) |>.trans ?_
          · apply sum_eq_zero; intro d₂ _; split_ifs with h
            · exfalso; apply hnot₁; rw [mem_divisors]
              exact ⟨h ▸ Nat.dvd_lcm_left d₁ d₂, ne_zero_of_dvd_ne_zero hd.2 hd.1⟩
            · rfl
          · refine sum_congr rfl fun d₁ _ ↦ sum_subset hsub fun d₂ _ hnot₂ ↦ ?_
            split_ifs with h
            · exfalso; apply hnot₂; rw [mem_divisors]
              exact ⟨h ▸ Nat.dvd_lcm_right d₁ d₂, ne_zero_of_dvd_ne_zero hd.2 hd.1⟩
            · rfl
    _ = ∑ d₁ ∈ divisors s.prodPrimes, ∑ d₂ ∈ divisors s.prodPrimes,
          |selbergWeights s y d₁| * |selbergWeights s y d₂| * |s.rem (d₁.lcm d₂)| := by
        rw [sum_comm]
        refine sum_congr rfl fun d₁ hd₁ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun d₂ hd₂ ↦ ?_
        have hlcm : d₁.lcm d₂ ∈ divisors s.prodPrimes := by
          rw [mem_divisors] at hd₁ hd₂ ⊢
          exact ⟨Nat.lcm_dvd hd₁.1 hd₂.1, hd₁.2⟩
        rw [sum_ite_eq_of_mem' _ _ _ hlcm]
    _ ≤ ∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)| := by
        have hsub : selbergDivisors s y ⊆ divisors s.prodPrimes := filter_subset _ _
        rw [← sum_subset hsub]
        · refine sum_le_sum fun d₁ hd₁ ↦ ?_
          rw [← sum_subset hsub]
          · refine sum_le_sum fun d₂ hd₂ ↦ ?_
            have hw₁ := abs_selbergWeights_le_one s y hy d₁
            have hw₂ := abs_selbergWeights_le_one s y hy d₂
            have hprod : |selbergWeights s y d₁| * |selbergWeights s y d₂| ≤ 1 := by
              nlinarith [abs_nonneg (selbergWeights s y d₁), abs_nonneg (selbergWeights s y d₂)]
            nlinarith [abs_nonneg (s.rem (d₁.lcm d₂))]
          · intro d₂ _ hnot₂
            simp [selbergWeights_eq_zero_of_notMem s y hnot₂]
        · intro d₁ _ hnot₁
          apply sum_eq_zero; intro d₂ _
          simp [selbergWeights_eq_zero_of_notMem s y hnot₁]

/-- **The Selberg Upper Bound Sieve Theorem**: for any `s : BoundingSieve` and `1 ≤ y`,
`s.siftedSum ≤ s.totalMass / selbergJ s y + ∑_{d₁, d₂ ∈ D} |s.rem(lcm(d₁, d₂))|`. -/
theorem siftedSum_le_selberg_bound (hy : 1 ≤ y) :
    s.siftedSum ≤ s.totalMass / selbergJ s y +
      ∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)| := by
  have hupper : IsUpperMoebius (lambdaSquared (selbergWeights s y)) :=
    upperMoebius_lambdaSquared _ (selbergWeights_one s y hy)
  calc s.siftedSum
      ≤ s.totalMass * s.mainSum (lambdaSquared (selbergWeights s y)) +
          s.errSum (lambdaSquared (selbergWeights s y)) :=
        s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
    _ = s.totalMass / selbergJ s y + s.errSum (lambdaSquared (selbergWeights s y)) := by
        rw [mainSum_selbergWeights s y hy, div_eq_mul_inv]
    _ ≤ s.totalMass / selbergJ s y +
          ∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)| := by
        gcongr
        exact errSum_selbergWeights_le s y hy

end GeneralSelbergBound

end TLMC.P00000000149
