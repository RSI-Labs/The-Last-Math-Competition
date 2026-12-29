import Main.Diophantine
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

noncomputable section

open Finset Real Complex Filter
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt Topology

namespace TLMC.P00000000134

/-!
# Vaughan's identity and exponential sums over primes

This module proves that for any real `β` satisfying `HasQuadraticDiophantine β`,
`(∑_{1 ≤ n ≤ x} Λ(n) e(n β)) / x → 0` as `x → ∞`, via Vaughan's four-sum decomposition and
a single Cauchy–Schwarz Type II estimate.
-/

/-! ### Second moment of the divisor function -/

private lemma card_multiples_Icc_le (Y : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (#({u ∈ Finset.Icc 1 Y | L ∣ u}) : ℝ) ≤ (Y : ℝ) / (L : ℝ) := by
  let A : Finset ℕ := {u ∈ Finset.Icc 1 Y | L ∣ u}
  have hinj : Set.InjOn (fun u ↦ u / L) (A : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have hu₁' : u₁ ∈ A := hu₁
    have hu₂' : u₂ ∈ A := hu₂
    simp only [A, Finset.mem_filter] at hu₁' hu₂'
    calc u₁ = L * (u₁ / L) := (Nat.mul_div_cancel' hu₁'.2).symm
      _ = L * (u₂ / L) := by rw [heq]
      _ = u₂ := Nat.mul_div_cancel' hu₂'.2
  have hsub : A.image (fun u ↦ u / L) ⊆ Finset.Icc 1 (Y / L) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    rcases hu with ⟨⟨hu1, huY⟩, hdvd⟩
    have hLu : L ≤ u := Nat.le_of_dvd hu1 hdvd
    have hq_pos : 1 ≤ u / L := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hLu)
    exact ⟨hq_pos, Nat.div_le_div_right huY⟩
  have hcard : #A ≤ Y / L := by
    calc #A
      _ = #(A.image (fun u ↦ u / L)) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.Icc 1 (Y / L)) := Finset.card_le_card hsub
      _ = Y / L := by simp
  calc (#A : ℝ)
    _ ≤ ((Y / L : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (Y : ℝ) / (L : ℝ) := Nat.cast_div_le

/-- Elementary upper bound `∑_{u=1}^Y τ(u)^2 ≤ Y (1 + log Y)^3`. -/
lemma sum_card_divisors_sq_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 Y, ((#(Nat.divisors u) : ℝ)) ^ 2 ≤
      (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
  have hdiv_eq : ∀ u ∈ Finset.Icc 1 Y,
      (#(Nat.divisors u) : ℝ) = ∑ d ∈ Finset.Icc 1 Y, if d ∣ u then (1 : ℝ) else 0 := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hset : Nat.divisors u = {d ∈ Finset.Icc 1 Y | d ∣ u} := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, hu0⟩
        exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hu0⟩),
          (Nat.le_of_dvd (by omega) hd).trans hu.2⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [hset, ← Finset.sum_filter]
    simp
  have hsq : ∑ u ∈ Finset.Icc 1 Y, ((#(Nat.divisors u) : ℝ)) ^ 2 =
      ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
        (#({u ∈ Finset.Icc 1 Y | Nat.lcm p.1 p.2 ∣ u}) : ℝ) := by
    calc ∑ u ∈ Finset.Icc 1 Y, ((#(Nat.divisors u) : ℝ)) ^ 2
      _ = ∑ u ∈ Finset.Icc 1 Y,
            (∑ d₁ ∈ Finset.Icc 1 Y, if d₁ ∣ u then (1 : ℝ) else 0) *
            (∑ d₂ ∈ Finset.Icc 1 Y, if d₂ ∣ u then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [sq, hdiv_eq u hu]
      _ = ∑ u ∈ Finset.Icc 1 Y,
            ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
              if Nat.lcm p.1 p.2 ∣ u then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Nat.lcm_dvd_iff, ite_mul, one_mul, zero_mul, ite_and]
      _ = ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
            ∑ u ∈ Finset.Icc 1 Y, if Nat.lcm p.1 p.2 ∣ u then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
            (#({u ∈ Finset.Icc 1 Y | Nat.lcm p.1 p.2 ∣ u}) : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_filter]
          simp
  rw [hsq]
  let P : Finset (ℕ × ℕ) := Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y
  let F : ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun p ↦ (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hF_inj : Set.InjOn F (P : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ heq
    dsimp [F] at heq
    injection heq with hg hrest
    injection hrest with ha hb
    ext
    · calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [ha, hg]
        _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    · calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [hb, hg]
        _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hF_mem : ∀ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
      F p ∈ Finset.Icc 1 Y ×ˢ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, F] at hp ⊢
    rcases hp with ⟨⟨hp1_1, hp1_Y⟩, ⟨hp2_1, hp2_Y⟩⟩
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ hp1_1
    have hg_le : Nat.gcd p.1 p.2 ≤ p.1 := Nat.le_of_dvd hp1_1 (Nat.gcd_dvd_left _ _)
    have hg_le2 : Nat.gcd p.1 p.2 ≤ p.2 := Nat.le_of_dvd hp2_1 (Nat.gcd_dvd_right _ _)
    refine ⟨⟨hg_pos, hg_le.trans hp1_Y⟩, ⟨?_, Nat.div_le_self _ _ |>.trans hp1_Y⟩,
      ⟨?_, Nat.div_le_self _ _ |>.trans hp2_Y⟩⟩
    · exact (Nat.le_div_iff_mul_le hg_pos).mpr (by simpa using hg_le)
    · exact (Nat.le_div_iff_mul_le hg_pos).mpr (by simpa using hg_le2)
  have hlcm_eq : ∀ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
      Nat.lcm p.1 p.2 = (F p).1 * (F p).2.1 * (F p).2.2 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    set g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hp.1.1
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
      _ = (g * (p.1 / g)) * (g * (p.2 / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
              Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = g * (g * (p.1 / g) * (p.2 / g)) := by ring
  calc ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
        (#({u ∈ Finset.Icc 1 Y | Nat.lcm p.1 p.2 ∣ u}) : ℝ)
    _ ≤ ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
          (Y : ℝ) * ((Nat.lcm p.1 p.2 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        simp only [Finset.mem_product, Finset.mem_Icc] at hp
        have hlcm_pos : 1 ≤ Nat.lcm p.1 p.2 :=
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        rw [← div_eq_mul_inv]
        exact card_multiples_Icc_le Y hlcm_pos
    _ = (Y : ℝ) * ∑ p ∈ P,
          (((F p).1 : ℝ)⁻¹ * (((F p).2.1 : ℝ)⁻¹ * ((F p).2.2 : ℝ)⁻¹)) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hlcm_eq p hp]
        push_cast
        rw [mul_inv_rev, mul_inv_rev]
        ring
    _ = (Y : ℝ) * ∑ q ∈ P.image F,
          ((q.1 : ℝ)⁻¹ * ((q.2.1 : ℝ)⁻¹ * (q.2.2 : ℝ)⁻¹)) := by
        rw [Finset.sum_image hF_inj]
    _ ≤ (Y : ℝ) * ∑ q ∈ Finset.Icc 1 Y ×ˢ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y),
          ((q.1 : ℝ)⁻¹ * ((q.2.1 : ℝ)⁻¹ * (q.2.2 : ℝ)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Y)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hF_mem p hp
        · intro q _ _; positivity
    _ = (Y : ℝ) * (∑ j ∈ Finset.Icc 1 Y, (j : ℝ)⁻¹) ^ 3 := by
        congr 1
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ = (Y : ℝ) * (harmonic Y : ℝ) ^ 3 := by
        congr 2
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
        gcongr
        · rw [harmonic_eq_sum_Icc]; positivity
        · exact harmonic_le_one_add_log Y

/-! ### Vaughan's four-sum decomposition -/

/-- Triples `(d, m, r)` of positive integers with `d * m * r ≤ N`. -/
private def triples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {t ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) | t.1 * t.2.1 * t.2.2 ≤ N}

private def vaughanTerm (β : ℝ) (t : ℕ × ℕ × ℕ) : ℂ :=
  ((μ t.1 : ℤ) : ℂ) * (Λ t.2.1 : ℂ) * eChar (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * β)

private lemma mem_triples_iff {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ triples N ↔ 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 * t.2.1 * t.2.2 ≤ N := by
  simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1, _⟩, ⟨hm1, _⟩, ⟨hr1, _⟩⟩, hprod⟩
    exact ⟨hd1, hm1, hr1, hprod⟩
  · rintro ⟨hd1, hm1, hr1, hprod⟩
    have hdN : t.1 ≤ N := by
      calc t.1 ≤ t.1 * t.2.1 := Nat.le_mul_of_pos_right _ hm1
        _ ≤ t.1 * t.2.1 * t.2.2 := Nat.le_mul_of_pos_right _ hr1
        _ ≤ N := hprod
    have hmN : t.2.1 ≤ N := by
      calc t.2.1 ≤ t.1 * t.2.1 := Nat.le_mul_of_pos_left _ hd1
        _ ≤ t.1 * t.2.1 * t.2.2 := Nat.le_mul_of_pos_right _ hr1
        _ ≤ N := hprod
    have hrN : t.2.2 ≤ N := by
      have hdm : 1 ≤ t.1 * t.2.1 := Nat.mul_pos hd1 hm1
      calc t.2.2 ≤ t.1 * t.2.1 * t.2.2 := Nat.le_mul_of_pos_left _ hdm
        _ ≤ N := hprod
    exact ⟨⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩, ⟨hr1, hrN⟩⟩, hprod⟩

private lemma sum_moebius_antidiagonal {c : ℕ} (_hc : 1 ≤ c) :
    (∑ p ∈ Nat.divisorsAntidiagonal c, ((μ p.1 : ℤ) : ℂ)) = if c = 1 then 1 else 0 := by
  have h1 : (∑ p ∈ Nat.divisorsAntidiagonal c, (μ p.1 : ℤ)) =
      (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) c := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
    simp [ArithmeticFunction.zeta_apply, hp2]
  rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h1
  exact_mod_cast h1

private lemma sum_triples_filter_m_le (N W : ℕ) (β : ℝ) :
    ∑ t ∈ {t ∈ triples N | t.2.1 ≤ W}, vaughanTerm β t =
      ∑ m ∈ Finset.Icc 1 (min N W), (Λ m : ℂ) * eChar ((m : ℝ) * β) := by
  let S : Finset ((m : ℕ) × (c : ℕ) × (ℕ × ℕ)) :=
    (Finset.Icc 1 (min N W)).sigma fun m ↦
      (Finset.Icc 1 (N / m)).sigma fun c ↦ Nat.divisorsAntidiagonal c
  have hbij : ∑ t ∈ {t ∈ triples N | t.2.1 ≤ W}, vaughanTerm β t =
      ∑ x ∈ S, vaughanTerm β (x.2.2.1, x.1, x.2.2.2) := by
    refine Finset.sum_bij (fun t _ ↦ ⟨t.2.1, ⟨t.1 * t.2.2, (t.1, t.2.2)⟩⟩) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_triples_iff] at ht
      rcases ht with ⟨⟨hd1, hm1, hr1, hprod⟩, hmW⟩
      have hmN : t.2.1 ≤ N := by
        calc t.2.1 ≤ t.1 * t.2.1 * t.2.2 :=
              (Nat.le_mul_of_pos_left _ hd1).trans (Nat.le_mul_of_pos_right _ hr1)
          _ ≤ N := hprod
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      refine ⟨⟨hm1, le_min hmN hmW⟩, ⟨Nat.mul_pos hd1 hr1, ?_⟩, trivial, ?_⟩
      · rw [Nat.le_div_iff_mul_le hm1]
        calc (t.1 * t.2.2) * t.2.1 = t.1 * t.2.1 * t.2.2 := by ring
          _ ≤ N := hprod
      · exact (Nat.mul_pos hd1 hr1).ne'
    · intro t₁ _ t₂ _ heq
      rcases t₁ with ⟨d₁, m₁, r₁⟩
      rcases t₂ with ⟨d₂, m₂, r₂⟩
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, _, rfl, rfl⟩
      rfl
    · intro x hx
      rcases x with ⟨m, c, d, r⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      rcases hx with ⟨⟨hm1, hmMW⟩, ⟨hc1, hcdiv⟩, hmul, _⟩
      have hmul_ne : d * r ≠ 0 := by omega
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hmul_ne)
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul hmul_ne)
      have hprod : d * m * r ≤ N := by
        calc d * m * r = (d * r) * m := by ring
          _ = c * m := by rw [hmul]
          _ ≤ N := (Nat.le_div_iff_mul_le hm1).mp hcdiv
      refine ⟨(d, m, r), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_triples_iff]
        exact ⟨⟨hd1, hm1, hr1, hprod⟩, le_trans hmMW (min_le_right N W)⟩
      · simp [hmul]
    · intro _ _; rfl
  rw [hbij]
  dsimp only [S]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [Finset.sum_sigma]
  have heval : ∀ c ∈ Finset.Icc 1 (N / m),
      ∑ p ∈ Nat.divisorsAntidiagonal c, vaughanTerm β (p.1, m, p.2) =
        if c = 1 then (Λ m : ℂ) * eChar ((m : ℝ) * β) else 0 := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    have hconst : ∀ p ∈ Nat.divisorsAntidiagonal c,
        vaughanTerm β (p.1, m, p.2) =
          ((μ p.1 : ℤ) : ℂ) * ((Λ m : ℂ) * eChar (((m * c : ℕ) : ℝ) * β)) := by
      intro p hp
      have hmul : p.1 * p.2 = c := (Nat.mem_divisorsAntidiagonal.mp hp).1
      dsimp [vaughanTerm]
      have hmc : p.1 * m * p.2 = m * c := by
        calc p.1 * m * p.2 = m * (p.1 * p.2) := by ring
          _ = m * c := by rw [hmul]
      rw [hmc, mul_assoc]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sum_moebius_antidiagonal hc.1]
    split_ifs with hc1
    · subst hc1; simp
    · simp
  rw [Finset.sum_congr rfl heval]
  have h1mem : 1 ∈ Finset.Icc 1 (N / m) := by
    rw [Finset.mem_Icc]
    refine ⟨le_rfl, (Nat.le_div_iff_mul_le hm.1).mpr ?_⟩
    simpa using le_trans hm.2 (min_le_left N W)
  simp [h1mem]

private lemma sum_triples_eq (N : ℕ) (β : ℝ) :
    ∑ t ∈ triples N, vaughanTerm β t =
      ∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * eChar ((m : ℝ) * β) := by
  have hfilt : {t ∈ triples N | t.2.1 ≤ N} = triples N := by
    ext t
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro ht
    rw [mem_triples_iff] at ht
    calc t.2.1 ≤ t.1 * t.2.1 * t.2.2 :=
          (Nat.le_mul_of_pos_left _ ht.1).trans (Nat.le_mul_of_pos_right _ ht.2.2.1)
      _ ≤ N := ht.2.2.2
  have h := sum_triples_filter_m_le N N β
  rwa [hfilt, min_self] at h

private lemma vaughan_four_sum_eq (N U V : ℕ) (β : ℝ) :
    ∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * eChar ((m : ℝ) * β) =
      (∑ t ∈ {t ∈ triples N | t.2.1 ≤ V}, vaughanTerm β t) +
      (∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t) -
      (∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ V}, vaughanTerm β t) +
      (∑ t ∈ {t ∈ triples N | U < t.1 ∧ V < t.2.1}, vaughanTerm β t) := by
  rw [← sum_triples_eq]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hd : t.1 ≤ U <;> by_cases hm : t.2.1 ≤ V
  · have hnd : ¬ U < t.1 := not_lt.mpr hd
    simp [hd, hm, hnd]
  · have hnm : V < t.2.1 := not_le.mp hm
    have hnd : ¬ U < t.1 := not_lt.mpr hd
    simp [hd, hm, hnm, hnd]
  · have hnd : U < t.1 := not_le.mp hd
    have hnm : ¬ V < t.2.1 := not_lt.mpr hm
    simp [hd, hm, hnd, hnm]
  · have hnd : U < t.1 := not_le.mp hd
    have hnm : V < t.2.1 := not_le.mp hm
    simp [hd, hm, hnd, hnm]

/-! ### Bounds for the four Vaughan sums -/

private lemma norm_vaughan_sum1_le {N : ℕ} (hN : 1 ≤ N) (V : ℕ) (β : ℝ) :
    ‖∑ t ∈ {t ∈ triples N | t.2.1 ≤ V}, vaughanTerm β t‖ ≤
      (V : ℝ) * Real.log (N : ℝ) := by
  rw [sum_triples_filter_m_le]
  calc ‖∑ m ∈ Finset.Icc 1 (min N V), (Λ m : ℂ) * eChar ((m : ℝ) * β)‖
    _ ≤ ∑ m ∈ Finset.Icc 1 (min N V), ‖(Λ m : ℂ) * eChar ((m : ℝ) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 (min N V), Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [norm_mul, norm_eChar, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans <|
          Real.log_le_log (by exact_mod_cast hm.1)
            (by exact_mod_cast le_trans hm.2 (min_le_left N V))
    _ = (#(Finset.Icc 1 (min N V)) : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (V : ℝ) * Real.log (N : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hN))
        rw [Nat.card_Icc]
        have : min N V + 1 - 1 ≤ V := by
          have := min_le_right N V
          omega
        exact_mod_cast this

private lemma norm_vaughan_sum2_le {N U : ℕ} (hN : 1 ≤ N) (_hU : 1 ≤ U) {β : ℝ}
    (hpos : ∀ q : ℕ, 1 ≤ q → 0 < distInt ((q : ℝ) * β)) :
    ‖∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t‖ ≤
      Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 U, (distInt ((d : ℝ) * β))⁻¹ := by
  let S : Finset ((d : ℕ) × (l : ℕ) × (ℕ × ℕ)) :=
    (Finset.Icc 1 (min N U)).sigma fun d ↦
      (Finset.Icc 1 (N / d)).sigma fun l ↦ Nat.divisorsAntidiagonal l
  have hbij : ∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t =
      ∑ x ∈ S, vaughanTerm β (x.1, x.2.2.1, x.2.2.2) := by
    refine Finset.sum_bij (fun t _ ↦ ⟨t.1, ⟨t.2.1 * t.2.2, (t.2.1, t.2.2)⟩⟩) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_triples_iff] at ht
      rcases ht with ⟨⟨hd1, hm1, hr1, hprod⟩, hdU⟩
      have hdN : t.1 ≤ N := by
        calc t.1 ≤ t.1 * t.2.1 * t.2.2 :=
              (Nat.le_mul_of_pos_right _ hm1).trans (Nat.le_mul_of_pos_right _ hr1)
          _ ≤ N := hprod
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      refine ⟨⟨hd1, le_min hdN hdU⟩, ⟨Nat.mul_pos hm1 hr1, ?_⟩, trivial, (Nat.mul_pos hm1 hr1).ne'⟩
      rw [Nat.le_div_iff_mul_le hd1]
      calc (t.2.1 * t.2.2) * t.1 = t.1 * t.2.1 * t.2.2 := by ring
        _ ≤ N := hprod
    · intro t₁ _ t₂ _ heq
      rcases t₁ with ⟨d₁, m₁, r₁⟩
      rcases t₂ with ⟨d₂, m₂, r₂⟩
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, _, rfl, rfl⟩
      rfl
    · intro x hx
      rcases x with ⟨d, l, m, r⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      rcases hx with ⟨⟨hd1, hdMU⟩, ⟨hl1, hldiv⟩, hmul, _⟩
      have hmul_ne : m * r ≠ 0 := by omega
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (left_ne_zero_of_mul hmul_ne)
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul hmul_ne)
      have hprod : d * m * r ≤ N := by
        calc d * m * r = (m * r) * d := by ring
          _ = l * d := by rw [hmul]
          _ ≤ N := (Nat.le_div_iff_mul_le hd1).mp hldiv
      refine ⟨(d, m, r), ?_, by simp [hmul]⟩
      simp only [Finset.mem_filter, mem_triples_iff]
      exact ⟨⟨hd1, hm1, hr1, hprod⟩, le_trans hdMU (min_le_right N U)⟩
    · intro _ _; rfl
  rw [hbij]
  dsimp only [S]
  rw [Finset.sum_sigma]
  have hinner : ∀ d ∈ Finset.Icc 1 (min N U),
      ∑ x ∈ (Finset.Icc 1 (N / d)).sigma (fun l ↦ Nat.divisorsAntidiagonal l),
          vaughanTerm β (d, x.2.1, x.2.2) =
        ((μ d : ℤ) : ℂ) *
          ∑ l ∈ Finset.Icc 1 (N / d), (Real.log (l : ℝ) : ℂ) * eChar ((l : ℝ) * ((d : ℝ) * β)) := by
    intro d _
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconst : ∀ p ∈ Nat.divisorsAntidiagonal l,
        vaughanTerm β (d, p.1, p.2) =
          ((μ d : ℤ) : ℂ) * (Λ p.1 : ℂ) * eChar ((l : ℝ) * ((d : ℝ) * β)) := by
      intro p hp
      have hmul : p.1 * p.2 = l := (Nat.mem_divisorsAntidiagonal.mp hp).1
      dsimp [vaughanTerm]
      have hdl : d * p.1 * p.2 = l * d := by
        calc d * p.1 * p.2 = (p.1 * p.2) * d := by ring
          _ = l * d := by rw [hmul]
      rw [hdl]
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    have hvon : (∑ p ∈ Nat.divisorsAntidiagonal l, (Λ p.1 : ℂ)) = ((Real.log (l : ℝ) : ℝ) : ℂ) := by
      have hvonR : ∑ p ∈ Nat.divisorsAntidiagonal l, Λ p.1 = Real.log (l : ℝ) := by
        rw [← ArithmeticFunction.vonMangoldt_sum]
        refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
        · intro p₁ hp₁ p₂ hp₂ h1
          rw [Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
          have hp₁0 : 0 < p₁.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hp₁.1.symm ▸ hp₁.2))
          have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp₁0 (by rw [hp₁.1, h1, hp₂.1])
          exact Prod.ext h1 h2
        · intro m hm
          rw [Nat.mem_divisors] at hm
          rcases hm with ⟨⟨q, hmul⟩, hl0⟩
          exact ⟨(m, q), Nat.mem_divisorsAntidiagonal.mpr ⟨hmul.symm, hl0⟩, rfl⟩
        · intro _ _; rfl
      exact_mod_cast hvonR
    rw [hvon, mul_assoc]
  rw [Finset.sum_congr rfl hinner]
  calc ‖∑ d ∈ Finset.Icc 1 (min N U), ((μ d : ℤ) : ℂ) *
          ∑ l ∈ Finset.Icc 1 (N / d), (Real.log (l : ℝ) : ℂ) * eChar ((l : ℝ) * ((d : ℝ) * β))‖
    _ ≤ ∑ d ∈ Finset.Icc 1 (min N U), ‖((μ d : ℤ) : ℂ) *
          ∑ l ∈ Finset.Icc 1 (N / d), (Real.log (l : ℝ) : ℂ) * eChar ((l : ℝ) * ((d : ℝ) * β))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (min N U), Real.log (N : ℝ) * (distInt ((d : ℝ) * β))⁻¹ := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        rw [norm_mul]
        have hmu : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hexp := norm_sum_Icc_log_mul_eChar_le (hpos d hd.1) (N / d)
        have hlog_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
          rcases eq_or_ne (N / d) 0 with h0 | hne
          · rw [h0, Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by exact_mod_cast hN)
          · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hne)
              (by exact_mod_cast Nat.div_le_self N d)
        calc ‖((μ d : ℤ) : ℂ)‖ *
              ‖∑ l ∈ Finset.Icc 1 (N / d), (Real.log (l : ℝ) : ℂ) * eChar ((l : ℝ) * ((d : ℝ) * β))‖
          _ ≤ 1 * (Real.log ((N / d : ℕ) : ℝ) * (distInt ((d : ℝ) * β))⁻¹) :=
              mul_le_mul hmu hexp (norm_nonneg _) zero_le_one
          _ = Real.log ((N / d : ℕ) : ℝ) * (distInt ((d : ℝ) * β))⁻¹ := one_mul _
          _ ≤ Real.log (N : ℝ) * (distInt ((d : ℝ) * β))⁻¹ :=
              mul_le_mul_of_nonneg_right hlog_le (inv_nonneg.mpr (distInt_nonneg _))
    _ ≤ ∑ d ∈ Finset.Icc 1 U, Real.log (N : ℝ) * (distInt ((d : ℝ) * β))⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc_right (min_le_right N U)
        · intro d _ _
          exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hN))
            (inv_nonneg.mpr (distInt_nonneg _))
    _ = Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 U, (distInt ((d : ℝ) * β))⁻¹ :=
        (Finset.mul_sum ..).symm

private lemma norm_vaughan_sum3_le {N U V : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hpos : ∀ q : ℕ, 1 ≤ q → 0 < distInt ((q : ℝ) * β)) :
    ‖∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ V}, vaughanTerm β t‖ ≤
      Real.log (N : ℝ) * ∑ k ∈ Finset.Icc 1 (U * V), (distInt ((k : ℝ) * β))⁻¹ := by
  let S : Finset ((k : ℕ) × (r : ℕ) × (ℕ × ℕ)) :=
    (Finset.Icc 1 (min N (U * V))).sigma fun k ↦
      (Finset.Icc 1 (N / k)).sigma fun r ↦
        {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V}
  have hbij : ∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ V}, vaughanTerm β t =
      ∑ x ∈ S, vaughanTerm β (x.2.2.1, x.2.2.2, x.2.1) := by
    refine Finset.sum_bij (fun t _ ↦ ⟨t.1 * t.2.1, ⟨t.2.2, (t.1, t.2.1)⟩⟩) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_triples_iff] at ht
      rcases ht with ⟨⟨hd1, hm1, hr1, hprod⟩, hdU, hmV⟩
      have hdm1 : 1 ≤ t.1 * t.2.1 := Nat.mul_pos hd1 hm1
      have hdmN : t.1 * t.2.1 ≤ N :=
        (Nat.le_mul_of_pos_right _ hr1).trans hprod
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Nat.mem_divisorsAntidiagonal]
      refine ⟨⟨hdm1, le_min hdmN (Nat.mul_le_mul hdU hmV)⟩,
        ⟨hr1, (Nat.le_div_iff_mul_le hdm1).mpr (by simpa [mul_comm] using hprod)⟩,
        ⟨trivial, by omega⟩, hdU, hmV⟩
    · intro t₁ _ t₂ _ heq
      rcases t₁ with ⟨d₁, m₁, r₁⟩
      rcases t₂ with ⟨d₂, m₂, r₂⟩
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, rfl, rfl⟩
      rfl
    · intro x hx
      rcases x with ⟨k, r, d, m⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Nat.mem_divisorsAntidiagonal] at hx
      rcases hx with ⟨⟨hk1, _⟩, ⟨hr1, hrdiv⟩, ⟨⟨hmul, _⟩, hdU, hmV⟩⟩
      have hmul_ne : d * m ≠ 0 := by omega
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hmul_ne)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hmul_ne)
      have hprod : d * m * r ≤ N := by
        rw [hmul, mul_comm]
        exact (Nat.le_div_iff_mul_le hk1).mp hrdiv
      refine ⟨(d, m, r), ?_, by simp [hmul]⟩
      simp only [Finset.mem_filter, mem_triples_iff]
      exact ⟨⟨hd1, hm1, hr1, hprod⟩, hdU, hmV⟩
    · intro _ _; rfl
  rw [hbij]
  dsimp only [S]
  rw [Finset.sum_sigma]
  have hinner : ∀ k ∈ Finset.Icc 1 (min N (U * V)),
      ∑ x ∈ (Finset.Icc 1 (N / k)).sigma
          (fun _r ↦ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V}),
          vaughanTerm β (x.2.1, x.2.2, x.1) =
        (∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V},
            ((μ p.1 : ℤ) : ℂ) * (Λ p.2 : ℂ)) *
          ∑ r ∈ Finset.Icc 1 (N / k), eChar ((r : ℝ) * ((k : ℝ) * β)) := by
    intro k _
    rw [Finset.sum_sigma, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmul : p.1 * p.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1
    dsimp [vaughanTerm]
    rw [hmul]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hinner]
  calc ‖∑ k ∈ Finset.Icc 1 (min N (U * V)),
          (∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V},
            ((μ p.1 : ℤ) : ℂ) * (Λ p.2 : ℂ)) *
          ∑ r ∈ Finset.Icc 1 (N / k), eChar ((r : ℝ) * ((k : ℝ) * β))‖
    _ ≤ ∑ k ∈ Finset.Icc 1 (min N (U * V)),
          ‖(∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V},
            ((μ p.1 : ℤ) : ℂ) * (Λ p.2 : ℂ)) *
          ∑ r ∈ Finset.Icc 1 (N / k), eChar ((r : ℝ) * ((k : ℝ) * β))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 (min N (U * V)), Real.log (N : ℝ) * (distInt ((k : ℝ) * β))⁻¹ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [norm_mul]
        have hcoeff : ‖∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V},
            ((μ p.1 : ℤ) : ℂ) * (Λ p.2 : ℂ)‖ ≤ Real.log (N : ℝ) := by
          calc ‖∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V},
                ((μ p.1 : ℤ) : ℂ) * (Λ p.2 : ℂ)‖
            _ ≤ ∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V},
                  ‖((μ p.1 : ℤ) : ℂ) * (Λ p.2 : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ p ∈ {p ∈ Nat.divisorsAntidiagonal k | p.1 ≤ U ∧ p.2 ≤ V}, Λ p.2 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rw [norm_mul, Complex.norm_intCast, Complex.norm_real,
                  Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                have hmu : |(μ p.1 : ℝ)| ≤ 1 := by
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
                nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := p.2)]
            _ ≤ ∑ p ∈ Nat.divisorsAntidiagonal k, Λ p.2 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
            _ = Real.log (k : ℝ) := by
                rw [← ArithmeticFunction.vonMangoldt_sum]
                refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
                · intro p hp; exact Nat.snd_mem_divisors_of_mem_antidiagonal hp
                · intro p₁ hp₁ p₂ hp₂ h2
                  rw [Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
                  have hp₁0 : 0 < p₁.2 :=
                    Nat.pos_of_ne_zero (right_ne_zero_of_mul (hp₁.1.symm ▸ hp₁.2))
                  have h1 : p₁.1 = p₂.1 :=
                    Nat.eq_of_mul_eq_mul_right hp₁0 (by rw [hp₁.1, h2, hp₂.1])
                  exact Prod.ext h1 h2
                · intro m hm
                  rw [Nat.mem_divisors] at hm
                  rcases hm with ⟨⟨q, hmul⟩, hk0⟩
                  exact ⟨(q, m), Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm, ← hmul], hk0⟩, rfl⟩
                · intro _ _; rfl
            _ ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hk.1)
                  (by exact_mod_cast le_trans hk.2 (min_le_left _ _))
        have hexp := norm_sum_Icc_eChar_le (hpos k hk.1) 1 (N / k)
        exact mul_le_mul hcoeff hexp (norm_nonneg _) (Real.log_nonneg (by exact_mod_cast hN))
    _ ≤ ∑ k ∈ Finset.Icc 1 (U * V), Real.log (N : ℝ) * (distInt ((k : ℝ) * β))⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc_right (min_le_right _ _)
        · intro k _ _
          exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hN))
            (inv_nonneg.mpr (distInt_nonneg _))
    _ = Real.log (N : ℝ) * ∑ k ∈ Finset.Icc 1 (U * V), (distInt ((k : ℝ) * β))⁻¹ :=
        (Finset.mul_sum ..).symm

/-! ### Type II bilinear sum via Cauchy–Schwarz -/

private lemma norm_vaughan_sum4_sq_le {N U V : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V) {β : ℝ}
    (hpos : ∀ q : ℕ, 1 ≤ q → 0 < distInt ((q : ℝ) * β)) :
    ‖∑ t ∈ {t ∈ triples N | U < t.1 ∧ V < t.2.1}, vaughanTerm β t‖ ^ 2 ≤
      ((N / V : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 *
        (Real.log (N : ℝ) ^ 2 *
          (((N / U : ℕ) : ℝ) * ((N / V : ℕ) : ℝ) +
            2 * ((N / U : ℕ) : ℝ) *
              ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹)) := by
  set B : ℕ := N / V
  set M : ℕ := N / U
  let b : ℕ → ℝ := fun u ↦
    ∑ p ∈ {p ∈ Nat.divisorsAntidiagonal u | U < p.1}, (μ p.1 : ℝ)
  let S : ℕ → ℂ := fun u ↦
    ∑ m ∈ Finset.Ioc V (N / u), (Λ m : ℂ) * eChar (((u * m : ℕ) : ℝ) * β)
  have hbij : ∑ t ∈ {t ∈ triples N | U < t.1 ∧ V < t.2.1}, vaughanTerm β t =
      ∑ u ∈ Finset.Ioc U B, (b u : ℂ) * S u := by
    let T : Finset ((u : ℕ) × (m : ℕ) × (ℕ × ℕ)) :=
      (Finset.Ioc U B).sigma fun u ↦
        (Finset.Ioc V (N / u)).sigma fun _m ↦
          {p ∈ Nat.divisorsAntidiagonal u | U < p.1}
    have h1 : ∑ t ∈ {t ∈ triples N | U < t.1 ∧ V < t.2.1}, vaughanTerm β t =
        ∑ x ∈ T, vaughanTerm β (x.2.2.1, x.2.1, x.2.2.2) := by
      refine Finset.sum_bij (fun t _ ↦ ⟨t.1 * t.2.2, ⟨t.2.1, (t.1, t.2.2)⟩⟩) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, mem_triples_iff] at ht
        rcases ht with ⟨⟨hd1, hm1, hr1, hprod⟩, hdU, hmV⟩
        have huU : U < t.1 * t.2.2 := lt_of_lt_of_le hdU (Nat.le_mul_of_pos_right _ hr1)
        have huB : t.1 * t.2.2 ≤ B := by
          dsimp [B]
          rw [Nat.le_div_iff_mul_le hV]
          calc (t.1 * t.2.2) * V ≤ (t.1 * t.2.2) * t.2.1 := Nat.mul_le_mul_left _ hmV.le
            _ = t.1 * t.2.1 * t.2.2 := by ring
            _ ≤ N := hprod
        have hu1 : 1 ≤ t.1 * t.2.2 := by omega
        have hm_div : t.2.1 ≤ N / (t.1 * t.2.2) := by
          rw [Nat.le_div_iff_mul_le hu1]
          calc t.2.1 * (t.1 * t.2.2) = t.1 * t.2.1 * t.2.2 := by ring
            _ ≤ N := hprod
        simp only [T, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal]
        exact ⟨⟨huU, huB⟩, ⟨hmV, hm_div⟩, ⟨trivial, by omega⟩, hdU⟩
      · intro t₁ _ t₂ _ heq
        rcases t₁ with ⟨d₁, m₁, r₁⟩
        rcases t₂ with ⟨d₂, m₂, r₂⟩
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
        rcases heq with ⟨_, rfl, rfl, rfl⟩
        rfl
      · intro x hx
        rcases x with ⟨u, m, d, r⟩
        simp only [T, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal] at hx
        rcases hx with ⟨⟨huU, _⟩, ⟨hmV, hm_div⟩, ⟨⟨hmul, _⟩, hdU⟩⟩
        have hd1 : 1 ≤ d := by omega
        have hm1 : 1 ≤ m := by omega
        have hu1 : 1 ≤ u := by omega
        have hmul_ne : d * r ≠ 0 := by omega
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul hmul_ne)
        have hprod : d * m * r ≤ N := by
          calc d * m * r = m * (d * r) := by ring
            _ = m * u := by rw [hmul]
            _ ≤ N := (Nat.le_div_iff_mul_le hu1).mp hm_div
        refine ⟨(d, m, r), ?_, by simp [hmul]⟩
        simp only [Finset.mem_filter, mem_triples_iff]
        exact ⟨⟨hd1, hm1, hr1, hprod⟩, hdU, hmV⟩
      · intro _ _; rfl
    rw [h1]
    dsimp only [T]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_sigma]
    dsimp only [b, S]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmul : p.1 * p.2 = u := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1
    dsimp [vaughanTerm]
    have hdmr : p.1 * m * p.2 = u * m := by
      calc p.1 * m * p.2 = (p.1 * p.2) * m := by ring
        _ = u * m := by rw [hmul]
    rw [hdmr]
    push_cast
    ring
  rw [hbij]
  rcases eq_or_ne B 0 with hB0 | hBne
  · have hempty : Finset.Ioc U B = ∅ := by
      rw [hB0]; ext u; simp
    rw [hempty, Finset.sum_empty, norm_zero, zero_pow (by norm_num)]
    rw [hB0, Nat.cast_zero, zero_mul, zero_mul]
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hBne
  have hCS : ‖∑ u ∈ Finset.Ioc U B, (b u : ℂ) * S u‖ ^ 2 ≤
      (∑ u ∈ Finset.Ioc U B, |b u| ^ 2) * (∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2) := by
    have h1 : ‖∑ u ∈ Finset.Ioc U B, (b u : ℂ) * S u‖ ≤
        ∑ u ∈ Finset.Ioc U B, |b u| * ‖S u‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖∑ u ∈ Finset.Ioc U B, (b u : ℂ) * S u‖ ^ 2
      _ ≤ (∑ u ∈ Finset.Ioc U B, |b u| * ‖S u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ u ∈ Finset.Ioc U B, |b u| ^ 2) * (∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfac1 : ∑ u ∈ Finset.Ioc U B, |b u| ^ 2 ≤ (B : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
    have hbu : ∀ u, |b u| ≤ (#(Nat.divisors u) : ℝ) := by
      intro u
      calc |b u|
        _ ≤ ∑ p ∈ {p ∈ Nat.divisorsAntidiagonal u | U < p.1}, |(μ p.1 : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ {p ∈ Nat.divisorsAntidiagonal u | U < p.1}, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
        _ ≤ ∑ _p ∈ Nat.divisorsAntidiagonal u, (1 : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _; norm_num
        _ = (#(Nat.divisors u) : ℝ) := by
            simp [← Nat.map_div_right_divisors]
    calc ∑ u ∈ Finset.Ioc U B, |b u| ^ 2
      _ ≤ ∑ u ∈ Finset.Ioc U B, ((#(Nat.divisors u) : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hbu u) 2
      _ ≤ ∑ u ∈ Finset.Icc 1 B, ((#(Nat.divisors u) : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu; rw [Finset.mem_Ioc] at hu; rw [Finset.mem_Icc]; omega
          · intro u _ _; positivity
      _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ^ 3 := sum_card_divisors_sq_le hB1
      _ ≤ (B : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
          have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
          have hBN : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N V
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)
          refine pow_le_pow_left₀ ?_ ?_ 3
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB1)]
          · linarith [Real.log_le_log hBpos hBN]
  have hfac2 : ∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2 ≤
      Real.log (N : ℝ) ^ 2 *
        ((M : ℝ) * (B : ℝ) + 2 * (M : ℝ) * ∑ h ∈ Finset.Icc 1 M, (distInt ((h : ℝ) * β))⁻¹) := by
    have hS_rew : ∀ u ∈ Finset.Ioc U B,
        S u = ∑ m ∈ Finset.Ioc V M,
          if u ≤ N / m then (Λ m : ℂ) * eChar (((u * m : ℕ) : ℝ) * β) else 0 := by
      intro u hu
      rw [Finset.mem_Ioc] at hu
      have hu1 : 1 ≤ u := by omega
      dsimp only [S]
      rw [← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_filter]
      constructor
      · rintro ⟨hmV, hmu⟩
        have hm1 : 1 ≤ m := by omega
        have hmuN : m * u ≤ N := (Nat.le_div_iff_mul_le hu1).mp hmu
        have hmM : m ≤ M := by
          dsimp [M]
          rw [Nat.le_div_iff_mul_le hU]
          calc m * U ≤ m * u := Nat.mul_le_mul_left _ hu.1.le
            _ ≤ N := hmuN
        exact ⟨⟨hmV, hmM⟩, (Nat.le_div_iff_mul_le hm1).mpr (by simpa [mul_comm] using hmuN)⟩
      · rintro ⟨⟨hmV, _⟩, hum⟩
        have hm1 : 1 ≤ m := by omega
        have humN : u * m ≤ N := (Nat.le_div_iff_mul_le hm1).mp hum
        exact ⟨hmV, (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm] using humN)⟩
    have hexpand : ((∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
          (Λ p.1 : ℂ) * (Λ p.2 : ℂ) *
            ∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
              eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β)) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ u ∈ Finset.Ioc U B,
          ((‖S u‖ ^ 2 : ℝ) : ℂ) =
            ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
              if u ≤ N / p.1 ∧ u ≤ N / p.2 then
                (Λ p.1 : ℂ) * (Λ p.2 : ℂ) * eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))
              else 0 := by
        intro u hu
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hS_rew u hu, map_sum,
          Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h1 : u ≤ N / p.1 <;> by_cases h2 : u ≤ N / p.2
        · simp only [h1, h2, and_self, ↓reduceIte, map_mul, Complex.conj_ofReal]
          rw [← eChar_neg]
          have hphase : eChar (((u * p.1 : ℕ) : ℝ) * β) * eChar (-(((u * p.2 : ℕ) : ℝ) * β)) =
              eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β)) := by
            rw [← eChar_add]
            congr 1
            push_cast
            ring
          calc (Λ p.1 : ℂ) * eChar (((u * p.1 : ℕ) : ℝ) * β) *
                ((Λ p.2 : ℂ) * eChar (-(((u * p.2 : ℕ) : ℝ) * β)))
            _ = (Λ p.1 : ℂ) * (Λ p.2 : ℂ) *
                (eChar (((u * p.1 : ℕ) : ℝ) * β) * eChar (-(((u * p.2 : ℕ) : ℝ) * β))) := by ring
            _ = (Λ p.1 : ℂ) * (Λ p.2 : ℂ) *
                eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β)) := by rw [hphase]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_Ioc, le_min_iff]
      tauto
    have hnorm_le : ∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2 ≤
        Real.log (N : ℝ) ^ 2 *
          ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
            ‖∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
              eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖ := by
      have hnonneg : 0 ≤ ∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : ∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2 =
          ‖((∑ u ∈ Finset.Ioc U B, ‖S u‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      rw [h1, hexpand]
      calc ‖∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
              (Λ p.1 : ℂ) * (Λ p.2 : ℂ) *
                ∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
                  eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖
        _ ≤ ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
              ‖(Λ p.1 : ℂ) * (Λ p.2 : ℂ) *
                ∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
                  eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
              Real.log (N : ℝ) ^ 2 *
                ‖∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
                  eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [Finset.mem_product, Finset.mem_Ioc] at hp
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hM_le : M ≤ N := Nat.div_le_self N U
            have hl1 : Λ p.1 ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans <|
                Real.log_le_log (by exact_mod_cast (show 0 < p.1 by omega))
                  (by exact_mod_cast hp.1.2.trans hM_le)
            have hl2 : Λ p.2 ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans <|
                Real.log_le_log (by exact_mod_cast (show 0 < p.2 by omega))
                  (by exact_mod_cast hp.2.2.trans hM_le)
            have hprod : Λ p.1 * Λ p.2 ≤ Real.log (N : ℝ) ^ 2 := by
              rw [sq]
              exact mul_le_mul hl1 hl2 ArithmeticFunction.vonMangoldt_nonneg
                (Real.log_nonneg (by exact_mod_cast hN))
            exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = Real.log (N : ℝ) ^ 2 *
              ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
                ‖∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
                  eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖ :=
            (Finset.mul_sum ..).symm
    refine hnorm_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    -- Bound the sum over `(m₁, m₂) ∈ Ioc V M ×ˢ Ioc V M` by diagonal + 2 * upper-triangle
    have hpair_bound : ∀ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
        ‖∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
            eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖ ≤
          (if p.1 = p.2 then (B : ℝ) else 0) +
          (if p.2 < p.1 then (distInt (((p.1 - p.2 : ℕ) : ℝ) * β))⁻¹ else 0) +
          (if p.1 < p.2 then (distInt (((p.2 - p.1 : ℕ) : ℝ) * β))⁻¹ else 0) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Ioc] at hp
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · have hne : p.1 ≠ p.2 := ne_of_lt hlt
        have hng : ¬ p.2 < p.1 := not_lt_of_gt hlt
        simp only [hne, ↓reduceIte, hng, hlt, zero_add]
        have hdiff1 : 1 ≤ p.2 - p.1 := by omega
        have hd_eq : distInt (((p.1 : ℝ) - (p.2 : ℝ)) * β) =
            distInt (((p.2 - p.1 : ℕ) : ℝ) * β) := by
          have : ((p.1 : ℝ) - (p.2 : ℝ)) * β = -(((p.2 - p.1 : ℕ) : ℝ) * β) := by
            rw [Nat.cast_sub hlt.le]; ring
          rw [this, distInt_neg]
        have hd_pos : 0 < distInt (((p.1 : ℝ) - (p.2 : ℝ)) * β) := by
          rw [hd_eq]; exact hpos (p.2 - p.1) hdiff1
        exact (norm_sum_Ioc_eChar_le hd_pos U _).trans_eq (by rw [hd_eq])
      · simp only [heq, lt_irrefl, ↓reduceIte, add_zero]
        calc ‖∑ u ∈ Finset.Ioc U (min B (min (N / p.2) (N / p.2))),
                eChar ((u : ℝ) * (((p.2 : ℝ) - (p.2 : ℝ)) * β))‖
          _ ≤ ∑ u ∈ Finset.Ioc U (min B (min (N / p.2) (N / p.2))),
                ‖eChar ((u : ℝ) * (((p.2 : ℝ) - (p.2 : ℝ)) * β))‖ := norm_sum_le _ _
          _ = (#(Finset.Ioc U (min B (min (N / p.2) (N / p.2)))) : ℝ) := by simp
          _ ≤ (B : ℝ) := by
              rw [Nat.card_Ioc]
              have : min B (min (N / p.2) (N / p.2)) - U ≤ B :=
                (Nat.sub_le _ _).trans (min_le_left _ _)
              exact_mod_cast this
      · have hne : p.1 ≠ p.2 := ne_of_gt hgt
        have hnl : ¬ p.1 < p.2 := not_lt_of_gt hgt
        simp only [hne, ↓reduceIte, hgt, hnl, zero_add, add_zero]
        have hdiff1 : 1 ≤ p.1 - p.2 := by omega
        have hd_eq : distInt (((p.1 : ℝ) - (p.2 : ℝ)) * β) =
            distInt (((p.1 - p.2 : ℕ) : ℝ) * β) := by
          rw [Nat.cast_sub hgt.le]
        have hd_pos : 0 < distInt (((p.1 : ℝ) - (p.2 : ℝ)) * β) := by
          rw [hd_eq]; exact hpos (p.1 - p.2) hdiff1
        exact (norm_sum_Ioc_eChar_le hd_pos U _).trans_eq (by rw [hd_eq])
    have hdiag : ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
        (if p.1 = p.2 then (B : ℝ) else 0) ≤ (M : ℝ) * (B : ℝ) := by
      rw [Finset.sum_product]
      calc ∑ m₁ ∈ Finset.Ioc V M, ∑ m₂ ∈ Finset.Ioc V M, (if m₁ = m₂ then (B : ℝ) else 0)
        _ = ∑ m₁ ∈ Finset.Ioc V M, (B : ℝ) := by
            refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
            simp [hm₁]
        _ = (#(Finset.Ioc V M) : ℝ) * (B : ℝ) := by simp
        _ ≤ (M : ℝ) * (B : ℝ) := by
            gcongr
            rw [Nat.card_Ioc]
            exact_mod_cast Nat.sub_le M V
    have htri : ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
        (if p.2 < p.1 then (distInt (((p.1 - p.2 : ℕ) : ℝ) * β))⁻¹ else 0) ≤
        (M : ℝ) * ∑ h ∈ Finset.Icc 1 M, (distInt ((h : ℝ) * β))⁻¹ := by
      rw [← Finset.sum_filter]
      let Tri : Finset (ℕ × ℕ) := {p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M | p.2 < p.1}
      let G : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
      have hG_inj : Set.InjOn G (Tri : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : p₁ ∈ Tri := hp₁
        have hp₂' : p₂ ∈ Tri := hp₂
        simp only [Tri, Finset.mem_filter] at hp₁' hp₂'
        dsimp [G] at heq
        injection heq with h2 hdiff
        ext
        · omega
        · exact h2
      have hG_sub : Tri.image G ⊆ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc, G] at hp ⊢
        omega
      calc ∑ p ∈ Tri, (distInt (((p.1 - p.2 : ℕ) : ℝ) * β))⁻¹
        _ = ∑ q ∈ Tri.image G, (distInt ((q.2 : ℝ) * β))⁻¹ := by
            rw [Finset.sum_image hG_inj]
        _ ≤ ∑ q ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (distInt ((q.2 : ℝ) * β))⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hG_sub
            intro q _ _; exact inv_nonneg.mpr (distInt_nonneg _)
        _ = (M : ℝ) * ∑ h ∈ Finset.Icc 1 M, (distInt ((h : ℝ) * β))⁻¹ := by
            rw [Finset.sum_product]
            simp
    have htri_symm : ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
        (if p.1 < p.2 then (distInt (((p.2 - p.1 : ℕ) : ℝ) * β))⁻¹ else 0) =
        ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
        (if p.2 < p.1 then (distInt (((p.1 - p.2 : ℕ) : ℝ) * β))⁻¹ else 0) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product] at hp ⊢
        exact ⟨hp.2, hp.1⟩
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        simp only [Finset.mem_product] at hp
        exact ⟨(p.2, p.1), Finset.mem_product.mpr ⟨hp.2, hp.1⟩, by simp⟩
      · intro _ _; rfl
    calc ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
          ‖∑ u ∈ Finset.Ioc U (min B (min (N / p.1) (N / p.2))),
            eChar ((u : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) * β))‖
      _ ≤ ∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
            ((if p.1 = p.2 then (B : ℝ) else 0) +
             (if p.2 < p.1 then (distInt (((p.1 - p.2 : ℕ) : ℝ) * β))⁻¹ else 0) +
             (if p.1 < p.2 then (distInt (((p.2 - p.1 : ℕ) : ℝ) * β))⁻¹ else 0)) :=
          Finset.sum_le_sum hpair_bound
      _ = (∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M, (if p.1 = p.2 then (B : ℝ) else 0)) +
          (∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
            (if p.2 < p.1 then (distInt (((p.1 - p.2 : ℕ) : ℝ) * β))⁻¹ else 0)) +
          (∑ p ∈ Finset.Ioc V M ×ˢ Finset.Ioc V M,
            (if p.1 < p.2 then (distInt (((p.2 - p.1 : ℕ) : ℝ) * β))⁻¹ else 0)) := by
          simp [Finset.sum_add_distrib]
      _ ≤ (M : ℝ) * (B : ℝ) + 2 * (M : ℝ) * ∑ h ∈ Finset.Icc 1 M, (distInt ((h : ℝ) * β))⁻¹ := by
          rw [htri_symm]
          linarith [hdiag, htri]
  exact hCS.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))

/-! ### Main exponential sum cancellation theorem -/

private lemma one_add_log_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 61 * x ^ ((1 : ℝ) / 60) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hlog : Real.log x ≤ 60 * x ^ ((1 : ℝ) / 60) := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 60)
    linarith
  have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 60) :=
    Real.one_le_rpow hx (by norm_num)
  linarith

/-- For any `β` satisfying `HasQuadraticDiophantine`, the normalized exponential sum of `Λ`
tends to `0`. -/
theorem HasQuadraticDiophantine.tendsto_sum_vonMangoldt_eChar_div_nat {β : ℝ}
    (hβ : HasQuadraticDiophantine β) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * eChar ((n : ℝ) * β)) / (N : ℂ))
      atTop (nhds 0) := by
  obtain ⟨C, hC, hrecip⟩ := hβ.sum_inv_distInt_le
  obtain ⟨c, hc, hdist⟩ := hβ
  have hpos : ∀ q : ℕ, 1 ≤ q → 0 < distInt ((q : ℝ) * β) := fun q hq ↦
    lt_of_lt_of_le (div_pos hc (by exact_mod_cast hq)) (hdist q hq)
  set K₄ : ℝ := Real.sqrt (2 * (61 : ℝ) ^ 5 * (4 + 8 * C * 61))
  set K : ℝ := 61 + C * 61 ^ 2 + C * 61 ^ 2 + K₄
  have hbound : ∀ N : ℕ, 32 ≤ N →
      ‖(∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * eChar ((n : ℝ) * β)) / (N : ℂ)‖ ≤
        K * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    intro N hN32
    have hN1 : 1 ≤ N := by omega
    have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNR0 : (0 : ℝ) < (N : ℝ) := by positivity
    set U : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 5)⌋₊
    have hN25_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
      have h32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN32
      have h4eq : (4 : ℝ) = (32 : ℝ) ^ ((2 : ℝ) / 5) := by
        have h32_pow : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
        rw [h32_pow, ← Real.rpow_mul zero_le_two]
        norm_num
      rw [h4eq]
      exact Real.rpow_le_rpow (by norm_num) h32 (by norm_num)
    have hU4 : 4 ≤ U := Nat.le_floor (by exact_mod_cast hN25_ge4)
    have hU1 : 1 ≤ U := by omega
    have hU_le : (U : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := Nat.floor_le (by positivity)
    have hU_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (U : ℝ) := by
      have hlt : (N : ℝ) ^ ((2 : ℝ) / 5) - 1 < (U : ℝ) := by
        linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((2 : ℝ) / 5))]
      linarith
    have hUV1 : 1 ≤ U * U := Nat.mul_pos hU1 hU1
    have hUV_le_N45 : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := by
      push_cast
      calc (U : ℝ) * (U : ℝ)
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5) :=
            mul_le_mul hU_le hU_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ ((4 : ℝ) / 5) := by
            rw [← Real.rpow_add hNR0]; norm_num
    have hUV_le_N : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := hUV_le_N45
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have hB_le : ((N / U : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 5) := by
      calc ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / (U : ℝ) := Nat.cast_div_le
        _ ≤ (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)) :=
            div_le_div_of_nonneg_left hNR0.le (by positivity) hU_ge
        _ = 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 5)) := by
            rw [Real.rpow_one]; field_simp
        _ = 2 * (N : ℝ) ^ ((3 : ℝ) / 5) := by
            rw [← Real.rpow_sub hNR0]; norm_num
    have hlog1 : 1 + Real.log (N : ℝ) ≤ 61 * (N : ℝ) ^ ((1 : ℝ) / 60) :=
      one_add_log_le_rpow hNR1
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR1
    have hlog_le : Real.log (N : ℝ) ≤ 61 * (N : ℝ) ^ ((1 : ℝ) / 60) := by linarith
    -- Bound each of the four sums by multiples of `N ^ (19 / 20)`
    have hS1 : ‖∑ t ∈ {t ∈ triples N | t.2.1 ≤ U}, vaughanTerm β t‖ ≤
        61 * (N : ℝ) ^ ((19 : ℝ) / 20) := by
      calc ‖∑ t ∈ {t ∈ triples N | t.2.1 ≤ U}, vaughanTerm β t‖
        _ ≤ (U : ℝ) * Real.log (N : ℝ) := norm_vaughan_sum1_le hN1 U β
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) :=
            mul_le_mul hU_le hlog_le hlog0 (by positivity)
        _ = 61 * (N : ℝ) ^ ((25 : ℝ) / 60) := by
            rw [mul_left_comm, ← Real.rpow_add hNR0]; norm_num
        _ ≤ 61 * (N : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)) (by norm_num)
    have hS2 : ‖∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t‖ ≤
        C * 61 ^ 2 * (N : ℝ) ^ ((19 : ℝ) / 20) := by
      have hlogU : 1 + Real.log (U : ℝ) ≤ 61 * (N : ℝ) ^ ((1 : ℝ) / 60) := by
        have hU_le_N : (U : ℝ) ≤ (N : ℝ) := by
          calc (U : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := hU_le
            _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith [Real.log_le_log (show (0 : ℝ) < (U : ℝ) by exact_mod_cast hU1) hU_le_N]
      have hlogU0 : 0 ≤ 1 + Real.log (U : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg (show (1 : ℝ) ≤ (U : ℝ) by exact_mod_cast hU1))
      have hCU : C * (U : ℝ) * (1 + Real.log (U : ℝ)) ≤
          C * (N : ℝ) ^ ((2 : ℝ) / 5) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hU_le hC.le) hlogU hlogU0 (by positivity)
      calc ‖∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t‖
        _ ≤ Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 U, (distInt ((d : ℝ) * β))⁻¹ :=
            norm_vaughan_sum2_le hN1 hU1 hpos
        _ ≤ Real.log (N : ℝ) * (C * (U : ℝ) * (1 + Real.log (U : ℝ))) :=
            mul_le_mul_of_nonneg_left (hrecip U hU1) hlog0
        _ ≤ (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) *
              (C * (N : ℝ) ^ ((2 : ℝ) / 5) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60))) :=
            mul_le_mul hlog_le hCU (by positivity) (by positivity)
        _ = C * 61 ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 60) * (N : ℝ) ^ ((2 : ℝ) / 5) *
              (N : ℝ) ^ ((1 : ℝ) / 60)) := by ring
        _ = C * 61 ^ 2 * (N : ℝ) ^ ((26 : ℝ) / 60) := by
            rw [← Real.rpow_add hNR0, ← Real.rpow_add hNR0]; norm_num
        _ ≤ C * 61 ^ 2 * (N : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)) (by positivity)
    have hS3 : ‖∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ U}, vaughanTerm β t‖ ≤
        C * 61 ^ 2 * (N : ℝ) ^ ((19 : ℝ) / 20) := by
      have hlogUV : 1 + Real.log ((U * U : ℕ) : ℝ) ≤ 61 * (N : ℝ) ^ ((1 : ℝ) / 60) := by
        linarith [Real.log_le_log (show (0 : ℝ) < ((U * U : ℕ) : ℝ) by exact_mod_cast hUV1) hUV_le_N]
      have hlogUV0 : 0 ≤ 1 + Real.log ((U * U : ℕ) : ℝ) :=
        add_nonneg zero_le_one
          (Real.log_nonneg (show (1 : ℝ) ≤ ((U * U : ℕ) : ℝ) by exact_mod_cast hUV1))
      have hCUV : C * ((U * U : ℕ) : ℝ) * (1 + Real.log ((U * U : ℕ) : ℝ)) ≤
          C * (N : ℝ) ^ ((4 : ℝ) / 5) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hUV_le_N45 hC.le) hlogUV hlogUV0 (by positivity)
      calc ‖∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ U}, vaughanTerm β t‖
        _ ≤ Real.log (N : ℝ) * ∑ k ∈ Finset.Icc 1 (U * U), (distInt ((k : ℝ) * β))⁻¹ :=
            norm_vaughan_sum3_le hN1 hpos
        _ ≤ Real.log (N : ℝ) * (C * ((U * U : ℕ) : ℝ) * (1 + Real.log ((U * U : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hrecip (U * U) hUV1) hlog0
        _ ≤ (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) *
              (C * (N : ℝ) ^ ((4 : ℝ) / 5) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60))) :=
            mul_le_mul hlog_le hCUV (by positivity) (by positivity)
        _ = C * 61 ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 60) * (N : ℝ) ^ ((4 : ℝ) / 5) *
              (N : ℝ) ^ ((1 : ℝ) / 60)) := by ring
        _ = C * 61 ^ 2 * (N : ℝ) ^ ((50 : ℝ) / 60) := by
            rw [← Real.rpow_add hNR0, ← Real.rpow_add hNR0]; norm_num
        _ ≤ C * 61 ^ 2 * (N : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)) (by positivity)
    have hS4 : ‖∑ t ∈ {t ∈ triples N | U < t.1 ∧ U < t.2.1}, vaughanTerm β t‖ ≤
        K₄ * (N : ℝ) ^ ((19 : ℝ) / 20) := by
      have hrecip_M : ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹ ≤
          C * (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) := by
        rcases eq_or_ne (N / U) 0 with h0 | hne
        · rw [h0]; simp; positivity
        · have hM1 : 1 ≤ N / U := Nat.one_le_iff_ne_zero.mpr hne
          have hMN : ((N / U : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N U
          have hlogM : 1 + Real.log ((N / U : ℕ) : ℝ) ≤ 61 * (N : ℝ) ^ ((1 : ℝ) / 60) := by
            linarith [Real.log_le_log (show (0 : ℝ) < ((N / U : ℕ) : ℝ) by exact_mod_cast hM1) hMN]
          have hlogM0 : 0 ≤ 1 + Real.log ((N / U : ℕ) : ℝ) :=
            add_nonneg zero_le_one
              (Real.log_nonneg (show (1 : ℝ) ≤ ((N / U : ℕ) : ℝ) by exact_mod_cast hM1))
          calc ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹
            _ ≤ C * ((N / U : ℕ) : ℝ) * (1 + Real.log ((N / U : ℕ) : ℝ)) := hrecip (N / U) hM1
            _ ≤ C * (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hB_le hC.le) hlogM hlogM0 (by positivity)
      have hsq_le : ‖∑ t ∈ {t ∈ triples N | U < t.1 ∧ U < t.2.1}, vaughanTerm β t‖ ^ 2 ≤
          2 * (61 : ℝ) ^ 5 * (4 + 8 * C * 61) * (N : ℝ) ^ ((19 : ℝ) / 10) := by
        have hraw := norm_vaughan_sum4_sq_le hN1 hU1 hU1 hpos
        have hterm_inner :
            ((N / U : ℕ) : ℝ) * ((N / U : ℕ) : ℝ) +
              2 * ((N / U : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹ ≤
            (4 + 8 * C * 61) * (N : ℝ) ^ ((73 : ℝ) / 60) := by
          have h1 : ((N / U : ℕ) : ℝ) * ((N / U : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ ((73 : ℝ) / 60) := by
            calc ((N / U : ℕ) : ℝ) * ((N / U : ℕ) : ℝ)
              _ ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) * (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) :=
                  mul_le_mul hB_le hB_le (by positivity) (by positivity)
              _ = 4 * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5)) := by ring
              _ = 4 * (N : ℝ) ^ ((6 : ℝ) / 5) := by rw [← Real.rpow_add hNR0]; norm_num
              _ ≤ 4 * (N : ℝ) ^ ((73 : ℝ) / 60) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)) (by norm_num)
          have h2 : 2 * ((N / U : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹ ≤
              8 * C * 61 * (N : ℝ) ^ ((73 : ℝ) / 60) := by
            have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹ :=
              Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (distInt_nonneg _)
            have h2M : 2 * ((N / U : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hB_le zero_le_two
            calc 2 * ((N / U : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹
              _ ≤ (2 * (2 * (N : ℝ) ^ ((3 : ℝ) / 5))) *
                    (C * (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60))) :=
                  mul_le_mul h2M hrecip_M hsum_nn (by positivity)
              _ = 8 * C * 61 * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5) *
                    (N : ℝ) ^ ((1 : ℝ) / 60)) := by ring
              _ = 8 * C * 61 * (N : ℝ) ^ ((73 : ℝ) / 60) := by
                  rw [← Real.rpow_add hNR0, ← Real.rpow_add hNR0]; norm_num
          linarith
        have hfacA : ((N / U : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 ≤
            (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) ^ 3 :=
          mul_le_mul hB_le (pow_le_pow_left₀ (by linarith) hlog1 3) (by positivity) (by positivity)
        have hinner_nn : 0 ≤ ((N / U : ℕ) : ℝ) * ((N / U : ℕ) : ℝ) +
            2 * ((N / U : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹ := by
          have : 0 ≤ ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹ :=
            Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (distInt_nonneg _)
          positivity
        have hfacB : Real.log (N : ℝ) ^ 2 *
            (((N / U : ℕ) : ℝ) * ((N / U : ℕ) : ℝ) +
              2 * ((N / U : ℕ) : ℝ) * ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹) ≤
            (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) ^ 2 *
              ((4 + 8 * C * 61) * (N : ℝ) ^ ((73 : ℝ) / 60)) :=
          mul_le_mul (pow_le_pow_left₀ hlog0 hlog_le 2) hterm_inner hinner_nn (by positivity)
        calc ‖∑ t ∈ {t ∈ triples N | U < t.1 ∧ U < t.2.1}, vaughanTerm β t‖ ^ 2
          _ ≤ ((N / U : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 *
                (Real.log (N : ℝ) ^ 2 *
                  (((N / U : ℕ) : ℝ) * ((N / U : ℕ) : ℝ) +
                    2 * ((N / U : ℕ) : ℝ) *
                      ∑ h ∈ Finset.Icc 1 (N / U), (distInt ((h : ℝ) * β))⁻¹)) := hraw
          _ ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 5)) * (61 * (N : ℝ) ^ ((1 : ℝ) / 60)) ^ 3 *
                ((61 * (N : ℝ) ^ ((1 : ℝ) / 60)) ^ 2 *
                  ((4 + 8 * C * 61) * (N : ℝ) ^ ((73 : ℝ) / 60))) :=
              mul_le_mul hfacA hfacB (mul_nonneg (sq_nonneg _) hinner_nn) (by positivity)
          _ = 2 * (61 : ℝ) ^ 5 * (4 + 8 * C * 61) *
                ((N : ℝ) ^ ((3 : ℝ) / 5) * ((N : ℝ) ^ ((1 : ℝ) / 60)) ^ 3 *
                  ((N : ℝ) ^ ((1 : ℝ) / 60)) ^ 2 * (N : ℝ) ^ ((73 : ℝ) / 60)) := by ring
          _ = 2 * (61 : ℝ) ^ 5 * (4 + 8 * C * 61) * (N : ℝ) ^ ((19 : ℝ) / 10) := by
              have hp3 : ((N : ℝ) ^ ((1 : ℝ) / 60)) ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 60) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hNR0.le]; norm_num
              have hp2 : ((N : ℝ) ^ ((1 : ℝ) / 60)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 60) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hNR0.le]; norm_num
              rw [hp3, hp2, ← Real.rpow_add hNR0, ← Real.rpow_add hNR0, ← Real.rpow_add hNR0]
              norm_num
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((N : ℝ) ^ ((19 : ℝ) / 10)), ← Real.rpow_mul hNR0.le] at hsqrt
      convert hsqrt using 2
      norm_num
    -- Combine the four bounds
    rw [norm_div, Complex.norm_natCast, vaughan_four_sum_eq N U U β]
    have htri4 : ‖(∑ t ∈ {t ∈ triples N | t.2.1 ≤ U}, vaughanTerm β t) +
        (∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t) -
        (∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ U}, vaughanTerm β t) +
        (∑ t ∈ {t ∈ triples N | U < t.1 ∧ U < t.2.1}, vaughanTerm β t)‖ ≤
        K * (N : ℝ) ^ ((19 : ℝ) / 20) := by
      set A₁ := ∑ t ∈ {t ∈ triples N | t.2.1 ≤ U}, vaughanTerm β t
      set A₂ := ∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t
      set A₃ := ∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ U}, vaughanTerm β t
      set A₄ := ∑ t ∈ {t ∈ triples N | U < t.1 ∧ U < t.2.1}, vaughanTerm β t
      calc ‖A₁ + A₂ - A₃ + A₄‖
        _ ≤ ‖A₁ + A₂ - A₃‖ + ‖A₄‖ := norm_add_le _ _
        _ ≤ ‖A₁ + A₂‖ + ‖A₃‖ + ‖A₄‖ := by linarith [norm_sub_le (A₁ + A₂) A₃]
        _ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ + ‖A₄‖ := by linarith [norm_add_le A₁ A₂]
        _ ≤ 61 * (N : ℝ) ^ ((19 : ℝ) / 20) + C * 61 ^ 2 * (N : ℝ) ^ ((19 : ℝ) / 20) +
              C * 61 ^ 2 * (N : ℝ) ^ ((19 : ℝ) / 20) + K₄ * (N : ℝ) ^ ((19 : ℝ) / 20) := by
            linarith [hS1, hS2, hS3, hS4]
        _ = K * (N : ℝ) ^ ((19 : ℝ) / 20) := by dsimp [K]; ring
    calc ‖(∑ t ∈ {t ∈ triples N | t.2.1 ≤ U}, vaughanTerm β t) +
            (∑ t ∈ {t ∈ triples N | t.1 ≤ U}, vaughanTerm β t) -
            (∑ t ∈ {t ∈ triples N | t.1 ≤ U ∧ t.2.1 ≤ U}, vaughanTerm β t) +
            (∑ t ∈ {t ∈ triples N | U < t.1 ∧ U < t.2.1}, vaughanTerm β t)‖ / (N : ℝ)
      _ ≤ (K * (N : ℝ) ^ ((19 : ℝ) / 20)) / (N : ℝ) :=
          div_le_div_of_nonneg_right htri4 hNR0.le
      _ = K * ((N : ℝ) ^ ((19 : ℝ) / 20) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one, mul_div_assoc]
      _ = K * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
          rw [← Real.rpow_sub hNR0]; norm_num
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrpow : Tendsto (fun N : ℕ ↦ K * (N : ℝ) ^ (-(1 : ℝ) / 20)) atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
        tendsto_natCast_atTop_atTop).const_mul K |>.congr (fun N ↦ by simp [neg_div])
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
  filter_upwards [eventually_ge_atTop 32] with N hN
  exact hbound N hN

/-- Real-cutoff form: `(∑_{0 < n ≤ ⌊x⌋₊} Λ(n) e(n β)) / x → 0` as `x → ∞`. -/
theorem HasQuadraticDiophantine.tendsto_sum_vonMangoldt_eChar_div {β : ℝ}
    (hβ : HasQuadraticDiophantine β) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * eChar ((n : ℝ) * β)) / (x : ℂ))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnat : Tendsto
      (fun x : ℝ ↦ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * eChar ((n : ℝ) * β)) / (⌊x⌋₊ : ℂ)‖)
      atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hβ.tendsto_sum_vonMangoldt_eChar_div_nat).comp
      (tendsto_nat_floor_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnat
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc, norm_div, norm_div, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg (zero_le_one.trans hx)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hfl1)
    (Nat.floor_le (zero_le_one.trans hx))

end TLMC.P00000000134
