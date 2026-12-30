module

public import Main.SelbergUpper
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Upper Bound Sieve for Shifted Prime `m`-Tuples

Using `siftedSum_le_selberg_bound` from `Main.SelbergUpper`, we prove an explicit upper bound
for the number of integers `x ∈ [1, X]` such that `x + h_0, x + h_1, ..., x + h_{m-1}` are
simultaneously prime, for any strictly increasing tuple `h : Fin m → ℕ` (`m ≥ 1`).
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction BoundingSieve

namespace TLMC.P00000000149

/-! ### Part 0: Small algebraic helpers on `Finset` products -/

lemma prime_dvd_finset_prod_iff {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ i ∈ S, f i) ↔ ∃ i ∈ S, p ∣ f i := by
  refine Finset.induction_on S ?_ ?_
  · simp [hp.not_dvd_one]
  · intro a s ha ih
    rw [prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (hpa | ⟨i, his, hpi⟩)
      · exact ⟨a, mem_insert_self a s, hpa⟩
      · exact ⟨i, mem_insert_of_mem his, hpi⟩
    · rintro ⟨i, hi, hpi⟩
      rcases mem_insert.mp hi with rfl | his
      · exact Or.inl hpi
      · exact Or.inr ⟨i, his, hpi⟩

lemma nat_prod_le_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ S, f i ≤ g i) :
    (∏ i ∈ S, f i) ≤ ∏ i ∈ S, g i := by
  revert h
  refine Finset.induction_on S (by simp) fun a s ha ih h ↦ ?_
  rw [prod_insert ha, prod_insert ha]
  exact Nat.mul_le_mul (h a (mem_insert_self a s))
    (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma nat_prod_lt_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℕ) (hpos : ∀ i ∈ S, 0 < f i) (hlt : ∀ i ∈ S, f i < g i) :
    (∏ i ∈ S, f i) < ∏ i ∈ S, g i := by
  revert hS hpos hlt
  refine Finset.induction_on S (by simp) fun a s ha ih _ hpos hlt ↦ ?_
  rw [prod_insert ha, prod_insert ha]
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp [hlt a (mem_insert_self a ∅)]
  · have hfa : f a < g a := hlt a (mem_insert_self a s)
    have hps : (∏ i ∈ s, f i) < ∏ i ∈ s, g i :=
      ih hsne (fun i hi ↦ hpos i (mem_insert_of_mem hi))
        (fun i hi ↦ hlt i (mem_insert_of_mem hi))
    have hf_pos : 0 < ∏ i ∈ s, f i :=
      prod_pos fun i hi ↦ hpos i (mem_insert_of_mem hi)
    exact Nat.mul_lt_mul_of_lt_of_le' hfa hps.le hf_pos

lemma nat_prod_dvd_prod_of_subset {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι}
    (f : ι → ℕ) (h : S₁ ⊆ S₂) :
    (∏ i ∈ S₁, f i) ∣ ∏ i ∈ S₂, f i :=
  ⟨∏ i ∈ S₂ \ S₁, f i, by rw [mul_comm, Finset.prod_sdiff h]⟩

lemma real_one_le_prod (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ ∏ x ∈ S, f x := by
  revert hf
  refine Finset.induction_on S (by simp) fun a s ha ih hf ↦ ?_
  rw [prod_insert ha]
  have h1 : 1 ≤ f a := hf a (mem_insert_self a s)
  have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx ↦ hf x (mem_insert_of_mem hx)
  nlinarith

lemma real_prod_le_prod (S : Finset ℕ) (f g : ℕ → ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    (∏ x ∈ S, f x) ≤ ∏ x ∈ S, g x := by
  revert hf0 hfg
  refine Finset.induction_on S (by simp) fun a s ha ih hf0 hfg ↦ ?_
  rw [prod_insert ha, prod_insert ha]
  have hfa0 : 0 ≤ f a := hf0 a (mem_insert_self a s)
  have hfga : f a ≤ g a := hfg a (mem_insert_self a s)
  have hps0 : 0 ≤ ∏ x ∈ s, f x := prod_nonneg fun x hx ↦ hf0 x (mem_insert_of_mem hx)
  have hps : (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x :=
    ih (fun x hx ↦ hf0 x (mem_insert_of_mem hx)) (fun x hx ↦ hfg x (mem_insert_of_mem hx))
  exact mul_le_mul hfga hps hps0 (hfa0.trans hfga)

lemma real_prod_le_of_subset_of_one_le {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) (f : ℕ → ℝ)
    (hf : ∀ x ∈ S₂, 1 ≤ f x) :
    (∏ x ∈ S₁, f x) ≤ ∏ x ∈ S₂, f x := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ x ∈ S₂ \ S₁, f x :=
    real_one_le_prod (S₂ \ S₁) f fun x hx ↦ hf x (mem_sdiff.mp hx).1
  have h2 : 0 ≤ ∏ x ∈ S₁, f x :=
    Finset.prod_nonneg fun x hx ↦ zero_le_one.trans (hf x (h hx))
  nlinarith

lemma pow_sum_eq_sum_piFinset (m : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ S, g k) ^ m =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ S), ∏ i : Fin m, g (f i) := by
  have h1 : (∑ k ∈ S, g k) ^ m = ∏ _i : Fin m, ∑ k ∈ S, g k := by
    simp
  rw [h1, Finset.prod_univ_sum]

/-! ### Part 1: Harmonic sum, smooth-rough splitting, and Euler product bounds -/

/-- Elementary integral comparison: `log (W + 1) ≤ ∑_{a=1}^W 1 / a` for all `W : ℕ`. -/
lemma log_add_one_le_harmonic (W : ℕ) :
    Real.log ((W : ℝ) + 1) ≤ ∑ a ∈ Icc 1 W, (1 : ℝ) / (a : ℝ) := by
  induction W with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : (k + 1) ∉ Icc 1 k := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤
        (((k : ℝ) + 2) / ((k : ℝ) + 1)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    rw [Real.log_div hk2.ne' hk1.ne'] at hlog
    have hdiff : (((k : ℝ) + 2) / ((k : ℝ) + 1)) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    rw [hdiff] at hlog
    push_cast
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    linarith

/-- Finite geometric series bound: for `0 ≤ r < 1`, `∑_{e=0}^W r^e ≤ (1 - r)⁻¹`. -/
lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (W : ℕ) :
    (∑ e ∈ range (W + 1), r ^ e) ≤ (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ e ∈ range (W + 1), r ^ e) * (1 - r) = 1 - r ^ (W + 1) := by
    have := geom_sum_mul r (W + 1)
    linarith
  have hle1 : (∑ e ∈ range (W + 1), r ^ e) * (1 - r) ≤ 1 := by
    rw [hmul]; linarith [pow_nonneg hr0 (W + 1)]
  nlinarith [inv_pos.mpr h1, mul_inv_cancel₀ h1.ne']

/-- For any finite set `B` of primes and any `W : ℕ`,
`∑_{1 ≤ u ≤ W, u.primeFactors ⊆ B} 1 / u ≤ ∏_{q ∈ B} (1 - 1 / q)⁻¹`. -/
lemma sum_inv_smooth_le_euler_prod (W : ℕ) (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime) :
    (∑ u ∈ (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ B), (1 : ℝ) / (u : ℝ)) ≤
      ∏ q ∈ B, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
  classical
  revert hB
  refine Finset.induction_on B ?_ ?_
  · intro _
    rw [prod_empty]
    have hsub : (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ (∅ : Finset ℕ)) ⊆ {1} := by
      intro u hu
      rw [mem_filter, mem_Icc, subset_empty] at hu
      rw [mem_singleton]
      by_contra hu1
      have hu0 : u ≠ 0 := by omega
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hu1
      have hmem : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq1, hq2, hu0⟩
      rw [hu.2] at hmem
      exact notMem_empty q hmem
    calc (∑ u ∈ (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ (∅ : Finset ℕ)), (1 : ℝ) / (u : ℝ))
        ≤ ∑ u ∈ ({1} : Finset ℕ), (1 : ℝ) / (u : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = 1 := by simp
  · intro q₀ B' hqnot ih hB
    have hq₀ : q₀.Prime := hB q₀ (mem_insert_self q₀ B')
    have hB' : ∀ q ∈ B', q.Prime := fun q hq ↦ hB q (mem_insert_of_mem hq)
    rw [prod_insert hqnot]
    let U := (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ insert q₀ B')
    let U' := (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ B')
    let φ : ℕ → ℕ × ℕ := fun u ↦ (u.factorization q₀, u / q₀ ^ (u.factorization q₀))
    have hφ_mem : ∀ u ∈ U, φ u ∈ range (W + 1) ×ˢ U' := by
      intro u hu
      rw [mem_filter, mem_Icc] at hu
      have hu0 : u ≠ 0 := by omega
      set e := u.factorization q₀
      have hdvd : q₀ ^ e ∣ u := Nat.ordProj_dvd u q₀
      have hpe_le : q₀ ^ e ≤ u := Nat.le_of_dvd (by omega) hdvd
      have he_lt : e < q₀ ^ e := Nat.lt_pow_self hq₀.one_lt
      have heW : e < W + 1 := by omega
      set u' := u / q₀ ^ e
      have hmul : q₀ ^ e * u' = u := Nat.mul_div_cancel' hdvd
      have hu'0 : u' ≠ 0 := fun h ↦ by simp [h] at hmul; omega
      have hu'1 : 1 ≤ u' := Nat.one_le_iff_ne_zero.mpr hu'0
      have hu'W : u' ≤ W := (Nat.div_le_self u (q₀ ^ e)).trans hu.1.2
      have hnot_dvd : ¬ q₀ ∣ u' := Nat.not_dvd_ordCompl hq₀ hu0
      have hu'_pf : u'.primeFactors ⊆ B' := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have hq_u : q ∈ u.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans ⟨q₀ ^ e, by rw [← hmul, mul_comm]⟩, hu0⟩
        rcases mem_insert.mp (hu.2 hq_u) with rfl | hqB'
        · exact (hnot_dvd hq.2.1).elim
        · exact hqB'
      exact mem_product.mpr ⟨mem_range.mpr heW, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu'1, hu'W⟩, hu'_pf⟩⟩
    have hφ_inj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, φ u₁ = φ u₂ → u₁ = u₂ := by
      intro u₁ _ u₂ _ heq
      have hd₁ : q₀ ^ (u₁.factorization q₀) ∣ u₁ := Nat.ordProj_dvd u₁ q₀
      have hd₂ : q₀ ^ (u₂.factorization q₀) ∣ u₂ := Nat.ordProj_dvd u₂ q₀
      calc u₁ = q₀ ^ (φ u₁).1 * (φ u₁).2 := (Nat.mul_div_cancel' hd₁).symm
        _ = q₀ ^ (φ u₂).1 * (φ u₂).2 := by rw [heq]
        _ = u₂ := Nat.mul_div_cancel' hd₂
    let term : ℕ × ℕ → ℝ := fun z ↦ ((1 : ℝ) / (q₀ : ℝ)) ^ z.1 * ((1 : ℝ) / (z.2 : ℝ))
    have hφ_val : ∀ u ∈ U, (1 : ℝ) / (u : ℝ) = term (φ u) := by
      intro u _
      have hd : q₀ ^ (u.factorization q₀) ∣ u := Nat.ordProj_dvd u q₀
      have hmul : q₀ ^ (u.factorization q₀) * (u / q₀ ^ (u.factorization q₀)) = u :=
        Nat.mul_div_cancel' hd
      dsimp [term, φ]
      conv_lhs => rw [← hmul]
      push_cast
      rw [one_div_pow, _root_.div_mul_div_comm, one_mul]
    calc (∑ u ∈ U, (1 : ℝ) / (u : ℝ))
        = ∑ u ∈ U, term (φ u) := sum_congr rfl hφ_val
      _ = ∑ z ∈ U.image φ, term z := (sum_image hφ_inj).symm
      _ ≤ ∑ z ∈ range (W + 1) ×ˢ U', term z := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ ↦ by dsimp [term]; positivity)
          intro z hz
          rcases mem_image.mp hz with ⟨u, hu, rfl⟩
          exact hφ_mem u hu
      _ = (∑ e ∈ range (W + 1), ((1 : ℝ) / (q₀ : ℝ)) ^ e) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
          rw [sum_product]
          dsimp [term]
          simp_rw [← mul_sum]
          rw [← sum_mul]
      _ ≤ (1 - (1 : ℝ) / (q₀ : ℝ))⁻¹ * ∏ q ∈ B', (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
          have hp2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀.two_le
          have hr0 : 0 ≤ (1 : ℝ) / (q₀ : ℝ) := by positivity
          have hr1 : (1 : ℝ) / (q₀ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hnn : 0 ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := sum_nonneg fun _ _ ↦ by positivity
          have hinv_nn : 0 ≤ (1 - (1 : ℝ) / (q₀ : ℝ))⁻¹ := by
            have : 0 < 1 - (1 : ℝ) / (q₀ : ℝ) := sub_pos.mpr hr1
            positivity
          exact mul_le_mul (geom_sum_le_inv_one_sub hr0 hr1 W) (ih hB') hnn hinv_nn

/-- Smooth-rough splitting of the harmonic sum `∑_{a=1}^W 1 / a`. -/
lemma harmonic_le_smooth_mul_rough (W : ℕ) (B Q : Finset ℕ)
    (hcover : Nat.primesLE W ⊆ B ∪ Q) (hdisj : Disjoint B Q) :
    (∑ a ∈ Icc 1 W, (1 : ℝ) / (a : ℝ)) ≤
      (∑ u ∈ (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ B), (1 : ℝ) / (u : ℝ)) *
      (∑ v ∈ (Icc 1 W).filter (fun v ↦ v.primeFactors ⊆ Q), (1 : ℝ) / (v : ℝ)) := by
  classical
  let U := (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ B)
  let V := (Icc 1 W).filter (fun v ↦ v.primeFactors ⊆ Q)
  let uPart : ℕ → ℕ := fun a ↦ ∏ q ∈ a.primeFactors ∩ B, q ^ (a.factorization q)
  let vPart : ℕ → ℕ := fun a ↦ ∏ q ∈ a.primeFactors ∩ Q, q ^ (a.factorization q)
  let pairFn : ℕ → ℕ × ℕ := fun a ↦ (uPart a, vPart a)
  have hmul_eq : ∀ a ∈ Icc 1 W, uPart a * vPart a = a := by
    intro a ha
    rw [mem_Icc] at ha
    have ha0 : a ≠ 0 := by omega
    have hdisj_a : Disjoint (a.primeFactors ∩ B) (a.primeFactors ∩ Q) :=
      hdisj.mono inter_subset_right inter_subset_right
    have hunion_a : (a.primeFactors ∩ B) ∪ (a.primeFactors ∩ Q) = a.primeFactors := by
      ext q
      simp only [mem_union, mem_inter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hq ↦ ?_⟩
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqle : q ≤ W := (Nat.le_of_mem_primeFactors hq).trans ha.2
      rcases mem_union.mp (hcover (Nat.mem_primesLE.mpr ⟨hqle, hqp⟩)) with hqB | hqQ
      · exact Or.inl ⟨hq, hqB⟩
      · exact Or.inr ⟨hq, hqQ⟩
    dsimp [uPart, vPart]
    rw [← prod_union hdisj_a, hunion_a]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ha0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
  have hpsi_mem : ∀ a ∈ Icc 1 W, pairFn a ∈ U ×ˢ V := by
    intro a ha
    have heq := hmul_eq a ha
    rw [mem_Icc] at ha
    have hu0 : uPart a ≠ 0 := fun h ↦ by simp [h] at heq; omega
    have hv0 : vPart a ≠ 0 := fun h ↦ by simp [h] at heq; omega
    have hu1 : 1 ≤ uPart a := Nat.one_le_iff_ne_zero.mpr hu0
    have hv1 : 1 ≤ vPart a := Nat.one_le_iff_ne_zero.mpr hv0
    have huW : uPart a ≤ W := (Nat.le_mul_of_pos_right _ (by omega)).trans (heq.le.trans ha.2)
    have hvW : vPart a ≤ W := (Nat.le_mul_of_pos_left _ (by omega)).trans (heq.le.trans ha.2)
    have hupf : (uPart a).primeFactors ⊆ B := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨q, hq, hpq⟩ := (prime_dvd_finset_prod_iff _ _ hp.1).mp hp.2.1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hqp).mp (hp.1.dvd_of_dvd_pow hpq)
      exact hp_eq_q ▸ (mem_inter.mp hq).2
    have hvpf : (vPart a).primeFactors ⊆ Q := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨q, hq, hpq⟩ := (prime_dvd_finset_prod_iff _ _ hp.1).mp hp.2.1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hqp).mp (hp.1.dvd_of_dvd_pow hpq)
      exact hp_eq_q ▸ (mem_inter.mp hq).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, huW⟩, hupf⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hv1, hvW⟩, hvpf⟩⟩
  have hpsi_inj : ∀ a₁ ∈ Icc 1 W, ∀ a₂ ∈ Icc 1 W, pairFn a₁ = pairFn a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 : uPart a₁ = uPart a₂ := congrArg Prod.fst heq
    have h2 : vPart a₁ = vPart a₂ := congrArg Prod.snd heq
    rw [← hmul_eq a₁ ha₁, ← hmul_eq a₂ ha₂, h1, h2]
  let term : ℕ × ℕ → ℝ := fun z ↦ ((1 : ℝ) / (z.1 : ℝ)) * ((1 : ℝ) / (z.2 : ℝ))
  calc (∑ a ∈ Icc 1 W, (1 : ℝ) / (a : ℝ))
      = ∑ a ∈ Icc 1 W, term (pairFn a) := by
        refine sum_congr rfl fun a ha ↦ ?_
        dsimp [term, pairFn]
        conv_lhs => rw [← hmul_eq a ha]
        push_cast
        rw [_root_.div_mul_div_comm, one_mul]
    _ = ∑ z ∈ (Icc 1 W).image pairFn, term z := (sum_image hpsi_inj).symm
    _ ≤ ∑ z ∈ U ×ˢ V, term z := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ ↦ by dsimp [term]; positivity)
        intro z hz
        rcases mem_image.mp hz with ⟨a, ha, rfl⟩
        exact hpsi_mem a ha
    _ = (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V, (1 : ℝ) / (v : ℝ)) := by
        rw [sum_product]
        dsimp [term]
        simp_rw [← mul_sum]
        rw [← sum_mul]

/-- Telescoping upper bound on small primes: for any `Z ≥ 1`,
`∏_{q ∈ primesLE Z} (1 - 1 / q)⁻¹ ≤ Z`. -/
lemma prod_primesLE_inv_one_sub_le (Z : ℕ) (hZ : 1 ≤ Z) :
    (∏ q ∈ Nat.primesLE Z, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ (Z : ℝ) := by
  induction Z with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [Nat.primesLE_succ]
      split_ifs with hkp
      · rw [prod_insert (Nat.notMem_primesLE k)]
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hterm : (1 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ = ((k : ℝ) + 1) / (k : ℝ) := by
          push_cast
          have hsub : (1 : ℝ) - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
            field_simp; ring
          rw [hsub, inv_div]
        rw [hterm]
        calc (((k : ℝ) + 1) / (k : ℝ)) * ∏ q ∈ Nat.primesLE k, (1 - (1 : ℝ) / (q : ℝ))⁻¹
            ≤ (((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ) := by
              have : 0 ≤ ((k : ℝ) + 1) / (k : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left (ih hk1) this
          _ = ((k + 1 : ℕ) : ℝ) := by push_cast; exact div_mul_cancel₀ _ hk_ne
      · exact (ih hk1).trans (by push_cast; linarith)

/-- Bernoulli bound for large primes dividing `Δ`. -/
lemma prod_large_divisors_inv_one_sub_le (T₂ : Finset ℕ)
    (hT₂ : ∀ q ∈ T₂, 2 * T₂.card + 2 ≤ q) :
    (∏ q ∈ T₂, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ 2 := by
  have hinv_eq : ∀ S : Finset ℕ,
      (∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹) = (∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ)))⁻¹ := by
    intro S
    refine Finset.induction_on S (by simp) fun a s ha ih ↦ ?_
    rw [prod_insert ha, prod_insert ha, ih, mul_inv]
  rw [hinv_eq T₂]
  set Z : ℝ := ((2 * T₂.card + 2 : ℕ) : ℝ)
  have hZ_pos : 2 ≤ Z := by
    dsimp [Z]; push_cast; linarith
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ q ∈ T₂, (1 - (1 : ℝ) / (q : ℝ)) := by
    calc (1 / 2 : ℝ)
        ≤ 1 - (T₂.card : ℝ) * (1 / Z) := by
          have hcard : 2 * (T₂.card : ℝ) ≤ Z := by dsimp [Z]; push_cast; linarith
          rw [mul_one_div, le_sub_comm, div_le_iff₀ (by linarith)]
          linarith
      _ ≤ (1 - 1 / Z) ^ T₂.card := by
          have h1 : (-2 : ℝ) ≤ -(1 / Z) := by
            have : 1 / Z ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
            linarith
          simpa [sub_eq_add_neg, mul_comm] using one_add_mul_le_pow h1 T₂.card
      _ = ∏ _q ∈ T₂, (1 - 1 / Z) := by simp
      _ ≤ ∏ q ∈ T₂, (1 - (1 : ℝ) / (q : ℝ)) := by
          refine real_prod_le_prod T₂ _ _ (fun _ _ ↦ ?_) (fun q hq ↦ ?_)
          · have : 1 / Z ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
            linarith
          · have hZq : Z ≤ (q : ℝ) := Nat.cast_le.mpr (hT₂ q hq)
            have hZ0 : 0 < Z := by linarith
            exact sub_le_sub_left (one_div_le_one_div_of_le hZ0 hZq) 1
  have hpos : 0 < ∏ q ∈ T₂, (1 - (1 : ℝ) / (q : ℝ)) := lt_of_lt_of_le (by norm_num) hprod_ge
  calc (∏ q ∈ T₂, (1 - (1 : ℝ) / (q : ℝ)))⁻¹
      ≤ ((1 / 2 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hprod_ge
    _ = 2 := by norm_num

/-! ### Part 2: Lower bound on the Selberg `m`-tuple denominator `J` -/

lemma sum_tuples_exact_support_le (W m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ)
    (hS_prime : ∀ q ∈ S, q.Prime) (hS_gt : ∀ q ∈ S, m < q) :
    (∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ Icc 1 W).filter
        (fun f ↦ (∀ i, (f i).primeFactors ⊆ S) ∧ (∀ q ∈ S, ∃ i, q ∣ f i)),
      ∏ i : Fin m, (1 : ℝ) / (f i : ℝ)) ≤
      ∏ q ∈ S, (m : ℝ) / ((q : ℝ) - (m : ℝ)) := by
  classical
  revert hS_prime hS_gt
  refine Finset.induction_on S ?_ ?_
  · intro _ _
    rw [prod_empty]
    let f₀ : Fin m → ℕ := fun _ ↦ 1
    have hsub : (Fintype.piFinset fun _ : Fin m ↦ Icc 1 W).filter
        (fun f ↦ (∀ i, (f i).primeFactors ⊆ (∅ : Finset ℕ)) ∧
          (∀ q ∈ (∅ : Finset ℕ), ∃ i, q ∣ f i)) ⊆ {f₀} := by
      intro f hf
      rw [mem_filter, Fintype.mem_piFinset] at hf
      rw [mem_singleton]
      ext i
      have hfi := mem_Icc.mp (hf.1 i)
      have hpf := subset_empty.mp (hf.2.1 i)
      by_contra hne
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hne
      have hmem : q ∈ (f i).primeFactors := Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩
      rw [hpf] at hmem
      exact notMem_empty q hmem
    calc _ ≤ ∑ f ∈ ({f₀} : Finset (Fin m → ℕ)), ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ by positivity)
      _ = 1 := by simp [f₀]
  · intro p₀ S' hpnot ih hS_prime hS_gt
    have hp₀ : p₀.Prime := hS_prime p₀ (mem_insert_self p₀ S')
    have hpm : m < p₀ := hS_gt p₀ (mem_insert_self p₀ S')
    have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq ↦ hS_prime q (mem_insert_of_mem hq)
    have hS'_gt : ∀ q ∈ S', m < q := fun q hq ↦ hS_gt q (mem_insert_of_mem hq)
    rw [prod_insert hpnot]
    let T_S := (Fintype.piFinset fun _ : Fin m ↦ Icc 1 W).filter
      (fun f ↦ (∀ i, (f i).primeFactors ⊆ insert p₀ S') ∧ (∀ q ∈ insert p₀ S', ∃ i, q ∣ f i))
    let T_S' := (Fintype.piFinset fun _ : Fin m ↦ Icc 1 W).filter
      (fun f ↦ (∀ i, (f i).primeFactors ⊆ S') ∧ (∀ q ∈ S', ∃ i, q ∣ f i))
    let E_pos := (Fintype.piFinset fun _ : Fin m ↦ range (W + 1)).filter (fun e ↦ ∃ i, e i ≠ 0)
    let Ψ : (Fin m → ℕ) → (Fin m → ℕ) × (Fin m → ℕ) := fun f ↦
      (fun i ↦ (f i).factorization p₀, fun i ↦ f i / p₀ ^ ((f i).factorization p₀))
    have hΨ_mem : ∀ f ∈ T_S, Ψ f ∈ E_pos ×ˢ T_S' := by
      intro f hf
      rw [mem_filter, Fintype.mem_piFinset] at hf
      have hf1 : ∀ i, 1 ≤ f i ∧ f i ≤ W := fun i ↦ mem_Icc.mp (hf.1 i)
      have hf0 : ∀ i, f i ≠ 0 := fun i ↦ by have := (hf1 i).1; omega
      refine mem_product.mpr ⟨?_, ?_⟩
      · rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hd : p₀ ^ ((f i).factorization p₀) ∣ f i := Nat.ordProj_dvd (f i) p₀
          have hfi_pos : 0 < f i := (hf1 i).1
          have hle : p₀ ^ ((f i).factorization p₀) ≤ W :=
            (Nat.le_of_dvd hfi_pos hd).trans (hf1 i).2
          have hlt : (f i).factorization p₀ < p₀ ^ ((f i).factorization p₀) :=
            Nat.lt_pow_self hp₀.one_lt
          exact mem_range.mpr (lt_of_lt_of_le hlt (hle.trans (Nat.le_succ W)))
        · obtain ⟨i, hi⟩ := hf.2.2 p₀ (mem_insert_self p₀ S')
          refine ⟨i, ?_⟩
          have hge1 : 1 ≤ (f i).factorization p₀ :=
            (Nat.Prime.dvd_iff_one_le_factorization hp₀ (hf0 i)).mp hi
          exact Nat.one_le_iff_ne_zero.mp hge1
      · rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun q hq ↦ ?_⟩
        · have hd : p₀ ^ ((f i).factorization p₀) ∣ f i := Nat.ordProj_dvd (f i) p₀
          have hmul : p₀ ^ ((f i).factorization p₀) * (f i / p₀ ^ ((f i).factorization p₀)) = f i :=
            Nat.mul_div_cancel' hd
          have hne0 : f i / p₀ ^ ((f i).factorization p₀) ≠ 0 := fun h ↦ by
            simp [h] at hmul; exact hf0 i hmul.symm
          exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0,
            (Nat.div_le_self _ _).trans (hf1 i).2⟩
        · intro q hq
          rw [Nat.mem_primeFactors] at hq
          have hd : p₀ ^ ((f i).factorization p₀) ∣ f i := Nat.ordProj_dvd (f i) p₀
          have hmul : p₀ ^ ((f i).factorization p₀) * (f i / p₀ ^ ((f i).factorization p₀)) = f i :=
            Nat.mul_div_cancel' hd
          have hnot : ¬ p₀ ∣ (f i / p₀ ^ ((f i).factorization p₀)) :=
            Nat.not_dvd_ordCompl hp₀ (hf0 i)
          have hq_fi : q ∈ (f i).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans ⟨_, by rw [← hmul, mul_comm]⟩, hf0 i⟩
          rcases mem_insert.mp (hf.2.1 i hq_fi) with rfl | hqS'
          · exact (hnot hq.2.1).elim
          · exact hqS'
        · obtain ⟨i, hi⟩ := hf.2.2 q (mem_insert_of_mem hq)
          refine ⟨i, ?_⟩
          have hd : p₀ ^ ((f i).factorization p₀) ∣ f i := Nat.ordProj_dvd (f i) p₀
          have hmul : p₀ ^ ((f i).factorization p₀) * (f i / p₀ ^ ((f i).factorization p₀)) = f i :=
            Nat.mul_div_cancel' hd
          have hqp : q ≠ p₀ := fun h ↦ hpnot (h ▸ hq)
          have hcop : q.Coprime (p₀ ^ ((f i).factorization p₀)) :=
            ((Nat.coprime_primes (hS'_prime q hq) hp₀).mpr hqp).pow_right _
          exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hi)
    have hΨ_inj : ∀ f₁ ∈ T_S, ∀ f₂ ∈ T_S, Ψ f₁ = Ψ f₂ → f₁ = f₂ := by
      intro f₁ _ f₂ _ heq
      ext i
      calc f₁ i = p₀ ^ ((Ψ f₁).1 i) * ((Ψ f₁).2 i) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd (f₁ i) p₀)).symm
        _ = p₀ ^ ((Ψ f₂).1 i) * ((Ψ f₂).2 i) := by rw [heq]
        _ = f₂ i := Nat.mul_div_cancel' (Nat.ordProj_dvd (f₂ i) p₀)
    let term : ((Fin m → ℕ) × (Fin m → ℕ)) → ℝ := fun z ↦
      (∏ i : Fin m, ((1 : ℝ) / (p₀ : ℝ)) ^ (z.1 i)) *
      (∏ i : Fin m, (1 : ℝ) / (z.2 i : ℝ))
    have hΨ_val : ∀ f ∈ T_S, (∏ i : Fin m, (1 : ℝ) / (f i : ℝ)) = term (Ψ f) := by
      intro f _
      dsimp [term]
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      have hmul : p₀ ^ ((f i).factorization p₀) * (f i / p₀ ^ ((f i).factorization p₀)) = f i :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd (f i) p₀)
      dsimp [Ψ]
      conv_lhs => rw [← hmul]
      push_cast
      rw [one_div_pow, _root_.div_mul_div_comm, one_mul]
    have hE_bound : (∑ e ∈ E_pos, ∏ i : Fin m, ((1 : ℝ) / (p₀ : ℝ)) ^ (e i)) ≤
        (m : ℝ) / ((p₀ : ℝ) - (m : ℝ)) := by
      let E_all := Fintype.piFinset fun _ : Fin m ↦ range (W + 1)
      let e₀ : Fin m → ℕ := fun _ ↦ 0
      have he₀_mem : e₀ ∈ E_all := by
        rw [Fintype.mem_piFinset]; intro _; exact mem_range.mpr (Nat.zero_lt_succ W)
      have hE_eq : E_pos = E_all.erase e₀ := by
        ext e
        simp only [E_pos, E_all, mem_filter, mem_erase, ne_eq]
        refine ⟨fun ⟨h1, i, hi⟩ ↦ ⟨fun h ↦ hi (congrFun h i), h1⟩,
          fun ⟨hne, h1⟩ ↦ ⟨h1, Function.ne_iff.mp hne⟩⟩
      rw [hE_eq, sum_erase_eq_sub he₀_mem]
      have he₀_val : (∏ i : Fin m, ((1 : ℝ) / (p₀ : ℝ)) ^ (e₀ i)) = 1 := by simp [e₀]
      have hE_all_val : (∑ e ∈ E_all, ∏ i : Fin m, ((1 : ℝ) / (p₀ : ℝ)) ^ (e i)) =
          (∑ k ∈ range (W + 1), ((1 : ℝ) / (p₀ : ℝ)) ^ k) ^ m :=
        (pow_sum_eq_sum_piFinset m (range (W + 1)) (fun k ↦ ((1 : ℝ) / (p₀ : ℝ)) ^ k)).symm
      rw [he₀_val, hE_all_val]
      have hp_gt_m : (m : ℝ) < (p₀ : ℝ) := by exact_mod_cast hpm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hp_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
      have hr0 : 0 ≤ (1 : ℝ) / (p₀ : ℝ) := by positivity
      have hr1 : (1 : ℝ) / (p₀ : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
      have hgeom : (∑ k ∈ range (W + 1), ((1 : ℝ) / (p₀ : ℝ)) ^ k) ≤ (1 - 1 / (p₀ : ℝ))⁻¹ :=
        geom_sum_le_inv_one_sub hr0 hr1 W
      have hsum_nonneg : 0 ≤ ∑ k ∈ range (W + 1), ((1 : ℝ) / (p₀ : ℝ)) ^ k :=
        sum_nonneg fun _ _ ↦ by positivity
      have hbern : 1 - (m : ℝ) / (p₀ : ℝ) ≤ (1 - 1 / (p₀ : ℝ)) ^ m := by
        have h1 : (-2 : ℝ) ≤ -(1 / (p₀ : ℝ)) := by linarith
        simpa [sub_eq_add_neg, mul_comm, div_eq_mul_inv] using one_add_mul_le_pow h1 m
      have hsub_pos : 0 < 1 - (m : ℝ) / (p₀ : ℝ) := by
        rw [sub_pos, div_lt_one hp_pos]; exact hp_gt_m
      have hpow_le : (∑ k ∈ range (W + 1), ((1 : ℝ) / (p₀ : ℝ)) ^ k) ^ m ≤
          (1 - (m : ℝ) / (p₀ : ℝ))⁻¹ := by
        calc (∑ k ∈ range (W + 1), ((1 : ℝ) / (p₀ : ℝ)) ^ k) ^ m
            ≤ ((1 - 1 / (p₀ : ℝ))⁻¹) ^ m := pow_le_pow_left₀ hsum_nonneg hgeom m
          _ = ((1 - 1 / (p₀ : ℝ)) ^ m)⁻¹ := inv_pow _ _
          _ ≤ (1 - (m : ℝ) / (p₀ : ℝ))⁻¹ := inv_anti₀ hsub_pos hbern
      have hident : (1 - (m : ℝ) / (p₀ : ℝ))⁻¹ - 1 = (m : ℝ) / ((p₀ : ℝ) - (m : ℝ)) := by
        have hpm_ne : (p₀ : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr hp_gt_m.ne'
        field_simp; ring
      linarith
    calc (∑ f ∈ T_S, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ))
        = ∑ f ∈ T_S, term (Ψ f) := sum_congr rfl hΨ_val
      _ = ∑ z ∈ T_S.image Ψ, term z := (sum_image hΨ_inj).symm
      _ ≤ ∑ z ∈ E_pos ×ˢ T_S', term z := by
          refine sum_le_sum_of_subset_of_nonneg ?_
            (fun z _ _ ↦ by
              dsimp [term]
              exact mul_nonneg (prod_nonneg fun _ _ ↦ by positivity)
                (prod_nonneg fun _ _ ↦ by positivity))
          intro z hz
          rcases mem_image.mp hz with ⟨f, hf, rfl⟩
          exact hΨ_mem f hf
      _ = (∑ e ∈ E_pos, ∏ i : Fin m, ((1 : ℝ) / (p₀ : ℝ)) ^ (e i)) *
          (∑ f' ∈ T_S', ∏ i : Fin m, (1 : ℝ) / (f' i : ℝ)) := by
          rw [sum_product]
          dsimp [term]
          simp_rw [← mul_sum]
          rw [← sum_mul]
      _ ≤ ((m : ℝ) / ((p₀ : ℝ) - (m : ℝ))) * ∏ q ∈ S', (m : ℝ) / ((q : ℝ) - (m : ℝ)) := by
          have hp_gt_m : (m : ℝ) < (p₀ : ℝ) := by exact_mod_cast hpm
          have h1 : 0 ≤ (m : ℝ) / ((p₀ : ℝ) - (m : ℝ)) :=
            div_nonneg (by positivity) (sub_nonneg.mpr hp_gt_m.le)
          have h2 : 0 ≤ ∑ f' ∈ T_S', ∏ i : Fin m, (1 : ℝ) / (f' i : ℝ) :=
            sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity
          exact mul_le_mul hE_bound (ih hS'_prime hS'_gt) h2 h1

/-! ### Part 3: CRT residue count & `BoundingSieve` instantiation for shifted `m`-tuples -/

def tupleNu (m : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else ((m : ℝ) ^ d.primeFactors.card) / (d : ℝ)
  map_zero' := rfl

lemma tupleNu_apply {m d : ℕ} (hd : d ≠ 0) :
    tupleNu m d = ((m : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  simp [tupleNu, hd]

lemma tupleNu_isMultiplicative (m : ℕ) : (tupleNu m).IsMultiplicative := by
  refine ⟨by simp [tupleNu], ?_⟩
  intro a b hab
  by_cases ha : a = 0
  · simp [tupleNu, ha]
  by_cases hb : b = 0
  · simp [tupleNu, hb]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  rw [tupleNu_apply hab0, tupleNu_apply ha, tupleNu_apply hb]
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := hab.primeFactors_mul
  have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
  rw [hpf, card_union_of_disjoint hdisj, pow_add]
  push_cast
  rw [_root_.div_mul_div_comm]

lemma card_residues_mod_prime {m : ℕ} (h : Fin m → ℕ) {q : ℕ} (hq : q.Prime)
    (hndvd : ∀ i j : Fin m, i < j → ¬ q ∣ (h j - h i)) :
    ((range q).filter (fun r ↦ q ∣ ∏ i : Fin m, (r + h i))).card = m := by
  classical
  let res : Fin m → ℕ := fun i ↦ (q - (h i % q)) % q
  have hq_pos : 0 < q := hq.pos
  have hres_lt : ∀ i, res i < q := fun i ↦ Nat.mod_lt _ hq_pos
  have hres_dvd : ∀ i, q ∣ (res i + h i) := by
    intro i
    dsimp [res]
    have hmod : h i % q < q := Nat.mod_lt _ hq_pos
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod]
    have hsum : q - h i % q + h i % q = q := Nat.sub_add_cancel hmod.le
    rw [hsum, Nat.mod_self]
  have hset : (range q).filter (fun r ↦ q ∣ ∏ i : Fin m, (r + h i)) = univ.image res := by
    ext r
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · intro ⟨hr, hdvd⟩
      obtain ⟨i, _, hi⟩ := (prime_dvd_finset_prod_iff _ _ hq).mp hdvd
      refine ⟨i, ?_⟩
      have h1 : (res i + h i) % q = 0 := Nat.mod_eq_zero_of_dvd (hres_dvd i)
      have h2 : (r + h i) % q = 0 := Nat.mod_eq_zero_of_dvd hi
      have hcong : res i ≡ r [MOD q] :=
        Nat.ModEq.add_right_cancel' (h i) (by rw [Nat.ModEq, h1, h2])
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hres_lt i), Nat.mod_eq_of_lt hr] at hcong
      exact hcong
    · rintro ⟨i, rfl⟩
      exact ⟨hres_lt i, dvd_trans (hres_dvd i) (dvd_prod_of_mem _ (mem_univ i))⟩
  have hinj : Function.Injective res := by
    intro i j hij
    by_contra hne
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
    have haux : ∀ a b : Fin m, a < b → res a = res b → False := by
      intro a b hab heq_ab
      have hd1 := hres_dvd a
      have hd2 := hres_dvd b
      rw [heq_ab] at hd1
      by_cases hle : h a ≤ h b
      · have hsub : (res b + h b) - (res b + h a) = h b - h a := by omega
        have hd_sub : q ∣ ((res b + h b) - (res b + h a)) := Nat.dvd_sub hd2 hd1
        rw [hsub] at hd_sub
        exact hndvd a b hab hd_sub
      · have hzero : h b - h a = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        exact hndvd a b hab (hzero ▸ dvd_zero q)
    rcases hlt_or with hlt | hgt
    · exact haux i j hlt hij
    · exact haux j i hgt hij.symm
  rw [hset, Finset.card_image_of_injective univ hinj]
  simp

lemma card_residues_mod_squarefree {m : ℕ} (h : Fin m → ℕ) {d : ℕ} (hd : Squarefree d)
    (hprimes : ∀ q ∈ d.primeFactors,
      ((range q).filter (fun r ↦ q ∣ ∏ i : Fin m, (r + h i))).card = m) :
    ((range d).filter (fun r ↦ d ∣ ∏ i : Fin m, (r + h i))).card = m ^ d.primeFactors.card := by
  classical
  revert hd hprimes
  refine Nat.strongRecOn d fun d ih hd hprimes ↦ ?_
  have hd0 : d ≠ 0 := hd.ne_zero
  by_cases hd1 : d = 1
  · subst hd1; simp
  · obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hd1
    set d' := d / q
    have hmul : q * d' = d := Nat.mul_div_cancel' hqd
    have hcop : q.Coprime d' := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hd)
    have hd'_sq : Squarefree d' := hd.squarefree_of_dvd ⟨q, by rw [← hmul, mul_comm]⟩
    have hd'_lt : d' < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hqp.one_lt
    have hpf_eq : d.primeFactors = insert q d'.primeFactors := by
      rw [← hmul, hcop.primeFactors_mul, hqp.primeFactors, singleton_union]
    have hq_not_d' : q ∉ d'.primeFactors := fun hmem ↦ by
      have hqd' : q ∣ d' := Nat.dvd_of_mem_primeFactors hmem
      have : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd'
      exact Nat.Prime.not_dvd_one hqp this
    have hd'_primes : ∀ p ∈ d'.primeFactors,
        ((range p).filter (fun r ↦ p ∣ ∏ i : Fin m, (r + h i))).card = m :=
      fun p hp ↦ hprimes p (hpf_eq ▸ mem_insert_of_mem hp)
    have hq_card := hprimes q (hpf_eq ▸ mem_insert_self q _)
    have hd'_card := ih d' hd'_lt hd'_sq hd'_primes
    let P : ℕ → ℕ := fun r ↦ ∏ i : Fin m, (r + h i)
    have hP_mod : ∀ a b k : ℕ, a ≡ b [MOD k] → P a ≡ P b [MOD k] := by
      intro a b k hab
      dsimp [P]
      refine Finset.induction_on (univ : Finset (Fin m)) (by simp [Nat.ModEq]) ?_
      intro i s hi ihs
      rw [prod_insert hi, prod_insert hi]
      exact (hab.add_right (h i)).mul ihs
    let S_d := (range d).filter (fun r ↦ d ∣ P r)
    let S_q := (range q).filter (fun r ↦ q ∣ P r)
    let S_d' := (range d').filter (fun r ↦ d' ∣ P r)
    have hbij : S_d.card = (S_q ×ˢ S_d').card := by
      refine card_bij (fun r _ ↦ (r % q, r % d')) ?_ ?_ ?_
      · intro r hr
        rw [mem_filter, mem_range] at hr
        rw [mem_product, mem_filter, mem_filter, mem_range, mem_range]
        have h1 : q ∣ P r := hqd.trans hr.2
        have hd'_dvd : d' ∣ d := ⟨q, by rw [← hmul, mul_comm]⟩
        have h2 : d' ∣ P r := hd'_dvd.trans hr.2
        have hmod1 : P (r % q) ≡ P r [MOD q] := hP_mod _ _ _ (Nat.mod_modEq r q)
        have hmod2 : P (r % d') ≡ P r [MOD d'] := hP_mod _ _ _ (Nat.mod_modEq r d')
        refine ⟨⟨Nat.mod_lt r hqp.pos, (Nat.ModEq.dvd_iff hmod1.symm dvd_rfl).mp h1⟩,
          ⟨Nat.mod_lt r (Nat.pos_of_ne_zero hd'_sq.ne_zero),
            (Nat.ModEq.dvd_iff hmod2.symm dvd_rfl).mp h2⟩⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [mem_filter, mem_range] at hr₁ hr₂
        have h1 : r₁ ≡ r₂ [MOD q] := congrArg Prod.fst heq
        have h2 : r₁ ≡ r₂ [MOD d'] := congrArg Prod.snd heq
        have h12 : r₁ ≡ r₂ [MOD q * d'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        rw [hmul] at h12
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at h12
      · rintro ⟨a, b⟩ hab
        rw [mem_product, mem_filter, mem_filter, mem_range, mem_range] at hab
        let c := Nat.chineseRemainder hcop a b
        have hc_lt : c.val < d := by
          rw [← hmul]; exact Nat.chineseRemainder_lt_mul hcop a b hqp.ne_zero hd'_sq.ne_zero
        have hca : c.val % q = a := by rw [c.property.1, Nat.mod_eq_of_lt hab.1.1]
        have hcb : c.val % d' = b := by rw [c.property.2, Nat.mod_eq_of_lt hab.2.1]
        refine ⟨c.val, ?_, Prod.ext hca hcb⟩
        rw [mem_filter, mem_range]
        refine ⟨hc_lt, ?_⟩
        rw [← hmul]
        apply hcop.mul_dvd_of_dvd_of_dvd
        · exact (Nat.ModEq.dvd_iff (hP_mod _ _ _ c.property.1).symm dvd_rfl).mp hab.1.2
        · exact (Nat.ModEq.dvd_iff (hP_mod _ _ _ c.property.2).symm dvd_rfl).mp hab.2.2
    rw [hbij, card_product, hq_card, hd'_card, hpf_eq, card_insert_of_notMem hq_not_d', pow_succ']

lemma abs_card_Icc_mod_eq_sub_div_le_one (X : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |(((Icc 1 X).filter (fun x ↦ x % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  set q := X / d
  let A := (Icc 1 (q * d)).filter (fun x ↦ x % d = r)
  let B := (Icc (q * d + 1) X).filter (fun x ↦ x % d = r)
  have hqd_le : q * d ≤ X := Nat.div_mul_le_self X d
  have hX_eq : q * d + X % d = X := by
    have := Nat.div_add_mod X d
    dsimp [q]; linarith
  have hX_mod_lt : X % d < d := Nat.mod_lt X hd
  have hunion : (Icc 1 X).filter (fun x ↦ x % d = r) = A ∪ B := by
    ext x; simp only [A, B, mem_union, mem_filter, mem_Icc]; omega
  have hdisj : Disjoint A B := by
    rw [disjoint_left]; intro x hxA hxB
    simp only [A, B, mem_filter, mem_Icc] at hxA hxB; omega
  have hA_card : A.card = q := by
    let f : ℕ → ℕ := fun j ↦ j * d + (if r = 0 then d else r)
    have hbij : A.card = (range q).card := by
      refine (card_bij (s := range q) (t := A) (fun j _ ↦ f j) ?_ ?_ ?_).symm
      · intro j hj
        rw [mem_range] at hj
        rw [mem_filter, mem_Icc]
        dsimp [f]
        split_ifs with hr0
        · subst hr0
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · calc j * d + d = (j + 1) * d := by ring
              _ ≤ q * d := Nat.mul_le_mul_right d hj
          · rw [show j * d + d = (j + 1) * d by ring]
            exact Nat.mul_mod_left (j + 1) d
        · refine ⟨⟨by omega, ?_⟩, ?_⟩
          · calc j * d + r ≤ j * d + d := by omega
              _ = (j + 1) * d := by ring
              _ ≤ q * d := Nat.mul_le_mul_right d hj
          · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      · intro j₁ _ j₂ _ heq
        dsimp [f] at heq
        exact Nat.eq_of_mul_eq_mul_right hd (by omega)
      · intro x hx
        rw [mem_filter, mem_Icc] at hx
        let j := (x - 1) / d
        have hlt_mul : x - 1 < d * q := by
          have : q * d = d * q := mul_comm q d
          omega
        have hj_lt : j < q := Nat.div_lt_of_lt_mul hlt_mul
        refine ⟨j, mem_range.mpr hj_lt, ?_⟩
        dsimp [f, j]
        have hdiv := Nat.div_add_mod (x - 1) d
        have hlt : (x - 1) % d < d := Nat.mod_lt _ hd
        have hx_eq : x = ((x - 1) / d) * d + ((x - 1) % d + 1) := by
          have : d * ((x - 1) / d) = ((x - 1) / d) * d := mul_comm _ _
          omega
        have hx_mod : x % d = ((x - 1) % d + 1) % d := by
          conv_lhs => rw [hx_eq]
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        rw [hx.2] at hx_mod
        have hrem : (x - 1) % d + 1 = if r = 0 then d else r := by
          split_ifs with hr0
          · subst hr0
            by_contra hne
            have hlt2 : (x - 1) % d + 1 < d := by omega
            rw [Nat.mod_eq_of_lt hlt2] at hx_mod; omega
          · have hlt2 : (x - 1) % d + 1 < d := by
              by_contra hge
              have heq_d : (x - 1) % d + 1 = d := by omega
              rw [heq_d, Nat.mod_self] at hx_mod; exact hr0 hx_mod
            rw [Nat.mod_eq_of_lt hlt2] at hx_mod
            exact hx_mod.symm
        have hmul_comm : ((x - 1) / d) * d = d * ((x - 1) / d) := mul_comm _ _
        omega
    simpa using hbij
  have hB_card : B.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [mem_filter, mem_Icc] at hx₁ hx₂
    by_contra hne
    have haux : ∀ a b : ℕ, q * d + 1 ≤ a → a ≤ X → b ≤ X → a < b → a % d = b % d → False := by
      intro a b ha1 _ hb2 hab hmod_ab
      have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' hab.le).mp hmod_ab
      have hle : d ≤ b - a := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux x₁ x₂ hx₁.1.1 hx₁.1.2 hx₂.1.2 hlt (hx₁.2.trans hx₂.2.symm)
    · exact haux x₂ x₁ hx₂.1.1 hx₂.1.2 hx₁.1.2 hgt (hx₂.2.trans hx₁.2.symm)
  rw [hunion, card_union_of_disjoint hdisj, hA_card]
  have hX_div : (q : ℝ) ≤ (X : ℝ) / (d : ℝ) ∧ (X : ℝ) / (d : ℝ) < (q : ℝ) + 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have h2 : X < (q + 1) * d := by
      calc X = q * d + X % d := hX_eq.symm
        _ < q * d + d := by omega
        _ = (q + 1) * d := by ring
    constructor
    · rw [le_div_iff₀ hd_pos]; exact_mod_cast hqd_le
    · rw [div_lt_iff₀ hd_pos]; exact_mod_cast h2
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
  have hB1 : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB_card
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- **Main Shifted Prime-Tuple Sieve Estimate**. -/
theorem card_prime_tuple_le {m : ℕ} (hm : 1 ≤ m) (h : Fin m → ℕ) (hmono : StrictMono h)
    {H : ℕ} (hH2 : 2 ≤ H) (hH : ∀ i, h i ≤ H) (X W : ℕ) (hW2 : 2 ≤ W) :
    (((Icc 1 X).filter (fun p ↦ ∀ i : Fin m, (p + h i).Prime)).card : ℝ) ≤
      (W : ℝ) + ((W ^ m : ℕ) : ℝ) ^ 4 +
        (X : ℝ) *
          ((2 * ((2 * (m * m * ⌈Real.log (H : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
            Real.log ((W : ℝ) + 1)) ^ m := by
  classical
  let pairs := (univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)
  let Δ : ℕ := ∏ p ∈ pairs, (h p.2 - h p.1)
  have hΔ_pos : 0 < Δ := by
    apply prod_pos
    intro p hp
    have := hmono (mem_filter.mp hp).2
    omega
  have hΔ_le : Δ ≤ H ^ (m * m) := by
    calc Δ ≤ ∏ _p ∈ pairs, H :=
          nat_prod_le_prod pairs _ _ fun p _ ↦ (Nat.sub_le _ _).trans (hH p.2)
      _ = H ^ pairs.card := prod_const H
      _ ≤ H ^ (m * m) := by
          apply Nat.pow_le_pow_right (by omega)
          calc pairs.card ≤ (univ : Finset (Fin m × Fin m)).card := card_filter_le _ _
            _ = m * m := by simp
  let Q : Finset ℕ := (Nat.primesLE W).filter (fun q ↦ m < q ∧ ¬ q ∣ Δ)
  let P_prod : ℕ := ∏ q ∈ Q, q
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
  have hP_sq : Squarefree P_prod := by
    have haux : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → Squarefree (∏ q ∈ S, q) := by
      intro S
      refine Finset.induction_on S (by simp) fun q S' hqnot ihS hSp ↦ ?_
      rw [prod_insert hqnot]
      have hqp := hSp q (mem_insert_self q S')
      have hS'p : ∀ r ∈ S', r.Prime := fun r hr ↦ hSp r (mem_insert_of_mem hr)
      have hcop : q.Coprime (∏ r ∈ S', r) :=
        Nat.Coprime.prod_right fun r hr ↦
          (Nat.coprime_primes hqp (hS'p r hr)).mpr fun heq ↦ hqnot (heq ▸ hr)
      exact (Nat.squarefree_mul hcop).mpr ⟨hqp.squarefree, ihS hS'p⟩
    exact haux Q hQ_prime
  let poly : ℕ → ℕ := fun x ↦ ∏ i : Fin m, (x + h i)
  have hpoly_strictMono : StrictMonoOn poly (Set.Ici 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    rw [Set.mem_Ici] at hx₁ hx₂
    exact nat_prod_lt_prod univ ⟨⟨0, hm⟩, mem_univ _⟩ _ _
      (fun i _ ↦ by omega) (fun i _ ↦ by omega)
  have hpoly_inj : ∀ x₁ ∈ Icc 1 X, ∀ x₂ ∈ Icc 1 X, poly x₁ = poly x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    exact hpoly_strictMono.injOn (Set.mem_Ici.mpr (mem_Icc.mp hx₁).1)
      (Set.mem_Ici.mpr (mem_Icc.mp hx₂).1) heq
  have hsplit : (((Icc 1 X).filter (fun p ↦ ∀ i : Fin m, (p + h i).Prime)).card : ℝ) ≤
      (W : ℝ) + (((Icc 1 X).filter (fun p ↦ P_prod.Coprime (poly p))).card : ℝ) := by
    have hsub : (Icc 1 X).filter (fun p ↦ ∀ i : Fin m, (p + h i).Prime) ⊆
        Icc 1 W ∪ (Icc 1 X).filter (fun p ↦ P_prod.Coprime (poly p)) := by
      intro p hp
      rw [mem_filter, mem_Icc] at hp
      by_cases hpW : p ≤ W
      · exact mem_union_left _ (mem_Icc.mpr ⟨hp.1.1, hpW⟩)
      · apply mem_union_right
        rw [mem_filter, mem_Icc]
        refine ⟨hp.1, Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun i _ ↦ ?_⟩
        have hqp : q.Prime := hQ_prime q hq
        have hqW : q ≤ W := Nat.le_of_mem_primesLE (mem_filter.mp hq).1
        exact (Nat.coprime_primes hqp (hp.2 i)).mpr (by omega)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have hcardW : (Icc 1 W).card = W := by simp
    rw [hcardW] at hcard
    exact_mod_cast hcard
  let s : BoundingSieve := {
    support := (Icc 1 X).image poly
    prodPrimes := P_prod
    prodPrimes_squarefree := hP_sq
    weights := fun _ ↦ 1
    weights_nonneg := fun _ ↦ zero_le_one
    totalMass := (X : ℝ)
    nu := tupleNu m
    nu_mult := tupleNu_isMultiplicative m
    nu_pos_of_prime := by
      intro q hqp _
      rw [tupleNu_apply hqp.ne_zero, hqp.primeFactors, card_singleton, pow_one]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      positivity
    nu_lt_one_of_prime := by
      intro q hqp hqd
      rw [tupleNu_apply hqp.ne_zero, hqp.primeFactors, card_singleton, pow_one]
      obtain ⟨r, hrQ, hqr⟩ := (prime_dvd_finset_prod_iff Q id hqp).mp hqd
      have hqe : q = r := (Nat.prime_dvd_prime_iff_eq hqp (hQ_prime r hrQ)).mp hqr
      subst hqe
      have hmq : m < q := (mem_filter.mp hrQ).2.1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      rw [div_lt_one hq_pos]
      exact_mod_cast hmq
  }
  let y : ℝ := ((W ^ m : ℕ) : ℝ)
  have hy1 : 1 ≤ y := by
    dsimp [y]; exact_mod_cast Nat.one_le_pow m W (by omega)
  have hsifted : s.siftedSum = (((Icc 1 X).filter (fun p ↦ P_prod.Coprime (poly p))).card : ℝ) := by
    rw [BoundingSieve.siftedSum]
    dsimp [s]
    rw [sum_image hpoly_inj, ← sum_filter]
    simp
  have hrem_le : ∀ d : ℕ, d ∣ P_prod → |s.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hd
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_pf_Q : d.primeFactors ⊆ Q := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      obtain ⟨r, hrQ, hqr⟩ := (prime_dvd_finset_prod_iff Q id hq.1).mp (hq.2.1.trans hd)
      have hqe : q = r := (Nat.prime_dvd_prime_iff_eq hq.1 (hQ_prime r hrQ)).mp hqr
      exact hqe ▸ hrQ
    have hcard_res : ((range d).filter (fun r ↦ d ∣ poly r)).card = m ^ d.primeFactors.card := by
      apply card_residues_mod_squarefree h hd_sq
      intro q hq
      have hqQ := hd_pf_Q hq
      rw [mem_filter] at hqQ
      apply card_residues_mod_prime h (hQ_prime q (hd_pf_Q hq))
      intro i j hij hdvd
      apply hqQ.2.2
      exact hdvd.trans (dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ (i, j), hij⟩))
    have hmult : s.multSum d =
        ∑ r ∈ (range d).filter (fun r ↦ d ∣ poly r),
          (((Icc 1 X).filter (fun x ↦ x % d = r)).card : ℝ) := by
      rw [BoundingSieve.multSum]
      dsimp [s]
      rw [sum_image hpoly_inj, ← sum_filter]
      have hpart : ((Icc 1 X).filter (fun x ↦ d ∣ poly x)).card =
          ∑ r ∈ (range d).filter (fun r ↦ d ∣ poly r),
            ((Icc 1 X).filter (fun x ↦ x % d = r)).card := by
        rw [← card_biUnion]
        · congr 1
          ext x
          simp only [mem_filter, mem_biUnion, mem_range]
          have hmod_poly : ∀ a : ℕ, d ∣ poly a ↔ d ∣ poly (a % d) := by
            intro a
            have hcong : poly a ≡ poly (a % d) [MOD d] := by
              dsimp [poly]
              have ha_mod : a ≡ a % d [MOD d] := (Nat.mod_modEq a d).symm
              refine Finset.induction_on (univ : Finset (Fin m)) (by simp [Nat.ModEq]) ?_
              intro i t hi iht
              rw [prod_insert hi, prod_insert hi]
              exact (ha_mod.add_right (h i)).mul iht
            exact ⟨fun h1 ↦ (Nat.ModEq.dvd_iff hcong dvd_rfl).mp h1,
              fun h1 ↦ (Nat.ModEq.dvd_iff hcong.symm dvd_rfl).mp h1⟩
          refine ⟨fun ⟨hx, hdvd⟩ ↦ ⟨x % d, ⟨Nat.mod_lt x hd_pos, (hmod_poly x).mp hdvd⟩, hx, rfl⟩,
            fun ⟨r, ⟨_, hdvd⟩, hx, hxr⟩ ↦ ⟨hx, (hmod_poly x).mpr (hxr ▸ hdvd)⟩⟩
        · intro r₁ _ r₂ _ hne
          change Disjoint ((Icc 1 X).filter (fun x ↦ x % d = r₁))
            ((Icc 1 X).filter (fun x ↦ x % d = r₂))
          rw [disjoint_left]
          intro x hx₁ hx₂
          rw [mem_filter] at hx₁ hx₂
          exact hne (hx₁.2.symm.trans hx₂.2)
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hpart
    have hrem_eq : s.rem d =
        ∑ r ∈ (range d).filter (fun r ↦ d ∣ poly r),
          ((((Icc 1 X).filter (fun x ↦ x % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)) := by
      rw [BoundingSieve.rem, hmult, sum_sub_distrib, sum_const, hcard_res]
      dsimp [s]
      rw [tupleNu_apply hd0, nsmul_eq_mul]
      push_cast
      ring
    calc |s.rem d|
        ≤ ∑ r ∈ (range d).filter (fun r ↦ d ∣ poly r),
            |(((Icc 1 X).filter (fun x ↦ x % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| := by
          rw [hrem_eq]; exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ (range d).filter (fun r ↦ d ∣ poly r), (1 : ℝ) := by
          refine sum_le_sum fun r hr ↦ ?_
          rw [mem_filter, mem_range] at hr
          exact abs_card_Icc_mod_eq_sub_div_le_one X hd_pos hr.1
      _ = ((m : ℝ) ^ d.primeFactors.card) := by simp [hcard_res]
      _ ≤ (d : ℝ) := by
          have hnat : m ^ d.primeFactors.card ≤ d := by
            conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
            rw [← Finset.prod_const]
            exact nat_prod_le_prod d.primeFactors _ _ fun q hq ↦
              (mem_filter.mp (hd_pf_Q hq)).2.1.le
          exact_mod_cast hnat
  have herr_bound :
      (∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)|) ≤ y ^ 4 := by
    have hD_sub : selbergDivisors s y ⊆ Icc 1 (W ^ m) := by
      intro d hd
      rw [selbergDivisors, mem_filter, Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1)
      have hd_le_real : (d : ℝ) ≤ ((W ^ m : ℕ) : ℝ) := hd.2
      exact mem_Icc.mpr ⟨hd_pos, Nat.cast_le.mp hd_le_real⟩
    have hD_card : ((selbergDivisors s y).card : ℝ) ≤ y := by
      have hc : (selbergDivisors s y).card ≤ W ^ m :=
        (card_le_card hD_sub).trans (by simp)
      dsimp [y]
      exact Nat.cast_le.mpr hc
    calc (∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)|)
        ≤ ∑ _d₁ ∈ selbergDivisors s y, ∑ _d₂ ∈ selbergDivisors s y, y ^ 2 := by
          refine sum_le_sum fun d₁ hd₁ ↦ sum_le_sum fun d₂ hd₂ ↦ ?_
          have h1 := hd₁; have h2 := hd₂
          rw [selbergDivisors, mem_filter, Nat.mem_divisors] at h1 h2
          have hlcm_dvd : d₁.lcm d₂ ∣ P_prod := Nat.lcm_dvd h1.1.1 h2.1.1
          have hlcm_le : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.div_le_self (d₁ * d₂) (d₁.gcd d₂)
          calc |s.rem (d₁.lcm d₂)|
              ≤ ((d₁.lcm d₂ : ℕ) : ℝ) := hrem_le _ hlcm_dvd
            _ ≤ ((d₁ * d₂ : ℕ) : ℝ) := Nat.cast_le.mpr hlcm_le
            _ = (d₁ : ℝ) * (d₂ : ℝ) := by push_cast; rfl
            _ ≤ y * y := mul_le_mul h1.2 h2.2 (by positivity) (by linarith)
            _ = y ^ 2 := (sq y).symm
      _ = ((selbergDivisors s y).card : ℝ) * ((selbergDivisors s y).card : ℝ) * y ^ 2 := by
          simp [mul_assoc]
      _ ≤ y * y * y ^ 2 := by
          have hy0 : 0 ≤ y := by linarith
          have hc0 : 0 ≤ ((selbergDivisors s y).card : ℝ) := by positivity
          nlinarith [mul_le_mul hD_card hD_card hc0 hy0, sq_nonneg y]
      _ = y ^ 4 := by ring
  let V := (Icc 1 W).filter (fun v ↦ v.primeFactors ⊆ Q)
  have hJ_ge_V : (∑ v ∈ V, (1 : ℝ) / (v : ℝ)) ^ m ≤ selbergJ s y := by
    rw [pow_sum_eq_sum_piFinset m V (fun v ↦ (1 : ℝ) / (v : ℝ)), selbergJ]
    let supp : (Fin m → ℕ) → Finset ℕ := fun f ↦ Q.filter (fun q ↦ ∃ i, q ∣ f i)
    let prodSupp : Finset ℕ → ℕ := fun S ↦ ∏ q ∈ S, q
    have hprod_mem : ∀ f ∈ Fintype.piFinset (fun _ : Fin m ↦ V),
        prodSupp (supp f) ∈ selbergDivisors s y := by
      intro f hf
      rw [Fintype.mem_piFinset] at hf
      have hfV : ∀ i, 1 ≤ f i ∧ f i ≤ W ∧ (f i).primeFactors ⊆ Q := fun i ↦ by
        have hi := mem_filter.mp (hf i)
        exact ⟨(mem_Icc.mp hi.1).1, (mem_Icc.mp hi.1).2, hi.2⟩
      rw [selbergDivisors, mem_filter, Nat.mem_divisors]
      refine ⟨⟨nat_prod_dvd_prod_of_subset id (filter_subset _ Q), hP_sq.ne_zero⟩, ?_⟩
      have hprod_pos : 0 < ∏ i : Fin m, f i := prod_pos fun i _ ↦ (hfV i).1
      have hdvd : prodSupp (supp f) ∣ ∏ i : Fin m, f i := by
        have hS_sq : Squarefree (prodSupp (supp f)) :=
          hP_sq.squarefree_of_dvd (nat_prod_dvd_prod_of_subset id (filter_subset _ Q))
        rw [← Nat.factorization_prime_le_iff_dvd hS_sq.ne_zero hprod_pos.ne']
        intro p hp
        by_cases hp_dvd : p ∣ prodSupp (supp f)
        · have hle1 : (prodSupp (supp f)).factorization p ≤ 1 :=
            hS_sq.natFactorization_le_one p
          obtain ⟨q, hqS, hpq⟩ := (prime_dvd_finset_prod_iff (supp f) id hp).mp hp_dvd
          have hqp : q.Prime := hQ_prime q (filter_subset _ Q hqS)
          have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
          subst hpeq
          obtain ⟨i, hi⟩ := (mem_filter.mp hqS).2
          have hp_prod : p ∣ ∏ j : Fin m, f j := dvd_trans hi (dvd_prod_of_mem _ (mem_univ i))
          have hge1 : 1 ≤ (∏ j : Fin m, f j).factorization p :=
            (Nat.Prime.dvd_iff_one_le_factorization hp hprod_pos.ne').mp hp_prod
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hp_dvd]; exact Nat.zero_le _
      have hle_Wm : prodSupp (supp f) ≤ W ^ m := by
        refine (Nat.le_of_dvd hprod_pos hdvd).trans ?_
        calc (∏ i : Fin m, f i) ≤ ∏ _i : Fin m, W :=
              nat_prod_le_prod univ _ _ fun i _ ↦ (hfV i).2.1
          _ = W ^ m := by simp
      dsimp [y]
      exact Nat.cast_le.mpr hle_Wm
    rw [← sum_fiberwise_of_maps_to hprod_mem]
    refine sum_le_sum fun l hl ↦ ?_
    have hl_div : l ∣ P_prod := by
      rw [selbergDivisors, mem_filter, Nat.mem_divisors] at hl; exact hl.1.1
    let S := l.primeFactors
    have hS_sub_Q : S ⊆ Q := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      obtain ⟨r, hrQ, hqr⟩ := (prime_dvd_finset_prod_iff Q id hq.1).mp (hq.2.1.trans hl_div)
      have hqe : q = r := (Nat.prime_dvd_prime_iff_eq hq.1 (hQ_prime r hrQ)).mp hqr
      exact hqe ▸ hrQ
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq ↦ hQ_prime q (hS_sub_Q hq)
    have hS_gt : ∀ q ∈ S, m < q := fun q hq ↦ (mem_filter.mp (hS_sub_Q hq)).2.1
    have hfiber_sub :
        (Fintype.piFinset fun _ : Fin m ↦ V).filter (fun f ↦ prodSupp (supp f) = l) ⊆
        (Fintype.piFinset fun _ : Fin m ↦ Icc 1 W).filter
          (fun f ↦ (∀ i, (f i).primeFactors ⊆ S) ∧ (∀ q ∈ S, ∃ i, q ∣ f i)) := by
      intro f hf
      rw [mem_filter, Fintype.mem_piFinset] at hf
      have hl_pf : (prodSupp (supp f)).primeFactors = supp f := by
        ext q
        simp only [Nat.mem_primeFactors, prodSupp]
        constructor
        · rintro ⟨hqp, hqd, _⟩
          obtain ⟨r, hrS, hqr⟩ := (prime_dvd_finset_prod_iff (supp f) id hqp).mp hqd
          have hqe : q = r :=
            (Nat.prime_dvd_prime_iff_eq hqp (hQ_prime r (filter_subset _ Q hrS))).mp hqr
          exact hqe ▸ hrS
        · intro hqS
          have hqp : q.Prime := hQ_prime q (filter_subset _ Q hqS)
          refine ⟨hqp, dvd_prod_of_mem _ hqS, ?_⟩
          exact ne_of_gt (prod_pos fun r hr ↦ (hQ_prime r (filter_subset _ Q hr)).pos)
      have hsupp_eq : supp f = S := by dsimp [S]; rw [← hf.2, hl_pf]
      rw [mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ (mem_filter.mp (hf.1 i)).1, fun i q hq ↦ ?_, fun q hq ↦ ?_⟩
      · rw [← hsupp_eq, mem_filter]
        exact ⟨(mem_filter.mp (hf.1 i)).2 hq, i, Nat.dvd_of_mem_primeFactors hq⟩
      · rw [← hsupp_eq, mem_filter] at hq
        exact hq.2
    have hst_eq : s.selbergTerms l = ∏ q ∈ S, (m : ℝ) / ((q : ℝ) - (m : ℝ)) := by
      rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hl_div, ← prod_mul_distrib]
      refine prod_congr rfl fun q hq ↦ ?_
      have hqp : q.Prime := hS_prime q hq
      have hmq : (m : ℝ) < (q : ℝ) := by exact_mod_cast hS_gt q hq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqp.ne_zero
      have hqm0 : (q : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr hmq.ne'
      dsimp [s]
      rw [tupleNu_apply hqp.ne_zero, hqp.primeFactors, card_singleton, pow_one]
      field_simp
    rw [hst_eq]
    calc _ ≤ ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ Icc 1 W).filter
              (fun f ↦ (∀ i, (f i).primeFactors ⊆ S) ∧ (∀ q ∈ S, ∃ i, q ∣ f i)),
            ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hfiber_sub
            (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ by positivity)
      _ ≤ ∏ q ∈ S, (m : ℝ) / ((q : ℝ) - (m : ℝ)) :=
          sum_tuples_exact_support_le W m hm S hS_prime hS_gt
  let B := Nat.primesLE W \ Q
  have hB_prime : ∀ q ∈ B, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1
  let K : ℕ := m * m * ⌈Real.log (H : ℝ) / Real.log 2⌉₊
  have hcard_Δ : Δ.primeFactors.card ≤ K := by
    have h2pow : 2 ^ Δ.primeFactors.card ≤ Δ := by
      calc 2 ^ Δ.primeFactors.card
          = ∏ _q ∈ Δ.primeFactors, 2 := (prod_const 2).symm
        _ ≤ ∏ q ∈ Δ.primeFactors, q :=
            nat_prod_le_prod Δ.primeFactors _ _ fun q hq ↦
              (Nat.prime_of_mem_primeFactors hq).two_le
        _ ≤ Δ := Nat.le_of_dvd hΔ_pos (Nat.prod_primeFactors_dvd Δ)
    have hH_le_2 : (H : ℝ) ≤ (2 : ℝ) ^ ⌈Real.log (H : ℝ) / Real.log 2⌉₊ := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hceil : Real.log (H : ℝ) ≤ (⌈Real.log (H : ℝ) / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
        rw [← div_le_iff₀ hlog2]; exact Nat.le_ceil _
      calc (H : ℝ) = Real.exp (Real.log (H : ℝ)) := (Real.exp_log hH_pos).symm
        _ ≤ Real.exp ((⌈Real.log (H : ℝ) / Real.log 2⌉₊ : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr hceil
        _ = (Real.exp (Real.log 2)) ^ ⌈Real.log (H : ℝ) / Real.log 2⌉₊ := by
            rw [Real.exp_natCast_mul]
        _ = (2 : ℝ) ^ ⌈Real.log (H : ℝ) / Real.log 2⌉₊ := by
            rw [Real.exp_log zero_lt_two]
    have h2K : (2 : ℝ) ^ Δ.primeFactors.card ≤ (2 : ℝ) ^ K := by
      calc (2 : ℝ) ^ Δ.primeFactors.card
          ≤ (Δ : ℝ) := by exact_mod_cast h2pow
        _ ≤ ((H ^ (m * m) : ℕ) : ℝ) := by exact_mod_cast hΔ_le
        _ = (H : ℝ) ^ (m * m) := by push_cast; rfl
        _ ≤ ((2 : ℝ) ^ ⌈Real.log (H : ℝ) / Real.log 2⌉₊) ^ (m * m) :=
            pow_le_pow_left₀ (by positivity) hH_le_2 (m * m)
        _ = (2 : ℝ) ^ K := by dsimp [K]; rw [← pow_mul, mul_comm]
    exact (pow_le_pow_iff_right₀ one_lt_two).mp (by exact_mod_cast h2K)
  let Z₀ : ℕ := 2 * K + m + 2
  have hZ₀_ge1 : 1 ≤ Z₀ := by dsimp [Z₀]; omega
  let B₁ := B ∩ Nat.primesLE Z₀
  let B₂ := B \ Nat.primesLE Z₀
  have hB₂_sub : B₂ ⊆ Δ.primeFactors := by
    intro q hq
    rw [mem_sdiff] at hq
    have hqB := mem_sdiff.mp hq.1
    have hqp : q.Prime := Nat.prime_of_mem_primesLE hqB.1
    have hqZ : ¬ q ≤ Z₀ := fun hle ↦ hq.2 (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)
    have hqm : m < q := by dsimp [Z₀] at hqZ; omega
    have hqΔ : q ∣ Δ := by
      by_contra hnd
      exact hqB.2 (mem_filter.mpr ⟨hqB.1, hqm, hnd⟩)
    exact Nat.mem_primeFactors.mpr ⟨hqp, hqΔ, hΔ_pos.ne'⟩
  have hB₂_large : ∀ q ∈ B₂, 2 * B₂.card + 2 ≤ q := by
    intro q hq
    have hcard_B₂ : B₂.card ≤ K := (card_le_card hB₂_sub).trans hcard_Δ
    have hqB := mem_sdiff.mp (mem_sdiff.mp hq).1
    have hqp : q.Prime := Nat.prime_of_mem_primesLE hqB.1
    have hqZ : ¬ q ≤ Z₀ := fun hle ↦ (mem_sdiff.mp hq).2 (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)
    dsimp [Z₀] at hqZ
    omega
  have hB_prod_le : (∏ q ∈ B, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ 2 * (Z₀ : ℝ) := by
    have hB_union : B = B₁ ∪ B₂ := by
      ext x; simp only [B₁, B₂, mem_union, mem_inter, mem_sdiff]; tauto
    have hB_disj : Disjoint B₁ B₂ := by
      rw [disjoint_left]; intro x hx1 hx2
      exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
    rw [hB_union, prod_union hB_disj, mul_comm]
    have h1 : (∏ q ∈ B₁, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ (Z₀ : ℝ) := by
      calc (∏ q ∈ B₁, (1 - (1 : ℝ) / (q : ℝ))⁻¹)
          ≤ ∏ q ∈ Nat.primesLE Z₀, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
            refine real_prod_le_of_subset_of_one_le inter_subset_right _ fun q hq ↦ ?_
            have hqp : (2 : ℝ) ≤ (q : ℝ) :=
              Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hq).two_le
            have hsub_pos : 0 < 1 - (1 : ℝ) / (q : ℝ) := by
              rw [sub_pos, div_lt_one (by linarith)]; linarith
            have hsub_le : 1 - (1 : ℝ) / (q : ℝ) ≤ 1 := by
              have : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
              linarith
            exact one_le_inv_iff₀.mpr ⟨hsub_pos, hsub_le⟩
        _ ≤ (Z₀ : ℝ) := prod_primesLE_inv_one_sub_le Z₀ hZ₀_ge1
    have h2 : (∏ q ∈ B₂, (1 - (1 : ℝ) / (q : ℝ))⁻¹) ≤ 2 :=
      prod_large_divisors_inv_one_sub_le B₂ hB₂_large
    have h1_nn : 0 ≤ ∏ q ∈ B₁, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
      refine prod_nonneg fun q hq ↦ ?_
      have hqp : (2 : ℝ) ≤ (q : ℝ) :=
        Nat.cast_le.mpr (hB_prime q (inter_subset_left hq)).two_le
      have : 0 < 1 - (1 : ℝ) / (q : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    nlinarith
  have hlogW_pos : 0 < Real.log ((W : ℝ) + 1) := by
    apply Real.log_pos
    have hW2_real : (2 : ℝ) ≤ (W : ℝ) := Nat.cast_le.mpr hW2
    linarith
  have hZ₀_pos : 0 < 2 * (Z₀ : ℝ) := by positivity
  have hV_ge : Real.log ((W : ℝ) + 1) / (2 * (Z₀ : ℝ)) ≤ ∑ v ∈ V, (1 : ℝ) / (v : ℝ) := by
    rw [div_le_iff₀ hZ₀_pos, mul_comm]
    have hcover : Nat.primesLE W ⊆ B ∪ Q := by
      intro q hq; dsimp [B]; rw [sdiff_union_of_subset (filter_subset _ _)]; exact hq
    have hdisj : Disjoint B Q := sdiff_disjoint
    have hV_nn : 0 ≤ ∑ v ∈ V, (1 : ℝ) / (v : ℝ) := sum_nonneg fun _ _ ↦ by positivity
    have hU_nn : 0 ≤ ∑ u ∈ (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ B), (1 : ℝ) / (u : ℝ) :=
      sum_nonneg fun _ _ ↦ by positivity
    calc Real.log ((W : ℝ) + 1)
        ≤ ∑ a ∈ Icc 1 W, (1 : ℝ) / (a : ℝ) := log_add_one_le_harmonic W
      _ ≤ (∑ u ∈ (Icc 1 W).filter (fun u ↦ u.primeFactors ⊆ B), (1 : ℝ) / (u : ℝ)) *
          (∑ v ∈ V, (1 : ℝ) / (v : ℝ)) := harmonic_le_smooth_mul_rough W B Q hcover hdisj
      _ ≤ (∏ q ∈ B, (1 - (1 : ℝ) / (q : ℝ))⁻¹) * (∑ v ∈ V, (1 : ℝ) / (v : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_smooth_le_euler_prod W B hB_prime) hV_nn
      _ ≤ (2 * (Z₀ : ℝ)) * (∑ v ∈ V, (1 : ℝ) / (v : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_prod_le hV_nn
  have hJ_lower : (Real.log ((W : ℝ) + 1) / (2 * (Z₀ : ℝ))) ^ m ≤ selbergJ s y :=
    (pow_le_pow_left₀ (by positivity) hV_ge m).trans hJ_ge_V
  have hsel := siftedSum_le_selberg_bound s y hy1
  rw [hsifted] at hsel
  have hmain_le : s.totalMass / selbergJ s y ≤
      (X : ℝ) * ((2 * (Z₀ : ℝ)) / Real.log ((W : ℝ) + 1)) ^ m := by
    dsimp [s]
    have hpow_pos : 0 < (Real.log ((W : ℝ) + 1) / (2 * (Z₀ : ℝ))) ^ m :=
      pow_pos (div_pos hlogW_pos hZ₀_pos) m
    calc (X : ℝ) / selbergJ s y
        ≤ (X : ℝ) / (Real.log ((W : ℝ) + 1) / (2 * (Z₀ : ℝ))) ^ m :=
          div_le_div_of_nonneg_left (by positivity) hpow_pos hJ_lower
      _ = (X : ℝ) * ((2 * (Z₀ : ℝ)) / Real.log ((W : ℝ) + 1)) ^ m := by
          rw [div_eq_mul_inv, ← inv_pow, inv_div]
  calc (((Icc 1 X).filter (fun p ↦ ∀ i : Fin m, (p + h i).Prime)).card : ℝ)
      ≤ (W : ℝ) + (((Icc 1 X).filter (fun p ↦ P_prod.Coprime (poly p))).card : ℝ) := hsplit
    _ ≤ (W : ℝ) + (s.totalMass / selbergJ s y +
          ∑ d₁ ∈ selbergDivisors s y, ∑ d₂ ∈ selbergDivisors s y, |s.rem (d₁.lcm d₂)|) := by
        linarith
    _ ≤ (W : ℝ) + ((X : ℝ) * ((2 * (Z₀ : ℝ)) / Real.log ((W : ℝ) + 1)) ^ m + y ^ 4) := by
        linarith
    _ = (W : ℝ) + ((W ^ m : ℕ) : ℝ) ^ 4 +
          (X : ℝ) *
            ((2 * ((2 * (m * m * ⌈Real.log (H : ℝ) / Real.log 2⌉₊) + m + 2 : ℕ) : ℝ)) /
              Real.log ((W : ℝ) + 1)) ^ m := by
        dsimp [y, Z₀, K]; ring

end TLMC.P00000000149
