import Mathlib

/-!
# Conjecture 00000000143 — Disproof

Conjecture 00000000143 asks whether, when prime-residue pairs `(p_i, a_i)` (`p_i` ranging over
primes) are chosen independently and uniformly, the number of uncovered residue classes tends to `0`
almost surely if and only if `∑ 1 / p_i` diverges with respect to the chosen distribution.

This module formalizes the random modular covering process and proves that the conjecture is
**false** (`TLMC.P00000000143.main : ¬ Conjecture143`).

Specifically, we construct an explicit probability space `(CounterexampleSpace, counterexampleMeasure)`
and an independent sequence of prime-residue pairs `(counterexamplePrime i, counterexampleResidue i)`
such that:
1. At each step `i`, `(p_i, a_i)` is chosen independently and uniformly over the valid prime-residue
   pairs of the two-prime block `S_i = {q_{2i}, q_{2i+1}}`, where `q_k` is the `k`-th prime; hence
   `S` partitions the set of all primes and `a_i` is conditionally uniform modulo `p_i`.
2. For every sample path `ω`, `∑ 1 / p_i(ω)` diverges (`¬ Summable (fun i => 1 / p_i(ω))`).
3. For every sample path `ω` and every `n`, the joint modulus `M_n = lcm(p_0, ..., p_{n-1})` equals
   `∏_{i < n} p_i(ω)` and the exact number of uncovered residue classes in `ℤ / M_n ℤ` is
   `∏_{i < n} (p_i(ω) - 1) ≥ 1`, which tends to `+∞` rather than `0` as `n → ∞` (even though the
   *density* `∏_{i < n} (1 - 1 / p_i(ω))` of uncovered residue classes tends to `0`).
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace TLMC.P00000000143

/-! ## 1. Modular covering definitions and statement of Conjecture 00000000143 -/

/-- The combined modulus `M_n = lcm(p_0, ..., p_{n-1})` of the first `n` prime congruences. -/
def jointModulus {Ω : Type} (p : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.range n).lcm (fun i => p i ω)

lemma dvd_jointModulus {Ω : Type} (p : ℕ → Ω → ℕ) {i n : ℕ} (hi : i < n) (ω : Ω) :
    p i ω ∣ jointModulus p n ω :=
  Finset.dvd_lcm (Finset.mem_range.mpr hi)

/-- The set of residue classes in `ℤ / M_n ℤ` (where `M_n = lcm(p_0, ..., p_{n-1})`) left uncovered
by the first `n` congruences `x ≡ a_i (mod p_i)` (`0 ≤ i < n`). -/
def uncoveredResidueClasses {Ω : Type} (p a : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Set (ZMod (jointModulus p n ω)) :=
  { z | ∀ (i : ℕ) (hi : i < n),
    ZMod.castHom (dvd_jointModulus p hi ω) (ZMod (p i ω)) z ≠ (a i ω : ZMod (p i ω)) }

/-- The number of uncovered residue classes modulo `lcm(p_0, ..., p_{n-1})` after `n` steps. -/
noncomputable def uncoveredResidueCount {Ω : Type} (p a : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  Nat.card (uncoveredResidueClasses p a n ω)

/-- The density (proportion) of uncovered residue classes modulo `lcm(p_0, ..., p_{n-1})`
after `n` steps. -/
noncomputable def uncoveredResidueDensity {Ω : Type} (p a : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (uncoveredResidueCount p a n ω : ℝ) / (jointModulus p n ω : ℝ)

/-- A valid random modular covering process by primes on a probability space `(Ω, μ)`:
pairs `(p_i, a_i)` are chosen independently, `p_i` takes prime values and ranges over all primes
with positive probability, and conditioned on `p_i = q`, the residue `a_i ∈ {0, ..., q - 1}` is
chosen uniformly. -/
structure IsRandomPrimeCovering {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p a : ℕ → Ω → ℕ) : Prop where
  isProb : IsProbabilityMeasure μ
  measurable_p : ∀ i, Measurable (p i)
  measurable_a : ∀ i, Measurable (a i)
  prime_p : ∀ i ω, Nat.Prime (p i ω)
  lt_a : ∀ i ω, a i ω < p i ω
  indep_pairs : iIndepFun (fun i ω => (p i ω, a i ω)) μ
  ranges_over_primes : ∀ q, Nat.Prime q → ∃ i, μ {ω | p i ω = q} ≠ 0
  uniform_residue : ∀ i q, Nat.Prime q → ∀ r < q,
    μ {ω | p i ω = q ∧ a i ω = r} = μ {ω | p i ω = q} / (q : ℝ≥0∞)

/-- The finite set of all valid prime-residue pairs `(q, r)` with `q ∈ S` and `0 ≤ r < q`. -/
def validPrimeResiduePairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  S.biUnion (fun q => (Finset.range q).image (fun r => (q, r)))

/-- Strengthened step-wise uniform prime covering process: at each step `i`, `(p_i, a_i)` is
jointly uniformly distributed over `validPrimeResiduePairs (S i)` for a finite set `S i` of at
least two primes, with `⋃_i S_i` covering all primes. -/
structure IsStepUniformPrimeCovering {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p a : ℕ → Ω → ℕ) (S : ℕ → Finset ℕ) : Prop extends IsRandomPrimeCovering μ p a where
  card_two_le : ∀ i, 2 ≤ (S i).card
  primes_mem : ∀ i q, q ∈ S i → Nat.Prime q
  mem_support : ∀ i ω, p i ω ∈ S i
  covers_primes : ∀ q, Nat.Prime q → ∃ i, q ∈ S i
  step_uniform : ∀ i,
    Measure.map (fun ω => (p i ω, a i ω)) μ =
      Measure.uniformOfFinset (validPrimeResiduePairs (S i))

/-- Conjecture 00000000143: For every valid random modular covering process by primes `(p_i, a_i)`,
the number of uncovered residue classes tends to `0` almost surely if and only if `∑ 1 / p_i`
diverges almost surely with respect to the chosen distribution. -/
def Conjecture143 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (p a : ℕ → Ω → ℕ),
    IsRandomPrimeCovering μ p a →
      ((∀ᵐ ω ∂μ,
          Tendsto (fun n => (uncoveredResidueCount p a n ω : ℝ)) atTop (nhds (0 : ℝ))) ↔
        (∀ᵐ ω ∂μ, ¬ Summable (fun i => (1 : ℝ) / (p i ω : ℝ))))

/-! ## 2. Exact count of uncovered residue classes for strictly increasing primes -/

section DeterministicCRT

lemma jointModulus_zero {Ω : Type} (p : ℕ → Ω → ℕ) (ω : Ω) :
    jointModulus p 0 ω = 1 := by
  simp [jointModulus]

lemma jointModulus_succ {Ω : Type} (p : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    jointModulus p (n + 1) ω = Nat.lcm (jointModulus p n ω) (p n ω) := by
  rw [jointModulus, Finset.range_add_one, Finset.lcm_insert]
  exact Nat.lcm_comm (p n ω) (jointModulus p n ω)

lemma jointModulus_eq_prod_of_strictMono {Ω : Type} {p : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (hmono : StrictMono (fun i => p i ω)) :
    ∀ n, jointModulus p n ω = ∏ i ∈ Finset.range n, p i ω
  | 0 => by simp [jointModulus]
  | n + 1 => by
    have ih := jointModulus_eq_prod_of_strictMono hp hmono n
    have hcop : Nat.Coprime (jointModulus p n ω) (p n ω) := by
      rw [ih]
      refine Nat.Coprime.prod_left fun i hi => ?_
      have hilt : i < n := Finset.mem_range.mp hi
      exact (Nat.coprime_primes (hp i) (hp n)).mpr (hmono hilt).ne
    rw [jointModulus_succ, hcop.lcm_eq_mul, ih, Finset.prod_range_succ]

lemma jointModulus_pos {Ω : Type} {p : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (n : ℕ) :
    0 < jointModulus p n ω := by
  induction n with
  | zero => simp [jointModulus]
  | succ n ih =>
    rw [jointModulus_succ]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ih.ne' (hp n).ne_zero)

lemma card_ne_in_zmod (q : ℕ) (hq : Nat.Prime q) (c : ZMod q) :
    Nat.card { x : ZMod q // x ≠ c } = q - 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card { x : ZMod q // x ≠ c } = (Finset.univ.erase c).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card]

/-- When `i ↦ p i ω` is a strictly increasing sequence of primes, the number of uncovered residue
classes modulo `lcm(p_0, ..., p_{n-1})` after `n` steps is identically `∏_{i < n} (p_i - 1)`. -/
theorem uncoveredResidueCount_eq_prod {Ω : Type} {p a : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (hmono : StrictMono (fun i => p i ω)) :
    ∀ n, uncoveredResidueCount p a n ω = ∏ i ∈ Finset.range n, (p i ω - 1)
  | 0 => by
    have hM : jointModulus p 0 ω = 1 := jointModulus_zero p ω
    have hset : uncoveredResidueClasses p a 0 ω = Set.univ := by
      ext z
      simp [uncoveredResidueClasses]
    rw [uncoveredResidueCount, hset, Nat.card_univ, hM, Nat.card_zmod]
    simp
  | n + 1 => by
    have hcop : Nat.Coprime (jointModulus p n ω) (p n ω) := by
      rw [jointModulus_eq_prod_of_strictMono hp hmono n]
      refine Nat.Coprime.prod_left fun i hi => ?_
      exact (Nat.coprime_primes (hp i) (hp n)).mpr (hmono (Finset.mem_range.mp hi)).ne
    have hM : jointModulus p (n + 1) ω = jointModulus p n ω * p n ω := by
      rw [jointModulus_succ, hcop.lcm_eq_mul]
    have : NeZero (jointModulus p n ω) := ⟨(jointModulus_pos hp n).ne'⟩
    have : NeZero (p n ω) := ⟨(hp n).ne_zero⟩
    let castEquiv : ZMod (jointModulus p (n + 1) ω) ≃+* ZMod (jointModulus p n ω * p n ω) :=
      ZMod.ringEquivCongr hM
    let crt : ZMod (jointModulus p (n + 1) ω) ≃+* ZMod (jointModulus p n ω) × ZMod (p n ω) :=
      castEquiv.trans (ZMod.chineseRemainder hcop)
    have hfst : ∀ (i : ℕ) (hi : i < n) (z : ZMod (jointModulus p (n + 1) ω)),
        ZMod.castHom (dvd_jointModulus p hi ω) (ZMod (p i ω)) (crt z).1 =
        ZMod.castHom (dvd_jointModulus p (Nat.lt_succ_of_lt hi) ω) (ZMod (p i ω)) z := by
      intro i hi
      let f₁ : ZMod (jointModulus p (n + 1) ω) →+* ZMod (p i ω) :=
        (ZMod.castHom (dvd_jointModulus p hi ω) (ZMod (p i ω))).comp
          ((RingHom.fst (ZMod (jointModulus p n ω)) (ZMod (p n ω))).comp crt.toRingHom)
      let f₂ : ZMod (jointModulus p (n + 1) ω) →+* ZMod (p i ω) :=
        ZMod.castHom (dvd_jointModulus p (Nat.lt_succ_of_lt hi) ω) (ZMod (p i ω))
      have hff : f₁ = f₂ := RingHom.ext_zmod f₁ f₂
      intro z
      exact DFunLike.congr_fun hff z
    have hsnd : ∀ z : ZMod (jointModulus p (n + 1) ω),
        (crt z).2 =
        ZMod.castHom (dvd_jointModulus p (Nat.lt_succ_self n) ω) (ZMod (p n ω)) z := by
      let g₁ : ZMod (jointModulus p (n + 1) ω) →+* ZMod (p n ω) :=
        (RingHom.snd (ZMod (jointModulus p n ω)) (ZMod (p n ω))).comp crt.toRingHom
      let g₂ : ZMod (jointModulus p (n + 1) ω) →+* ZMod (p n ω) :=
        ZMod.castHom (dvd_jointModulus p (Nat.lt_succ_self n) ω) (ZMod (p n ω))
      have hgg : g₁ = g₂ := RingHom.ext_zmod g₁ g₂
      intro z
      exact DFunLike.congr_fun hgg z
    have hmem : ∀ z : ZMod (jointModulus p (n + 1) ω),
        z ∈ uncoveredResidueClasses p a (n + 1) ω ↔
          (crt z).1 ∈ uncoveredResidueClasses p a n ω ∧ (crt z).2 ≠ (a n ω : ZMod (p n ω)) := by
      intro z
      constructor
      · intro hz
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [hfst i hi z]
          exact hz i (Nat.lt_succ_of_lt hi)
        · rw [hsnd z]
          exact hz n (Nat.lt_succ_self n)
      · rintro ⟨hall, hlast⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [← hfst i hilt z]
          exact hall i hilt
        · rw [← hsnd z]
          exact hlast
    let equivUncovered :
        ↥(uncoveredResidueClasses p a (n + 1) ω) ≃
          ↥(uncoveredResidueClasses p a n ω) × { x : ZMod (p n ω) // x ≠ (a n ω : ZMod (p n ω)) } :=
      { toFun := fun z => ⟨⟨(crt z.1).1, (hmem z.1).mp z.2 |>.1⟩,
          ⟨(crt z.1).2, (hmem z.1).mp z.2 |>.2⟩⟩
        invFun := fun y => ⟨crt.symm (y.1.1, y.2.1), by
          rw [hmem]
          simp [y.1.2, y.2.2]⟩
        left_inv := fun z => by
          apply Subtype.ext
          exact crt.symm_apply_apply z.1
        right_inv := fun y => by
          ext <;> simp }
    rw [uncoveredResidueCount, Nat.card_congr equivUncovered, Nat.card_prod,
      ← uncoveredResidueCount, uncoveredResidueCount_eq_prod hp hmono n,
      card_ne_in_zmod (p n ω) (hp n), Finset.prod_range_succ]

lemma one_le_uncoveredResidueCount {Ω : Type} {p a : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (hmono : StrictMono (fun i => p i ω)) (n : ℕ) :
    1 ≤ uncoveredResidueCount p a n ω := by
  rw [uncoveredResidueCount_eq_prod hp hmono n]
  exact Finset.one_le_prod fun i _ => Nat.le_sub_of_add_le (hp i).two_le

lemma tendsto_uncoveredResidueCount_atTop {Ω : Type} {p a : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (hmono : StrictMono (fun i => p i ω)) :
    Tendsto (fun n => uncoveredResidueCount p a n ω) atTop atTop := by
  have hbound : ∀ n ≥ 1, 2 ^ (n - 1) ≤ uncoveredResidueCount p a n ω := by
    intro n hn
    rw [uncoveredResidueCount_eq_prod hp hmono n]
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hm
      · simp
        exact Nat.le_sub_of_add_le (hp 0).two_le
      · rw [Finset.prod_range_succ, Nat.add_sub_cancel]
        have hm1 : 1 ≤ m := hm
        have hih : 2 ^ (m - 1) ≤ ∏ i ∈ Finset.range m, (p i ω - 1) := ih hm1
        have hpm : 3 ≤ p m ω := by
          have hlt : p 0 ω < p m ω := hmono hm1
          have hp0 : 2 ≤ p 0 ω := (hp 0).two_le
          omega
        have hsub : 2 ≤ p m ω - 1 := by omega
        calc
          2 ^ m = 2 ^ (m - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hm1]
          _ ≤ (∏ i ∈ Finset.range m, (p i ω - 1)) * (p m ω - 1) :=
            Nat.mul_le_mul hih hsub
  refine tendsto_atTop_mono' atTop
    (f₁ := fun n : ℕ => 2 ^ (n - 1))
    (Eventually.of_forall ?_) ?_
  · intro n
    by_cases hn : 1 ≤ n
    · exact hbound n hn
    · have hn0 : n = 0 := by omega
      subst hn0
      simpa using one_le_uncoveredResidueCount hp hmono 0
  · exact (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two).comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right h 1)
        fun b => ⟨b + 1, by omega⟩)

lemma not_tendsto_uncoveredResidueCount_zero {Ω : Type} {p a : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (hmono : StrictMono (fun i => p i ω)) :
    ¬ Tendsto (fun n => (uncoveredResidueCount p a n ω : ℝ)) atTop (nhds (0 : ℝ)) := by
  intro h
  have h1 : ∀ n, (1 : ℝ) ≤ (uncoveredResidueCount p a n ω : ℝ) := fun n => by
    exact_mod_cast one_le_uncoveredResidueCount hp hmono n
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto h (Eventually.of_forall h1)
  norm_num at hle

/-- Contrast with density: when `i ↦ p i ω` is strictly increasing and `∑ 1 / p_i(ω)` diverges,
the *density* `|U_n| / M_n = ∏_{i < n} (1 - 1 / p_i)` tends to `0`, whereas the *count* `|U_n|`
tends to `+∞`. -/
theorem tendsto_uncoveredResidueDensity_zero {Ω : Type} {p a : ℕ → Ω → ℕ} {ω : Ω}
    (hp : ∀ i, Nat.Prime (p i ω)) (hmono : StrictMono (fun i => p i ω))
    (hdiv : ¬ Summable (fun i => (1 : ℝ) / (p i ω : ℝ))) :
    Tendsto (fun n => uncoveredResidueDensity p a n ω) atTop (nhds (0 : ℝ)) := by
  have hsum_atTop : Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / (p i ω : ℝ))
      atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => by positivity) |>.mp hdiv
  have hexp_zero :
      Tendsto (fun n => Real.exp (- ∑ i ∈ Finset.range n, (1 : ℝ) / (p i ω : ℝ)))
        atTop (nhds (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_atTop)
  refine squeeze_zero (fun n => by unfold uncoveredResidueDensity; positivity) (fun n => ?_)
    hexp_zero
  rw [uncoveredResidueDensity, uncoveredResidueCount_eq_prod hp hmono n,
    jointModulus_eq_prod_of_strictMono hp hmono n, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have hp_pos : (0 : ℝ) < (p i ω : ℝ) := by exact_mod_cast (hp i).pos
    have hp_sub : (0 : ℝ) ≤ ((p i ω - 1 : ℕ) : ℝ) := by positivity
    exact div_nonneg hp_sub hp_pos.le
  · have hp_pos : (0 : ℝ) < (p i ω : ℝ) := by exact_mod_cast (hp i).pos
    have hp1 : (1 : ℕ) ≤ p i ω := (hp i).one_le
    have hrew : ((p i ω - 1 : ℕ) : ℝ) / (p i ω : ℝ) = 1 - (1 : ℝ) / (p i ω : ℝ) := by
      rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hp_pos.ne']
    rw [hrew]
    linarith [Real.add_one_le_exp (-((1 : ℝ) / (p i ω : ℝ)))]

end DeterministicCRT

/-! ## 3. Explicit counterexample process -/

/-- `nthPrime k` is the `k`-th prime number (`nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

lemma nthPrime_prime (k : ℕ) : Nat.Prime (nthPrime k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma not_summable_nthPrime_inv : ¬ Summable (fun k : ℕ => (1 : ℝ) / (nthPrime k : ℝ)) := by
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun k => ⟨nthPrime k, nthPrime_prime k⟩
      invFun := fun q => Nat.count Nat.Prime q.1
      left_inv := fun k => Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
      right_inv := fun q => Subtype.ext (Nat.nth_count q.2) }
  intro h
  have h' : Summable ((fun q : Nat.Primes => (1 : ℝ) / (q : ℝ)) ∘ e) := h
  exact Nat.Primes.not_summable_one_div (e.summable_iff.mp h')

/-- At step `i`, the candidate prime set is the two-element block `{q_{2i}, q_{2i+1}}`. -/
noncomputable def primeBlock (i : ℕ) : Finset ℕ :=
  {nthPrime (2 * i), nthPrime (2 * i + 1)}

lemma primeBlock_card (i : ℕ) : (primeBlock i).card = 2 := by
  have hne : nthPrime (2 * i) ≠ nthPrime (2 * i + 1) :=
    (nthPrime_strictMono (by omega : 2 * i < 2 * i + 1)).ne
  simp [primeBlock, hne]

lemma primeBlock_prime {i q : ℕ} (hq : q ∈ primeBlock i) : Nat.Prime q := by
  simp only [primeBlock, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact nthPrime_prime (2 * i)
  · exact nthPrime_prime (2 * i + 1)

lemma primeBlock_covers {q : ℕ} (hq : Nat.Prime q) : ∃ i, q ∈ primeBlock i := by
  let k := Nat.count Nat.Prime q
  have hk : nthPrime k = q := Nat.nth_count hq
  refine ⟨k / 2, ?_⟩
  simp only [primeBlock, Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · left
    have : 2 * (k / 2) = k := by omega
    rw [this, hk]
  · right
    have : 2 * (k / 2) + 1 = k := by omega
    rw [this, hk]

/-- The finite set of valid prime-residue pairs at step `i`. -/
noncomputable def stepPairs (i : ℕ) : Finset (ℕ × ℕ) :=
  validPrimeResiduePairs (primeBlock i)

lemma mem_validPrimeResiduePairs {S : Finset ℕ} {x : ℕ × ℕ} :
    x ∈ validPrimeResiduePairs S ↔ x.1 ∈ S ∧ x.2 < x.1 := by
  rcases x with ⟨q, r⟩
  simp only [validPrimeResiduePairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨q', hq', r', hr', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨hq', hr'⟩
  · rintro ⟨hq, hr⟩
    exact ⟨q, hq, r, hr, rfl⟩

lemma stepPairs_nonempty (i : ℕ) : (stepPairs i).Nonempty := by
  refine ⟨(nthPrime (2 * i), 0), ?_⟩
  rw [stepPairs, mem_validPrimeResiduePairs]
  exact ⟨by simp [primeBlock], (nthPrime_prime (2 * i)).pos⟩

instance instNonemptyStepPairs (i : ℕ) : Nonempty ↥(stepPairs i) :=
  (stepPairs_nonempty i).to_subtype

/-- Step-`i` coordinate probability measure: uniform distribution on `↥(stepPairs i)`. -/
noncomputable def stepMeasure (i : ℕ) : Measure ↥(stepPairs i) :=
  uniformOn (Set.univ : Set ↥(stepPairs i))

instance instIsProbabilityMeasureStepMeasure (i : ℕ) :
    IsProbabilityMeasure (stepMeasure i) := by
  unfold stepMeasure
  infer_instance

/-- Sample space of the counterexample: infinite product `∏_{i : ℕ} ↥(stepPairs i)`. -/
abbrev CounterexampleSpace : Type :=
  ∀ i : ℕ, ↥(stepPairs i)

/-- Joint probability measure of the counterexample: infinite product of step uniform measures. -/
noncomputable def counterexampleMeasure : Measure CounterexampleSpace :=
  Measure.infinitePi stepMeasure

instance : IsProbabilityMeasure counterexampleMeasure := by
  unfold counterexampleMeasure
  infer_instance

/-- Chosen prime `p_i(ω)` at step `i`. -/
def counterexamplePrime (i : ℕ) (ω : CounterexampleSpace) : ℕ :=
  (ω i).1.1

/-- Chosen residue representative `a_i(ω) ∈ {0, ..., p_i(ω) - 1}` at step `i`. -/
def counterexampleResidue (i : ℕ) (ω : CounterexampleSpace) : ℕ :=
  (ω i).1.2

@[fun_prop]
lemma measurable_counterexamplePrime (i : ℕ) : Measurable (counterexamplePrime i) := by
  unfold counterexamplePrime
  fun_prop

@[fun_prop]
lemma measurable_counterexampleResidue (i : ℕ) : Measurable (counterexampleResidue i) := by
  unfold counterexampleResidue
  fun_prop

lemma counterexamplePrime_mem_block (i : ℕ) (ω : CounterexampleSpace) :
    counterexamplePrime i ω ∈ primeBlock i :=
  (mem_validPrimeResiduePairs.mp (ω i).2).1

lemma counterexamplePrime_prime (i : ℕ) (ω : CounterexampleSpace) :
    Nat.Prime (counterexamplePrime i ω) :=
  primeBlock_prime (counterexamplePrime_mem_block i ω)

lemma counterexampleResidue_lt (i : ℕ) (ω : CounterexampleSpace) :
    counterexampleResidue i ω < counterexamplePrime i ω :=
  (mem_validPrimeResiduePairs.mp (ω i).2).2

lemma counterexamplePrime_strictMono (ω : CounterexampleSpace) :
    StrictMono (fun i => counterexamplePrime i ω) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hi : counterexamplePrime i ω ≤ nthPrime (2 * i + 1) := by
    have hmem := counterexamplePrime_mem_block i ω
    simp only [primeBlock, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · rw [h]; exact (nthPrime_strictMono (by omega : 2 * i < 2 * i + 1)).le
    · rw [h]
  have hi1 : nthPrime (2 * (i + 1)) ≤ counterexamplePrime (i + 1) ω := by
    have hmem := counterexamplePrime_mem_block (i + 1) ω
    simp only [primeBlock, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · rw [h]
    · rw [h]; exact (nthPrime_strictMono (by omega : 2 * (i + 1) < 2 * (i + 1) + 1)).le
  exact lt_of_le_of_lt hi
    (lt_of_lt_of_le (nthPrime_strictMono (by omega : 2 * i + 1 < 2 * (i + 1))) hi1)

lemma counterexample_not_summable (ω : CounterexampleSpace) :
    ¬ Summable (fun i : ℕ => (1 : ℝ) / (counterexamplePrime i ω : ℝ)) := by
  intro hsum
  have hodd : Summable (fun i : ℕ => (1 : ℝ) / (nthPrime (2 * i + 1) : ℝ)) := by
    refine hsum.of_nonneg_of_le (fun i => by positivity) fun i => ?_
    have hle : counterexamplePrime i ω ≤ nthPrime (2 * i + 1) := by
      have hmem := counterexamplePrime_mem_block i ω
      simp only [primeBlock, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rw [h]; exact (nthPrime_strictMono (by omega : 2 * i < 2 * i + 1)).le
      · rw [h]
    have hpos : (0 : ℝ) < (counterexamplePrime i ω : ℝ) := by
      exact_mod_cast (counterexamplePrime_prime i ω).pos
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  have heven_shift : Summable (fun i : ℕ => (1 : ℝ) / (nthPrime (2 * (i + 1)) : ℝ)) := by
    refine hodd.of_nonneg_of_le (fun i => by positivity) fun i => ?_
    have hle : nthPrime (2 * i + 1) ≤ nthPrime (2 * (i + 1)) :=
      (nthPrime_strictMono (by omega : 2 * i + 1 < 2 * (i + 1))).le
    have hpos : (0 : ℝ) < (nthPrime (2 * i + 1) : ℝ) := by
      exact_mod_cast (nthPrime_prime (2 * i + 1)).pos
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  have heven : Summable (fun i : ℕ => (1 : ℝ) / (nthPrime (2 * i) : ℝ)) :=
    Summable.comp_nat_add (k := 1) (f := fun i : ℕ => (1 : ℝ) / (nthPrime (2 * i) : ℝ))
      heven_shift
  exact not_summable_nthPrime_inv (Summable.even_add_odd heven hodd)

lemma counterexample_map_pair (i : ℕ) :
    Measure.map (fun ω : CounterexampleSpace => (counterexamplePrime i ω, counterexampleResidue i ω))
      counterexampleMeasure =
    Measure.uniformOfFinset (stepPairs i) := by
  have hcomp :
      (fun ω : CounterexampleSpace => (counterexamplePrime i ω, counterexampleResidue i ω)) =
        Subtype.val ∘ (fun ω : CounterexampleSpace => ω i) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), counterexampleMeasure,
    Measure.infinitePi_map_eval stepMeasure i]
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x),
    Measure.uniformOfFinset_apply_singleton]
  by_cases hx : x ∈ stepPairs i
  · simp only [hx, ↓reduceIte]
    have hpre : (Subtype.val : ↥(stepPairs i) → ℕ × ℕ) ⁻¹' {x} = {(⟨x, hx⟩ : ↥(stepPairs i))} := by
      ext y
      simp [Subtype.ext_iff]
    rw [hpre, stepMeasure, uniformOn_univ, Measure.count_singleton, Fintype.card_coe, one_div]
  · simp only [hx, ↓reduceIte]
    have hpre : (Subtype.val : ↥(stepPairs i) → ℕ × ℕ) ⁻¹' {x} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hx (hy ▸ y.2)
    rw [hpre, measure_empty]

lemma counterexample_pair_prob (i : ℕ) (q r : ℕ) :
    counterexampleMeasure
      {ω | counterexamplePrime i ω = q ∧ counterexampleResidue i ω = r} =
    if q ∈ primeBlock i ∧ r < q then ((stepPairs i).card : ℝ≥0∞)⁻¹ else 0 := by
  have hset :
      {ω : CounterexampleSpace | counterexamplePrime i ω = q ∧ counterexampleResidue i ω = r} =
        (fun ω : CounterexampleSpace => (counterexamplePrime i ω, counterexampleResidue i ω)) ⁻¹'
          {(q, r)} := by
    ext ω
    simp [Prod.ext_iff]
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton (q, r)),
    counterexample_map_pair i, Measure.uniformOfFinset_apply_singleton]
  have hmem : (q, r) ∈ stepPairs i ↔ q ∈ primeBlock i ∧ r < q := by
    simpa [stepPairs] using (mem_validPrimeResiduePairs (S := primeBlock i) (x := (q, r)))
  by_cases hqr : q ∈ primeBlock i ∧ r < q
  · have hqr' : (q, r) ∈ stepPairs i := hmem.mpr hqr
    simp [hqr, hqr']
  · have hqr' : (q, r) ∉ stepPairs i := fun h => hqr (hmem.mp h)
    simp [hqr, hqr']

lemma counterexample_prime_prob (i : ℕ) (q : ℕ) :
    counterexampleMeasure {ω | counterexamplePrime i ω = q} =
    if q ∈ primeBlock i then (q : ℝ≥0∞) * ((stepPairs i).card : ℝ≥0∞)⁻¹ else 0 := by
  set T : Finset (ℕ × ℕ) := (Finset.range q).image (fun r => (q, r))
  have hset :
      {ω : CounterexampleSpace | counterexamplePrime i ω = q} =
        (fun ω : CounterexampleSpace => (counterexamplePrime i ω, counterexampleResidue i ω)) ⁻¹'
          (T : Set (ℕ × ℕ)) := by
    ext ω
    simp only [T, Set.mem_preimage, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    change counterexamplePrime i ω = q ↔ _
    constructor
    · intro hq
      exact ⟨counterexampleResidue i ω, hq ▸ counterexampleResidue_lt i ω, hq.symm, rfl⟩
    · rintro ⟨r, _, hq, _⟩
      exact hq.symm
  have hTcard : T.card = q := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  rw [hset, ← Measure.map_apply (by fun_prop) T.measurableSet,
    counterexample_map_pair i, Measure.uniformOfFinset_apply]
  by_cases hq : q ∈ primeBlock i
  · simp only [hq, ↓reduceIte]
    have hsub : ∀ {inst : DecidablePred (fun x => x ∈ (T : Set (ℕ × ℕ)))},
        @Finset.filter (ℕ × ℕ) (fun x => x ∈ (T : Set (ℕ × ℕ))) inst (stepPairs i) = T := by
      intro _
      ext ⟨q', r'⟩
      simp only [T, Finset.mem_filter, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq, stepPairs, mem_validPrimeResiduePairs]
      constructor
      · rintro ⟨_, r, hr, rfl, rfl⟩
        exact ⟨r, hr, rfl, rfl⟩
      · rintro ⟨r, hr, rfl, rfl⟩
        exact ⟨⟨hq, hr⟩, r, hr, rfl, rfl⟩
    rw [hsub, hTcard, ENNReal.div_eq_inv_mul, mul_comm]
  · simp only [hq, ↓reduceIte]
    have hemp : ∀ {inst : DecidablePred (fun x => x ∈ (T : Set (ℕ × ℕ)))},
        @Finset.filter (ℕ × ℕ) (fun x => x ∈ (T : Set (ℕ × ℕ))) inst (stepPairs i) = ∅ := by
      intro _
      ext ⟨q', r'⟩
      simp only [T, Finset.mem_filter, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq, stepPairs, mem_validPrimeResiduePairs, Finset.notMem_empty, iff_false,
        not_and]
      rintro ⟨hq', _⟩ ⟨r, _, rfl, rfl⟩
      exact hq hq'
    rw [hemp, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

lemma counterexample_isStepUniform :
    IsStepUniformPrimeCovering counterexampleMeasure
      counterexamplePrime counterexampleResidue primeBlock where
  isProb := inferInstance
  measurable_p := measurable_counterexamplePrime
  measurable_a := measurable_counterexampleResidue
  prime_p := counterexamplePrime_prime
  lt_a := counterexampleResidue_lt
  indep_pairs := by
    change iIndepFun (fun i (ω : CounterexampleSpace) => (ω i).1)
      (Measure.infinitePi stepMeasure)
    exact iIndepFun_infinitePi (P := stepMeasure)
      (X := fun i (u : ↥(stepPairs i)) => u.1) (by fun_prop)
  ranges_over_primes := fun q hq => by
    obtain ⟨i, hi⟩ := primeBlock_covers hq
    refine ⟨i, ?_⟩
    rw [counterexample_prime_prob]
    simp only [hi, ↓reduceIte]
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hcard_ne_top : ((stepPairs i).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact mul_ne_zero hq0 (ENNReal.inv_ne_zero.mpr hcard_ne_top)
  uniform_residue := fun i q hq r hr => by
    rw [counterexample_pair_prob, counterexample_prime_prob]
    by_cases hmem : q ∈ primeBlock i
    · simp only [hmem, hr, and_self, ↓reduceIte]
      have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
      rw [mul_comm, ENNReal.mul_div_cancel_right hq0 hq_top]
    · simp only [hmem, false_and, ↓reduceIte, ENNReal.zero_div]
  card_two_le := fun i => (primeBlock_card i).ge
  primes_mem := fun _ _ hq => primeBlock_prime hq
  mem_support := counterexamplePrime_mem_block
  covers_primes := fun _ hq => primeBlock_covers hq
  step_uniform := counterexample_map_pair

/-! ## 4. Main theorem: Disproof of Conjecture 00000000143 -/

/-- Even under the strengthened step-wise uniform hypothesis (with `|S_i| ≥ 2` primes per step
and `⋃_i S_i` covering all primes), the conjecture fails. -/
theorem not_conjecture143_stepUniform :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (p a : ℕ → Ω → ℕ)
        (S : ℕ → Finset ℕ),
        IsStepUniformPrimeCovering μ p a S →
          ((∀ᵐ ω ∂μ,
              Tendsto (fun n => (uncoveredResidueCount p a n ω : ℝ)) atTop (nhds (0 : ℝ))) ↔
            (∀ᵐ ω ∂μ, ¬ Summable (fun i => (1 : ℝ) / (p i ω : ℝ))))) := by
  intro h
  have hiff :=
    h CounterexampleSpace counterexampleMeasure counterexamplePrime counterexampleResidue
      primeBlock counterexample_isStepUniform
  have hrhs : ∀ᵐ ω ∂counterexampleMeasure,
      ¬ Summable (fun i => (1 : ℝ) / (counterexamplePrime i ω : ℝ)) :=
    Eventually.of_forall counterexample_not_summable
  have hlhs : ∀ᵐ ω ∂counterexampleMeasure,
      Tendsto (fun n => (uncoveredResidueCount counterexamplePrime counterexampleResidue n ω : ℝ))
        atTop (nhds (0 : ℝ)) :=
    hiff.mpr hrhs
  have hnot : ∀ ω : CounterexampleSpace,
      ¬ Tendsto
          (fun n => (uncoveredResidueCount counterexamplePrime counterexampleResidue n ω : ℝ))
          atTop (nhds (0 : ℝ)) :=
    fun ω => not_tendsto_uncoveredResidueCount_zero
      (fun i => counterexamplePrime_prime i ω)
      (counterexamplePrime_strictMono ω)
  have hfalse : ∀ᵐ _ : CounterexampleSpace ∂counterexampleMeasure, False :=
    hlhs.mono fun ω hω => hnot ω hω
  rw [ae_iff] at hfalse
  simp at hfalse

/-- The pointwise almost-sure equivalence variant (`∀ᵐ ω, (|U_n(ω)| → 0 ↔ ¬ Summable (1/p_i(ω)))`)
is also false on the same counterexample. -/
theorem not_conjecture143_pointwise :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (p a : ℕ → Ω → ℕ),
        IsRandomPrimeCovering μ p a →
          ∀ᵐ ω ∂μ,
            (Tendsto (fun n => (uncoveredResidueCount p a n ω : ℝ)) atTop (nhds (0 : ℝ)) ↔
              ¬ Summable (fun i => (1 : ℝ) / (p i ω : ℝ)))) := by
  intro h
  have hae :=
    h CounterexampleSpace counterexampleMeasure counterexamplePrime counterexampleResidue
      counterexample_isStepUniform.toIsRandomPrimeCovering
  have hfalse : ∀ᵐ _ : CounterexampleSpace ∂counterexampleMeasure, False :=
    hae.mono fun ω hiff =>
      not_tendsto_uncoveredResidueCount_zero
        (fun i => counterexamplePrime_prime i ω)
        (counterexamplePrime_strictMono ω)
        (hiff.mpr (counterexample_not_summable ω))
  rw [ae_iff] at hfalse
  simp at hfalse

/-- **Main Theorem**: Conjecture 00000000143 is false. -/
theorem main : ¬ Conjecture143 := by
  intro h
  exact not_conjecture143_stepUniform fun Ω _ μ p a _ hstep =>
    h Ω μ p a hstep.toIsRandomPrimeCovering

end TLMC.P00000000143
