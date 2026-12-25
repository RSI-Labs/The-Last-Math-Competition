/-
Conjecture 00000000002 — Beatty prime asymptotics.

Basic definitions and the elementary "dyadic window" analysis.

* `BeattyMem α β p` : `p` occurs in the Beatty sequence `n ↦ ⌊n α + β⌋` (`n ≥ 1`).
* `primeCountBeatty α β N` : number of primes `p ≤ N` in that sequence.
* `piAP N q a` : number of primes `p ≤ N` with `p ≡ a [MOD q]`.
* `li`, `err` : the expected main term `li x / α` and the error term.

The key elementary fact (`beattyMem_of_dyadic`): if `θ = B / 2^n + ρ / 2^n` with `B` odd, `ρ > 0`
small, then every odd prime `p` with `(p*B) % 2^n ≥ 2^n - B` lies in the Beatty sequence of
`α = 1/θ`.  Inside such a "window" the Beatty sequence is exactly periodic modulo `2^n`.
-/
import Mathlib

namespace TLMC.P00000000002

open Filter Topology
open Finset

/-- `p` occurs in the Beatty sequence `n ↦ ⌊n α + β⌋` (indexed by integers `n ≥ 1`). -/
noncomputable def BeattyMem (α β : ℝ) (p : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ⌊(n : ℝ) * α + β⌋ = (p : ℤ)

open scoped Classical in
/-- Number of primes `p ≤ N` occurring in the Beatty sequence with parameters `α, β`. -/
noncomputable def primeCountBeatty (α β : ℝ) (N : ℕ) : ℕ :=
  #{p ∈ Finset.Ioc 0 N | p.Prime ∧ BeattyMem α β p}

/-- Number of primes `p ≤ N` with `p ≡ a [MOD q]` (with its computational decidability instance,
so that it matches the statement of `Nat.isEquivalent_card_prime_modEq`). -/
def piAP (N q a : ℕ) : ℕ := #{p ∈ Finset.Ioc 0 N | p.Prime ∧ p ≡ a [MOD q]}

open scoped Classical

/-- The offset logarithmic integral `∫₂ˣ dt / log t`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The error term of the conjecture: prime count minus `li x / α`. -/
noncomputable def err (α β : ℝ) (x : ℝ) : ℝ :=
  (primeCountBeatty α β ⌊x⌋₊ : ℝ) - li x / α

/-! ### Membership in the Beatty sequence inside a dyadic window -/

/-- **Dyadic window membership.**  Let `θ = (B + ρ) / 2^n` with `ρ > 0`.  If `p` is an integer with
`p ρ < 1` and `2^n ≤ B + (p*B) % 2^n`, then `p` lies in the Beatty sequence of `α = θ⁻¹`. -/
lemma beattyMem_of_dyadic {θ : ℝ} {n B p : ℕ} {ρ : ℝ}
    (hθ : θ * (2 : ℝ) ^ n = B + ρ) (hρ : 0 < ρ) (hρp : (p : ℝ) * ρ < 1)
    (hs : 2 ^ n ≤ B + (p * B) % 2 ^ n) : BeattyMem θ⁻¹ 0 p := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hBρ : (0 : ℝ) < B + ρ := by positivity
  have hθpos : 0 < θ := by
    by_contra! h
    have hnp : θ * (2 : ℝ) ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h2.le
    rw [hθ] at hnp
    linarith
  have hθ' : θ = (B + ρ) / (2 : ℝ) ^ n := (eq_div_iff h2.ne').2 hθ
  set s := (p * B) % 2 ^ n with hsdef
  set j := p * B / 2 ^ n with hjdef
  have hpB : s + 2 ^ n * j = p * B := Nat.mod_add_div _ _
  have hs0 : s < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hs0' : (s : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hs0
  have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
  have hkey : (j : ℝ) * (2 : ℝ) ^ n = (p : ℝ) * (B : ℝ) - s := by
    have : ((s + 2 ^ n * j : ℕ) : ℝ) = (p * B : ℕ) := by exact_mod_cast hpB
    push_cast at this
    linarith
  have hj1 : ((j : ℝ) + 1) * (2 : ℝ) ^ n = (j : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by ring
  have hpB' : (p : ℝ) * ((B : ℝ) + ρ) = (p : ℝ) * (B : ℝ) + (p : ℝ) * ρ := by ring
  have hpB'' : ((p : ℝ) + 1) * ((B : ℝ) + ρ) =
      (p : ℝ) * (B : ℝ) + (B : ℝ) + ((p : ℝ) + 1) * ρ := by ring
  have hBsn : (2 : ℝ) ^ n ≤ (B : ℝ) + s := by
    have : ((2 ^ n : ℕ) : ℝ) ≤ ((B + s : ℕ) : ℝ) := by exact_mod_cast hs
    rw [h2n] at this
    simpa using this
  have hlow : (p : ℝ) * θ < (j : ℝ) + 1 := by
    rw [hθ', ← mul_div_assoc, div_lt_iff₀ h2, hpB', hj1]
    linarith
  have hup : (j : ℝ) + 1 < ((p : ℝ) + 1) * θ := by
    rw [hθ', ← mul_div_assoc, lt_div_iff₀ h2, hpB'', hj1]
    have : (0 : ℝ) < ((p : ℝ) + 1) * ρ := by positivity
    linarith
  have hJ : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by simp
  have hP : ((p : ℤ) : ℝ) = (p : ℝ) := by simp
  refine ⟨j + 1, Nat.succ_pos _, ?_⟩
  rw [Int.floor_eq_iff]
  constructor
  · have h1 : ((p : ℤ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / θ := by
      rw [hP, hJ, le_div_iff₀ hθpos]
      exact hlow.le
    rw [← div_eq_mul_inv, add_zero]
    exact h1
  · have h1 : ((j + 1 : ℕ) : ℝ) / θ < ((p : ℤ) : ℝ) + 1 := by
      rw [hJ, hP, div_lt_iff₀ hθpos]
      exact hup
    rw [← div_eq_mul_inv, add_zero]
    exact h1

/-- Inside a dyadic window, the odd primes `p` with `2^n ≤ B + (p*B) % 2^n` all lie in the
Beatty sequence of `θ⁻¹`, so the prime count of the Beatty sequence is at least the cardinality
of this (explicitly periodic) set. -/
lemma primeCountBeatty_ge_of_dyadic {θ : ℝ} {n B N : ℕ} {ρ : ℝ}
    (hθ : θ * (2 : ℝ) ^ n = B + ρ) (hρ : 0 < ρ) (hρN : (N : ℝ) * ρ < 1) :
    #{p ∈ Finset.Ioc 0 N | p.Prime ∧ Odd p ∧ 2 ^ n ≤ B + (p * B) % 2 ^ n} ≤
      primeCountBeatty θ⁻¹ 0 N := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  obtain ⟨⟨hp0, hpN⟩, hprime, hodd, hs⟩ := hp
  refine ⟨⟨hp0, hpN⟩, hprime, ?_⟩
  refine beattyMem_of_dyadic hθ hρ ?_ hs
  calc (p : ℝ) * ρ ≤ (N : ℝ) * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpN) hρ.le
    _ < 1 := hρN

/-! ### The residue classes of the dyadic window -/

lemma exists_mod_inverse (B n : ℕ) (hB : Odd B) (hn : 1 ≤ n) : ∃ c, B * c % 2 ^ n = 1 := by
  have hcop : Nat.Coprime B (2 ^ n) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < n), Nat.coprime_two_right]
    exact hB
  have hg : Nat.gcd B (2 ^ n) = 1 := hcop.gcd_eq_one
  have hk : Nat.gcd B (2 ^ n) < 2 ^ n := by
    rw [hg]; exact Nat.one_lt_two_pow (by omega)
  obtain ⟨c, _, hc⟩ := Nat.exists_mul_mod_eq_gcd hk
  exact ⟨c, by omega⟩

/-- `2` divides `2^n` for `n ≥ 1`. -/
lemma two_dvd_two_pow {n : ℕ} (hn : 1 ≤ n) : (2 : ℕ) ∣ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.pow_succ, mul_comm]
  exact dvd_mul_right 2 (2 ^ m)

/-- Reducing a number modulo `2^n` (`n ≥ 1`) does not change its parity. -/
lemma mod_two_pow_mod_two {x n : ℕ} (hn : 1 ≤ n) : x % 2 ^ n % 2 = x % 2 :=
  Nat.mod_mod_of_dvd _ (two_dvd_two_pow hn)

/-- The odd residues in `[2^n - B, 2^n)` number `(B + 1) / 2` when `B` is odd. -/
lemma card_odd_window (n B : ℕ) (hn : 1 ≤ n) (hB : B < 2 ^ n) (hBodd : Odd B) :
    #{s ∈ Finset.Ico 0 (2 ^ n) | Odd s ∧ 2 ^ n - B ≤ s} = (B + 1) / 2 := by
  classical
  have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hBodd
  have h2mod : (2 ^ n) % 2 = (0 : ℕ) := Nat.mod_eq_zero_of_dvd (two_dvd_two_pow hn)
  have hB1 : 1 ≤ B := by omega
  have hLmod : (2 ^ n - B) % 2 = 1 := by omega
  have h2mul : 2 * ((B - 1) / 2) = B - 1 := by
    have := Nat.div_add_mod (B - 1) 2
    omega
  symm
  calc (B + 1) / 2 = ((B - 1) / 2) + 1 := by omega
    _ = #(Finset.Icc 0 ((B - 1) / 2)) := by
      rw [Nat.card_Icc]; simp
    _ = #{s ∈ Finset.Ico 0 (2 ^ n) | Odd s ∧ 2 ^ n - B ≤ s} := by
      apply Finset.card_bij (fun k _ => (2 ^ n - B) + 2 * k)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.mem_Ico]
        have hLlt : 2 ^ n - B < 2 ^ n := Nat.sub_lt h2pos hB1
        refine ⟨by omega, ?_, ?_⟩
        · rw [Nat.odd_iff]; omega
        · have : (2 ^ n - B) + 2 * k ≤ (2 ^ n - B) + 2 * ((B - 1) / 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hk.2) _
          omega
      · intro k₁ _ k₂ _ h
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ico] at hs
        have hsmod : s % 2 = 1 := Nat.odd_iff.1 hs.2.1
        have hseven' : 2 * ((s - (2 ^ n - B)) / 2) = s - (2 ^ n - B) := by
          have := Nat.div_add_mod (s - (2 ^ n - B)) 2
          omega
        have hsub : s - (2 ^ n - B) ≤ (2 ^ n - 1) - (2 ^ n - B) := by omega
        have hsub' : ((2 ^ n - 1) - (2 ^ n - B)) = B - 1 := by omega
        refine ⟨(s - (2 ^ n - B)) / 2, ?_, ?_⟩
        · simp only [Finset.mem_Icc]
          have : (s - (2 ^ n - B)) / 2 ≤ ((2 ^ n - 1) - (2 ^ n - B)) / 2 :=
            Nat.div_le_div_right hsub
          omega
        · omega

/-- The residues `a mod 2^n` with `2^n ≤ B + (a*B) % 2^n` number `(B + 1) / 2` when `B` is odd
and `B < 2^n`: multiplication by `B` is a bijection of the residues modulo `2^n`. -/
lemma card_residues (n B : ℕ) (hn : 1 ≤ n) (hB : B < 2 ^ n) (hBodd : Odd B) :
    #{a ∈ Finset.Ico 0 (2 ^ n) | Odd a ∧ 2 ^ n ≤ B + (a * B) % 2 ^ n} = (B + 1) / 2 := by
  classical
  obtain ⟨c, hc⟩ := exists_mod_inverse B n hBodd hn
  have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hBodd
  have hdvd : (2 : ℕ) ∣ 2 ^ n := two_dvd_two_pow hn
  have hBc : B * c ≡ 1 [MOD 2 ^ n] := by
    rw [Nat.ModEq, hc, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  -- for s in the odd window, the preimage is (s * c) % 2^n
  have hpre : ∀ s : ℕ, s < 2 ^ n → (s * c) % 2 ^ n * B % 2 ^ n = s := by
    intro s hs2
    have h1 : (s * c) % 2 ^ n * B ≡ s * c * B [MOD 2 ^ n] :=
      (Nat.mod_modEq (s * c) (2 ^ n)).mul_right B
    have h2 : s * c * B ≡ s * (B * c) [MOD 2 ^ n] := by rw [Nat.ModEq]; ring_nf
    have h3 : s * (B * c) ≡ s * 1 [MOD 2 ^ n] := (Nat.ModEq.refl s).mul hBc
    have h4 : s * c * B ≡ s [MOD 2 ^ n] := by
      refine (h2.trans h3).trans ?_
      rw [Nat.ModEq, mul_one, Nat.mod_eq_of_lt hs2]
    have h5 : (s * c) % 2 ^ n * B ≡ s [MOD 2 ^ n] := h1.trans h4
    have h5' : (s * c) % 2 ^ n * B % 2 ^ n = s % 2 ^ n := h5
    rw [h5', Nat.mod_eq_of_lt hs2]
  have hpreodd : ∀ s : ℕ, s < 2 ^ n → Odd s → Odd ((s * c) % 2 ^ n) := by
    intro s hs2 hsodd
    have hcongr : (s * c) % 2 ^ n * B % 2 ^ n = s % 2 ^ n := by
      rw [hpre s hs2, Nat.mod_eq_of_lt hs2]
    have h2' : ((s * c) % 2 ^ n * B) % 2 = s % 2 := Nat.ModEq.of_dvd hdvd hcongr
    rw [Nat.mul_mod, hBmod, mul_one, Nat.mod_mod_of_dvd _ (dvd_refl 2),
      Nat.odd_iff.1 hsodd] at h2'
    rw [Nat.odd_iff, h2']
  rw [← card_odd_window n B hn hB hBodd]
  apply Finset.card_bij (fun a _ => (a * B) % 2 ^ n)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨_, ha2⟩, hodd, hle⟩ := ha
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.zero_le _, Nat.mod_lt _ h2pos⟩, ?_, by omega⟩
    rw [Nat.odd_iff, mod_two_pow_mod_two hn, Nat.odd_mul_odd (Nat.odd_iff.1 hodd) hBmod]
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
    have h1 : a₁ * B ≡ a₂ * B [MOD 2 ^ n] := h
    have h2 : a₁ * B * c ≡ a₂ * B * c [MOD 2 ^ n] := h1.mul_right c
    have h3₁ : a₁ * B * c ≡ a₁ [MOD 2 ^ n] := by
      have : a₁ * (B * c) ≡ a₁ * 1 [MOD 2 ^ n] := (Nat.ModEq.refl a₁).mul hBc
      simpa [mul_assoc] using this
    have h3₂ : a₂ * B * c ≡ a₂ [MOD 2 ^ n] := by
      have : a₂ * (B * c) ≡ a₂ * 1 [MOD 2 ^ n] := (Nat.ModEq.refl a₂).mul hBc
      simpa [mul_assoc] using this
    have h3 : a₁ ≡ a₂ [MOD 2 ^ n] := (h3₁.symm.trans h2).trans h3₂
    rw [Nat.ModEq] at h3
    rw [Nat.mod_eq_of_lt ha₁.1.2, Nat.mod_eq_of_lt ha₂.1.2] at h3
    exact h3
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    obtain ⟨⟨_, hs2⟩, hsodd, hsle⟩ := hs
    refine ⟨(s * c) % 2 ^ n, ?_, hpre s hs2⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, Nat.mod_lt _ h2pos⟩, hpreodd s hs2 hsodd,
      by rw [hpre s hs2]; omega⟩

/-- **Decomposition of the window.**  The odd primes `p ≤ N` with `2^n ≤ B + (p*B) % 2^n` split
according to `p % 2^n` into the residue classes `a` with `2^n ≤ B + (a*B) % 2^n`. -/
lemma window_decompose (N n B : ℕ) (hn : 1 ≤ n) :
    #{p ∈ Finset.Ioc 0 N | p.Prime ∧ Odd p ∧ 2 ^ n ≤ B + (p * B) % 2 ^ n} =
      ∑ a ∈ {a ∈ Finset.Ico 0 (2 ^ n) | Odd a ∧ 2 ^ n ≤ B + (a * B) % 2 ^ n},
        piAP N (2 ^ n) a := by
  classical
  have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hmod : ∀ p : ℕ, (p * B) % 2 ^ n = (p % 2 ^ n * B) % 2 ^ n := fun p =>
    ((Nat.mod_modEq p (2 ^ n)).mul_right B).symm
  set A : Finset ℕ := {a ∈ Finset.Ico 0 (2 ^ n) | Odd a ∧ 2 ^ n ≤ B + (a * B) % 2 ^ n} with hA
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p % 2 ^ n) (t := A)]
  · apply Finset.sum_congr rfl
    intro a ha
    simp only [hA, Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨_, ha2⟩, haodd, hale⟩ := ha
    have heq : {p ∈ ({p ∈ Finset.Ioc 0 N | p.Prime ∧ Odd p ∧ 2 ^ n ≤ B + (p * B) % 2 ^ n}) |
                  p % 2 ^ n = a} = {p ∈ Finset.Ioc 0 N | p.Prime ∧ p ≡ a [MOD 2 ^ n]} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hp0, hpN⟩, hprime, hodd, hle⟩, hpa⟩
        refine ⟨⟨hp0, hpN⟩, hprime, ?_⟩
        rw [Nat.ModEq, hpa, Nat.mod_eq_of_lt ha2]
      · rintro ⟨⟨hp0, hpN⟩, hprime, hpa⟩
        have hpa' : p % 2 ^ n = a % 2 ^ n := hpa
        rw [Nat.mod_eq_of_lt ha2] at hpa'
        refine ⟨⟨⟨hp0, hpN⟩, hprime, ?_, ?_⟩, hpa'⟩
        · rw [Nat.odd_iff, ← mod_two_pow_mod_two hn, hpa', Nat.odd_iff.1 haodd]
        · rw [hmod p, hpa']
          exact hale
    rw [heq]
    rfl
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨_, _⟩, _, hodd, hle⟩ := hp
    simp only [Finset.mem_coe, hA, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.zero_le _, Nat.mod_lt _ h2pos⟩, ?_, ?_⟩
    · rw [Nat.odd_iff, mod_two_pow_mod_two hn, Nat.odd_iff.1 hodd]
    · rw [← hmod p]
      exact hle

/-! ### The prime number theorem in arithmetic progressions modulo `2^n` -/

/-- **Uniform PNT in APs modulo `2^n`.**  There is a threshold function `X` such that for all
`n ≥ 1`, all `x ≥ X n` and all odd `a`, the number of primes `p ≤ x` with `p ≡ a [MOD 2^n]` is
at least `(1 - 2^-(2n+4)) · x / (2^(n-1) log x)`.  This is Mathlib's
`Nat.isEquivalent_card_prime_modEq` with `φ(2^n) = 2^(n-1)`, made uniform in `a`. -/
lemma exists_ap_threshold : ∃ X : ℕ → ℝ, (∀ n, 3 ≤ X n) ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, X n ≤ x →
    ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ) := by
  have key : ∀ n : ℕ, 1 ≤ n → ∀ᶠ x in atTop, ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ) := by
    intro n hn
    have hall : ∀ᶠ x : ℝ in atTop, ∀ a ∈ (Finset.Ico 0 (2 ^ n)).filter (fun a => Odd a),
        (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
          ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ) := by
      rw [Filter.eventually_all_finset]
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha
      obtain ⟨⟨_, ha2⟩, haodd⟩ := ha
      have hcop : a.Coprime (2 ^ n) := by
        rw [Nat.coprime_pow_right_iff (by omega : 0 < n), Nat.coprime_two_right]
        exact haodd
      have h := Nat.isEquivalent_card_prime_modEq (q := 2 ^ n) (a := a) hcop
      have hφ : ((2 ^ n).totient : ℝ) = ((2 ^ (n - 1) : ℕ) : ℝ) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp
      rw [hφ] at h
      have hz : ∀ᶠ x in atTop,
          (fun x : ℝ => x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) x ≠ 0 := by
        filter_upwards [eventually_gt_atTop 1] with x hx
        have : (0 : ℝ) < Real.log x := Real.log_pos hx
        positivity
      rw [Asymptotics.isEquivalent_iff_tendsto_one hz] at h
      have hev := h.eventually_const_le (show 1 - (1 / 2 : ℝ) ^ (2 * n + 4) < 1 by
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * n + 4) := by positivity
        have : (1 / 2 : ℝ) ^ (2 * n + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith)
      filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
      have hv : (0 : ℝ) < x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x) := by positivity
      have h := (le_div_iff₀ hv).1 hx
      have hfun : (fun x : ℝ => ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ)) =
          (fun x : ℝ => ((#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | Nat.Prime p ∧ p ≡ a [MOD 2 ^ n]} : ℕ) : ℝ)) := by
        rfl
      rw [← hfun] at hx
      have h := (le_div_iff₀ hv).1 hx
      exact h
    filter_upwards [hall] with x hx a haodd ha2
    exact hx a (by simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨Nat.zero_le _, ha2⟩, haodd⟩)
  have ex : ∀ n : ℕ, ∃ T : ℝ, 3 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ a : ℕ, Odd a → a < 2 ^ n →
      (1 - (1 / 2 : ℝ) ^ (2 * n + 4)) * (x / (((2 ^ (n - 1) : ℕ) : ℝ) * Real.log x)) ≤
        ((piAP ⌊x⌋₊ (2 ^ n) a : ℕ) : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨3, le_rfl, fun x _ a ha ha2 => ?_⟩
      simp only [Nat.pow_zero, Nat.lt_one_iff] at ha2
      subst ha2
      simp at ha
    · obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (key n (by omega))
      refine ⟨max 3 M, le_max_left _ _, fun x hx => hM x (le_trans (le_max_right _ _) hx)⟩
  choose X hX1 hX2 using ex
  refine ⟨X, hX1, ?_⟩
  intro n hn x hx a ha ha2
  exact hX2 n x hx a ha ha2


/-! ### The window lower bound -/

/-- **Window lower bound.**  If `θ·2^n = B + ρ` with `B` odd, `B < 2^n`, `0 < ρ` and `Nρ < 1`,
then every residue class `a mod 2^n` counted in the window contributes, so the Beatty prime
count of `θ⁻¹` is at least `((B+1)/2) · κ` whenever each admissible class contains at least `κ`
primes `≤ N`. -/
lemma primeCountBeatty_window_lower {θ : ℝ} {n B N : ℕ} {ρ κ : ℝ}
    (hθ : θ * (2 : ℝ) ^ n = B + ρ) (hρ : 0 < ρ) (hρN : (N : ℝ) * ρ < 1)
    (hB : B < 2 ^ n) (hBodd : Odd B) (hn : 1 ≤ n)
    (hκ : ∀ a : ℕ, Odd a → a < 2 ^ n → κ ≤ (piAP N (2 ^ n) a : ℝ)) :
    (((B + 1) / 2 : ℕ) : ℝ) * κ ≤ (primeCountBeatty θ⁻¹ 0 N : ℝ) := by
  classical
  set A : Finset ℕ := {a ∈ Finset.Ico 0 (2 ^ n) | Odd a ∧ 2 ^ n ≤ B + (a * B) % 2 ^ n} with hA
  set T : Finset ℕ := {p ∈ Finset.Ioc 0 N | p.Prime ∧ Odd p ∧ 2 ^ n ≤ B + (p * B) % 2 ^ n} with hT
  have h1 : (((B + 1) / 2 : ℕ) : ℝ) * κ = ∑ a ∈ A, κ := by
    rw [Finset.sum_const, nsmul_eq_mul, hA, card_residues n B hn hB hBodd]
  have h2 : ∑ a ∈ A, κ ≤ ∑ a ∈ A, (piAP N (2 ^ n) a : ℝ) := by
    apply Finset.sum_le_sum
    intro a ha
    simp only [hA, Finset.mem_filter, Finset.mem_Ico] at ha
    exact hκ a ha.2.1 ha.1.2
  have h3 : ∑ a ∈ A, (piAP N (2 ^ n) a : ℝ) = ((#T : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, hA, hT]
    exact_mod_cast (window_decompose N n B hn).symm
  calc (((B + 1) / 2 : ℕ) : ℝ) * κ = ∑ a ∈ A, κ := h1
    _ ≤ ∑ a ∈ A, (piAP N (2 ^ n) a : ℝ) := h2
    _ = ((#T : ℕ) : ℝ) := h3
    _ ≤ (primeCountBeatty θ⁻¹ 0 N : ℝ) := by exact_mod_cast primeCountBeatty_ge_of_dyadic hθ hρ hρN


end TLMC.P00000000002
