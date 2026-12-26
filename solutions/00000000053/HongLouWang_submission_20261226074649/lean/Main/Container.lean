module

public import Mathlib

@[expose] public section

/-! Finite containers for relations with a lower bound on the maximum degree. -/

namespace TLMC.P00000000053

open Finset

private def CoversIndependent {V : Type} (R : V → V → Prop) (S : Finset V)
    (C : Finset (Finset V)) : Prop :=
  ∀ A : Finset V, A ⊆ S → (∀ v ∈ A, ∀ w ∈ A, ¬ R v w) → ∃ T ∈ C, A ⊆ T

/-- Scan high-degree vertices until finding one in the independent set. In that
case all its out-neighbors can be deleted, and otherwise the vertex can be deleted. -/
private theorem containerStep {V : Type} (R : V → V → Prop) [DecidableRel R] (m d : ℕ)
    (hd : ∀ S : Finset V, m ≤ S.card → ∃ v ∈ S, S.card ≤ d * (S.filter (R v)).card)
    (S : Finset V) :
    ∃ C : Finset (Finset V), C.card ≤ S.card + 1 ∧
      (∀ T ∈ C, T.card ≤ S.card ∧ (m < T.card → (d + 1) * T.card ≤ d * S.card)) ∧
      CoversIndependent R S C := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ m
    · refine ⟨{S}, by simp, ?_, fun A hA _ ↦ ⟨S, mem_singleton_self _, hA⟩⟩
      intro T hT
      obtain rfl := mem_singleton.mp hT
      exact ⟨le_rfl, fun ht ↦ (not_lt.mpr h ht).elim⟩
    obtain ⟨v, hv, hdeg⟩ := hd S (le_of_not_ge h)
    obtain ⟨C, hC, hsize, hcover⟩ := ih (S.erase v) (erase_ssubset hv)
    let B := S.filter fun w ↦ ¬ R v w
    have hB : (S.filter (R v)).card + B.card = S.card :=
      card_filter_add_card_filter_not (R v)
    have he := card_erase_add_one hv
    refine ⟨insert B C, (card_insert_le _ _).trans (by omega), ?_, ?_⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl | ht
      · have hsmall : B.card ≤ S.card := card_filter_le _ _
        refine ⟨hsmall, fun _ ↦ ?_⟩
        rw [← hB, mul_add, add_mul, one_mul]
        exact (Nat.add_le_add_left (hsmall.trans hdeg) _).trans_eq (Nat.add_comm _ _)
      · obtain ⟨ht₁, ht₂⟩ := hsize T ht
        exact ⟨by omega, fun hlarge ↦ (ht₂ hlarge).trans (Nat.mul_le_mul_left _ (by omega))⟩
    · intro A hA hind
      by_cases ha : v ∈ A
      · exact ⟨B, mem_insert_self _ _, fun w hw ↦ mem_filter.mpr ⟨hA hw, hind v ha w hw⟩⟩
      obtain ⟨T, ht, hsub⟩ := hcover A (subset_erase.mpr ⟨hA, ha⟩) hind
      exact ⟨T, mem_insert_of_mem ht, hsub⟩

/-- After each step only the containers still above the threshold need to satisfy
geometric decay. All estimates are kept in natural numbers. -/
private theorem containerIterate {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (m d : ℕ) (hd : ∀ S : Finset V, m ≤ S.card → ∃ v ∈ S, S.card ≤ d * (S.filter (R v)).card)
    (S : Finset V) (k : ℕ) :
    ∃ C : Finset (Finset V), C.card ≤ (Fintype.card V + 1)^k ∧
      (∀ T ∈ C, m < T.card → (d + 1)^k * T.card ≤ d^k * S.card) ∧
      CoversIndependent R S C := by
  classical
  induction k with
  | zero =>
    refine ⟨{S}, by simp, ?_, fun A hA _ ↦ ⟨S, mem_singleton_self _, hA⟩⟩
    simp
  | succ k ih =>
    obtain ⟨C, hC, hsize, hcover⟩ := ih
    choose D hD hs hc using containerStep R m d hd
    refine ⟨C.biUnion D, ?_, ?_, ?_⟩
    · rw [pow_succ]
      exact (card_biUnion_le_card_mul C D (Fintype.card V + 1)
        (fun T _ ↦ (hD T).trans (Nat.add_le_add_right (card_le_univ T) 1))).trans
          (Nat.mul_le_mul_right _ hC)
    · intro U hu hlarge
      obtain ⟨T, ht, hut⟩ := mem_biUnion.mp hu
      obtain ⟨hle, hdec⟩ := hs T U hut
      calc
        (d + 1)^(k+1) * U.card = (d + 1)^k * ((d + 1) * U.card) := by
          rw [pow_succ, mul_assoc]
        _ ≤ (d + 1)^k * (d * T.card) := Nat.mul_le_mul_left _ (hdec hlarge)
        _ = d * ((d + 1)^k * T.card) := mul_left_comm _ _ _
        _ ≤ d * (d^k * S.card) := Nat.mul_le_mul_left _ (hsize T ht (hlarge.trans_le hle))
        _ = d^(k+1) * S.card := by rw [pow_succ', mul_assoc]
    · intro A hA hind
      obtain ⟨T, ht, hsub⟩ := hcover A hA hind
      obtain ⟨U, hu, hus⟩ := hc T A hsub hind
      exact ⟨U, mem_biUnion.mpr ⟨T, ht, hu⟩, hus⟩

/-- The integral form of Bernoulli's inequality gives a factor of two in `d` steps. -/
private theorem containerDouble (d : ℕ) (hd : 0 < d) : 2 * d^d ≤ (d + 1)^d := by
  have h (k : ℕ) : d^k * (d + k) ≤ (d + 1)^k * d := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        d^(k+1) * (d + (k+1)) = d^k * (d * (d + (k+1))) := by rw [pow_succ, mul_assoc]
        _ ≤ d^k * ((d + k) * (d + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = d^k * (d + k) * (d + 1) := (mul_assoc _ _ _).symm
        _ ≤ (d + 1)^k * d * (d + 1) := Nat.mul_le_mul_right _ ih
        _ = (d + 1)^(k+1) * d := by rw [pow_succ, mul_right_comm]
  apply Nat.le_of_mul_le_mul_left _ hd
  nlinarith only [h d]

/-- Small containers for all independent sets in a relation of large maximum degree
on every sufficiently large induced subset. -/
theorem containers {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R] (n q : ℕ)
    (hp : 0 < q) (hq : q = 2^n) (hv : Fintype.card V ≤ q^4)
    (hd : ∀ S : Finset V, 8*q^2 ≤ S.card → ∃ v ∈ S, S.card ≤ 64*q*(S.filter (R v)).card) :
    ∃ C : Finset (Finset V), C.card ≤ (Fintype.card V + 1)^(256*q*n) ∧
      (∀ T ∈ C, T.card ≤ 8*q^2+256*q*n) ∧
      ∀ A : Finset V, (∀ v ∈ A, ∀ w ∈ A, ¬ R v w) → ∃ T ∈ C, A ⊆ T := by
  let d := 64 * q
  let k := 256 * q * n
  have hdpos : 0 < d := Nat.mul_pos (by decide) hp
  have hk : k = d * (n * 4) := by unfold k d; ring
  have hg : d^k * q^4 ≤ (d + 1)^k := by
    have hq4 : q^4 = 2^(n*4) := by rw [hq, pow_mul]
    rw [hk, hq4, pow_mul d, pow_mul (d + 1), mul_comm, ← mul_pow]
    exact Nat.pow_le_pow_left (containerDouble d hdpos) _
  obtain ⟨C, hC, hsize, hcov⟩ := containerIterate R (8*q^2) d hd univ k
  refine ⟨C, hC, ?_, fun A hA ↦ hcov A (subset_univ _) hA⟩
  intro T ht
  by_cases h : T.card ≤ 8*q^2
  · exact h.trans (Nat.le_add_right _ _)
  have ht' : T.card ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < d + 1 by omega) (n := k))
    rw [mul_one]
    exact (hsize T ht (lt_of_not_ge h)).trans
      ((Nat.mul_le_mul_left _ ((card_le_univ univ).trans hv)).trans hg)
  have : 0 < q^2 := Nat.pow_pos hp
  omega

end TLMC.P00000000053
