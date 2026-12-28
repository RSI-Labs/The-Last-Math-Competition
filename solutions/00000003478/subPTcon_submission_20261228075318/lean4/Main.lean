import Gap.Bipartite

/-!
Conjecture 00000003478. The gap spectrum is full, but the minimum
order has a linear-times-logarithmic upper bound.
-/
namespace DPGap

/-- A total search over the naturals up to a known witness. -/
theorem leastWitness {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ t, Least P t := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ t, t < n ∧ P t
    · obtain ⟨t, lt, pt⟩ := smaller
      exact ih t lt pt
    · refine ⟨n, h, fun m pm => ?_⟩
      exact Nat.le_of_not_lt (fun lt => smaller ⟨m, lt, pm⟩)

/-- Stop at the first right part for which q colors do not suffice.
This uses actual covers on both sides of the one-vertex extension. -/
theorem exactBipartite (q : Nat) (hq : 0 < q) :
    ∃ t, 0 < t ∧ t ≤ side q ∧ DPChromatic (bip (side q) t) (q+1) := by
  let P := fun t => ¬ DPColorable (bip (side q) t) q
  obtain ⟨t, fail, first⟩ := leastWitness (P := P) (obstruct q hq)
  have small := first _ (obstruct q hq)
  cases t with
  | zero => exact False.elim (fail (emptyRight _ hq))
  | succ t =>
    have prev : DPColorable (bip (side q) t) q := by
      apply Classical.byContradiction
      intro h
      have := first t h
      omega
    refine ⟨t+1, Nat.succ_pos _, small, addRight prev, ?_⟩
    intro r hr
    have : ¬ r ≤ q := fun le => fail (dpMono hr le)
    omega

private theorem expandBound (q : Nat) : 2 * side q = 4 * q * (q.log2+1) := by
  unfold side
  rw [Nat.mul_comm (q.log2+1) 2, Nat.mul_assoc 2 (q.log2+1) q,
      Nat.mul_comm (q.log2+1) q, ← Nat.mul_assoc, ← Nat.mul_assoc]

/-- Every nonnegative difference, including zero, occurs on a small graph. -/
theorem fullSpectrum (k : Nat) : ∃ n, Realizes k n ∧
    n ≤ 4 * (k+1) * ((k+1).log2+1) := by
  have pos := Nat.succ_pos k
  obtain ⟨t, ht, small, dp⟩ := exactBipartite (k+1) pos
  refine ⟨side (k+1)+t, ⟨_, bip (side (k+1)) t, 2, bipOrder _ _,
    bipChromatic (sidePositive pos) ht, ?_⟩, ?_⟩
  · rw [show 2+k = k+1+1 by omega]
    exact dp
  · rw [← expandBound]
    omega

/-- Signed differences characterize the exact spectrum without relying
on the convention for subtraction on natural numbers. -/
theorem spectrum (z : Int) :
    (∃ (V : Type) (G : Graph V) (n a b : Nat), HasOrder V n ∧
      Chromatic G a ∧ DPChromatic G b ∧ (b : Int) - (a : Int) = z) ↔ 0 ≤ z := by
  constructor
  · rintro ⟨_, _, _, _, _, _, ha, hb, eq⟩
    have := gapNonnegative ha hb
    omega
  · intro hz
    obtain ⟨n, ⟨V, G, a, size, ha, hb⟩, _⟩ := fullSpectrum z.toNat
    exact ⟨V, G, n, a, a + z.toNat, size, ha, hb, by omega⟩

theorem minimumBound (k : Nat) : ∃ n, MinOrder k n ∧ n ≤ 2 * side (k+1) := by
  obtain ⟨m, real, le⟩ := fullSpectrum k
  obtain ⟨n, least⟩ := leastWitness real
  refine ⟨n, least, Nat.le_trans (least.2 m real) ?_⟩
  rw [expandBound]
  exact le

/-- Every positive linear rate in the exponent eventually dominates
some reciprocal integer rate 1/d. Natural division rounds down. -/
def ExponentialLower : Prop :=
  ∃ d N : Nat, 0 < d ∧ ∀ k n : Nat, N ≤ k → MinOrder k n → 2^(k/d) ≤ n

theorem noExponentialLower : ¬ ExponentialLower := by
  rintro ⟨d, N, hd, lower⟩
  obtain ⟨k, hk, lt⟩ := beatExp d N hd
  obtain ⟨n, hn, le⟩ := minimumBound k
  exact Nat.not_le_of_lt lt (Nat.le_trans (lower k n hk hn) le)

/-- Integer version of minimum order 2^{Θ(k)}. -/
def ExponentialOrder : Prop :=
  ∃ d D N : Nat, 0 < d ∧ 0 < D ∧ ∀ k, N ≤ k →
    ∃ n, MinOrder k n ∧ 2^(k/d) ≤ n ∧ n ≤ 2^(D*k)

theorem disproof_00000003478 : ¬ ExponentialOrder := by
  rintro ⟨d, _, N, hd, _, h⟩
  apply noExponentialLower
  refine ⟨d, N, hd, ?_⟩
  intro k n hk hn
  obtain ⟨m, hm, lower, _⟩ := h k hk
  exact Nat.le_trans lower (hm.2 n hn.1)

end DPGap

#print axioms DPGap.gapNonnegative
#print axioms DPGap.badShift
#print axioms DPGap.countBound
#print axioms DPGap.obstruct
#print axioms DPGap.addRight
#print axioms DPGap.exactBipartite
#print axioms DPGap.fullSpectrum
#print axioms DPGap.spectrum
#print axioms DPGap.minimumBound
#print axioms DPGap.noExponentialLower
#print axioms DPGap.disproof_00000003478
