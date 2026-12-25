/-
Pumping for automatic sets and the main theorem.

The key observation is that *every infinite* automatic set contains the tail of a
geometric-type sequence `n ↦ c * b ^ n + d` with rational `c, d` and an integer `b ≥ 2`:
take an accepted base-`k` representation that is longer than the number of states; two
prefixes lead to the same state, and pumping the loop between them produces accepted words
`a ++ b^m ++ c` (`m ≥ 1`) whose values are `C * (k ^ |b|) ^ m + D`.
-/
import TLMC.P00000000007.Basic

namespace TLMC.P00000000007

section Pumping

/-- The values of the words `lpow v m ++ t` read in base `k` form a partial geometric sum. -/
lemma val_lpow_t (k : ℕ) (v t : List ℕ) (m : ℕ) :
    (val k (lpow v m ++ t) : ℚ) =
      (val k t : ℚ) +
        (val k v : ℚ) * (k : ℚ) ^ t.length * ∑ i ∈ Finset.range m, ((k : ℚ) ^ v.length) ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [val_lpow_app]
    push_cast
    rw [ih, Finset.sum_range_succ]
    have hpow : (((k : ℕ) ^ (m * v.length + t.length) : ℚ)) =
        ((k : ℚ) ^ v.length) ^ m * (k : ℚ) ^ t.length := by
      rw [pow_add, ← pow_mul]
      ring
    rw [hpow]
    ring

/-- The values of pumped words `u ++ v^m ++ t` read in base `k` form a geometric-type
sequence `c * b ^ m + d` with rational `c`, `d` and `b = k ^ |v|`. -/
lemma val_pumped (k : ℕ) (hk : 2 ≤ k) (u v t : List ℕ) (hv : 0 < v.length) :
    ∃ c d : ℚ,
      (∀ m, (val k (u ++ lpow v m ++ t) : ℚ) = c * ((k : ℚ) ^ v.length) ^ m + d) ∧
      c * ((k : ℚ) ^ v.length - 1) =
        (k : ℚ) ^ t.length * ((val k u : ℚ) * ((k : ℚ) ^ v.length - 1) + val k v) := by
  have hb1 : (k : ℚ) ^ v.length ≠ 1 := ne_of_gt (one_lt_pow_cast hk hv)
  have hsum : ∀ m, ∑ i ∈ Finset.range m, ((k : ℚ) ^ v.length) ^ i =
      (((k : ℚ) ^ v.length) ^ m - 1) / ((k : ℚ) ^ v.length - 1) := fun m => geom_sum_eq hb1 m
  refine ⟨(k : ℚ) ^ t.length * ((val k u : ℚ) * ((k : ℚ) ^ v.length - 1) + val k v) /
            ((k : ℚ) ^ v.length - 1),
          (val k t : ℚ) - (k : ℚ) ^ t.length * val k v / ((k : ℚ) ^ v.length - 1), ?_, ?_⟩
  · intro m
    have h1 : (val k (u ++ lpow v m ++ t) : ℚ) =
        (val k u : ℚ) * ((k : ℚ) ^ v.length) ^ m * (k : ℚ) ^ t.length +
          (val k (lpow v m ++ t) : ℚ) := by
      have h2 : val k (u ++ lpow v m ++ t) =
          val k u * k ^ (m * v.length + t.length) + val k (lpow v m ++ t) := by
        rw [List.append_assoc, val_append, List.length_append, lpow_length]
      rw [h2]
      push_cast
      rw [pow_add, ← pow_mul]
      ring
    rw [h1, val_lpow_t, hsum]
    field_simp
    ring
  · field_simp

end Pumping

section Main

/-- The set of primes belonging to `A`. -/
def primesIn (A : Set ℕ) : Set ℕ := {a ∈ A | Nat.Prime a}

/-- `A` is sparse: its counting function `x ↦ #(A ∩ [1, x])` is `O(log x)`. -/
def Sparse (A : Set ℕ) : Prop :=
  (fun x : ℕ => ((A ∩ Set.Icc 1 x).ncard : ℝ)) =O[Filter.atTop] (fun x : ℕ => Real.log (x : ℝ))

/-- `A` contains the tail (from index `N` on) of the geometric-type sequence
`n ↦ c * b ^ n + d` with `b ≥ 2` and `c ≠ 0`. -/
def ContainsGeometricTail (A : Set ℕ) (c d : ℚ) (b N : ℕ) : Prop :=
  2 ≤ b ∧ c ≠ 0 ∧ ∀ n, N ≤ n → ∃ a ∈ A, (a : ℚ) = c * (b : ℚ) ^ n + d

/-- Every infinite automatic set contains the tail of a geometric-type sequence. -/
theorem infinite_automatic_contains_geometric_tail {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : IsAutomatic k A) (hinf : A.Infinite) :
    ∃ (c d : ℚ) (b N : ℕ), ContainsGeometricTail A c d b N := by
  obtain ⟨σ, hσ, M, hM⟩ := hA
  -- pick an element of `A` with at least `card σ` digits
  obtain ⟨n, hnA, hn⟩ : ∃ n ∈ A, k ^ Fintype.card σ ≤ n := by
    have h : (A \ Set.Icc 0 (k ^ Fintype.card σ - 1)).Nonempty :=
      (hinf.sdiff (Set.finite_Icc 0 (k ^ Fintype.card σ - 1))).nonempty
    obtain ⟨n, hn, hn'⟩ := h
    refine ⟨n, hn, ?_⟩
    have hcard : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨M.start⟩
    have hpow : 0 < k ^ Fintype.card σ := by positivity
    simp only [Set.mem_Icc, not_and_or] at hn'
    omega
  set s := Fintype.card σ with hs
  set w := rep k n with hw
  have hspos : 0 < s := Fintype.card_pos_iff.2 ⟨M.start⟩
  have hwlen : s ≤ w.length := by
    by_contra h
    have h2 : w.length ≤ s := Nat.le_of_not_le h
    have := (rep_length hk n s).1 h2
    omega
  have hwne : w ≠ [] := by
    intro h
    have h0 : w.length = 0 := by rw [h]; simp
    omega
  have hwd : ∀ d ∈ w, d < k := fun d h => lt_of_mem_rep hk h
  have hnl : NoLead w := noLead_rep hk (by
    have : 0 < k ^ s := by positivity
    omega)
  have hacc : w ∈ M.accepts := (hM n).1 hnA
  obtain ⟨a, b, c, hx, hb, hlen, hpump⟩ := DFA.accepts_lpow M hacc hwlen
  -- geometric data of the loop `b`
  have hbpos : 0 < b.length := List.length_pos_iff.2 hb
  have hb2 : 2 ≤ k ^ b.length := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ b.length := Nat.pow_le_pow_right (by omega) hbpos
  -- `a ++ b` is a nonempty prefix of `w`, hence has no leading zero
  have hlenw : a.length + b.length ≤ w.length := hlen.trans hwlen
  have hab : a ++ b = w.take (a.length + b.length) := by
    rw [hx, ← List.length_append, List.take_left]
  have habnl : NoLead (a ++ b) := by
    rw [hab]
    exact noLead_take hnl (by omega)
  have habne : a ++ b ≠ [] := by
    rw [hab]
    have hpos : 0 < (w.take (a.length + b.length)).length := by
      rw [List.length_take_of_le hlenw]
      omega
    intro h
    rw [h] at hpos
    simp at hpos
  -- the pumped words have digits `< k` and no leading zero
  have hdigits : ∀ m, ∀ d ∈ a ++ lpow b (m + 1) ++ c, d < k := by
    intro m d hd
    have hdw : d ∈ a ++ b ++ c := by
      simp only [List.mem_append] at hd ⊢
      rcases hd with (hd | hd) | hd
      · exact Or.inl (Or.inl hd)
      · exact Or.inl (Or.inr (mem_lpow hd))
      · exact Or.inr hd
    exact hwd d (by rw [hx]; exact hdw)
  have hnoLead : ∀ m, NoLead (a ++ lpow b (m + 1) ++ c) := by
    intro m
    have : a ++ lpow b (m + 1) ++ c = (a ++ b) ++ (lpow b m ++ c) := by
      simp only [lpow, List.append_assoc]
    rw [this]
    exact noLead_of_append_left habnl habne
  -- hence they are representations of elements of `A`
  have hmem : ∀ m, val k (a ++ lpow b (m + 1) ++ c) ∈ A := by
    intro m
    rw [hM, rep_val hk (hdigits m) (hnoLead m)]
    exact hpump (m + 1)
  obtain ⟨C, D, hcf, hC⟩ := val_pumped k hk a b c hbpos
  -- the leading coefficient is nonzero
  have hbk : 1 < (k : ℚ) ^ b.length := one_lt_pow_cast hk hbpos
  have hnpos : 0 < val k (a ++ b) := val_pos_of_noLead (by omega) habne habnl
  have hCpos : 0 < C := by
    have h1 : 0 < (k : ℚ) ^ b.length - 1 := by linarith
    have hk0 : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    have h2 : 0 < (k : ℚ) ^ c.length := by positivity
    have h3 : 0 < (val k a : ℚ) * ((k : ℚ) ^ b.length - 1) + (val k b : ℚ) := by
      by_cases ha : a = []
      · subst ha
        simp only [List.nil_append, val_nil, Nat.cast_zero, zero_mul, zero_add] at hnpos ⊢
        exact_mod_cast hnpos
      · have hanl : NoLead a := noLead_of_append habnl
        have hap : 0 < (val k a : ℚ) := by
          exact_mod_cast (val_pos_of_noLead (by omega) ha hanl)
        have hbv : 0 ≤ (val k b : ℚ) := by positivity
        nlinarith [mul_pos hap h1]
    have h4 : 0 < (k : ℚ) ^ c.length * ((val k a : ℚ) * ((k : ℚ) ^ b.length - 1) + val k b) :=
      mul_pos h2 h3
    have h5 : 0 < (↑k ^ b.length - 1) * C := by
      rw [mul_comm, hC]
      exact h4
    exact pos_of_mul_pos_right h5 h1.le
  refine ⟨C, D, k ^ b.length, 1, hb2, hCpos.ne', ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨val k (a ++ lpow b (m + 1) ++ c), hmem m, by rw [hcf (m + 1)]; push_cast; ring⟩

set_option linter.unusedVariables false in
/-- **Main theorem** (conjecture 00000000007). -/
theorem main (A : Set ℕ) (hauto : ∃ k, 2 ≤ k ∧ IsAutomatic k A) (hs : Sparse A) :
    (primesIn A).Finite ∨ ∃ (c d : ℚ) (b N : ℕ), ContainsGeometricTail A c d b N := by
  -- `hs` is not needed: the conclusion holds for every automatic set (see the remark in the
  -- report); we keep the parameter to match the statement of the conjecture.
  rcases A.finite_or_infinite with h | h
  · exact Or.inl (h.subset (fun x hx => hx.1))
  · obtain ⟨k, hk, hA⟩ := hauto
    exact Or.inr (infinite_automatic_contains_geometric_tail hk hA h)

end Main

end TLMC.P00000000007
