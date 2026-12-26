import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace Game1210

/-- The proposed Sprague-Grundy sequence for octal game 4.7. -/
def grundy (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 1 then 1 else 2

/-- Two positive heaps whose total is `n` or `n - 1`. -/
def splitPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter
    (fun p => p.1 + p.2 = n ∨ p.1 + p.2 + 1 = n)

lemma mem_splitPairs {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (han : a ≤ n) (hbn : b ≤ n)
    (hsum : a + b = n ∨ a + b + 1 = n) : (a, b) ∈ splitPairs n := by
  change (a, b) ∈ ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter _
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha, han⟩, Finset.mem_Icc.mpr ⟨hb, hbn⟩⟩, hsum⟩

def options (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅ else
    {grundy (n - 1)} ∪ (splitPairs n).image
      (fun p => grundy p.1 ^^^ grundy p.2)

def IsMex (s : Finset ℕ) (m : ℕ) : Prop :=
  m ∉ s ∧ ∀ k < m, k ∈ s

lemma grundy_pos_odd {n : ℕ} (hn : 0 < n) (ho : n % 2 = 1) : grundy n = 1 := by
  simp [grundy, Nat.ne_of_gt hn, ho]

lemma grundy_pos_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) : grundy n = 2 := by
  simp [grundy, Nat.ne_of_gt hn, he]

lemma grundy_of_pos (n : ℕ) (hn : 0 < n) :
    grundy n = if n % 2 = 1 then 1 else 2 := by
  by_cases ho : n % 2 = 1
  · rw [grundy_pos_odd hn ho]
    simp [ho]
  · have he : n % 2 = 0 := by omega
    rw [grundy_pos_even hn he]
    simp [ho]

lemma split_xor_ne_one {n : ℕ} (_hn : n % 2 = 1) {p : ℕ × ℕ}
    (hp : p ∈ splitPairs n) : grundy p.1 ^^^ grundy p.2 ≠ 1 := by
  have hmem := Finset.mem_filter.mp hp
  have hpair := Finset.mem_product.mp hmem.1
  have ha : 0 < p.1 := by
    have h := Finset.mem_Icc.mp hpair.1
    omega
  have hb : 0 < p.2 := by
    have h := Finset.mem_Icc.mp hpair.2
    omega
  rw [grundy_of_pos p.1 ha, grundy_of_pos p.2 hb]
  rcases Nat.mod_two_eq_zero_or_one p.1 with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one p.2 with hb0 | hb1 <;>
    simp_all

lemma split_xor_ne_two {n : ℕ} (_hn : n % 2 = 0) {p : ℕ × ℕ}
    (hp : p ∈ splitPairs n) : grundy p.1 ^^^ grundy p.2 ≠ 2 := by
  have hmem := Finset.mem_filter.mp hp
  have hpair := Finset.mem_product.mp hmem.1
  have ha : 0 < p.1 := by
    have h := Finset.mem_Icc.mp hpair.1
    omega
  have hb : 0 < p.2 := by
    have h := Finset.mem_Icc.mp hpair.2
    omega
  rw [grundy_of_pos p.1 ha, grundy_of_pos p.2 hb]
  rcases Nat.mod_two_eq_zero_or_one p.1 with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one p.2 with hb0 | hb1 <;>
    simp_all

theorem grundy_isMex (n : ℕ) : IsMex (options n) (grundy n) := by
  by_cases h0 : n = 0
  · simp [IsMex, options, grundy, h0]
  have hn : 0 < n := Nat.pos_of_ne_zero h0
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hgn : grundy n = 2 := grundy_pos_even hn he
    have hprev : grundy (n - 1) = 1 :=
      grundy_pos_odd (by omega) (by omega)
    have hsplit : (1, n - 1) ∈ splitPairs n := by
      apply mem_splitPairs <;> omega
    have hval : grundy 1 ^^^ grundy (n - 1) = 0 := by
      rw [grundy_pos_odd (by omega) (by omega), hprev]
      decide
    refine ⟨?_, ?_⟩
    · have hopt : options n = {grundy (n - 1)} ∪
          (splitPairs n).image (fun p => grundy p.1 ^^^ grundy p.2) := by
        simp only [options, if_neg h0]
      rw [hopt]
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · have heq := Finset.mem_singleton.mp hm
        rw [hgn, hprev] at heq
        norm_num at heq
      · rcases Finset.mem_image.mp hm with ⟨p, hp, hval⟩
        have hne := split_xor_ne_two he hp
        rw [hgn] at hval
        exact hne hval
    · intro k hk
      have hopt : options n = {grundy (n - 1)} ∪
          (splitPairs n).image (fun p => grundy p.1 ^^^ grundy p.2) := by
        simp only [options, if_neg h0]
      rw [hopt]
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · apply Finset.mem_union.mpr
        right
        apply Finset.mem_image.mpr
        exact ⟨(1, n - 1), hsplit, hval⟩
      · apply Finset.mem_union.mpr
        left
        simp [hprev]
  · have hgn : grundy n = 1 := grundy_pos_odd hn ho
    have hprev : grundy (n - 1) ≠ 1 := by
      by_cases hn1 : n = 1
      · subst n
        norm_num [grundy]
      · have hprevPos : 0 < n - 1 := by omega
        have hprevEven : (n - 1) % 2 = 0 := by omega
        rw [grundy_pos_even hprevPos hprevEven]
        decide
    refine ⟨?_, ?_⟩
    · have hopt : options n = {grundy (n - 1)} ∪
          (splitPairs n).image (fun p => grundy p.1 ^^^ grundy p.2) := by
        simp only [options, if_neg h0]
      rw [hopt]
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · have heq := Finset.mem_singleton.mp hm
        rw [hgn] at heq
        exact hprev heq.symm
      · rcases Finset.mem_image.mp hm with ⟨p, hp, hval⟩
        have hne := split_xor_ne_one ho hp
        rw [hgn] at hval
        exact hne hval
    · intro k hk
      have hopt : options n = {grundy (n - 1)} ∪
          (splitPairs n).image (fun p => grundy p.1 ^^^ grundy p.2) := by
        simp only [options, if_neg h0]
      rw [hopt]
      have hk0 : k = 0 := by omega
      subst k
      by_cases hn1 : n = 1
      · subst n
        simp [grundy]
      · have hn3 : 3 ≤ n := by omega
        have hsplit : (1, n - 2) ∈ splitPairs n := by
          apply mem_splitPairs <;> omega
        have hval : grundy 1 ^^^ grundy (n - 2) = 0 := by
          rw [grundy_pos_odd (by omega) (by omega), grundy_pos_odd (by omega) (by omega)]
          decide
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_image.mpr
        exact ⟨(1, n - 2), hsplit, hval⟩

end Game1210
