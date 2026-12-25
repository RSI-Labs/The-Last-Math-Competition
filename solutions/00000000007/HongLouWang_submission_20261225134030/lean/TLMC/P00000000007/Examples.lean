/-
An example: the base-`k` repunits.

The set of base-`k` repunits `repunits k = {(k ^ n - 1) / (k - 1) : n ≥ 1}` (numbers whose
base-`k` representation consists of ones only) is shown to be `k`-automatic and sparse in
the sense of the main theorem.  For `k = 3` this is the set
`{1, 4, 13, 40, 121, …}`; the geometric-type sequence whose tail it contains is
`n ↦ (1/2) · 3 ^ n - 1/2`, whose coefficients are not integers.
-/
import TLMC.P00000000007.Pumping

namespace TLMC.P00000000007

/-- The `n`-th base-`k` repunit `(k ^ n - 1) / (k - 1) = 1 + k + ⋯ + k ^ (n - 1)`. -/
def repunit (k n : ℕ) : ℕ := (k ^ n - 1) / (k - 1)

/-- The set of base-`k` repunits with at least one digit. -/
def repunits (k : ℕ) : Set ℕ := {a | ∃ n, 1 ≤ n ∧ a = repunit k n}

/-- `(k - 1) · (1 + k + ⋯ + k ^ (n - 1)) + 1 = k ^ n`. -/
lemma pred_mul_ofDigits_replicate {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k - 1) * Nat.ofDigits k (List.replicate n 1) + 1 = k ^ n := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk1 : k' + 1 - 1 = k' := by omega
  rw [hk1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    have h1 : 1 ≤ (k' + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    have h2 : k' * Nat.ofDigits (k' + 1) (List.replicate n 1) = (k' + 1) ^ n - 1 := by
      have := ih
      omega
    have h3 : (k' + 1) * ((k' + 1) ^ n - 1) = (k' + 1) * (k' + 1) ^ n - (k' + 1) := by
      rw [Nat.mul_sub, mul_one]
    have h4 : (k' + 1) * (k' + 1) ^ n = (k' + 1) ^ (n + 1) := by rw [pow_succ']
    have h5 : k' * (1 + (k' + 1) * Nat.ofDigits (k' + 1) (List.replicate n 1)) + 1 =
        (k' + 1) + (k' + 1) * (k' * Nat.ofDigits (k' + 1) (List.replicate n 1)) := by ring
    rw [h5, h2, h3, h4]
    have h6 : k' + 1 ≤ (k' + 1) * (k' + 1) ^ n := by nlinarith
    rw [← h4]
    omega

lemma repunit_eq_ofDigits {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    repunit k n = Nat.ofDigits k (List.replicate n 1) := by
  unfold repunit
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk1 : k' + 1 - 1 = k' := by omega
  have h := pred_mul_ofDigits_replicate (k := k' + 1) (by omega) n
  rw [hk1] at h ⊢
  have h' : Nat.ofDigits (k' + 1) (List.replicate n 1) * k' + 1 = (k' + 1) ^ n := by
    rw [mul_comm]
    exact h
  have h1 : 1 ≤ (k' + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  refine Nat.div_eq_of_eq_mul_left (n := k') (by omega) ?_
  omega

/-- The identity defining the repunits: `(k - 1) · repunit k n = k ^ n - 1`. -/
lemma pred_mul_repunit {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (k - 1) * repunit k n + 1 = k ^ n := by
  rw [repunit_eq_ofDigits hk]
  exact pred_mul_ofDigits_replicate (by omega) n

lemma digits_repunit {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    Nat.digits k (repunit k n) = List.replicate n 1 := by
  rw [repunit_eq_ofDigits hk, Nat.digits_ofDigits k (by omega)]
  · intro l hl
    rw [List.mem_replicate] at hl
    obtain ⟨i, -, rfl⟩ := hl
    omega
  · intro h
    have hne : List.replicate n 1 ≠ [] := by
      intro h0
      have := (List.replicate_eq_nil_iff 1).1 h0
      omega
    rw [List.getLast_replicate h]
    exact one_ne_zero

lemma rep_ne_nil_iff {k m : ℕ} : rep k m ≠ [] ↔ m ≠ 0 := by
  simp [rep, Nat.digits_eq_nil_iff_eq_zero]

lemma mem_repunits_iff {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    m ∈ repunits k ↔ m ≠ 0 ∧ ∀ a ∈ rep k m, a = 1 := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 := pred_mul_repunit hk n
      rcases Nat.eq_zero_or_pos (repunit k n) with h0 | h0
      · rw [h0, mul_zero, zero_add] at h1
        have h2 : 1 < k ^ n := Nat.one_lt_pow (by omega) (by omega)
        omega
      · exact h0.ne'
    · rw [rep, digits_repunit hk hn, List.reverse_replicate]
      intro a ha
      rw [List.mem_replicate] at ha
      obtain ⟨i, -, rfl⟩ := ha
      rfl
  · intro ⟨hm, hall⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (Nat.digits k m).length = ℓ := ⟨_, rfl⟩
    have hd : Nat.digits k m = List.replicate ℓ 1 := by
      rw [← hℓ]
      exact List.eq_replicate_of_mem (fun a ha => hall a (List.mem_reverse.2 ha))
    refine ⟨ℓ, ?_, ?_⟩
    · by_contra h0
      have h1 : Nat.digits k m = [] := List.length_eq_zero_iff.1 (by omega)
      exact hm (Nat.digits_eq_nil_iff_eq_zero.1 h1)
    · rw [repunit_eq_ofDigits hk, ← hd, Nat.ofDigits_digits]

/-- States of the repunit automaton. -/
inductive RepSt where
  | start
  | ones
  | dead
  deriving DecidableEq, Fintype

/-- The transition function of the repunit automaton: a digit `1` moves a live state to the
state `ones`, anything else moves to the dead state. -/
def repStep (q : RepSt) (a : ℕ) : RepSt :=
  if q = .dead then .dead else if a = 1 then .ones else .dead

/-- The automaton accepting exactly the nonempty words all of whose digits are `1`. -/
def repDFA : DFA ℕ RepSt where
  step := repStep
  start := .start
  accept := {.ones}

lemma repDFA_step_ones {q : RepSt} {a : ℕ} : repDFA.step q a = .ones ↔ q ≠ .dead ∧ a = 1 := by
  have h : repDFA.step = repStep := rfl
  rw [h]
  unfold repStep
  split_ifs <;> simp_all

lemma repDFA_step_dead {q : RepSt} {a : ℕ} : repDFA.step q a = .dead ↔ q = .dead ∨ a ≠ 1 := by
  have h : repDFA.step = repStep := rfl
  rw [h]
  unfold repStep
  split_ifs <;> simp_all

/-- The repunit automaton accepts exactly the nonempty words all of whose digits are `1`. -/
lemma repDFA_mem_accepts (w : List ℕ) :
    w ∈ repDFA.accepts ↔ w ≠ [] ∧ ∀ a ∈ w, a = 1 := by
  have key : ∀ (w : List ℕ) (q : RepSt), repDFA.evalFrom q w ∈ repDFA.accept ↔
      (q = .ones ∨ w ≠ []) ∧ q ≠ .dead ∧ ∀ a ∈ w, a = 1 := by
    intro w
    induction w with
    | nil => intro q; cases q <;> simp [repDFA]
    | cons a w ih =>
      intro q
      show repDFA.evalFrom (repDFA.step q a) w ∈ repDFA.accept ↔ _
      rw [ih]
      by_cases hq : q = .dead
      · subst hq
        have h1 : repDFA.step .dead a = .dead := repDFA_step_dead.2 (Or.inl rfl)
        rw [h1]
        constructor <;> intro h <;> obtain ⟨-, h2, -⟩ := h <;> exact absurd rfl h2
      · by_cases ha : a = 1
        · subst ha
          have h1 : repDFA.step q 1 = .ones := repDFA_step_ones.2 ⟨hq, rfl⟩
          rw [h1]
          constructor
          · intro h
            obtain ⟨-, -, hall⟩ := h
            exact ⟨Or.inr (List.cons_ne_nil _ _), hq,
              fun a' ha' => (List.mem_cons.1 ha').elim id (fun h => hall a' h)⟩
          · intro h
            obtain ⟨-, -, hall⟩ := h
            refine ⟨Or.inl rfl, by simp, fun a' ha' => hall a' (List.mem_cons.2 (Or.inr ha'))⟩
        · have h1 : repDFA.step q a = .dead := repDFA_step_dead.2 (Or.inr ha)
          rw [h1]
          constructor
          · intro h
            obtain ⟨-, h2, -⟩ := h
            exact absurd rfl h2
          · intro h
            obtain ⟨-, -, hall⟩ := h
            exact absurd (hall a (List.mem_cons.2 (Or.inl rfl))) ha
  rw [DFA.mem_accepts]
  show repDFA.evalFrom .start w ∈ repDFA.accept ↔ _
  simpa using key w .start

/-- The base-`k` repunits are `k`-automatic. -/
theorem repunits_isAutomatic {k : ℕ} (hk : 2 ≤ k) : IsAutomatic k (repunits k) := by
  refine ⟨RepSt, inferInstance, repDFA, fun m => ?_⟩
  rw [mem_repunits_iff hk, repDFA_mem_accepts, rep_ne_nil_iff]

/-- The base-`k` repunits are sparse: only `O(log x)` of them are at most `x`. -/
theorem repunits_sparse {k : ℕ} (hk : 2 ≤ k) : Sparse (repunits k) := by
  rw [Sparse, Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨3, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by omega
  set N := Nat.log k (k * x) with hN
  -- every repunit in `[1, x]` is `repunit k n` with `1 ≤ n ≤ N`
  have hsub : repunits k ∩ Set.Icc 1 x ⊆ repunit k '' Set.Icc 1 N := by
    intro a ha
    obtain ⟨⟨n, hn, rfl⟩, hax⟩ := ha
    have hle : k ^ n ≤ k * x := by
      have h1 := pred_mul_repunit hk n
      obtain ⟨_, hyx⟩ := hax
      have hk' : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have hkx : 1 ≤ k * x := by nlinarith
      nlinarith [hyx]
    have hnN : n ≤ N := Nat.le_log_of_pow_le (by omega) hle
    exact ⟨n, ⟨hn, hnN⟩, rfl⟩
  have hcard : (repunits k ∩ Set.Icc 1 x).ncard ≤ N := by
    calc
      (repunits k ∩ Set.Icc 1 x).ncard ≤ (repunit k '' Set.Icc 1 N).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.Icc 1 N).ncard := Set.ncard_image_le
      _ = N := by simp
  -- the elementary bound `N ≤ 3 log x`
  have hexp : (Real.exp 1 : ℝ) ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hlogx : 1 ≤ Real.log x := by
    have hx3 : (Real.exp 1 : ℝ) ≤ x := hexp.trans (by exact_mod_cast (show 3 ≤ x by omega))
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx3
  have hlogk : (2 / 3 : ℝ) < Real.log k := by
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      (2 / 3 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        norm_num at this ⊢
        linarith
      _ ≤ Real.log k := Real.log_le_log (by norm_num) h2
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hN0 : k ^ N ≤ k * x := Nat.pow_log_le_self k (x := k * x) (by positivity)
  have hN1 : (k : ℝ) ^ N ≤ k * x := by
    exact_mod_cast hN0
  have hlk : 0 < Real.log k := lt_trans (by norm_num) hlogk
  have hlogN : N * Real.log k ≤ Real.log k + Real.log x := by
    have h1 := Real.log_le_log (pow_pos hkR N) hN1
    rw [Real.log_pow k N, Real.log_mul (ne_of_gt hkR) (by linarith [hlogx])] at h1
    exact h1
  have hnonneg : 0 ≤ Real.log x := by linarith
  have hN2 : (N : ℝ) ≤ 3 * Real.log x := by
    have h5 : (N : ℝ) ≤ (Real.log k + Real.log x) / Real.log k := (le_div_iff₀ hlk).2 hlogN
    have h6 : (Real.log k + Real.log x) / Real.log k ≤ 1 + (3 / 2 : ℝ) * Real.log x := by
      rw [div_le_iff₀ hlk]
      have h7 : (3 / 2 : ℝ) * Real.log x * Real.log k ≥ Real.log x := by
        nlinarith [mul_nonneg hnonneg hlk.le]
      nlinarith
    linarith
  have h1 : ((repunits k ∩ Set.Icc 1 x).ncard : ℝ) ≤ 3 * Real.log x := by
    calc
      ((repunits k ∩ Set.Icc 1 x).ncard : ℝ) ≤ N := by exact_mod_cast hcard
      _ ≤ 3 * Real.log x := hN2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg hnonneg]
  exact h1

end TLMC.P00000000007
