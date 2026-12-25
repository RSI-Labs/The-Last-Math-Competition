/-
Deterministic finite automata and base-`k` representations of natural numbers.

This file contains only definitions and elementary lemmas:
* `TLMC.P00000000007.lpow`: the `m`-fold concatenation of a word with itself;
* `TLMC.P00000000007.rep`: the base-`k` representation of a natural number, most
  significant digit first (the empty word for `0`);
* `TLMC.P00000000007.val`: the number denoted by a digit word read in base `k`;
* `TLMC.P00000000007.IsAutomatic`: the set of numbers recognised by an automaton
  reading base-`k` digits.
-/
import Mathlib

namespace TLMC.P00000000007

/-- `lpow v m` is the word `v` concatenated with itself `m` times. -/
def lpow {α : Type*} (v : List α) : ℕ → List α
  | 0 => []
  | m + 1 => v ++ lpow v m

@[simp]
lemma lpow_zero {α : Type*} (v : List α) : lpow v 0 = [] := rfl

lemma lpow_length {α : Type*} (v : List α) (m : ℕ) : (lpow v m).length = m * v.length := by
  induction m with
  | zero => simp
  | succ m ih => rw [lpow, List.length_append, ih]; ring

section Automata

/-- If `b` is a loop at state `q` (reading `b` from `q` returns to `q`), then every power of
`b` can be read from `q` without leaving `q`. -/
lemma _root_.DFA.evalFrom_lpow_of_loop {α σ : Type*} (M : DFA α σ) {q : σ} {b : List α}
    (h : M.evalFrom q b = q) (m : ℕ) : M.evalFrom q (lpow b m) = q := by
  induction m with
  | zero => simp
  | succ m ih => rw [lpow, DFA.evalFrom_of_append, h, ih]

/-- Loop pumping.  If `M` accepts a word `x` whose length is at least the number of states,
then `x = a ++ b ++ c` with `b ≠ []` and `a ++ b^m ++ c` is accepted for every `m`. -/
lemma _root_.DFA.accepts_lpow {α σ : Type*} [Fintype σ] (M : DFA α σ) {x : List α}
    (hx : x ∈ M.accepts) (hlen : Fintype.card σ ≤ x.length) :
    ∃ a b c, x = a ++ b ++ c ∧ b ≠ [] ∧ a.length + b.length ≤ Fintype.card σ ∧
      ∀ m, a ++ lpow b m ++ c ∈ M.accepts := by
  obtain ⟨q, a, b, c, hx', hlen', hb, ha, hq, hc⟩ := M.evalFrom_split (s := M.start) hlen rfl
  refine ⟨a, b, c, hx', hb, hlen', fun m => ?_⟩
  have hx2 : M.evalFrom M.start (a ++ b ++ c) ∈ M.accept := by
    rw [DFA.mem_accepts, hx'] at hx
    exact hx
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, ha, hq] at hx2
  show M.evalFrom M.start (a ++ lpow b m ++ c) ∈ M.accept
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, ha, M.evalFrom_lpow_of_loop hq m]
  exact hx2

end Automata

section Rep

/-- The base-`k` representation of `n`, most significant digit first.  It is the reverse
of `Nat.digits k n`; in particular `rep k 0 = []`. -/
def rep (k n : ℕ) : List ℕ := (Nat.digits k n).reverse

/-- The number denoted by the digit word `w`, read most significant digit first, in
base `k`. -/
def val (k : ℕ) (w : List ℕ) : ℕ := Nat.ofDigits k w.reverse

/-- A word has no leading zero: its first symbol (if any) is nonzero. -/
def NoLead (w : List ℕ) : Prop := w.head? ≠ some 0

variable {k : ℕ}

lemma val_rep (n : ℕ) : val k (rep k n) = n := by
  simp [val, rep, Nat.ofDigits_digits]

lemma rep_zero : rep k 0 = [] := by simp [rep]

lemma mem_rep_iff {n d : ℕ} : d ∈ rep k n ↔ d ∈ Nat.digits k n := List.mem_reverse

lemma lt_of_mem_rep (hk : 1 < k) {n : ℕ} {d : ℕ} (h : d ∈ rep k n) : d < k :=
  Nat.digits_lt_base hk (mem_rep_iff.1 h)

/-- The most significant digit of a nonzero number is nonzero. -/
lemma digits_getLast?_ne_zero (hk : 1 < k) {n : ℕ} (h : Nat.digits k n ≠ []) :
    (Nat.digits k n).getLast? ≠ some 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · have hn : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.1 h
      rw [Nat.digits_of_lt k n hn hnk]
      simpa using hn
    · have hn : 0 < n := by
        have := Nat.digits_ne_nil_iff_ne_zero.1 h
        omega
      rw [Nat.digits_def' hk hn, List.getLast?_cons]
      have hd : Nat.digits k (n / k) ≠ [] := by
        intro hc
        have h0 : n / k = 0 := Nat.digits_eq_nil_iff_eq_zero.1 hc
        have := (Nat.div_eq_zero_iff).1 h0
        omega
      intro hcon
      apply ih (n / k) (Nat.div_lt_self hn hk) hd
      rw [List.getLast?_eq_some_getLast hd] at hcon ⊢
      simpa using hcon

lemma noLead_rep (hk : 1 < k) {n : ℕ} (hn : n ≠ 0) : NoLead (rep k n) := by
  unfold NoLead rep
  rw [List.head?_reverse]
  exact digits_getLast?_ne_zero hk (Nat.digits_ne_nil_iff_ne_zero.2 hn)

lemma noLead_nil : NoLead ([] : List ℕ) := by
  simp only [NoLead]
  exact fun h => nomatch h

lemma noLead_cons {a : ℕ} {w : List ℕ} (ha : a ≠ 0) : NoLead (a :: w) := by
  simp [NoLead, ha]

lemma noLead_of_append_left {w₁ w₂ : List ℕ} (h : NoLead w₁) (hw₁ : w₁ ≠ []) :
    NoLead (w₁ ++ w₂) := by
  obtain ⟨a, w₁, rfl⟩ := List.exists_cons_of_ne_nil hw₁
  have h' : (a :: w₁).head? ≠ some 0 := h
  simp only [List.head?_cons] at h'
  simp only [NoLead, List.head?_append, List.head?_cons, Option.some_or]
  exact h'

lemma noLead_of_append {w₁ w₂ : List ℕ} (h : NoLead (w₁ ++ w₂)) : NoLead w₁ := by
  simp only [NoLead, List.head?_append] at h ⊢
  cases h' : w₁.head? with
  | none => simp
  | some a =>
    rw [h'] at h
    simpa using h

lemma mem_lpow {α : Type*} {v : List α} {x : α} {m : ℕ} (h : x ∈ lpow v m) : x ∈ v := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [lpow, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact ih h

lemma noLead_take {w : List ℕ} {i : ℕ} (h : NoLead w) (hi : 0 < i) : NoLead (w.take i) := by
  simp only [NoLead, List.head?_take]
  simp only [show i ≠ 0 from Nat.ne_of_gt hi, ite_false]
  exact h

lemma val_nil : val k [] = 0 := rfl

lemma val_cons (a : ℕ) (w : List ℕ) : val k (a :: w) = a * k ^ w.length + val k w := by
  simp only [val, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_reverse]
  ring

lemma val_append (w₁ w₂ : List ℕ) :
    val k (w₁ ++ w₂) = val k w₁ * k ^ w₂.length + val k w₂ := by
  simp only [val, List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

lemma val_lpow_app (v t : List ℕ) (m : ℕ) :
    val k (lpow v (m + 1) ++ t) =
      val k v * k ^ (m * v.length + t.length) + val k (lpow v m ++ t) := by
  rw [lpow, List.append_assoc, val_append, val_append, List.length_append, lpow_length]

/-- The number of digits of `n` in base `k`. -/
lemma rep_length (hk : 1 < k) (n m : ℕ) : (rep k n).length ≤ m ↔ n < k ^ m := by
  simp [rep, Nat.digits_length_le_iff hk]

/-- A word without leading zero denotes a number whose representation is the word. -/
lemma rep_val (hk : 1 < k) {w : List ℕ} (hd : ∀ d ∈ w, d < k) (hl : NoLead w) :
    rep k (val k w) = w := by
  have hd' : ∀ d ∈ w.reverse, d < k := fun d h => hd d (List.mem_reverse.1 h)
  have hne : w.reverse.getLast? ≠ some 0 := by
    simpa only [NoLead, List.getLast?_reverse] using hl
  have hl' : ∀ h : w.reverse ≠ [], (w.reverse).getLast h ≠ 0 := by
    intro h h0
    exact hne (by rw [List.getLast?_eq_some_getLast h, h0])
  simp only [rep, val, Nat.digits_ofDigits k hk _ hd' hl', List.reverse_reverse]

/-- The value of a nonempty word without leading zero is positive. -/
lemma val_pos_of_noLead (hk : 0 < k) {w : List ℕ} (hw : w ≠ []) (hl : NoLead w) :
    0 < val k w := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  have hl' : (a :: w).head? ≠ some 0 := hl
  simp only [List.head?_cons] at hl'
  have ha : a ≠ 0 := by simpa using hl'
  rw [val_cons]
  have h1 : 0 < a := Nat.pos_of_ne_zero ha
  have h2 : 0 ≤ k ^ w.length * val k w := Nat.zero_le _
  have hk' : 1 ≤ k ^ w.length := Nat.one_le_pow _ _ hk
  have h3 : 0 < a * k ^ w.length := Nat.mul_pos h1 (by omega)
  omega

end Rep

/-- `k ^ L > 1` for `k ≥ 2`, `L ≥ 1`. -/
lemma one_lt_pow_cast {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L) : (1 : ℚ) < (k : ℚ) ^ L := by
  have h1 : 2 ^ 1 ≤ k ^ L := calc
    2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    _ ≤ k ^ L := Nat.pow_le_pow_left hk L
  norm_num at h1
  exact_mod_cast (show 1 < k ^ L by omega)

/-- `A` is recognised by an automaton reading base-`k` digits (i.e. `A` is `k`-automatic) if
some finite-state DFA `M` over the digit alphabet `ℕ` accepts exactly the base-`k`
representations of the elements of `A`. -/
def IsAutomatic (k : ℕ) (A : Set ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA ℕ σ), ∀ n, n ∈ A ↔ rep k n ∈ M.accepts

end TLMC.P00000000007
