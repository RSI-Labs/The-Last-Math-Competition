import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/- The alternating binomial basis for the length at exponent n+1,
   and the three successive partial sums for this example. -/
namespace TLMC596

def P₁ (a b : ℤ) (n : ℕ) : ℤ := a * (n+1 : ℤ) - b
def P₂ (a b c : ℤ) (n : ℕ) : ℤ :=
  a * (n+2).choose 2 - b * (n+1 : ℤ) + c
def P₃ (a b c d : ℤ) (n : ℕ) : ℤ :=
  a * (n+3).choose 3 - b * (n+2).choose 2 + c * (n+1 : ℤ) - d

private theorem inc₁ (a b : ℤ) (n : ℕ) :
    P₁ a b (n+1) - P₁ a b n = a := by
  simp only [P₁, Nat.cast_add, Nat.cast_one]
  ring

private theorem inc₂ (a b c : ℤ) (n : ℕ) :
    P₂ a b c (n+1) - P₂ a b c n = P₁ a b (n+1) := by
  unfold P₂ P₁
  rw [Nat.choose_succ_succ' (n+2) 1, Nat.choose_one_right]
  push_cast
  ring

private theorem inc₃ (a b c d : ℤ) (n : ℕ) :
    P₃ a b c d (n+1) - P₃ a b c d n = P₂ a b c (n+1) := by
  unfold P₃ P₂
  rw [Nat.choose_succ_succ' (n+3) 2, Nat.choose_succ_succ' (n+2) 1, Nat.choose_one_right]
  push_cast
  ring

theorem unique (a b c d a' b' c' d' : ℤ) (N : ℕ)
    (h : ∀ n ≥ N, P₃ a b c d n = P₃ a' b' c' d' n) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h₂ (n : ℕ) (hn : n ≥ N) : P₂ a b c (n+1) = P₂ a' b' c' (n+1) := by
    rw [← inc₃ a b c d, ← inc₃ a' b' c' d', h n hn, h (n+1) (by omega)]
  have h₁ (n : ℕ) (hn : n ≥ N) : P₁ a b (n+2) = P₁ a' b' (n+2) := by
    rw [← inc₂ a b c (n+1), ← inc₂ a' b' c' (n+1), h₂ n hn, h₂ (n+1) (by omega)]
  have ha : a = a' := by
    rw [← inc₁ a b (N+2), ← inc₁ a' b' (N+2), h₁ N le_rfl, h₁ (N+1) (by omega)]
  subst a'
  have hb := h₁ N le_rfl
  simp only [P₁, sub_right_inj] at hb
  subst b'
  have hc := h₂ N le_rfl
  simp only [P₂, add_right_inj] at hc
  subst c'
  have hd := h N le_rfl
  simp only [P₃, sub_right_inj] at hd
  exact ⟨rfl,rfl,rfl,hd⟩

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f n + f (n+1)

def F₀ (t : ℕ) := min t 4
def F₁ := acc F₀
def F₂ := acc F₁
def F₃ := acc F₂

private theorem sum₁ (n : ℕ) (hn : 3 ≤ n) : (F₁ (n+1) : ℤ) = P₁ 4 6 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : F₁ (n+1+1) = F₁ (n+1) + F₀ (n+1+1) := rfl
    rw [step, Nat.cast_add, ih, F₀, min_eq_right (by omega)]
    have := inc₁ 4 6 n
    omega

private theorem sum₂ (n : ℕ) (hn : 3 ≤ n) : (F₂ (n+1) : ℤ) = P₂ 4 6 4 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : F₂ (n+1+1) = F₂ (n+1) + F₁ (n+1+1) := rfl
    rw [step, Nat.cast_add, ih, sum₁ (n+1) (by omega)]
    have := inc₂ 4 6 4 n
    omega

theorem sum₃ (n : ℕ) (hn : 3 ≤ n) : (F₃ (n+1) : ℤ) = P₃ 4 6 4 1 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : F₃ (n+1+1) = F₃ (n+1) + F₂ (n+1+1) := rfl
    rw [step, Nat.cast_add, ih, sum₂ (n+1) (by omega)]
    have := inc₃ 4 6 4 1 n
    omega

end TLMC596
