import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace Game1214

/-- The take-all game: at heap `n + 1`, the sole option is the terminal heap `0`
exactly when `b n` is true. -/
def options (b : ℕ → Bool) (h : ℕ) : Finset ℕ :=
  if h > 0 ∧ b (h - 1) = true then {0} else ∅

def grundy (b : ℕ → Bool) (h : ℕ) : ℕ :=
  if h > 0 ∧ b (h - 1) = true then 1 else 0

/-- Characterization of minimum excluded value. -/
def IsMex (s : Finset ℕ) (m : ℕ) : Prop :=
  m ∉ s ∧ ∀ k < m, k ∈ s

theorem grundy_isMex (b : ℕ → Bool) (h : ℕ) :
    IsMex (options b h) (grundy b h) := by
  by_cases hh : h > 0 ∧ b (h - 1) = true
  · simp [IsMex, options, grundy, hh]
  · simp [IsMex, options, grundy, hh]

theorem options_strictly_decrease (b : ℕ → Bool) (h : ℕ) :
    ∀ m ∈ options b h, m < h := by
  intro m hm
  by_cases hh : h > 0 ∧ b (h - 1) = true
  · simp [options, hh] at hm
    simpa [hm] using hh.1
  · simp [options, hh] at hm

theorem grundy_isMex_of_options (b : ℕ → Bool) (h : ℕ) :
    IsMex ((options b h).image (grundy b)) (grundy b h) := by
  by_cases hh : h > 0 ∧ b (h - 1) = true
  · simp [IsMex, options, grundy, hh]
  · simp [IsMex, options, grundy, hh]

theorem grundy_positive_heap (b : ℕ → Bool) (n : ℕ) :
    grundy b (n + 1) = if b n then 1 else 0 := by
  simp [grundy]

theorem options_positive_heap (b : ℕ → Bool) (n : ℕ) :
    options b (n + 1) = if b n then {0} else ∅ := by
  simp [options]

end Game1214
