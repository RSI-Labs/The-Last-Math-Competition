import Mathlib.Algebra.Ring.Divisibility.Basic
import Window

namespace Window101

/-- A binary signal which is true exactly on the multiples of `s`. -/
def residueIndicator (s : ℕ) : ℤ → Bool := fun j => decide ((s : ℤ) ∣ j)

/-- The identically false signal. -/
def zeroIndicator : ℤ → Bool := fun _ => false

def Least (x : ℤ → Bool) (n : ℕ) : Prop :=
  0 < n ∧
    (∀ i : ℤ, x (i + n) = x i) ∧
    ∀ m : ℕ, 0 < m → (∀ i : ℤ, x (i + m) = x i) → n ≤ m

theorem residueIndicator_good {S : Set ℕ} {s : ℕ}
    (hs : s ∈ S) (hs1 : 1 < s) : Good S (residueIndicator s) := by
  intro a b h hh hlen ha hb hcover
  refine ⟨s, hs, hs1, ?_⟩
  intro j haj hj
  have haDiv : (s : ℤ) ∣ a := by
    simpa [residueIndicator] using ha
  have hDiv : (s : ℤ) ∣ j ↔ (s : ℤ) ∣ j - a := by
    constructor
    · intro hjDiv
      exact dvd_sub hjDiv haDiv
    · intro hjaDiv
      have hsum : (s : ℤ) ∣ (j - a) + a := dvd_add hjaDiv haDiv
      simpa using hsum
  simpa [residueIndicator] using hDiv

theorem residueIndicator_least {s : ℕ} (hs1 : 1 < s) :
    Least (residueIndicator s) s := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i
    change decide ((s : ℤ) ∣ i + (s : ℤ)) = decide ((s : ℤ) ∣ i)
    have hDiv : ((s : ℤ) ∣ i + (s : ℤ)) ↔ ((s : ℤ) ∣ i) := by
      constructor
      · intro hi
        have hsub : (s : ℤ) ∣ (i + (s : ℤ)) - (s : ℤ) :=
          dvd_sub hi (dvd_refl (s : ℤ))
        simpa using hsub
      · intro hi
        exact dvd_add hi (dvd_refl (s : ℤ))
    simp only [hDiv]
  · intro m hm hperiod
    have hdivInt : (s : ℤ) ∣ (m : ℤ) := by
      have hzero := hperiod 0
      simpa [residueIndicator] using hzero
    have hdivNat : s ∣ m := by exact_mod_cast hdivInt
    exact Nat.le_of_dvd hm hdivNat

theorem zeroIndicator_good (S : Set ℕ) : Good S zeroIndicator := by
  intro a b h hh hlen ha hb hcover
  simp [zeroIndicator] at ha

theorem zeroIndicator_least : Least zeroIndicator 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i
    rfl
  · intro m hm hperiod
    omega

end Window101
