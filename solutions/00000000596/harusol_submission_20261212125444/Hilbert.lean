import Hilbert.Local
import Hilbert.Base
import Hilbert.Dimension
import Hilbert.Polynomial

/- TLMC 596. The first conjunct alone is false, already for maximal
   ideals of Noetherian local rings of Krull dimension three. -/
namespace TLMC596

abbrev ExampleRing := PowerSeries (PowerSeries (PowerSeries (ZMod 16)))

/-- Coefficients of the eventual Hilbert–Samuel polynomial, with the
    alternating sign convention. The witness k keeps equality with the
    extended natural length explicit, including its finiteness. -/
def Coefficients (R : Type) [CommRing R] [IsLocalRing R] (a b c d : ℤ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ k : ℕ, L R (n+1) = k ∧ (k : ℤ) = P₃ a b c d n

theorem coefficients_unique {R : Type} [CommRing R] [IsLocalRing R]
    {a b c d a' b' c' d' : ℤ}
    (h : Coefficients R a b c d) (h' : Coefficients R a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨N, h⟩ := h
  obtain ⟨M, h'⟩ := h'
  apply unique a b c d a' b' c' d' (max N M)
  intro n hn
  obtain ⟨k,hk,pk⟩ := h n (by omega)
  obtain ⟨l,hl,pl⟩ := h' n (by omega)
  have e : k = l := Nat.cast_injective (R := ℕ∞) (hk.symm.trans hl)
  rw [← pk, ← pl, e]

private theorem length_acc (R : Type) [CommRing R] [IsLocalRing R]
    (f : ℕ → ℕ) (hf : ∀ n, L R n = f n) (n : ℕ) :
    L (PowerSeries R) n = acc f n := by
  induction n with
  | zero => simp [L_zero, acc]
  | succ n ih => rw [L_succ, ih, hf, acc, Nat.cast_add]

theorem example_length (n : ℕ) : L ExampleRing n = F₃ n := by
  apply length_acc _ F₂
  apply length_acc _ F₁
  apply length_acc _ F₀
  intro t
  unfold L
  rw [maximalIdeal16]
  exact base_length t

theorem coefficients_example : Coefficients ExampleRing 4 6 4 1 := by
  exact ⟨3, fun n hn => ⟨F₃ (n+1), example_length _, sum₃ n hn⟩⟩

theorem counterexample :
    IsNoetherianRing ExampleRing ∧ ringKrullDim ExampleRing = 3 ∧
    Coefficients ExampleRing 4 6 4 1 ∧
    ∀ a b c d, Coefficients ExampleRing a b c d → d = 1 ∧ ¬ d ≤ 0 := by
  refine ⟨inferInstance, dim_example, coefficients_example, ?_⟩
  intro a b c d h
  have hd := (coefficients_unique h coefficients_example).2.2.2
  exact ⟨hd, by omega⟩

/-- Restriction of the proposed sign bound to dimension three. -/
def NonpositiveInDimensionThree : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    ringKrullDim R = 3 → ∀ a b c d, Coefficients R a b c d → d ≤ 0

theorem disproof : ¬ NonpositiveInDimensionThree := by
  intro h
  obtain ⟨_, dim, coeffs, forced⟩ := counterexample
  exact (forced 4 6 4 1 coeffs).2 (h ExampleRing dim 4 6 4 1 coeffs)

#print axioms TLMC596.counterexample
#print axioms TLMC596.disproof
end TLMC596
