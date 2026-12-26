import Game1214
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Digits.Defs

namespace Game1214

variable {D : Type} [Encodable D]

/-- One finite rule for the heap game associated to a family of tests. -/
def diagonal (test : D → ℕ → Bool) (n : ℕ) : Bool :=
  match (Encodable.decode n : Option D) with
  | none => false
  | some d => !(test d (n+1))

theorem mismatch (test : D → ℕ → Bool) (d : D) :
    let h := Encodable.encode d + 1
    ¬ (test d h = true ↔ grundy (diagonal test) h = 1) := by
  dsimp only
  rw [grundy_positive_heap, diagonal, Encodable.encodek]
  cases he : test d (Encodable.encode d + 1) <;> simp [he]

/-- Base 0 or 1 denotes unary. For larger bases the order flag selects
most significant digit first or least significant digit first. -/
def numeral (b : ℕ) (msb : Bool) (n : ℕ) : List ℕ :=
  if b < 2 then List.replicate n 1
  else if msb then (Nat.digits b n).reverse else Nat.digits b n


/-- Even allowing arbitrary output conventions, any family indexed by finite
descriptions misses a take-all game. No effectiveness is needed here. -/
theorem countable_obstruction (predict : D → ℕ → ℕ) :
    ∃ b : ℕ → Bool, ∀ d : D, ∃ h : ℕ, predict d h ≠ grundy b h := by
  let test := fun (d : D) (h : ℕ) => decide (predict d h = 1)
  refine ⟨diagonal test, fun d => ⟨Encodable.encode d + 1, ?_⟩⟩
  intro he
  apply mismatch test d
  simp [test,he]
end Game1214
