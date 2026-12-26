import Mathlib.GroupTheory.FreeGroup.Reduce

namespace Word970

/-- A raw two-letter word consisting of the generator followed by its formal inverse. -/
def word : List (Unit × Bool) := [((), true), ((), false)]

theorem word_length : word.length = 2 := rfl

/-- The involution on words reverses order and flips each inverse marker. -/
def starWord (w : List (Unit × Bool)) : List (Unit × Bool) := FreeGroup.invRev w

theorem word_selfAdjoint : starWord word = word := by
  simp [starWord, word, FreeGroup.invRev]

/-- Evaluation of the two-letter self-adjoint word in the free group on one generator. -/
def evalWord : FreeGroup Unit := FreeGroup.mk word

theorem evalWord_eq_one : evalWord = 1 := by
  apply (FreeGroup.toWord_eq_nil_iff).mp
  simp [evalWord, word, FreeGroup.toWord_mk, FreeGroup.reduce]

theorem generator_times_inverse_eq_one :
    FreeGroup.of () * (FreeGroup.of () : FreeGroup Unit)⁻¹ = 1 := by
  exact mul_inv_cancel _

end Word970
