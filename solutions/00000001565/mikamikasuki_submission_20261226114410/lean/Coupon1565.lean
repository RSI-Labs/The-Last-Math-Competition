import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Coupon1565

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

noncomputable def encodeBad (f : {g : Fin n → V // ¬ Function.Surjective g}) :
    Σ y : V, Fin n → {v : V // v ≠ y} := by
  classical
  have hmiss : ∃ y : V, ∀ i, f.1 i ≠ y := by
    by_contra h
    push Not at h
    apply f.2
    intro y
    obtain ⟨i, hi⟩ := h y
    exact ⟨i, hi⟩
  let y := Classical.choose hmiss
  refine ⟨y, fun i => ⟨f.1 i, ?_⟩⟩
  exact Classical.choose_spec hmiss i

theorem bad_function_card_le (n : ℕ) :
    Fintype.card {f : Fin n → V // ¬ Function.Surjective f} ≤
      Fintype.card V * (Fintype.card V - 1) ^ n := by
  classical
  let enc := encodeBad (V := V) (n := n)
  let decode : (Σ y : V, Fin n → {v : V // v ≠ y}) → (Fin n → V) :=
    fun z i => (z.2 i).val
  have hinj : Function.Injective enc := by
    intro a b hab
    have hdecode : decode (enc a) = decode (enc b) := congrArg decode hab
    apply Subtype.ext
    funext i
    have hi := congrFun hdecode i
    simpa [decode, enc, encodeBad] using hi
  calc
    Fintype.card {f : Fin n → V // ¬ Function.Surjective f} ≤
        Fintype.card (Σ y : V, Fin n → {v : V // v ≠ y}) :=
      Fintype.card_le_of_injective enc hinj
    _ = Fintype.card V * (Fintype.card V - 1) ^ n := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_pi_const]
      have hcard : ∀ y : V, Fintype.card {v : V // v ≠ y} = Fintype.card V - 1 := by
        intro y
        rw [Fintype.card_subtype_compl]
        simp
      simp_rw [hcard]
      simp [Finset.sum_const, Finset.card_univ]

end Coupon1565
