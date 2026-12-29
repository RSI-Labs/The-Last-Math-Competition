module

public import Mathlib.Computability.Halting

@[expose] public section

namespace TLMC.P00000000103

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- A primitive recursive test for a bounded witness to halting on input zero. -/
theorem bounded : ∃ f : ℕ → ℕ, Nat.Primrec f ∧ ∀ c : Nat.Partrec.Code,
    (Nat.Partrec.Code.eval c 0).Dom ↔ ∃ k : ℕ, f (Nat.pair (Encodable.encode c) k) = 1 := by
  let run (n : ℕ) := evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1) 0
  have hrun : Primrec run := primrec_evaln.comp
    (((Primrec.snd.comp Primrec.unpair).pair
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))).pair (Primrec.const 0))
  have test (o : Option ℕ) : (bif o.isSome then 1 else 0 : ℕ) = 1 ↔ ∃ x, x ∈ o := by
    cases o <;> simp
  refine ⟨fun n ↦ bif (run n).isSome then 1 else 0,
    Primrec.nat_iff.mp (Primrec.cond (Primrec.option_isSome.comp hrun)
      (Primrec.const 1) (Primrec.const 0)), fun c ↦ ?_⟩
  simp only [Part.dom_iff_mem, evaln_complete, test, run, Nat.unpair_pair, Denumerable.ofNat_encode]
  exact exists_comm

end TLMC.P00000000103
