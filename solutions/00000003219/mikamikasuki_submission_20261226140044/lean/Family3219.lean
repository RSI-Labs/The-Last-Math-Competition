import Flat3219
import Graded3219
import Tensor3219
import Fiber3219

open scoped TensorProduct
namespace Family3219

local instance : Algebra (ZMod 4) (ZMod 2) :=
  ZMod.algebra' (R := ZMod 2) 2 (by norm_num : 2 ∣ 4)

/-- The same constant polynomial computes every fiber Hilbert function
in every degree, although the coordinate algebra is not flat. -/
theorem counterexample :
    (∀ (K : Type) [Field K] [Algebra (ZMod 4) K], ∀ n : ℕ,
      Module.finrank K (Graded3219.piece K (K ⊗[ZMod 4] ZMod 2) n) =
        (1 : Polynomial ℕ).eval n) ∧
    ¬ Module.Flat (ZMod 4) (ZMod 2) := by
  refine ⟨?_, Flat3219.quotient_not_flat⟩
  intro K _ _ n
  rw [Polynomial.eval_one]
  exact Graded3219.hilbert K _ (Flat3219.tensor_fiber_finrank_one K) n

#print axioms counterexample
end Family3219
