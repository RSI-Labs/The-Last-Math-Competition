import Main.Asymptotic
import Main.Blocks
import Main.Count
import Main.Grid
import Main.Jet
import Main.Lift
import Main.Lower
import Main.Ratio
import Main.RootCount
import Main.Upper

namespace TLMC.P00000000068

/-- Uniform finite-field Kakeya asymptotics in every fixed positive dimension `n + 1`. -/
theorem main :
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      Q ≤ Fintype.card F →
        |(minCard n F : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) - (1 : ℝ) / 2 ^ n| < ε :=
  asymptotic lower

end TLMC.P00000000068
