import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
namespace Frames3164
noncomputable section
abbrev Dict := Fin 6 → Fin 3 → ℝ
def gram (d : Dict) (i j : Fin 6) := ∑ k, d i k * d j k
def UnitCols (d : Dict) := ∀ i, gram d i i = 1
def Tight (d : Dict) := ∀ a b, (∑ i, d i a * d i b) = if a = b then 2 else 0
def ETF (d : Dict) := UnitCols d ∧ Tight d ∧ ∃ c : ℝ, ∀ i j, i ≠ j → |gram d i j| = c
end
end Frames3164
