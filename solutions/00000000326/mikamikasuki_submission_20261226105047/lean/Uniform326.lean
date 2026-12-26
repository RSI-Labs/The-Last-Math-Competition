import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter Topology
namespace Uniform326

def admissible (x w : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ q ≤ N ∧
    |(q : ℝ) * x - round ((q : ℝ) * x)| < (N : ℝ) ^ (-w)

def spectrum (τ : ℝ) := {x : ℝ | IsLUB {w : ℝ | admissible x w} τ}

theorem dirichlet (x : ℝ) : admissible x 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  obtain ⟨q,hq,hqn,h⟩ := Real.exists_nat_abs_mul_sub_round_le x hN
  refine ⟨q,hq,hqn,h.trans_lt ?_⟩
  rw [Real.rpow_neg (by positivity : 0 ≤ (N : ℝ)),Real.rpow_one,← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem empty_below_one (τ : ℝ) (h : τ < 1) : spectrum τ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h.not_ge (hx.1 (show (1 : ℝ) ∈ {w : ℝ | admissible x w} from dirichlet x))

def BoxBound (s : ℝ) (E : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∃ F : Finset ℝ,
    E ⊆ (⋃ x ∈ F, Set.Icc (x-r) (x+r)) ∧ (F.card : ℝ) * r ^ s ≤ C

/-- Critical exponent formulation of modified upper box dimension. -/
def exponents (A : Set ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ E : ℕ → Set ℝ, A ⊆ ⋃ i, E i ∧ ∀ i, BoxBound s (E i)}

noncomputable def packingDim (A : Set ℝ) : ℝ := sInf (exponents A)

theorem packing_empty : packingDim ∅ = 0 := by
  unfold packingDim
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨le_rfl,fun _ => ∅,Set.empty_subset _,fun _ => ⟨1,one_pos,?_⟩⟩
    exact fun _ _ _ => ⟨∅,Set.empty_subset _,by simp⟩
  · exact fun _ hs => hs.1

theorem disproof : ¬ ∀ τ : ℝ, 0 < τ → τ < 2 →
    dimH (spectrum τ) ≠ ENNReal.ofReal (packingDim (spectrum τ)) := by
  intro h
  have he := h (1/2) (by norm_num) (by norm_num)
  rw [empty_below_one _ (by norm_num),dimH_empty,packing_empty] at he
  exact he ENNReal.ofReal_zero.symm
end Uniform326
#print axioms Uniform326.disproof
