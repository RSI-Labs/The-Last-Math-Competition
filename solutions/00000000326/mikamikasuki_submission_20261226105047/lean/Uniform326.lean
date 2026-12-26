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

/-- Any approximation error bounded above by nearest-integer error
admits exponent one. This includes absolute rational approximation error. -/
def levels (err : ℝ → ℕ → ℝ) (τ : ℝ) : Set ℝ :=
  {x | IsLUB {w : ℝ | ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ q ≤ N ∧
    err x q < (N : ℝ) ^ (-w)} τ}

theorem robust (err : ℝ → ℕ → ℝ)
    (h : ∀ x q, 0 < q → err x q ≤ |(q : ℝ)*x - round ((q : ℝ)*x)|) :
    ∀ τ : ℝ, τ < 1 → dimH (levels err τ) = ENNReal.ofReal (packingDim (levels err τ)) := by
  intro τ ht
  have hempty : levels err τ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply ht.not_ge
    apply hx.1
    change ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ err x q < (N : ℝ) ^ (-(1:ℝ))
    filter_upwards [dirichlet x] with N hN
    obtain ⟨q,hq,hqn,he⟩ := hN
    exact ⟨q,hq,hqn,(h x q hq).trans_lt he⟩
  rw [hempty,dimH_empty,packing_empty,ENNReal.ofReal_zero]

noncomputable def rationalError (x : ℝ) (q : ℕ) : ℝ :=
  |x - (round ((q : ℝ)*x) : ℝ) / q|

theorem rational_levels :
    ∀ τ : ℝ, τ < 1 → dimH (levels rationalError τ) =
      ENNReal.ofReal (packingDim (levels rationalError τ)) := by
  apply robust
  intro x q hq
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by positivity
  unfold rationalError
  rw [show x - (round ((q : ℝ)*x) : ℝ) / q =
      ((q : ℝ)*x - round ((q : ℝ)*x)) / q by field_simp, abs_div,abs_of_pos hpos]
  exact div_le_self (abs_nonneg _) hq'
end Uniform326
#print axioms Uniform326.disproof
#print axioms Uniform326.rational_levels
