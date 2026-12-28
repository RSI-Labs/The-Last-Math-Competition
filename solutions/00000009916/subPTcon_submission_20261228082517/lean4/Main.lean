import Rips.Bounds

/-!
Conjecture 00000009916 requires, in particular, some O(n/ε) upper
bound. Even a threshold in n that depends on ε cannot make this true.
-/

noncomputable section

namespace TLMC.P00000009916

/-- An asymptotic upper bound only. We allow any positive constant,
arbitrarily small error cutoffs, and thresholds depending on the error. -/
def LinearUpper (cost : ℕ → ℝ → ℕ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ b : ℕ, cost n ε b ∧ (b : ℝ) ≤ C * (n : ℝ) / ε

variable (F : Type) [Field F]

/-- For each fixed small error, counterexamples exceed every proposed
linear budget at arbitrarily large input sizes. -/
theorem beyond_any_constant {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/4)
    (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ b : ℕ, Budget F n ε b → C * (n : ℝ) / ε < (b : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (N : ℝ) 6) (16*C/ε))
  obtain ⟨h, large⟩ := max_lt_iff.mp hn
  obtain ⟨nN, n6⟩ := max_lt_iff.mp h
  have hn6 : 6 ≤ n := by exact_mod_cast n6.le
  have pn : 0 < (n : ℝ) := by linarith
  refine ⟨n, by exact_mod_cast nN.le, ?_⟩
  intro b feasible
  have bound : (n : ℝ)^2 ≤ 16 * (b : ℝ) := by
    exact_mod_cast quadratic_lower F pos small hn6 feasible
  have strict : 16 * (C * (n : ℝ) / ε) < 16 * (b : ℝ) := calc
    _ = (16*C/ε) * (n : ℝ) := by ring
    _ < (n : ℝ)^2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right large pn
    _ ≤ _ := bound
  exact lt_of_mul_lt_mul_left strict (by norm_num)

/-- The obstruction already holds for arbitrary complexes, with only
their peak edge count charged and only degree one required. -/
theorem no_linear_relaxed : ¬ LinearUpper (Budget F) := by
  rintro ⟨C, ε₀, _, pe, h⟩
  let ε := min ε₀ (1/4)
  have pos : 0 < ε := lt_min pe (by norm_num)
  obtain ⟨N, bound⟩ := h ε pos (min_le_left _ _)
  obtain ⟨n, hn, gap⟩ := beyond_any_constant F pos (min_le_right _ _) C N
  obtain ⟨b, feasible, cheap⟩ := bound n hn
  exact not_le_of_gt (gap b feasible) cheap

/-- Disproof of the necessary upper bound for sparse Rips graphs,
over an arbitrary coefficient field. -/
theorem main : ¬ LinearUpper (GraphBudget F) := by
  rintro ⟨C, ε₀, pc, pe, h⟩
  apply no_linear_relaxed F
  refine ⟨C, ε₀, pc, pe, ?_⟩
  intro ε pos small
  obtain ⟨N, bound⟩ := h ε pos small
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨b, feasible, cheap⟩ := bound n hn
  exact ⟨b, relax F feasible, cheap⟩

end TLMC.P00000009916

#print axioms TLMC.P00000009916.main
#print axioms TLMC.P00000009916.single_stage_lower
#print axioms TLMC.P00000009916.quadratic_optimum
#print axioms TLMC.P00000009916.witness68
#print axioms TLMC.P00000009916.betti_one
