import Turtles1205
open Filter Topology
namespace Turtles1205

/-- Run count in the first n entries starting at index a. -/
def runs (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => runs f a n + if n = 0 ∨ f (a+n) ≠ f (a+n-1) then 1 else 0

theorem singleton_runs (a n : ℕ) : runs allOn a n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n = 0 ∨ allOn (a+n) ≠ allOn (a+n-1) := by
      by_cases hn : n = 0
      · exact Or.inl hn
      · right
        have hh := adjacent (a+n-1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ a+n)] at hh
    rw [runs,ih,if_pos h]

noncomputable def meanRun (a n : ℕ) : ℝ := (n:ℝ) / runs allOn a n

theorem run_limit (a : ℕ) : Tendsto (meanRun a) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [meanRun,singleton_runs,hn.ne']

theorem disproof (a : ℕ) : ¬ Tendsto (meanRun a) atTop (𝓝 3) := by
  intro h
  have := tendsto_nhds_unique (run_limit a) h
  norm_num at this
#print axioms disproof
end Turtles1205
