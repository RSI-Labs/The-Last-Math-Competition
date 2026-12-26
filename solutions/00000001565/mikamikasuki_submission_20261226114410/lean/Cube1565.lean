import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Combination

namespace Brown1565

/-- The Boolean vertices of the unit cube in `Fin d` coordinates. -/
def boolVertex {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then 1 else 0

theorem boolVertex_range_eq_pi (d : ℕ) :
    Set.range (fun v : Fin d → Bool => boolVertex (d := d) v) =
      Set.pi Set.univ (fun _ : Fin d => ({0, 1} : Set ℝ)) := by
  classical
  ext x
  constructor
  · rintro ⟨v, rfl⟩ i hi
    simp [boolVertex]
  · intro hx
    have hx' : ∀ i : Fin d, x i = 0 ∨ x i = 1 := by
      intro i
      have hi := hx i (Set.mem_univ i)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hi
    let v : Fin d → Bool := fun i => decide (x i = 1)
    refine ⟨v, ?_⟩
    funext i
    by_cases h : x i = 1
    · simp [boolVertex, v, h]
    · have h0 : x i = 0 := by
        rcases hx' i with h0 | h1
        · exact h0
        · exact (h h1).elim
      simp [boolVertex, v, h0]

theorem convexHull_boolVertex_eq_cube (d : ℕ) :
    convexHull ℝ (Set.range (fun v : Fin d → Bool => boolVertex (d := d) v)) =
      Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
  rw [boolVertex_range_eq_pi, convexHull_pi]
  congr 1
  funext i
  rw [convexHull_pair]
  exact segment_eq_Icc (by norm_num)

theorem cube_subset_convexHull_boolVertex (d : ℕ) :
    Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) ⊆
      convexHull ℝ (Set.range (fun v : Fin d → Bool => boolVertex (d := d) v)) := by
  rw [convexHull_boolVertex_eq_cube]

/-- In endpoint notation, the convex hull of all Boolean vertices contains
the product unit cube. -/
theorem Icc_zero_one_subset_convexHull_boolVertex (d : ℕ) :
    Set.Icc (0 : Fin d → ℝ) (fun _ => 1) ⊆
      convexHull ℝ (Set.range (fun v : Fin d → Bool => boolVertex (d := d) v)) := by
  rw [convexHull_boolVertex_eq_cube]
  intro x hx i _
  exact ⟨hx.1 i, hx.2 i⟩

end Brown1565
