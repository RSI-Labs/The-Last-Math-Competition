import Cube1565
import Tail1565
import Coupon1565
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Topology
namespace Brown1565
abbrev Vertex (d : ℕ) := Fin d → Bool
abbrev Sample (d n : ℕ) := Fin n → Vertex d
def cube (d : ℕ) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (0:ℝ) 1)
noncomputable def hull {d n : ℕ} (s : Sample d n) :=
  convexHull ℝ (Set.range (boolVertex ∘ s))

theorem volume_cube (d : ℕ) : volume (cube d) = 1 := by
  rw [cube, volume_pi_pi]
  simp

theorem hull_subset {d n : ℕ} (s : Sample d n) : hull s ⊆ cube d := by
  unfold cube
  rw [← convexHull_boolVertex_eq_cube]
  apply convexHull_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨s i,rfl⟩

theorem hull_full {d n : ℕ} {s : Sample d n} (hs : Function.Surjective s) :
    hull s = cube d := by
  unfold hull cube
  rw [Set.range_comp, hs.range_eq, Set.image_univ, convexHull_boolVertex_eq_cube]

noncomputable def ratio {d n : ℕ} (s : Sample d n) : ℝ :=
  (volume (hull s)).toReal / (volume (cube d)).toReal

theorem ratio_full {d n : ℕ} {s : Sample d n} (hs : Function.Surjective s) :
    ratio s = 1 := by simp [ratio, hull_full hs, volume_cube]

theorem ratio_le {d n : ℕ} (s : Sample d n) : ratio s ≤ 1 := by
  have h := measure_mono (μ := volume) (hull_subset s)
  rw [volume_cube] at h
  simpa [ratio, volume_cube] using ENNReal.toReal_mono (by simp) h

open Classical in
theorem sample_size (d : ℕ) :
    ∃ n : ℕ, Fintype.card (Vertex d) ≤ n ∧
    (Fintype.card {s : Sample d n // ¬ Function.Surjective s} : ℝ) /
      Fintype.card (Sample d n) < 1 / ((d:ℝ)+2) := by
  let N := Fintype.card (Vertex d)
  obtain ⟨n,hn,ht⟩ := Tail1565.exists_tail_lt N Fintype.card_pos (1 / ((d:ℝ)+2)) (by positivity)
  refine ⟨n,hn,lt_of_le_of_lt ?_ ht⟩
  rw [div_pow, ← mul_div_assoc]
  unfold Sample
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Coupon1565.bad_function_card_le (V := Vertex d) n
end Brown1565
