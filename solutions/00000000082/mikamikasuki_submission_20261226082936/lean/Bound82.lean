import Compact82
import Action82
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped UpperHalfPlane
set_option maxHeartbeats 1000000

namespace Length82

/-- Translates meeting two compact sets move the basepoint in a bounded
hyperbolic region, hence have uniformly bounded Lorentz coordinates. -/
theorem bounded_coords (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L)
    (w : ℍ) : ∃ R : ℝ, ∀ g : Deck,
      ((g • ·) '' K ∩ L).Nonempty → ∀ i, |vec (g • w) i| ≤ R := by
  obtain ⟨rK, hKsub⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨rL, hLsub⟩ := hL.isBounded.subset_closedBall UpperHalfPlane.I
  let D := rK + rL + dist UpperHalfPlane.I w
  let R := Real.sqrt 3 * Real.cosh D
  refine ⟨R, ?_⟩
  intro g hg i
  rcases hg with ⟨u, hu, huL⟩
  rcases hu with ⟨k, hk, rfl⟩
  have hkr : dist UpperHalfPlane.I k ≤ rK := by simpa [Metric.mem_closedBall, dist_comm] using hKsub hk
  have hlr : dist UpperHalfPlane.I (g • k) ≤ rL := by simpa [Metric.mem_closedBall, dist_comm] using hLsub huL
  have hrK : 0 ≤ rK := le_trans dist_nonneg hkr
  have hrL : 0 ≤ rL := le_trans dist_nonneg hlr
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdist : dist UpperHalfPlane.I (g • w) ≤ D := by
    have ht := dist_triangle UpperHalfPlane.I (g • k) (g • w)
    have hi := (deck_iso g).dist_eq k w
    have hkw := dist_triangle k UpperHalfPlane.I w
    dsimp [D]
    rw [hi] at ht
    have hkr' : dist k UpperHalfPlane.I ≤ rK := by simpa [dist_comm] using hkr
    linarith
  have hcosh : Real.cosh (dist UpperHalfPlane.I (g • w)) ≤ Real.cosh D := by
    have habs : |dist UpperHalfPlane.I (g • w)| ≤ |D| := by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hD]
      exact hdist
    have hc := (Real.cosh_le_cosh).2 habs
    exact hc
  have hheight : Z (g • w) ≤ Real.cosh D := by
    have h := lorentz_distance UpperHalfPlane.I (g • w)
    have hiX : X UpperHalfPlane.I = 0 := by simp [X, UpperHalfPlane.I]
    have hiY : Y UpperHalfPlane.I = 0 := by simp [Y, UpperHalfPlane.I]
    have hiZ : Z UpperHalfPlane.I = 1 := by simp [Z, UpperHalfPlane.I]
    rw [hiX, hiY, hiZ] at h
    have he : Real.cosh (dist UpperHalfPlane.I (g • w)) = Z (g • w) := by linarith
    rw [he] at hcosh
    exact hcosh
  have hs := (on_sheet (g • w)).1
  have hz : 0 < Z (g • w) := (on_sheet (g • w)).2
  have hroot : 0 < Real.sqrt 3 := by positivity
  have hroot2 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx2 : (X (g • w))^2 ≤ 3 * (Z (g • w))^2 := by nlinarith [sq_nonneg (Y (g • w))]
  have hy2 : (Y (g • w))^2 ≤ 3 * (Z (g • w))^2 := by nlinarith [sq_nonneg (X (g • w))]
  have hx : |X (g • w)| ≤ Real.sqrt 3 * Z (g • w) := by
    have habs : 0 ≤ |X (g • w)| := abs_nonneg _
    have hsquare : |X (g • w)|^2 ≤ (Real.sqrt 3 * Z (g • w))^2 := by
      simpa only [sq_abs, mul_pow, hroot2] using hx2
    have hpos : 0 ≤ Real.sqrt 3 * Z (g • w) := mul_nonneg hroot.le hz.le
    nlinarith [sq_nonneg (|X (g • w)| - Real.sqrt 3 * Z (g • w))]
  have hy : |Y (g • w)| ≤ Real.sqrt 3 * Z (g • w) := by
    have habs : 0 ≤ |Y (g • w)| := abs_nonneg _
    have hsquare : |Y (g • w)|^2 ≤ (Real.sqrt 3 * Z (g • w))^2 := by
      simpa only [sq_abs, mul_pow, hroot2] using hy2
    have hpos : 0 ≤ Real.sqrt 3 * Z (g • w) := mul_nonneg hroot.le hz.le
    nlinarith [sq_nonneg (|Y (g • w)| - Real.sqrt 3 * Z (g • w))]
  have hRcosh : Real.cosh D ≤ R := by
    dsimp [R]
    have h1 : 1 ≤ Real.sqrt 3 := by nlinarith [hroot2]
    have hcoshD : 0 ≤ Real.cosh D := (Real.cosh_pos D).le
    nlinarith
  have hRheight : Real.sqrt 3 * Z (g • w) ≤ R := by
    dsimp [R]
    exact mul_le_mul_of_nonneg_left hheight (le_of_lt hroot)
  fin_cases i
  · exact hx.trans hRheight
  · exact hy.trans hRheight
  · simpa [vec, abs_of_nonneg (le_of_lt hz)] using hheight.trans hRcosh

end Length82
