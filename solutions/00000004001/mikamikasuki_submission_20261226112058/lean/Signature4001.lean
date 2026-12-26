import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
open Filter Topology

namespace Brown4001

/-- Scalar signature truncated after levels one and two. -/
abbrev Signature2 := ℝ × ℝ

/-- Signature of a single straight segment with increment `d`:
the level-two iterated integral is `d²/2`. -/
noncomputable def segment (d : ℝ) : Signature2 := (d, d ^ 2 / 2)

/-- Chen's concatenation law, truncated at level two. -/
noncomputable def chen (s t : Signature2) : Signature2 :=
  (s.1 + t.1, s.2 + s.1 * t.1 + t.2)

/-- Chen-recursive signature of a polygonal path given by its segment increments. -/
noncomputable def polygonSignature : List ℝ → Signature2
  | [] => (0, 0)
  | d :: ds => chen (segment d) (polygonSignature ds)

/-- The polygonal signature depends only on the total displacement. -/
theorem polygonSignature_eq (ds : List ℝ) :
    polygonSignature ds = (ds.sum, ds.sum ^ 2 / 2) := by
  induction ds with
  | nil => simp [polygonSignature]
  | cons d ds ih =>
      simp [polygonSignature, segment, chen, ih]
      ring

/-- For any path partition whose increments telescope to the endpoint
displacement, its polygonal level-two signature is exactly the endpoint formula. -/
theorem polygonal_level_two_eq_endpoint (x₀ x₁ : ℝ) (ds : List ℝ)
    (htel : ds.sum = x₁ - x₀) :
    (polygonSignature ds).2 = (x₁ - x₀) ^ 2 / 2 := by
  rw [polygonSignature_eq, htel]

/-- Every sequence of polygonal approximations with the same endpoints has
level-two signatures converging to the same value. In particular this applies
when the partition mesh tends to zero; the equality holds at every mesh. -/
theorem polygonal_level_two_tendsto {P : ℕ → List ℝ} (x₀ x₁ : ℝ)
    (htel : ∀ n, (P n).sum = x₁ - x₀) :
    Tendsto (fun n => (polygonSignature (P n)).2) atTop
      (𝓝 ((x₁ - x₀) ^ 2 / 2)) := by
  simp_rw [polygonal_level_two_eq_endpoint x₀ x₁ (P _) (htel _)]
  exact tendsto_const_nhds

/-- The successive increments determined by a finite list of path values. -/
noncomputable def pathIncrements : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: pathIncrements (b :: rest)

/-- First and last values of a sampled path; the empty list is assigned zero. -/
def pathEndpoints : List ℝ → ℝ × ℝ
  | [] => (0, 0)
  | [a] => (a, a)
  | a :: b :: rest => (a, (pathEndpoints (b :: rest)).2)

theorem pathIncrements_sum (xs : List ℝ) :
    (pathIncrements xs).sum = (pathEndpoints xs).2 - (pathEndpoints xs).1 := by
  induction xs with
  | nil => simp [pathIncrements, pathEndpoints]
  | cons a xs ih =>
      cases xs with
      | nil => simp [pathIncrements, pathEndpoints]
      | cons b rest =>
          simp only [pathIncrements, List.sum_cons]
          rw [ih]
          cases rest <;> simp [pathEndpoints]

/-- Polygonal approximation to an arbitrary real-valued path from its values
at a finite partition. -/
noncomputable def sampledPathSignature (X : ℝ → ℝ) (ts : List ℝ) : Signature2 :=
  polygonSignature (pathIncrements (ts.map X))

theorem sampledPath_level_two (X : ℝ → ℝ) (ts : List ℝ) :
    (sampledPathSignature X ts).2 =
      ((pathEndpoints (ts.map X)).2 - (pathEndpoints (ts.map X)).1) ^ 2 / 2 := by
  apply polygonal_level_two_eq_endpoint
  exact pathIncrements_sum _

/-- If a sequence of partitions samples a fixed pair of endpoints, its level-two
polygonal signatures converge. Mesh control is unnecessary because the
polygonal level-two value is already exactly constant for every partition. -/
theorem sampledPath_level_two_tendsto {P : ℕ → List ℝ} (X : ℝ → ℝ) (a b : ℝ)
    (hfirst : ∀ n, (pathEndpoints ((P n).map X)).1 = a)
    (hlast : ∀ n, (pathEndpoints ((P n).map X)).2 = b) :
    Tendsto (fun n => (sampledPathSignature X (P n)).2) atTop
      (𝓝 ((b - a) ^ 2 / 2)) := by
  simp_rw [sampledPath_level_two, hfirst, hlast]
  exact tendsto_const_nhds

end Brown4001
