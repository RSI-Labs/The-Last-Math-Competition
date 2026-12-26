import Period88
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace Period88

noncomputable def pairPath {X I : Type} (A : Atlas X I) (i j : I) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, ∃ x y : X, x ∈ A.patch i ∧ y ∈ A.patch j ∧ Travel A x y r
    then Classical.choose h else 0

theorem pairPath_spec {X I : Type} (A : Atlas X I) (i j : I)
    (h : ∃ r : ℝ, ∃ x y : X, x ∈ A.patch i ∧ y ∈ A.patch j ∧ Travel A x y r) :
    ∃ x y : X, x ∈ A.patch i ∧ y ∈ A.patch j ∧ Travel A x y (pairPath A i j) := by
  classical
  simp only [pairPath, dif_pos h]
  exact Classical.choose_spec h

theorem travel_value_unique {X I : Type} (A : Atlas X I)
    (zeroLoops : ∀ x r, Travel A x x r → r = 0)
    {x y : X} {r s : ℝ} (hr : Travel A x y r) (hs : Travel A x y s) : r = s := by
  have hloop : Travel A x x (r - s) := by
    have h := Travel.join hr (Travel.reverse hs)
    simpa only [sub_eq_add_neg] using h
  have hz := zeroLoops x (r - s) hloop
  linarith

private theorem abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc
    |a - b| = |a + -b| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

/-- A finite atlas and vanishing loop displacement bound every travel displacement,
without requiring that the atlas be connected. -/
theorem pair_bound {X I : Type} [Fintype I]
    (A : Atlas X I) (zeroLoops : ∀ x r, Travel A x x r → r = 0) :
    ∃ B : ℝ, ∀ x y r, Travel A x y r → |r| ≤ B := by
  classical
  let B : ℝ := (∑ p : I × I, |pairPath A p.1 p.2|) + 4 * |A.bound|
  refine ⟨B, ?_⟩
  intro x y r hxy
  obtain ⟨i, hxi⟩ := A.cover x
  obtain ⟨j, hyj⟩ := A.cover y
  have hpair : ∃ q : ℝ, ∃ u v : X, u ∈ A.patch i ∧ v ∈ A.patch j ∧ Travel A u v q :=
    ⟨r, x, y, hxi, hyj, hxy⟩
  obtain ⟨u, v, hui, hvj, huv⟩ := pairPath_spec A i j hpair
  have hsum : |pairPath A i j| ≤ ∑ p : I × I, |pairPath A p.1 p.2| := by
    have hs := Finset.single_le_sum
      (s := Finset.univ) (f := fun p : I × I => |pairPath A p.1 p.2|)
      (fun p hp => abs_nonneg _) (Finset.mem_univ (i, j))
    simpa using hs
  have hcoordx : |A.coord i x| ≤ A.bound := A.bounded i x hxi
  have hcoordu : |A.coord i u| ≤ A.bound := A.bounded i u hui
  have hcoordy : |A.coord j y| ≤ A.bound := A.bounded j y hyj
  have hcoordv : |A.coord j v| ≤ A.bound := A.bounded j v hvj
  have hbound_nonneg : 0 ≤ |A.bound| := abs_nonneg _
  have hcoords : |A.coord i u - A.coord i x| ≤ 2 * |A.bound| := by
    calc
      |A.coord i u - A.coord i x| ≤ |A.coord i u| + |A.coord i x| := abs_sub_le_abs_add _ _
      _ ≤ 2 * |A.bound| := by
        have h1 : |A.coord i u| ≤ |A.bound| := le_trans hcoordu (le_abs_self _)
        have h2 : |A.coord i x| ≤ |A.bound| := le_trans hcoordx (le_abs_self _)
        linarith
  have hcoords' : |A.coord j y - A.coord j v| ≤ 2 * |A.bound| := by
    calc
      |A.coord j y - A.coord j v| ≤ |A.coord j y| + |A.coord j v| := abs_sub_le_abs_add _ _
      _ ≤ 2 * |A.bound| := by
        have h1 : |A.coord j y| ≤ |A.bound| := le_trans hcoordy (le_abs_self _)
        have h2 : |A.coord j v| ≤ |A.bound| := le_trans hcoordv (le_abs_self _)
        linarith
  have hconstructed : Travel A x y
      ((A.coord i u - A.coord i x) + pairPath A i j + (A.coord j y - A.coord j v)) := by
    have h1 : Travel A x u (A.coord i u - A.coord i x) :=
      Travel.segment (A := A) i x u hxi hui
    have h2 := Travel.join h1 huv
    have h3 : Travel A v y (A.coord j y - A.coord j v) :=
      Travel.segment (A := A) j v y hvj hyj
    simpa only [add_assoc] using Travel.join h2 h3
  have heq := travel_value_unique A zeroLoops hxy hconstructed
  rw [heq]
  dsimp [B]
  calc
    |(A.coord i u - A.coord i x) + pairPath A i j + (A.coord j y - A.coord j v)|
        ≤ |A.coord i u - A.coord i x| + |pairPath A i j| + |A.coord j y - A.coord j v| := by
          calc
            _ = |((A.coord i u - A.coord i x) + pairPath A i j) + (A.coord j y - A.coord j v)| := by
              rfl
            _ ≤ |(A.coord i u - A.coord i x) + pairPath A i j| + |A.coord j y - A.coord j v| := abs_add_le _ _
            _ ≤ |A.coord i u - A.coord i x| + |pairPath A i j| + |A.coord j y - A.coord j v| := by
              gcongr
              exact abs_add_le _ _
    _ ≤ (∑ p : I × I, |pairPath A p.1 p.2|) + 4 * |A.bound| := by
      linarith

end Period88
