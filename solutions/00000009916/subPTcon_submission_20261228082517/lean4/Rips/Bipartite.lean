import Rips.Persistence
import Mathlib.Data.Fintype.Sum

/-!
The shortest-path metric on K_{m+1,n+1}. Each part has an anchor
(vertex 0). A square through both anchors contains exactly one edge
disjoint from them, which supplies a private coordinate for the square.
-/

noncomputable section
namespace TLMC.P00000009916

open Module

inductive Pt (m n : ℕ)
  | left : Fin (m+1) → Pt m n
  | right : Fin (n+1) → Pt m n
  deriving DecidableEq

open Pt
variable {m n : ℕ}

def Pt.side : Pt m n → Bool
  | left _ => false
  | right _ => true

def ptEquiv (m n : ℕ) : (Fin (m+1) ⊕ Fin (n+1)) ≃ Pt m n where
  toFun := Sum.elim left right
  invFun
    | left i => .inl i
    | right j => .inr j
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

instance (m n : ℕ) : Fintype (Pt m n) := Fintype.ofEquiv _ (ptEquiv m n)

theorem card_pt (m n : ℕ) : Fintype.card (Pt m n) = (m+1)+(n+1) := by
  rw [← Fintype.card_congr (ptEquiv m n), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

def rho (x y : Pt m n) : ℝ :=
  if x = y then 0 else if x.side = y.side then 2 else 1

theorem rho_lo {x y : Pt m n} (ne : x ≠ y) : 1 ≤ rho x y := by
  rw [rho, if_neg ne]
  split <;> norm_num

theorem rho_hi (x y : Pt m n) : rho x y ≤ 2 := by
  unfold rho
  split_ifs <;> norm_num

instance (m n : ℕ) : MetricSpace (Pt m n) where
  dist := rho
  dist_self x := by simp [rho]
  dist_comm x y := by simp only [rho, eq_comm (a := x) (b := y),
    eq_comm (a := x.side) (b := y.side)]
  dist_triangle x y z := by
    by_cases xy : x = y
    · subst y; simp [rho]
    by_cases yz : y = z
    · subst z; simp [rho]
    linarith [rho_hi x z, rho_lo xy, rho_lo yz]
  eq_of_dist_eq_zero := by
    intro x y h
    change rho x y = 0 at h
    by_contra ne
    linarith [rho_lo ne]

theorem cross_edge {r : ℝ} (hr : 1 ≤ r) (i : Fin (m+1)) (j : Fin (n+1)) :
    ((rips (Pt m n)).stage r).Edge (left i) (right j) := by
  apply rips_edge.mpr
  refine ⟨by simp, ?_⟩
  change rho (m := m) (n := n) (left i) (right j) ≤ r
  simpa [rho, Pt.side] using hr

theorem diff_sides {r : ℝ} (hr : r < 2) {x y : Pt m n}
    (e : ((rips (Pt m n)).stage r).Edge x y) : x.side ≠ y.side := by
  intro eq
  obtain ⟨ne, h⟩ := rips_edge.mp e
  change rho x y ≤ r at h
  rw [rho, if_neg ne, if_pos eq] at h
  exact not_le_of_gt hr h

theorem no_triangles (m n : ℕ) {r : ℝ} (hr : r < 2) (x y z : Pt m n) :
    ¬ ((rips (Pt m n)).stage r).Tri x y z := by
  intro t
  obtain ⟨e, f, g⟩ := t.edges
  have xy := diff_sides hr e
  have yz := diff_sides hr f
  have zx := diff_sides hr g
  cases hx : x.side <;> cases hy : y.side <;> cases hz : z.side <;>
    simp [hx, hy, hz] at xy yz zx

variable (F : Type) [Field F] {r : ℝ}

/-- Traverse Lᵢ → Rⱼ → L₀ → R₀ → Lᵢ, where i and j here index the nonanchors. -/
def square (hr : 1 ≤ r) (p : Fin m × Fin n) : cycles F ((rips (Pt m n)).stage r) := by
  let i := p.1.succ
  let j := p.2.succ
  let a : Pt m n := left i
  let b : Pt m n := right j
  let c : Pt m n := left 0
  let d : Pt m n := right 0
  refine ⟨arc F a b + arc F b c + arc F c d + arc F d a, ?_⟩
  refine ⟨fun u v => ?_, fun u v off => ?_, fun u => ?_⟩
  · simp only [Pi.add_apply, arc_flip F a b u v, arc_flip F b c u v,
      arc_flip F c d u v, arc_flip F d a u v, neg_add]
  · have ab := cross_edge hr i j
    have bc := (cross_edge (m := m) hr 0 j).symm
    have cd := cross_edge (m := m) (n := n) hr 0 0
    have da := (cross_edge (n := n) hr i 0).symm
    simp only [a, b, c, d, Pi.add_apply, arc_support F ab off, arc_support F bc off,
      arc_support F cd off, arc_support F da off, add_zero]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, arc_sum]
    abel

def readSquare (r : ℝ) (p : Fin m × Fin n) :
    cycles F ((rips (Pt m n)).stage r) →ₗ[F] F where
  toFun z := z.val (left p.1.succ) (right p.2.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_square (hr : 1 ≤ r) (p q : Fin m × Fin n) :
    readSquare F r p (square F hr q) = if p = q then 1 else 0 := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨u,v⟩
  by_cases hi : i = u <;> by_cases hj : j = v <;>
    simp [readSquare, square, arc, delta, hi, hj]

theorem squares_independent (m n : ℕ) (hr : 1 ≤ r) :
    LinearIndependent F (square (m := m) (n := n) F hr) := by
  apply Fintype.linearIndependent_iff.mpr
  intro coeff eq p
  have ev := congrArg (readSquare F r p) eq
  simpa [map_sum, read_square] using ev

theorem many_cycles (m n : ℕ) (hr : 1 ≤ r) :
    m*n ≤ finrank F (cycles F ((rips (Pt m n)).stage r)) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (squares_independent F m n hr).fintype_card_le_finrank

/-- Read just the edges disjoint from the two anchors. -/
def readBlock (m n : ℕ) (r : ℝ) :
    cycles F ((rips (Pt m n)).stage r) →ₗ[F] (Fin m × Fin n → F) where
  toFun z p := readSquare F r p z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every remaining edge can be recovered by a row sum and skew symmetry. -/
theorem readBlock_injective (m n : ℕ) (hr : r < 2) :
    Function.Injective (readBlock F m n r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z zero
  have privateZero (i : Fin m) (j : Fin n) :
      z.val (left i.succ) (right j.succ) = 0 := congrFun zero (i,j)
  have same (x y : Pt m n) (h : x.side = y.side) : z.val x y = 0 :=
    z.property.2.1 x y (fun e => diff_sides hr e h)
  have last (x y : Pt m n) (other : ∀ u, u ≠ y → z.val x u = 0) : z.val x y = 0 := by
    have h := z.property.2.2 x
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun u _ ne => other u ne)] at h
    exact h
  have fromLeft (i : Fin m) (j : Fin (n+1)) : z.val (left i.succ) (right j) = 0 := by
    cases j using Fin.cases with
    | succ j => exact privateZero i j
    | zero =>
      apply last
      rintro (k | k) ne
      · exact same _ _ rfl
      · cases k using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ k => exact privateZero i k
  have fromRight (j : Fin (n+1)) (i : Fin (m+1)) : z.val (right j) (left i) = 0 := by
    cases i using Fin.cases with
    | succ i => rw [z.property.1, fromLeft, neg_zero]
    | zero =>
      apply last
      rintro (k | k) ne
      · cases k using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ k => rw [z.property.1, fromLeft, neg_zero]
      · exact same _ _ rfl
  apply Subtype.ext
  funext x y
  change z.val x y = 0
  cases x <;> cases y
  · exact same _ _ rfl
  · rw [z.property.1, fromRight, neg_zero]
  · exact fromRight _ _
  · exact same _ _ rfl

/-- Exact first Betti number throughout the bipartite interval. -/
theorem betti_one (m n : ℕ) (lo : 1 ≤ r) (hi : r < 2) :
    finrank F (AtH F (rips (Pt m n)) r) = m*n := by
  let K := (rips (Pt m n)).stage r
  have inj : Function.Injective (boundaries F K).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, boundaries_zero F (no_triangles m n hi)]
  apply le_antisymm
  · calc
      _ ≤ finrank F (cycles F K) := Submodule.finrank_quotient_le (boundaries F K)
      _ ≤ finrank F (Fin m × Fin n → F) :=
        LinearMap.finrank_le_finrank_of_injective (readBlock_injective F m n hi)
      _ = m*n := by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · exact (many_cycles F m n lo).trans (LinearMap.finrank_le_finrank_of_injective inj)

end TLMC.P00000009916
