import BinaryPoly.Distance
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
The logarithmic bound is attained by the complete vertex set of the
cube. The use of every binary vector in the midpoint argument is essential.
-/

noncomputable section
open scoped Classical
open SimpleGraph Set

namespace TLMC.P00000001467

theorem Poly.diam_le_log {ι V : Type} [Fintype ι] [Fintype V] [Nonempty V] (P : Poly ι V) :
    P.graph.diam ≤ Nat.log 2 (Fintype.card V) :=
  Nat.le_log_of_pow_le (by norm_num) P.pow_diam_le

def cube (k : ℕ) : Poly (Fin k) (Fin k → Bool) where
  pt x i := if x i then 1 else 0
  inj := by
    intro x y eq
    funext i
    have h := congrFun eq i
    cases hx : x i <;> cases hy : y i <;> norm_num [hx, hy] at h ⊢
  bit := by
    intro x i
    split <;> simp

theorem cube_card (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

variable {k : ℕ}

/-- Exchange a single coordinate between the endpoints. The two new
vertices have the same midpoint as the old pair. A face containing that
midpoint contains both new vertices. -/
theorem cube_adj_one {x y : Fin k → Bool} (adj : (cube k).graph.Adj x y)
    {i : Fin k} (diff : x i ≠ y i) (j : Fin k) (ne : j ≠ i) : x j = y j := by
  let P := cube k
  let u : Fin k → Bool := fun a => if a = i then y a else x a
  let v : Fin k → Bool := fun a => if a = i then x a else y a
  let m := (1/2 : ℝ) • P.pt x + (1/2 : ℝ) • P.pt y
  have av : (1/2 : ℝ) • P.pt u + (1/2 : ℝ) • P.pt v = m := by
    funext a
    by_cases e : a = i
    · simp [m, P, cube, u, v, e, add_comm]
    · simp [m, P, cube, u, v, e]
  have inside : m ∈ segment ℝ (P.pt x) (P.pt y) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
  have mid : m ∈ openSegment ℝ (P.pt u) (P.pt v) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, av⟩
  have hu : P.pt u ∈ segment ℝ (P.pt x) (P.pt y) :=
    (adj.2.2 (P.vertex u).1 (P.vertex v).1 inside mid).1
  have ends := (mem_extremePoints_iff_forall_segment.mp (P.vertex u)).2
    _ (P.vertex x).1 _ (P.vertex y).1 hu
  rcases ends with ex | ey
  · have eq := congrFun (P.inj ex) i
    exact (diff (by simpa [u] using eq)).elim
  · simpa [u, ne] using (congrFun (P.inj ey) j).symm

def weight (x : Fin k → Bool) := (Finset.univ.filter (fun i => x i = true)).card

theorem weight_step {x y : Fin k → Bool} (adj : (cube k).graph.Adj x y) :
    weight y ≤ weight x + 1 := by
  obtain ⟨i, diff⟩ : ∃ i, x i ≠ y i := by
    by_contra! same
    exact adj.ne (funext same)
  have sub : Finset.univ.filter (fun j => y j = true) ⊆
      insert i (Finset.univ.filter fun j => x j = true) := by
    intro j hj
    by_cases same : j = i
    · exact Finset.mem_insert.mpr (.inl same)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (cube_adj_one adj diff j same).trans (Finset.mem_filter.mp hj).2⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem weight_walk {x y : Fin k → Bool} (p : (cube k).graph.Walk x y) :
    weight y ≤ weight x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := weight_step h
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem cube_diam (k : ℕ) : (cube k).graph.diam = k := by
  have up := (cube k).diam_le_log
  rw [cube_card, Nat.log_pow (by norm_num : 1 < 2)] at up
  apply le_antisymm up
  have conn := (cube k).connected
  obtain ⟨p, eq⟩ := conn.exists_walk_length_eq_dist (fun _ => false) (fun _ => true)
  have lo := weight_walk p
  rw [eq] at lo
  simp [weight] at lo
  exact lo.trans (dist_le_diam (connected_iff_ediam_ne_top.mp conn))

theorem cube_sharp (k : ℕ) :
    2^(cube k).graph.diam = Fintype.card (Fin k → Bool) := by
  rw [cube_diam, cube_card]

end TLMC.P00000001467
