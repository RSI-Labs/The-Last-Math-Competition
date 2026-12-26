import Lift88
import Mathlib.Analysis.Normed.Group.Constructions

namespace Period88
variable {X I : Type} [TopologicalSpace X]

/-- The label selects the translation on each overlap piece.
The axes need not be globally orientable. -/
structure RegularCharts (X I J : Type) [TopologicalSpace X] where
  chart : I → OpenPartialHomeomorph X (ℝ × ℝ)
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  connected : ∀ i, IsPreconnected (chart i).source
  radius : I → ℝ
  bounded : ∀ i x, x ∈ (chart i).source → |(chart i x).1| ≤ radius i
  axis : I → X → Bool
  offset : J → ℝ
  overlap : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ∃ k, (chart j x).1 = signR (axis i x ^^ axis j x) * (chart i x).1 + offset k

variable {J : Type} [Fintype I] [Fintype J] [Nonempty X]

omit [Fintype I] [Fintype J] in
theorem coordinate_varies (C : RegularCharts X I J) :
    ∃ i x y, x ∈ (C.chart i).source ∧ y ∈ (C.chart i).source ∧
      (C.chart i x).1 ≠ (C.chart i y).1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,hx⟩ := C.cover x
  let e := C.chart i
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let y := ((e x).1 + r / 2, (e x).2)
  have hy : y ∈ e.target := by
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]
    simp only [y, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact max_lt (half_lt_self hr) hr
  refine ⟨i,x,e.symm y,hx,e.map_target hy,?_⟩
  change (e x).1 ≠ (e (e.symm y)).1
  rw [e.right_inv hy]
  exact ne_of_lt (lt_add_of_pos_right _ (half_pos hr))

noncomputable def RegularCharts.signed (C : RegularCharts X I J) : SignedAtlas X I where
  chart := C.chart
  cover := C.cover
  connected := C.connected
  axis := C.axis
  bound := ∑ i, |C.radius i|
  bounded i x h := (C.bounded i x h).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C.radius j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  shifts := Set.range fun z : Bool × J => -(signR z.1 * C.offset z.2)
  finite := Set.finite_range _
  transition := by
    intro i j x hi hj
    obtain ⟨k,hk⟩ := C.overlap i j x hi hj
    refine ⟨(C.axis j x,k),?_⟩
    rw [hk]
    cases ha : C.axis i x <;> cases hb : C.axis j x <;> simp [signR]
  varies := coordinate_varies C

end Period88
