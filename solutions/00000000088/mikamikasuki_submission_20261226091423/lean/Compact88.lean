import PseudoAnosov88
import Mathlib.Topology.Compactness.Compact

namespace Period88
variable {X I : Type} [TopologicalSpace X]

/-- Regular charts, with finite sectors at the prong ends. The regular
disk family can be infinite. Charts extend locally past their edges. -/
structure ProngAtlas (X I : Type) [TopologicalSpace X] where
  chart : I → OpenPartialHomeomorph X (ℝ × ℝ)
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  connected : ∀ i, IsPreconnected (chart i).source
  radius : I → ℝ
  bounded : ∀ i x, x ∈ (chart i).source → |(chart i x).1| ≤ radius i
  axis : I → X → Bool
  core : Set X
  compact : IsCompact core
  sectors : Finset I
  ends : ∀ x, x ∉ core → ∃ i ∈ sectors, x ∈ (chart i).source
  disk : ∀ i, i ∉ sectors → IsCompact (closure (chart i).source)
  centered : ∀ i ∈ sectors, ∀ j ∈ sectors, ∀ x,
    x ∈ (chart i).source → x ∈ (chart j).source →
      (chart j x).1 = signR (axis i x ^^ axis j x) * (chart i x).1
  flat : ∀ i j x, x ∈ closure (chart i).source ∩ closure (chart j).source →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ, ∀ y ∈ U,
      y ∈ (chart i).source → y ∈ (chart j).source →
      (chart j y).1 = signR (axis i y ^^ axis j y) * (chart i y).1 + c

theorem ProngAtlas.finite_charts (S : ProngAtlas X I) :
    ∃ t : Finset I, ∀ x, ∃ i ∈ t, x ∈ (S.chart i).source := by
  classical
  obtain ⟨u,hu⟩ := S.compact.elim_finite_subcover (fun i => (S.chart i).source)
    (fun i => (S.chart i).open_source) (fun x _ => Set.mem_iUnion.mpr (S.cover x))
  refine ⟨u ∪ S.sectors,fun x => ?_⟩
  by_cases hx : x ∈ S.core
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hu hx)
    obtain ⟨hm,hh⟩ := Set.mem_iUnion.mp hi
    exact ⟨i,Finset.mem_union_left _ hm,hh⟩
  · obtain ⟨i,hm,hh⟩ := S.ends x hx
    exact ⟨i,Finset.mem_union_right _ hm,hh⟩

def ProngAtlas.offset (S : ProngAtlas X I) (i j : I) (x : X) :=
  (S.chart j x).1 - signR (S.axis i x ^^ S.axis j x) * (S.chart i x).1

theorem ProngAtlas.finite_offsets (S : ProngAtlas X I) (i j : I) :
    ∃ t : Finset ℝ, ∀ x, x ∈ (S.chart i).source → x ∈ (S.chart j).source →
      S.offset i j x ∈ t := by
  classical
  by_cases hh : i ∈ S.sectors ∧ j ∈ S.sectors
  · refine ⟨{0},fun x hi hj => ?_⟩
    simp [offset,S.centered i hh.1 j hh.2 x hi hj]
  let K := closure (S.chart i).source ∩ closure (S.chart j).source
  have hk : IsCompact K := by
    by_cases h : i ∈ S.sectors
    · exact (S.disk j (fun hj => hh ⟨h,hj⟩)).inter_left isClosed_closure
    · exact (S.disk i h).inter_right isClosed_closure
  let U := fun c : ℝ => interior {x | x ∈ (S.chart i).source →
    x ∈ (S.chart j).source → S.offset i j x = c}
  have hc : K ⊆ ⋃ c, U c := by
    intro x hx
    obtain ⟨V,ho,hv,c,he⟩ := S.flat i j x hx
    refine Set.mem_iUnion.mpr ⟨c,interior_maximal ?_ ho hv⟩
    intro y hy hi hj
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact he y hy hi hj)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun _ => isOpen_interior) hc
  refine ⟨t,fun x hi hj => ?_⟩
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (ht ⟨subset_closure hi,subset_closure hj⟩)
  obtain ⟨hm,hu⟩ := Set.mem_iUnion.mp hc
  have he : S.offset i j x = c := interior_subset hu hi hj
  rwa [he]


/-- A pseudo-Anosov representative in signed regular coordinates. -/
structure ProngAction (C : ProngAtlas X I) (p : ℝ) where
  action : X ≃ₜ X
  direction : X → Bool
  diagonal : ∀ i j x, x ∈ (C.chart i).source → action x ∈ (C.chart j).source →
    ∃ e d : Bool, ∃ v : ℝ × ℝ, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ U ⊆ (C.chart i).source ∧
      ∀ y ∈ U, action y ∈ (C.chart j).source ∧
        (C.axis i y ^^ direction y ^^ C.axis j (action y)) = e ∧
        C.chart j (action y) =
          (signR e * p * (C.chart i y).1, signR d * p⁻¹ * (C.chart i y).2) + v

theorem ProngAction.reduce [Nonempty X] {S : ProngAtlas X I} {p : ℝ}
    (f : ProngAction S p) : Realizable p := by
  classical
  obtain ⟨t,ht⟩ := S.finite_charts
  choose L hL using S.finite_offsets
  let J := Σ ij : (↥t × ↥t), ↥(L ij.1.val ij.2.val)
  let C : RegularCharts X (↥t) J := {
    chart := fun i => S.chart i.val
    cover := by
      intro x
      obtain ⟨i,hi,hx⟩ := ht x
      exact ⟨⟨i,hi⟩,hx⟩
    connected := fun i => S.connected i.val
    radius := fun i => S.radius i.val
    bounded := fun i => S.bounded i.val
    axis := fun i => S.axis i.val
    offset := fun k => k.2.val
    overlap := by
      intro i j x hi hj
      refine ⟨⟨(i,j),⟨_,hL _ _ x hi hj⟩⟩,?_⟩
      simp [ProngAtlas.offset] }
  let : Fintype J := by unfold J; infer_instance
  exact ⟨X,↥t,J,‹_›,‹_›,inferInstance,inferInstance,C,
    ⟨⟨f.action,f.direction,fun i j => f.diagonal i.val j.val⟩⟩⟩

theorem no_integral_dilatation [Nonempty X] (S : ProngAtlas X I)
    (p : ℕ) (hp : 2 ≤ p) (f : ProngAction S p) : False := by
  obtain ⟨Y,A,B,t,n,i,j,C,⟨g⟩⟩ := f.reduce
  exact no_representative C p hp g

theorem conjecture_false : ¬ ∀ p : ℕ, Nat.Prime p →
    ∃ (Y A : Type) (_t : TopologicalSpace Y) (_n : Nonempty Y)
      (S : ProngAtlas Y A), Nonempty (ProngAction S p) := by
  intro h
  obtain ⟨Y,A,t,n,S,⟨f⟩⟩ := h 2 Nat.prime_two
  exact no_integral_dilatation S 2 le_rfl f

end Period88
#print axioms Period88.no_integral_dilatation
#print axioms Period88.conjecture_false
