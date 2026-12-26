import Branch88
namespace Period88
variable {Y I : Type} [TopologicalSpace Y] {P S : Set Y}

/-- A local finite-prong model in developed sectors. The coordinates of
the vertex are zero. The unsigned transverse reading is single-valued
even if the corresponding signed coordinate has monodromy. -/
structure ProngNeighborhood (S : Set Y) (s : S)
    (D : I → OpenPartialHomeomorph (Regular S) (ℝ × ℝ)) where
  region : Set Y
  open_region : IsOpen region
  vertex : s.val ∈ region
  count : ℕ
  index : Fin count → I
  sector : Fin count → OpenPartialHomeomorph (Regular S) (ℝ × ℝ)
  inside : ∀ i x, x ∈ (sector i).source → x.val ∈ region
  around : ∃ V : Set Y, IsOpen V ∧ s.val ∈ V ∧
    ∀ x : Regular S, x.val ∈ V → ∃ i, x ∈ (sector i).source
  extendsTo : ∀ i, closure (sector i).source ⊆ (D (index i)).source
  agrees : ∀ i, Set.EqOn (sector i) (D (index i)) (sector i).source
  connected : ∀ i, IsPreconnected (sector i).source
  bounded : ∀ i, IsCompact (closure (sector i).target)
  localDisk : OpenPartialHomeomorph Y (ℝ × ℝ)
  domain : region ⊆ localDisk.source
  origin : localDisk s.val = (0,0)
  prongs : ℕ
  positive : 0 < prongs
  branch : ∀ i x, x ∈ (sector i).source →
    sqCoord (sector i x) = powerCoord (localDisk x.val) prongs

/-- Simultaneous foliation boxes on the regular surface. There is no
compactness, boundedness or connectedness condition on regular boxes. -/
structure InvariantFoliations (f : Marked Y P) (S : Set Y) (I : Type) (p : ℝ) where
  finite : S.Finite
  marked : P ⊆ S
  invariant : ∀ y, f.map y ∈ S ↔ y ∈ S
  box : I → OpenPartialHomeomorph (Regular S) (ℝ × ℝ)
  cover : ∀ x, ∃ i, x ∈ (box i).source
  cone : ∀ s : S, ProngNeighborhood S s box
  separate : ∀ s t : S, s ≠ t → Disjoint (cone s).region (cone t).region
  overlap : ∀ i j x, x ∈ (box i).source → x ∈ (box j).source →
    LocalMeasure (fun y => (box i y).1) (fun y => (box j y).1) x 1 ∧
    LocalMeasure (fun y => (box i y).2) (fun y => (box j y).2) x 1
  scales : let F := restrictComplement f.map S invariant
           ∀ i j x, x ∈ (box i).source → F x ∈ (box j).source →
             LocalMeasure (fun y => (box i y).1) (fun y => (box j (F y)).1) x p ∧
             LocalMeasure (fun y => (box i y).2) (fun y => (box j (F y)).2) x p⁻¹

variable {f : Marked Y P} {p : ℝ} [T2Space Y]

theorem InvariantFoliations.refineAtlas (C : InvariantFoliations f S I p)
    (shrink : ∀ (D : OpenPartialHomeomorph (Regular S) (ℝ × ℝ)) (x : Regular S),
      x ∈ D.source → ∃ E : OpenPartialHomeomorph (Regular S) (ℝ × ℝ),
      x ∈ E.source ∧ closure E.source ⊆ D.source ∧ Set.EqOn E D E.source ∧
      IsCompact (closure E.target) ∧ IsPreconnected E.source ∧ IsCompact (closure E.source)) :
    ∃ J : Type, Nonempty (MeasuredPair f S J p) := by
  classical
  choose b hb using C.cover
  choose disk hd using fun x => shrink (C.box (b x)) x (hb x)
  let J := Regular S ⊕ (Σ s : S, Fin (C.cone s).count)
  let chart : J → OpenPartialHomeomorph (Regular S) (ℝ × ℝ) :=
    Sum.elim disk (fun z => (C.cone z.1).sector z.2)
  let idx : J → I := Sum.elim b (fun z => (C.cone z.1).index z.2)
  let fan : Y → Finset J := fun y => if h : y ∈ S then
    Finset.univ.image (fun i : Fin (C.cone ⟨y,h⟩).count => Sum.inr ⟨⟨y,h⟩,i⟩) else ∅
  have mem : ∀ (s : S) (i : Fin (C.cone s).count), Sum.inr ⟨s,i⟩ ∈ fan s.val := by
    intro s i
    unfold fan
    rw [dif_pos s.property]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨J,⟨{
    finite := C.finite
    closed := C.finite.isClosed
    marked := C.marked
    invariant := C.invariant
    patch := chart
    dev := fun i => C.box (idx i)
    larger := ?_
    agrees := ?_
    small := ?_
    cover := fun x => ⟨Sum.inl x,(hd x).1⟩
    connected := ?_
    fan := fan
    ends := ?_
    disk := ?_
    overlap := fun i j => C.overlap (idx i) (idx j)
    centered := ?_
    scales := fun i j => C.scales (idx i) (idx j) }⟩⟩
  · rintro (x|⟨s,i⟩)
    · exact (hd x).2.1
    · exact (C.cone s).extendsTo i
  · rintro (x|⟨s,i⟩)
    · exact (hd x).2.2.1
    · exact (C.cone s).agrees i
  · rintro (x|⟨s,i⟩)
    · exact (hd x).2.2.2.1
    · exact (C.cone s).bounded i
  · rintro (x|⟨s,i⟩)
    · exact (hd x).2.2.2.2.1
    · exact (C.cone s).connected i
  · intro y hy
    obtain ⟨V,ho,hm,hc⟩ := (C.cone ⟨y,hy⟩).around
    refine ⟨V,ho,hm,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hc x hx
    exact ⟨_,mem ⟨y,hy⟩ i,hi⟩
  · rintro (x|⟨s,i⟩) h
    · exact (hd x).2.2.2.2.2
    · exact (h s.val s.property (mem s i)).elim
  · intro y hy z hz i hi j hj x hx hx'
    unfold fan at hi hj
    rw [dif_pos hy] at hi
    rw [dif_pos hz] at hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hj
    have eq : (⟨y,hy⟩ : S) = ⟨z,hz⟩ := by
      by_contra hn
      exact Set.disjoint_left.mp (C.separate _ _ hn)
        ((C.cone ⟨y,hy⟩).inside a x hx) ((C.cone ⟨z,hz⟩).inside b' x hx')
    have yz : y = z := congrArg Subtype.val eq
    subst z
    let A := C.cone ⟨y,hy⟩
    refine ⟨rfl,?_⟩
    change |(C.box (A.index b') x).1| = |(C.box (A.index a) x).1|
    rw [← A.agrees b' hx',← A.agrees a hx]
    exact branch_abs ((A.branch b' x hx').trans (A.branch a x hx).symm)

/-- The finite-type definition with simultaneous transverse measure boxes.
At a prong of order r the two coordinates are local branches of z^(r/2).
We allow arbitrary positive orders to cover marked regular points as well. -/
def PseudoAnosov (g : MappingClass Y P) (p : ℝ) : Prop :=
  1 < p ∧ ∃ f : Marked Y P, ZerothHomotopy.mk f = g ∧
    ∃ (S : Set Y) (I : Type), Nonempty (Regular S) ∧ Nonempty (InvariantFoliations f S I p)
end Period88
