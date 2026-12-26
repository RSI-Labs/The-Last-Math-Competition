import Mathlib.Topology.CompactOpen
import Compact88
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas

namespace Period88
variable {Y X I : Type} [TopologicalSpace Y] [TopologicalSpace X]

/-- Regular charts in a compactified singular flat surface. Each missing
point has a neighborhood covered away from the point by finitely many
centered sectors. No finite cover of the regular locus is assumed. -/
structure SurfaceData (Y X I : Type) [TopologicalSpace Y] [TopologicalSpace X] where
  incl : X → Y
  emb : Topology.IsOpenEmbedding incl
  singular : Set.Finite (Set.range incl)ᶜ
  chart : I → OpenPartialHomeomorph X (ℝ × ℝ)
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  connected : ∀ i, IsPreconnected (chart i).source
  radius : I → ℝ
  bounded : ∀ i x, x ∈ (chart i).source → |(chart i x).1| ≤ radius i
  axis : I → X → Bool
  sector : I → Prop
  near : ∀ y ∉ Set.range incl, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∃ t : Finset I, (∀ i ∈ t, sector i) ∧
      ∀ x, incl x ∈ U → ∃ i ∈ t, x ∈ (chart i).source
  sectors_finite : Set.Finite {i | sector i}
  disk : ∀ i, ¬sector i → IsCompact (closure (chart i).source)
  centered : ∀ i, sector i → ∀ j, sector j → ∀ x,
    x ∈ (chart i).source → x ∈ (chart j).source →
    (chart j x).1 = signR (axis i x ^^ axis j x) * (chart i x).1
  flat : ∀ i j x, x ∈ closure (chart i).source ∩ closure (chart j).source →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ, ∀ y ∈ U,
      y ∈ (chart i).source → y ∈ (chart j).source →
      (chart j y).1 = signR (axis i y ^^ axis j y) * (chart i y).1 + c

variable [CompactSpace Y]
noncomputable def SurfaceData.atlas (S : SurfaceData Y X I) : ProngAtlas X I := by
  classical
  let E := {y | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ x, S.incl x ∈ U →
    ∃ i, S.sector i ∧ x ∈ (S.chart i).source}
  have he : IsOpen E := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨U,hu,hy,h⟩
    exact ⟨U,fun z hz => ⟨U,hu,hz,h⟩,hu,hy⟩
  have hr : Eᶜ ⊆ Set.range S.incl := by
    intro y hy
    by_contra hn
    obtain ⟨U,ho,hm,t,hsec,hc⟩ := S.near y hn
    apply hy
    refine ⟨U,ho,hm,fun x hx => ?_⟩
    obtain ⟨i,hi,h⟩ := hc x hx
    exact ⟨i,hsec i hi,h⟩
  refine {
    chart := S.chart
    cover := S.cover
    connected := S.connected
    radius := S.radius
    bounded := S.bounded
    axis := S.axis
    core := S.incl ⁻¹' Eᶜ
    compact := ?_
    sectors := S.sectors_finite.toFinset
    ends := ?_
    disk := ?_
    centered := ?_
    flat := S.flat }
  · rw [S.emb.isEmbedding.isCompact_iff, Set.image_preimage_eq_of_subset hr]
    exact he.isClosed_compl.isCompact
  · intro x hx
    have hx' : S.incl x ∈ E := by simpa using hx
    obtain ⟨U,ho,hu,h⟩ := hx'
    obtain ⟨i,hi,hx⟩ := h x hu
    exact ⟨i, S.sectors_finite.mem_toFinset.mpr hi,hx⟩
  · intro i hi
    exact S.disk i fun h => hi (S.sectors_finite.mem_toFinset.mpr h)
  · intro i hi j hj
    exact S.centered i (S.sectors_finite.mem_toFinset.mp hi) j (S.sectors_finite.mem_toFinset.mp hj)

end Period88

namespace Period88
variable {Y X I : Type} [TopologicalSpace Y] [TopologicalSpace X]

def Marked (Y : Type) [TopologicalSpace Y] (P : Set Y) :=
  {f : Y ≃ₜ Y // ∀ y, f y ∈ P ↔ y ∈ P}

def Marked.map {P : Set Y} (f : Marked Y P) : Y ≃ₜ Y := f.val

instance {P : Set Y} : TopologicalSpace (Marked Y P) :=
  TopologicalSpace.induced (fun f : Marked Y P =>
    ((⟨f.map, f.map.continuous⟩ : C(Y,Y)),
     (⟨f.map.symm, f.map.symm.continuous⟩ : C(Y,Y)))) inferInstance

abbrev MappingClass (Y : Type) [TopologicalSpace Y] (P : Set Y) :=
  ZerothHomotopy (Marked Y P)

structure SingularAffine {P : Set Y} (f : Marked Y P) (C : SurfaceData Y X I)
    (p : ℝ) where
  marked : P ⊆ (Set.range C.incl)ᶜ
  regular : X ≃ₜ X
  restricts : ∀ x, C.incl (regular x) = f.map (C.incl x)
  direction : X → Bool
  diagonal : ∀ i j x, x ∈ (C.chart i).source → regular x ∈ (C.chart j).source →
    ∃ e d : Bool, ∃ v : ℝ × ℝ, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ U ⊆ (C.chart i).source ∧
      ∀ y ∈ U, regular y ∈ (C.chart j).source ∧
        (C.axis i y ^^ direction y ^^ C.axis j (regular y)) = e ∧
        C.chart j (regular y) =
          (signR e * p * (C.chart i y).1, signR d * p⁻¹ * (C.chart i y).2) + v

variable [CompactSpace Y] {P : Set Y}

def HasDilatation (g : MappingClass Y P) (p : ℝ) : Prop :=
  ∃ f : Marked Y P, ZerothHomotopy.mk f = g ∧
    ∃ (X I : Type) (_t : TopologicalSpace X) (_n : Nonempty X)
      (C : SurfaceData Y X I), Nonempty (SingularAffine f C p)

theorem mapping_class_obstruction (g : MappingClass Y P) (p : ℕ) (hp : 2 ≤ p) :
    ¬ HasDilatation g p := by
  rintro ⟨f,_,X,I,t,n,C,⟨h⟩⟩
  exact no_integral_dilatation C.atlas p hp ⟨h.regular,h.direction,h.diagonal⟩

theorem tlmc88 : ¬ ∀ p : ℕ, Nat.Prime p →
    ∃ (Y : Type) (_t : TopologicalSpace Y) (_k : CompactSpace Y)
      (P : Set Y) (g : MappingClass Y P), HasDilatation g p := by
  intro h
  obtain ⟨Y,t,k,P,g,hg⟩ := h 2 Nat.prime_two
  exact mapping_class_obstruction g 2 le_rfl hg

end Period88
#print axioms Period88.tlmc88
