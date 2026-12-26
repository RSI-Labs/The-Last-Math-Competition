import Cone88
namespace Period88
variable {Y I : Type} [TopologicalSpace Y] {P S : Set Y}

/-- Half-translation coordinates with marked cone ends. The linear parts
are given on overlaps, without a choice of orientation on either axis. -/
structure FlatModel (f : Marked Y P) (S : Set Y) (I : Type) (p : ℝ) where
  finite : S.Finite
  closed : IsClosed S
  marked : P ⊆ S
  invariant : ∀ y, f.map y ∈ S ↔ y ∈ S
  patch : I → OpenPartialHomeomorph (Regular S) (ℝ × ℝ)
  dev : I → OpenPartialHomeomorph (Regular S) (ℝ × ℝ)
  larger : ∀ i, closure (patch i).source ⊆ (dev i).source
  agrees : ∀ i, Set.EqOn (patch i) (dev i) (patch i).source
  small : ∀ i, IsCompact (closure (patch i).target)
  cover : ∀ x, ∃ i, x ∈ (patch i).source
  connected : ∀ i, IsPreconnected (patch i).source
  fan : Y → Finset I
  ends : ∀ y ∈ S, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∀ x : Regular S, x.val ∈ U → ∃ i ∈ fan y, x ∈ (patch i).source
  disk : ∀ i, (∀ y ∈ S, i ∉ fan y) → IsCompact (closure (patch i).source)
  t : I → I → Regular S → Bool
  m : I → I → Regular S → Bool
  cocycle : ∀ i j k x, x ∈ (dev i).source → x ∈ (dev j).source → x ∈ (dev k).source →
    (t i j x ^^ t j k x) = t i k x
  compatible : let F := restrictComplement f.map S invariant
               ∀ i j k l x, x ∈ (dev i).source → x ∈ (dev j).source →
                 F x ∈ (dev k).source → F x ∈ (dev l).source →
                 m i l x = (t i j x ^^ m j k x ^^ t k l (F x))
  transition : ∀ i j x, x ∈ (dev i).source → x ∈ (dev j).source →
    ∃ U : Set (Regular S), IsOpen U ∧ x ∈ U ∧ ∃ a b : Bool, ∃ v : ℝ × ℝ, ∀ y ∈ U,
      y ∈ (dev i).source ∧ y ∈ (dev j).source ∧ t i j y = a ∧
      dev j y = (signR a * (dev i y).1, signR b * (dev i y).2) + v
  apex : ∀ y ∈ S, ∀ z ∈ S, ∀ i ∈ fan y, ∀ j ∈ fan z,
    ∀ x, x ∈ (patch i).source → x ∈ (patch j).source →
      y = z ∧ (dev j x).1 = signR (t i j x) * (dev i x).1
  affine : let F := restrictComplement f.map S invariant
           ∀ i j x, x ∈ (dev i).source → F x ∈ (dev j).source →
             ∃ e d : Bool, ∃ v : ℝ × ℝ, ∃ U : Set (Regular S),
               IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, m i j y = e ∧
                 dev j (F y) =
                   (signR e * p * (dev i y).1, signR d * p⁻¹ * (dev i y).2) + v

variable {f : Marked Y P} {p : ℝ}

theorem FlatModel.coneOfAxes (C : FlatModel f S I p)
    (axis : I → Regular S → Bool) (direction : Regular S → Bool)
    (ht : ∀ i j x, x ∈ (C.dev i).source → x ∈ (C.dev j).source →
      (axis i x ^^ axis j x) = C.t i j x)
    (hm : ∀ i j x, x ∈ (C.dev i).source →
      restrictComplement f.map S C.invariant x ∈ (C.dev j).source →
      (axis i x ^^ direction x ^^ axis j (restrictComplement f.map S C.invariant x)) = C.m i j x) :
    Nonempty (ConeMap f S I p) := by
  have sub : ∀ i, (C.patch i).source ⊆ (C.dev i).source :=
    fun i => subset_trans subset_closure (C.larger i)
  refine ⟨{
    finite := C.finite
    closed := C.closed
    marked := C.marked
    invariant := C.invariant
    patch := C.patch
    axis := axis
    extension := ⟨C.dev,C.larger,C.agrees,?_⟩
    small := C.small
    cover := C.cover
    connected := C.connected
    fan := C.fan
    ends := C.ends
    disk := C.disk
    apex := ?_
    direction := direction
    affine := ?_ }⟩
  · intro i j x hi hj
    obtain ⟨U,ho,hx,a,b,v,h⟩ := C.transition i j x hi hj
    refine ⟨U,ho,hx,a,b,v,fun y hy => ?_⟩
    obtain ⟨h1,h2,h3,h4⟩ := h y hy
    exact ⟨(ht i j y h1 h2).trans h3,h4⟩
  · intro y hy z hz i hi j hj x h1 h2
    rw [C.agrees i h1,C.agrees j h2,ht i j x (sub i h1) (sub j h2)]
    exact C.apex y hy z hz i hi j hj x h1 h2
  · intro F i j x hi hj
    obtain ⟨e,d,v,U,ho,hx,h⟩ := C.affine i j x (sub i hi) (sub j hj)
    refine ⟨e,d,v,U ∩ (C.patch i).source ∩ F ⁻¹' (C.patch j).source,
      (ho.inter (C.patch i).open_source).inter ((C.patch j).open_source.preimage F.continuous),
      ⟨⟨hx,hi⟩,hj⟩,fun _ hy => hy.1.2,?_⟩
    rintro y ⟨⟨hu,h1⟩,h2⟩
    refine ⟨h2,(hm i j y (sub i h1) (sub j h2)).trans (h y hu).1,?_⟩
    rw [C.agrees i h1,C.agrees j (show F y ∈ (C.patch j).source from h2)]
    exact (h y hu).2

theorem FlatModel.toCone (C : FlatModel f S I p) : Nonempty (ConeMap f S I p) := by
  choose r hr using C.cover
  have ref : ∀ x, x ∈ (C.dev (r x)).source := fun x => C.larger _ (subset_closure (hr x))
  let F := restrictComplement f.map S C.invariant
  have symm : ∀ i j x, x ∈ (C.dev i).source → x ∈ (C.dev j).source →
      C.t i j x = C.t j i x := by
    intro i j x hi hj
    have a := C.cocycle i j i x hi hj hi
    have b := C.cocycle i i i x hi hi hi
    cases h1 : C.t i j x <;> cases h2 : C.t j i x <;> cases h3 : C.t i i x <;>
      simp [h1,h2,h3] at a b ⊢
  apply C.coneOfAxes (fun i x => C.t i (r x) x) (fun x => C.m (r x) (r (F x)) x)
  · intro i j x hi hj
    rw [symm j (r x) x hj (ref x)]
    exact C.cocycle i (r x) j x hi (ref x) hj
  · intro i j x hi hj
    rw [symm j (r (F x)) (F x) hj (ref (F x))]
    exact (C.compatible i (r x) (r (F x)) j x hi (ref x) (ref (F x)) hj).symm

def FlatClass (g : MappingClass Y P) (p : ℝ) : Prop :=
  1 < p ∧ ∃ f : Marked Y P, ZerothHomotopy.mk f = g ∧
    ∃ (S : Set Y) (I : Type), Nonempty (Regular S) ∧ Nonempty (FlatModel f S I p)

theorem FlatClass.toSigned {g : MappingClass Y P} (h : FlatClass g p) :
    PseudoAnosovClass g p := by
  obtain ⟨hp,f,hg,S,I,n,⟨C⟩⟩ := h
  exact ⟨hp,f,hg,S,I,n,C.toCone⟩

theorem no_flat_prime_family : ¬ ∀ p : ℕ, Nat.Prime p →
    ∃ (Y : Type) (_t : TopologicalSpace Y) (_k : CompactSpace Y)
      (P : Set Y) (g : MappingClass Y P), FlatClass g p := by
  intro h
  apply no_prime_family
  intro q hq
  obtain ⟨Y,t,k,P,g,hg⟩ := h q hq
  exact ⟨Y,t,k,P,g,hg.toSigned⟩
end Period88
#print axioms Period88.no_flat_prime_family
