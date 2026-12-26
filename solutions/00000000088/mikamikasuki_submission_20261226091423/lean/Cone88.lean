import Natural88
import Restrict88
namespace Period88
variable {Y I : Type} [TopologicalSpace Y] {P S : Set Y}
abbrev Regular (S : Set Y) := {y : Y // y ∉ S}

/-- Signed natural coordinates for a finite-prong representative.
Only the finite sector cover and common origin of each cone are needed.
No relation between the prong orders and the genus is required. -/
structure ConeMap (f : Marked Y P) (S : Set Y) (I : Type) (p : ℝ) where
  finite : S.Finite
  closed : IsClosed S
  marked : P ⊆ S
  invariant : ∀ y, f.map y ∈ S ↔ y ∈ S
  patch : I → OpenPartialHomeomorph (Regular S) (ℝ × ℝ)
  axis : I → Regular S → Bool
  extension : Developments patch axis
  small : ∀ i, IsCompact (closure (patch i).target)
  cover : ∀ x, ∃ i, x ∈ (patch i).source
  connected : ∀ i, IsPreconnected (patch i).source
  fan : Y → Finset I
  ends : ∀ y ∈ S, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∀ x : Regular S, x.val ∈ U → ∃ i ∈ fan y, x ∈ (patch i).source
  disk : ∀ i, (∀ y ∈ S, i ∉ fan y) → IsCompact (closure (patch i).source)
  apex : ∀ y ∈ S, ∀ z ∈ S, ∀ i ∈ fan y, ∀ j ∈ fan z,
    ∀ x, x ∈ (patch i).source → x ∈ (patch j).source →
      y = z ∧ (patch j x).1 = signR (axis i x ^^ axis j x) * (patch i x).1
  direction : Regular S → Bool
  affine : let F := restrictComplement f.map S invariant
           ∀ i j x, x ∈ (patch i).source → F x ∈ (patch j).source →
             ∃ e d : Bool, ∃ v : ℝ × ℝ, ∃ U : Set (Regular S),
               IsOpen U ∧ x ∈ U ∧ U ⊆ (patch i).source ∧
               ∀ y ∈ U, F y ∈ (patch j).source ∧
                 (axis i y ^^ direction y ^^ axis j (F y)) = e ∧
                 patch j (F y) =
                   (signR e * p * (patch i y).1, signR d * p⁻¹ * (patch i y).2) + v

variable {f : Marked Y P} {p : ℝ}
omit [TopologicalSpace Y] in
theorem omitted (S : Set Y) : (Set.range (Subtype.val : Regular S → Y))ᶜ = S := by
  ext y
  simp

noncomputable def ConeMap.surface (C : ConeMap f S I p) :
    SurfaceData Y (Regular S) I := by
  classical
  refine {
    incl := Subtype.val
    emb := C.closed.isOpen_compl.isOpenEmbedding_subtypeVal
    singular := (omitted S).symm ▸ C.finite
    chart := C.patch
    cover := C.cover
    connected := C.connected
    radius := fun i => (patch_bound _ (C.small i)).choose
    bounded := fun i => (patch_bound _ (C.small i)).choose_spec
    axis := C.axis
    sector := fun i => ∃ y ∈ S, i ∈ C.fan y
    near := ?_
    sectors_finite := ?_
    disk := fun i hi => C.disk i fun y hy h => hi ⟨y,hy,h⟩
    centered := ?_
    flat := C.extension.flat }
  · intro y hy
    have hS : y ∈ S := (omitted S) ▸ (show y ∈ (Set.range (Subtype.val : Regular S → Y))ᶜ from hy)
    obtain ⟨U,ho,hm,h⟩ := C.ends y hS
    exact ⟨U,ho,hm,C.fan y,fun _ hi => ⟨y,hS,hi⟩,h⟩
  · apply (C.finite.biUnion (t := fun y => (C.fan y : Set I)) fun y _ => (C.fan y).finite_toSet).subset
    rintro i ⟨y,hy,hi⟩
    exact Set.mem_biUnion hy hi
  · rintro i ⟨y,hy,hi⟩ j ⟨z,hz,hj⟩ x hx hx'
    exact (C.apex y hy z hz i hi j hj x hx hx').2

def PseudoAnosovClass (g : MappingClass Y P) (p : ℝ) : Prop :=
  1 < p ∧ ∃ f : Marked Y P, ZerothHomotopy.mk f = g ∧
    ∃ (S : Set Y) (I : Type), Nonempty (Regular S) ∧ Nonempty (ConeMap f S I p)

theorem PseudoAnosovClass.toDilatation {g : MappingClass Y P}
    (h : PseudoAnosovClass g p) : HasDilatation g p := by
  obtain ⟨_,f,hg,S,I,n,⟨C⟩⟩ := h
  refine ⟨f,hg,Regular S,I,inferInstance,n,C.surface,⟨?_⟩⟩
  exact {
    marked := by change P ⊆ (Set.range (Subtype.val : Regular S → Y))ᶜ
                 rw [omitted]; exact C.marked
    regular := restrictComplement f.map S C.invariant
    restricts := fun _ => rfl
    direction := C.direction
    diagonal := C.affine }

theorem no_prime_family : ¬ ∀ p : ℕ, Nat.Prime p →
    ∃ (Y : Type) (_t : TopologicalSpace Y) (_k : CompactSpace Y)
      (P : Set Y) (g : MappingClass Y P), PseudoAnosovClass g p := by
  intro h
  obtain ⟨Y,t,k,P,g,hg⟩ := h 2 Nat.prime_two
  exact mapping_class_obstruction g 2 le_rfl hg.toDilatation
end Period88
#print axioms Period88.no_prime_family
