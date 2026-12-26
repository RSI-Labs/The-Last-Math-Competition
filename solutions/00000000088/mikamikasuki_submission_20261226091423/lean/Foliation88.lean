import Rigidity88
open Filter Topology
namespace Period88
variable {X : Type} [TopologicalSpace X] {x : X} {u v : X → ℝ}

theorem centered_measure (hn : Varies u x) (e : Bool) (hs : Slope u v x (signR e))
    (h : ∀ᶠ y in 𝓝 x, |v y| = |u y|) : v x = signR e * u x := by
  obtain ⟨y,hy,he,ha⟩ := (hn.and_eventually (hs.and h)).exists
  have a : v y ^ 2 = u y ^ 2 := by rw [← sq_abs (v y),ha,sq_abs]
  have b : v x ^ 2 = u x ^ 2 := by rw [← sq_abs (v x),h.self_of_nhds,sq_abs]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (v x - signR e * u x) * (u y - u x) = 0 from ?_)).resolve_right
  · exact sub_ne_zero.mpr hy
  cases e <;> simp only [signR, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at he ⊢ <;> rw [show v y = _ from sub_eq_iff_eq_add.mp he] at a <;>
    nlinarith

def LocalMeasure (u v : X → ℝ) (x : X) (p : ℝ) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, |v y - v z| = p * |u y - u z|

variable {Y I : Type} [TopologicalSpace Y] {P S : Set Y}
structure MeasuredPair (f : Marked Y P) (S : Set Y) (I : Type) (p : ℝ) where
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
  overlap : ∀ i j x, x ∈ (dev i).source → x ∈ (dev j).source →
    LocalMeasure (fun y => (dev i y).1) (fun y => (dev j y).1) x 1 ∧
    LocalMeasure (fun y => (dev i y).2) (fun y => (dev j y).2) x 1
  centered : ∀ y ∈ S, ∀ z ∈ S, ∀ i ∈ fan y, ∀ j ∈ fan z,
    ∀ x, x ∈ (patch i).source → x ∈ (patch j).source →
      y = z ∧ |(dev j x).1| = |(dev i x).1|
  scales : let F := restrictComplement f.map S invariant
           ∀ i j x, x ∈ (dev i).source → F x ∈ (dev j).source →
             LocalMeasure (fun y => (dev i y).1) (fun y => (dev j (F y)).1) x p ∧
             LocalMeasure (fun y => (dev i y).2) (fun y => (dev j (F y)).2) x p⁻¹

variable {f : Marked Y P} {p : ℝ}

theorem MeasuredPair.toFlat (C : MeasuredPair f S I p) (hp : 0 < p)
    (rigid : ∀ (u v : Regular S → ℝ) (x : Regular S) (a : ℝ), 0 < a →
      LocalMeasure u v x a → ∃ U : Set (Regular S), IsOpen U ∧ x ∈ U ∧
        ∃ e : Bool, ∃ c : ℝ, ∀ y ∈ U, v y = signR e * a * u y + c) :
    Nonempty (FlatModel f S I p) := by
  let F := restrictComplement f.map S C.invariant
  let u := fun i (x : Regular S) => (C.dev i x).1
  let t := fun i j => orientation (u i) (u j) 1
  let m := fun i j => orientation (u i) (u j ∘ F) p
  have T : ∀ i j x, x ∈ (C.dev i).source → x ∈ (C.dev j).source →
      Slope (u i) (u j) x (signR (t i j x)) := by
    intro i j x hi hj
    obtain ⟨U,ho,hx,e,c,h⟩ := rigid _ _ _ _ one_pos (C.overlap i j x hi hj).1
    have hs : Slope (u i) (u j) x (signR e * 1) := slope_of_eq ho hx c h
    have ht : t i j x = e := orientation_eq one_pos (chart_varies _ hi) e hs
    rw [ht]
    simpa using hs
  refine ⟨{
    finite := C.finite
    closed := C.closed
    marked := C.marked
    invariant := C.invariant
    patch := C.patch
    dev := C.dev
    larger := C.larger
    agrees := C.agrees
    small := C.small
    cover := C.cover
    connected := C.connected
    fan := C.fan
    ends := C.ends
    disk := C.disk
    t := t
    m := m
    cocycle := ?_
    compatible := ?_
    transition := ?_
    apex := ?_
    affine := ?_ }⟩
  · intro i j k x hi hj hk
    symm
    apply orientation_eq one_pos (chart_varies _ hi)
    rw [mul_one,sign_mul]
    exact (T i j x hi hj).chain (T j k x hj hk)
  · intro G i j k l x hi hj hk hl
    obtain ⟨U,ho,hx,e,c,h⟩ := rigid _ _ _ _ hp (C.scales j k x hj hk).1
    have hs : Slope (u j) (u k ∘ F) x (signR e * p) := slope_of_eq ho hx c h
    have hm : m j k x = e := orientation_eq hp (chart_varies _ hj) e hs
    rw [hm]
    exact compatible_slopes F.continuous hp (chart_varies _ hi) (T i j x hi hj) hs (T k l _ hk hl)
  · intro i j x hi hj
    obtain ⟨h1,h2⟩ := C.overlap i j x hi hj
    obtain ⟨U,ho,hx,e,c,h⟩ := rigid _ _ _ _ one_pos h1
    obtain ⟨V,vo,vx,d,b,k⟩ := rigid _ _ _ _ one_pos h2
    refine ⟨U ∩ V ∩ ((C.dev i).source ∩ (C.dev j).source),
      (ho.inter vo).inter ((C.dev i).open_source.inter (C.dev j).open_source),
      ⟨⟨hx,vx⟩,hi,hj⟩,e,d,(c,b),?_⟩
    rintro y ⟨⟨hy,vy⟩,iy,jy⟩
    refine ⟨iy,jy,orientation_eq one_pos (chart_varies _ iy) e (slope_of_eq ho hy c h),?_⟩
    exact Prod.ext (by simpa using h y hy) (by simpa using k y vy)
  · intro y hy z hz i hi j hj x ix jx
    refine ⟨(C.centered y hy z hz i hi j hj x ix jx).1,?_⟩
    have di := C.larger i (subset_closure ix)
    apply centered_measure (chart_varies _ di) _ (T i j x di (C.larger j (subset_closure jx)))
    filter_upwards [(C.patch i).open_source.mem_nhds ix,(C.patch j).open_source.mem_nhds jx]
      with a ha hb
    exact (C.centered y hy z hz i hi j hj a ha hb).2
  · intro G i j x hi hj
    obtain ⟨h1,h2⟩ := C.scales i j x hi hj
    obtain ⟨U,ho,hx,e,c,h⟩ := rigid _ _ _ _ hp h1
    obtain ⟨V,vo,vx,d,b,k⟩ := rigid _ _ _ _ (inv_pos.mpr hp) h2
    refine ⟨e,d,(c,b),U ∩ V ∩ (C.dev i).source,(ho.inter vo).inter (C.dev i).open_source,
      ⟨⟨hx,vx⟩,hi⟩,?_⟩
    rintro y ⟨⟨hy,vy⟩,iy⟩
    exact ⟨orientation_eq hp (chart_varies _ iy) e (slope_of_eq ho hy c h),
      Prod.ext (h y hy) (k y vy)⟩

/-- Invariant transverse measured foliations in simultaneous box
coordinates, with finite fans at the omitted points. -/
def HasMeasuredFoliations (g : MappingClass Y P) (p : ℝ) : Prop :=
  1 < p ∧ ∃ f : Marked Y P, ZerothHomotopy.mk f = g ∧
    ∃ (S : Set Y) (I : Type), Nonempty (Regular S) ∧ Nonempty (MeasuredPair f S I p)

theorem HasMeasuredFoliations.toFlatClass {g : MappingClass Y P}
    (h : HasMeasuredFoliations g p) : FlatClass g p := by
  obtain ⟨hp,f,hg,S,I,n,⟨C⟩⟩ := h
  refine ⟨hp,f,hg,S,I,n,C.toFlat (zero_lt_one.trans hp) ?_⟩
  rintro u v x a ha ⟨U,ho,hx,h⟩
  obtain ⟨e,c,hc⟩ := measure_affine U u v a ha h
  exact ⟨U,ho,hx,e,c,hc⟩

theorem no_measured_prime_family : ¬ ∀ p : ℕ, Nat.Prime p →
    ∃ (Y : Type) (_t : TopologicalSpace Y) (_k : CompactSpace Y)
      (P : Set Y) (g : MappingClass Y P), HasMeasuredFoliations g p := by
  intro h
  apply no_flat_prime_family
  intro q hq
  obtain ⟨Y,t,k,P,g,hg⟩ := h q hq
  exact ⟨Y,t,k,P,g,hg.toFlatClass⟩
end Period88
#print axioms Period88.no_measured_prime_family
