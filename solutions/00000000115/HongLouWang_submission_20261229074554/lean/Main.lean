module

public import Mathlib

/-! A period obstruction for pseudo-Anosov representatives. -/

public section

open Set Filter Topology

namespace TLMC.P00000000115

variable {X : Type} [TopologicalSpace X]

/-- Only the germ of `d x` at `x` matters. A primitive measures signed displacements. -/
def Primitive (d : X → X → ℝ) (s : Set X) (u : X → ℝ) : Prop :=
  ∀ x ∈ s, ∀ᶠ y in 𝓝 x, d x y = u y - u x

/-- An oriented transverse coordinate, allowing saddles but no local maxima. -/
structure Form (X : Type) [TopologicalSpace X] where
  d : X → X → ℝ
  charts : ∀ x, ∃ s ∈ 𝓝 x, ∃ u, Primitive d s u ∧ ContinuousAt u x
  rises : ∀ x, ∃ᶠ y in 𝓝 x, 0 < d x y

namespace Form

variable (D : Form X)

/-- A walk gets its weight by telescoping in connected pieces with a primitive. -/
inductive Walk : X → X → ℝ → Prop
  | step {x y : X} {s : Set X} {u : X → ℝ} (hs : IsPreconnected s) (hx : x ∈ s)
      (hy : y ∈ s) (hu : Primitive D.d s u) : Walk x y (u y - u x)
  | join {x y z : X} {a b : ℝ} : Walk x y a → Walk y z b → Walk x z (a + b)
  | rev {x y : X} {a : ℝ} : Walk x y a → Walk y x (-a)

variable {D}

/-- Test a walk against a global primitive modulo a subgroup. -/
theorem Walk.test {M : Submodule ℤ ℝ} {g : X → ℝ}
    (hg : ∀ x, ∀ᶠ y in 𝓝 x, D.d x y - (g y - g x) ∈ M)
    {x y : X} {a : ℝ} (w : D.Walk x y a) : a - (g y - g x) ∈ M := by
  induction w with
  | @step x y s u hs hx hy hu =>
    exact hs.induction₂ (fun p q ↦ u q - u p - (g q - g p) ∈ M)
      (fun p hp ↦ ((hu p hp).and (hg p)).filter_mono nhdsWithin_le_nhds |>.mono
        fun q h ↦ h.1 ▸ h.2)
      (fun p q r _ _ _ h k ↦ (show u r - u p - (g r - g p) =
        u q - u p - (g q - g p) + (u r - u q - (g r - g q)) by abel).symm ▸ M.add_mem h k)
      (fun p q _ _ h ↦ (show u p - u q - (g p - g q) = -(u q - u p - (g q - g p)) by
        abel).symm ▸ M.neg_mem h) hx hy
  | @join x y z a b _ _ ha hb =>
    exact (show a + b - (g z - g x) = a - (g y - g x) + (b - (g z - g y)) by
      abel).symm ▸ M.add_mem ha hb
  | @rev x y a _ ha =>
    exact (show -a - (g x - g y) = -(a - (g y - g x)) by abel).symm ▸ M.neg_mem ha

variable [LocallyConnectedSpace X]

lemma localWalk (D : Form X) (x : X) : ∀ᶠ y in 𝓝 x, D.Walk x y (D.d x y) :=
  let ⟨s, hs, _, hu, _⟩ := D.charts x
  ((hu x (mem_of_mem_nhds hs)).and (eventually_mem_set.mpr
    (connectedComponentIn_mem_nhds hs))).mono fun _ hy ↦
      hy.1.symm ▸ Walk.step isPreconnected_connectedComponentIn
        (mem_connectedComponentIn (mem_of_mem_nhds hs)) hy.2
        (fun z hz ↦ hu z (connectedComponentIn_subset s x hz))

/-- A local scaling law sends walks to walks, even when a step crosses many charts. -/
theorem Walk.scale {f : X → X} (hf : Continuous f) {c : ℝ}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, D.d (f x) (f y) = c * D.d x y)
    {x y : X} {a : ℝ} (w : D.Walk x y a) : D.Walk (f x) (f y) (c * a) := by
  induction w with
  | @step x y s u hs hx hy hu =>
    exact hs.induction₂ (fun p q ↦ D.Walk (f p) (f q) (c * (u q - u p)))
      (fun p hp ↦ ((((hf.tendsto p).eventually (D.localWalk (f p))).and (h p)).and
        (hu p hp)).filter_mono nhdsWithin_le_nhds |>.mono fun q k ↦
          (k.1.2.trans (congrArg (c * ·) k.2)) ▸ k.1.1)
      (fun p q r _ _ _ a b ↦ (show c * (u r - u p) = c * (u q - u p) + c * (u r - u q)
        by ring).symm ▸ Walk.join a b)
      (fun p q _ _ a ↦ (show c * (u p - u q) = -(c * (u q - u p)) by ring).symm ▸
        Walk.rev a) hx hy
  | @join _ _ _ a b _ _ ha hb => exact (mul_add c a b).symm ▸ Walk.join ha hb
  | @rev _ _ a _ ha => exact (mul_neg c a).symm ▸ Walk.rev ha

/-- When all closed walks have weight zero, the weight from a fixed point is unique. -/
lemma exactOnComponent (D : Form X) (o : X)
    (h : ∀ x a, D.Walk x x a → a = 0) :
    ∃ g : X → ℝ, ∀ x ∈ connectedComponent o, ∀ᶠ y in 𝓝 x, g y = g x + D.d x y := by
  have reach : ∀ x ∈ connectedComponent o, ∃ a, D.Walk o x a :=
    fun x hx ↦ isPreconnected_connectedComponent.induction₂ (fun p q ↦ ∃ a, D.Walk p q a)
      (fun p _ ↦ ((D.localWalk p).filter_mono nhdsWithin_le_nhds).mono fun _ k ↦ ⟨_, k⟩)
      (fun _ _ _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ ↦ ⟨_, Walk.join a b⟩)
      (fun _ _ _ _ ⟨_, a⟩ ↦ ⟨_, Walk.rev a⟩) mem_connectedComponent hx
  exact
    let g := fun x ↦ Classical.epsilon (fun a ↦ D.Walk o x a)
    have hg : ∀ x ∈ connectedComponent o, D.Walk o x (g x) :=
      fun x hx ↦ Classical.epsilon_spec (reach x hx)
    ⟨g, fun x hx ↦ ((D.localWalk x).and (eventually_mem_set.mpr
      (isOpen_connectedComponent.mem_nhds hx))).mono fun y hy ↦
        sub_eq_zero.mp ((sub_eq_add_neg (g y) (g x + D.d x y)).trans
          (h o _ ((hg y hy.2).join ((hg x hx).join hy.1).rev)))⟩

variable [CompactSpace X]

/-- A global primitive on one component would attain an impossible maximum. -/
theorem period_ne_zero [Nonempty X] (D : Form X) : ∃ x a, D.Walk x x a ∧ a ≠ 0 :=
  by_contra fun hn ↦
    let o : X := Classical.arbitrary X
    let ⟨g, hg⟩ := D.exactOnComponent o fun x a w ↦ by_contra fun ha ↦ hn ⟨x, a, w, ha⟩
    have cont : ContinuousOn g (connectedComponent o) := fun x hx ↦
      let ⟨_, hs, u, hu, hc⟩ := D.charts x
      have eq : g =ᶠ[𝓝 x] fun y ↦ g x + (u y - u x) :=
        ((hg x hx).and (hu x (mem_of_mem_nhds hs))).mono fun _ e ↦
          e.1.trans (congrArg (g x + ·) e.2)
      ((continuousAt_const.add (hc.sub continuousAt_const)).congr eq.symm).continuousWithinAt
    let ⟨x, hx, hm⟩ := isClosed_connectedComponent.isCompact.exists_isMaxOn
      ⟨o, mem_connectedComponent⟩ cont
    let ⟨_, hy, he, hy'⟩ := ((D.rises x).and_eventually ((hg x hx).and
      (eventually_mem_set.mpr (isOpen_connectedComponent.mem_nhds hx)))).exists
    (not_lt_of_ge (hm hy')) (he.symm ▸ lt_add_of_pos_right (g x) hy)

end Form

private lemma finiteOffsets {s : Set X} (hs : IsCompact s) {v : X → ℝ}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, v y = v x) : (v '' s).Finite :=
  let ⟨t, ht⟩ := hs.elim_nhds_subcover' (fun x _ ↦ {y | v y = v x}) h
  (t.finite_toSet.image (fun x : s ↦ v x)).subset fun _ ⟨x, hx, e⟩ ↦
    let ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (ht hx)
    ⟨y, hy, (show v x = v y from hy').symm.trans e⟩

namespace Form

variable (D : Form X) [CompactSpace X] [T2Space X]

/-- Shrink charts so that all pairwise overlaps used to record translations are compact. -/
private lemma closedCharts : ∃ (K : X → Set X) (u : X → X → ℝ),
    ∀ i, K i ∈ 𝓝 i ∧ IsClosed (K i) ∧ Primitive D.d (K i) (u i) :=
  have h : ∀ i, ∃ k ∈ 𝓝 i, IsClosed k ∧ ∃ u, Primitive D.d k u := fun i ↦
    let ⟨_, hs, u, hu, _⟩ := D.charts i
    let ⟨k, hk, hc, hks⟩ := exists_mem_nhds_isClosed_subset hs
    ⟨k, hk, hc, u, fun x hx ↦ hu x (hks hx)⟩
  let ⟨K, hk⟩ := Classical.skolem.mp h
  let ⟨u, hu⟩ := Classical.skolem.mp fun i ↦ (hk i).2.2
  ⟨K, u, fun i ↦ ⟨(hk i).1, (hk i).2.1, hu i⟩⟩

/-- Choose one coordinate per point. The jumps across the choices come from a finite set. -/
private theorem modularPotential : ∃ (M : Submodule ℤ ℝ) (g : X → ℝ),
    M.FG ∧ ∀ x, ∀ᶠ y in 𝓝 x, D.d x y - (g y - g x) ∈ M := by
  obtain ⟨K, u, hk⟩ := D.closedCharts
  exact
    let ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun i ↦ interior (K i))
      (fun i ↦ interior_mem_nhds.mpr (hk i).1)
    have cover : ∀ x, ∃ i ∈ t, K i ∈ 𝓝 x := fun x ↦
      let ⟨i, hi, hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ i ∈ t, interior (K i) from
        ht.symm ▸ (show x ∈ (⊤ : Set X) from trivial))
      ⟨i, hi, mem_interior_iff_mem_nhds.mp hx⟩
    let ⟨i, hi⟩ := Classical.skolem.mp cover
    let jump := fun a b ↦ (fun y ↦ u a y - u b y) '' (K a ∩ K b)
    have fin : ∀ a b, (jump a b).Finite := fun a b ↦
      finiteOffsets ((hk a).2.1.inter (hk b).2.1).isCompact fun x hx ↦
        (((hk a).2.2 x hx.1).and ((hk b).2.2 x hx.2)).mono fun y e ↦
          show u a y - u b y = u a x - u b x by linarith [e.1, e.2]
    let S := ⋃ a ∈ (t : Set X), ⋃ b ∈ (t : Set X), jump a b
    have hS : S.Finite := t.finite_toSet.biUnion fun a _ ↦
      t.finite_toSet.biUnion fun b _ ↦ fin a b
    ⟨Submodule.span ℤ S, fun x ↦ u (i x) x, Submodule.fg_span hS, fun x ↦
      (((hk (i x)).2.2 x (mem_of_mem_nhds (hi x).2)).and
        (eventually_mem_set.mpr (hi x).2)).mono fun y e ↦
        have h : u (i x) y - u (i y) y ∈ S :=
          mem_biUnion (hi x).1 (mem_biUnion (hi y).1
            ⟨y, ⟨e.2, mem_of_mem_nhds (hi y).2⟩, rfl⟩)
        Submodule.subset_span ((show D.d x y - (u (i y) y - u (i x) x) =
          u (i x) y - u (i y) y from e.1 ▸ sub_sub_sub_cancel_right _ _ _).symm ▸ h)⟩

/-- The entire period group, not just an ambient group, is finitely generated. -/
def periods : Submodule ℤ ℝ := Submodule.span ℤ {a | ∃ x, D.Walk x x a}

theorem periods_fg : D.periods.FG :=
  let ⟨M, _, hM, hg⟩ := D.modularPotential
  hM.of_le (Submodule.span_le.mpr fun a ⟨_, w⟩ ↦ by simpa using w.test hg)

variable [LocallyConnectedSpace X] [Nonempty X]

theorem integral {f : X → X} (hf : Continuous f) {c : ℝ}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, D.d (f x) (f y) = c * D.d x y) : IsIntegral ℤ c :=
  let ⟨x, a, w, ha⟩ := D.period_ne_zero
  have hn : D.periods ≠ ⊥ := fun he ↦ ha (Submodule.mem_bot ℤ |>.mp
    (he ▸ (show a ∈ D.periods from Submodule.subset_span ⟨x, w⟩)))
  isIntegral_of_smul_mem_submodule D.periods hn D.periods_fg c fun _ hm ↦
    Submodule.span_induction (s := {a : ℝ | ∃ x, D.Walk x x a})
      (p := fun r _ ↦ c • r ∈ D.periods)
      (fun _ ⟨x, v⟩ ↦ Submodule.subset_span ⟨f x, v.scale hf h⟩)
      (by simp)
      (fun r s _ _ hr hs ↦ (smul_add c r s).symm ▸ D.periods.add_mem hr hs)
      (fun z r _ hr ↦ (smul_comm c z r).symm ▸ D.periods.smul_mem z hr) hm

end Form

/-! ## Singular Euclidean coordinates and pseudo-Anosov maps -/

/-- A local translation coordinate with a possible cone of angle `2πn`. -/
structure ConeChart (a b : X → X → ℝ) (x : X) where
  z : OpenPartialHomeomorph X ℂ
  mem : x ∈ z.source
  center : z x = 0
  n : ℕ
  pos : n ≠ 0
  horizontal : Primitive a z.source (fun y ↦ (z y ^ n).re)
  vertical : Primitive b z.source (fun y ↦ (z y ^ n).im)

/-- Even at a cone vertex there are nearby points of larger real coordinate. -/
lemma ConeChart.rises {a b : X → X → ℝ} {x : X} (C : ConeChart a b x) :
    ∃ᶠ y in 𝓝 x, 0 < a x y :=
  have : NeZero C.n := ⟨C.pos⟩
  let v := fun z : ℂ ↦ (z ^ C.n).re
  have ho : IsOpenMap v := Complex.isOpenMap_re.comp (Complex.isOpenQuotientMap_pow C.n).isOpenMap
  have h : ∃ᶠ z in 𝓝 (C.z x), v (C.z x) < v z :=
    frequently_map.mp ((frequently_gt_nhds _).filter_mono (ho.nhds_le (C.z x)))
  have h' : ∃ᶠ y in 𝓝 x, v (C.z x) < v (C.z y) :=
    frequently_map.mp (h.filter_mono (C.z.map_nhds_eq C.mem).ge)
  (h'.and_eventually (C.horizontal x C.mem)).mono fun _ e ↦ e.2.symm ▸ sub_pos.mpr e.1

noncomputable def horizontalForm {a b : X → X → ℝ} (C : ∀ x, ConeChart a b x) : Form X where
  d := a
  charts x := ⟨(C x).z.source, (C x).z.open_source.mem_nhds (C x).mem, _, (C x).horizontal,
    Complex.continuous_re.continuousAt.comp (((C x).z.continuousAt (C x).mem).pow _)⟩
  rises x := (C x).rises

/-- The compact surface with the punctures filled in and recorded as marks. -/
structure Surface where
  carrier : Type
  [top : TopologicalSpace carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [connected : ConnectedSpace carrier]
  [charts : ChartedSpace ℂ carrier]
  marks : Set carrier
  finite_marks : marks.Finite

attribute [instance] Surface.top Surface.compact Surface.hausdorff Surface.connected Surface.charts

variable (S : Surface)

/-- A pair of transverse measured foliations presented on the cover of choices of
signs of their coordinates. The cover may be disconnected. -/
structure FlatCover (S : Surface) where
  space : Type
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  [localConn : LocallyConnectedSpace space]
  π : space → S.carrier
  continuous : Continuous π
  onto : Function.Surjective π
  finite : ∀ p, (π ⁻¹' {p}).Finite
  a : space → space → ℝ
  b : space → space → ℝ
  cone : ∀ x, ConeChart a b x
  prongs : S.carrier → ℕ
  singular : {p | prongs p ≠ 2}.Finite
  allowed : ∀ p, 0 < prongs p ∧ (prongs p = 1 → p ∈ S.marks)
  branch : ∀ x, ∃ (w : OpenPartialHomeomorph S.carrier ℂ) (e : ℕ),
    π x ∈ w.source ∧ (e = 1 ∨ e = 2) ∧ e * prongs (π x) = 2 * (cone x).n ∧
    ∀ᶠ y in 𝓝 x, w (π y) = (cone x).z y ^ e
  signs : ∀ x y, π x = π y → ∃ (t : space ≃ₜ space) (r s : ℝ),
    t x = y ∧ (∀ z, π (t z) = π z) ∧ |r| = 1 ∧ |s| = 1 ∧
    ∀ z, ∀ᶠ u in 𝓝 z, a (t z) (t u) = r * a z u ∧ b (t z) (t u) = s * b z u

attribute [instance] FlatCover.top FlatCover.compact FlatCover.hausdorff FlatCover.localConn

/-- In oriented natural coordinates the lift contracts one coordinate and expands the other. -/
def PseudoAnosov (f : S.carrier ≃ₜ S.carrier) (L : ℝ) : Prop :=
  1 < L ∧ f '' S.marks = S.marks ∧ ∃ (A : FlatCover S) (F : A.space ≃ₜ A.space),
    (∀ x, A.π (F x) = f (A.π x)) ∧
    ∀ x, ∀ᶠ y in 𝓝 x, A.a (F x) (F y) = L⁻¹ * A.a x y ∧ A.b (F x) (F y) = L * A.b x y

theorem inverse_integral {f : S.carrier ≃ₜ S.carrier} {L : ℝ} (h : PseudoAnosov S f L) :
    IsIntegral ℤ L⁻¹ :=
  let ⟨_, _, A, F, _, hF⟩ := h
  have : Nonempty A.space := A.onto.nonempty
  (horizontalForm A.cone).integral F.continuous fun x ↦ (hF x).mono fun _ k ↦ k.1

/-- Homeomorphisms preserving the marked set, with the compact-open topology on
both the forward and inverse maps. -/
structure MarkedHomeo (S : Surface) where
  map : S.carrier ≃ₜ S.carrier
  preserves : map '' S.marks = S.marks

instance : TopologicalSpace (MarkedHomeo S) :=
  TopologicalSpace.induced (fun f ↦ (f.map.toContinuousMap, f.map.symm.toContinuousMap)) inferInstance

/-- The underlying set of the extended mapping class group: isotopy classes. -/
abbrev MappingClass := ZerothHomotopy (MarkedHomeo S)

/-- Realization by a representative, so no uniqueness of the dilatation is needed. -/
def HasStretch (m : MappingClass S) (L : ℝ) : Prop :=
  ∃ f : MarkedHomeo S, ZerothHomotopy.mk f = m ∧ PseudoAnosov S f.map L

lemma not_inverse_integral {p : ℕ} (hp : 1 < p) : ¬ IsIntegral ℤ (p : ℝ)⁻¹ :=
  fun h ↦
    have hq : IsIntegral ℤ (p : ℚ)⁻¹ := isIntegral_ratCast_iff (K := ℝ) |>.mp (by simpa)
    let ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    have hz' : (z : ℚ) = (p : ℚ)⁻¹ := hz
    have hp' : 1 < (p : ℚ) := by exact_mod_cast hp
    have lo : (0 : ℤ) < z := by
      exact_mod_cast (show (0 : ℚ) < z from hz'.symm ▸ inv_pos.mpr (zero_lt_one.trans hp'))
    have hi : z < (1 : ℤ) := by
      exact_mod_cast (show (z : ℚ) < 1 from hz'.symm ▸ inv_lt_one_of_one_lt₀ hp')
    (Int.add_one_le_of_lt lo).not_gt hi

theorem no_integer (m : MappingClass S) {p : ℕ} (hp : 1 < p) : ¬ HasStretch S m p :=
  fun ⟨_, _, h⟩ ↦ not_inverse_integral hp (inverse_integral S h)

/-- Conjecture 00000000115 fails already for the prime two. -/
theorem main : ¬ (∀ p : ℕ, p.Prime → ∃ (S : Surface) (m : MappingClass S), HasStretch S m p) :=
  fun h ↦
    let ⟨T, m, hm⟩ := h 2 Nat.prime_two
    no_integer T m (by decide : 1 < 2) hm

end TLMC.P00000000115

#print axioms TLMC.P00000000115.main
