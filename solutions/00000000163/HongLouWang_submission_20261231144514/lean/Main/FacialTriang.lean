import Main.CombPlanar

namespace TLMC.P00000000163

open SimpleGraph Equiv Equiv.Perm Finset

noncomputable section

/-! ### Orbit and component utilities for `permSumCongr` and swap factorizations -/

def permSumCongr {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) : Perm (α ⊕ β) :=
  Equiv.sumCongr π₁ π₂

@[simp]
lemma permSumCongr_inl {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) (a : α) :
    permSumCongr π₁ π₂ (Sum.inl a) = Sum.inl (π₁ a) := rfl

@[simp]
lemma permSumCongr_inr {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) (b : β) :
    permSumCongr π₁ π₂ (Sum.inr b) = Sum.inr (π₂ b) := rfl

lemma numOrbits_one (α : Type*) [Fintype α] [DecidableEq α] :
    numOrbits (1 : Perm α) = Fintype.card α := by
  have horb : orbitFinset (1 : Perm α) = fun x => ({x} : Finset α) := by
    ext x y
    simp only [mem_orbitFinset, mem_singleton]
    exact ⟨fun ⟨k, hk⟩ => by simpa using hk.symm, fun h => h ▸ SameCycle.rfl⟩
  unfold numOrbits orbitsFinset
  rw [horb, card_image_of_injective _ (fun _ _ h => singleton_injective h), card_univ]

lemma not_sameCycle_of_fixed_left {α : Type*} {π : Perm α} {p x : α}
    (hp : π p = p) (hne : p ≠ x) : ¬ π.SameCycle p x := by
  rintro ⟨k, rfl⟩
  exact hne (zpow_of_fixed hp k).symm

lemma not_sameCycle_of_fixed_right {α : Type*} {π : Perm α} {x p : α}
    (hp : π p = p) (hne : x ≠ p) : ¬ π.SameCycle x p := by
  intro h
  exact not_sameCycle_of_fixed_left hp hne.symm h.symm

lemma zpow_permSumCongr_inl {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) (k : ℤ) (a : α) :
    ((permSumCongr π₁ π₂) ^ k) (Sum.inl a) = Sum.inl ((π₁ ^ k) a) := by
  have hinv : (permSumCongr π₁ π₂)⁻¹ = permSumCongr π₁⁻¹ π₂⁻¹ := by
    ext z; rcases z with x | y <;> rfl
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have h1 : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [h1, zpow_add, zpow_one, Perm.mul_apply, ih, zpow_add, zpow_one, Perm.mul_apply]
    rfl
  | pred n ih =>
    have h1 : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
    rw [h1, zpow_add, zpow_neg_one, Perm.mul_apply, ih, zpow_add, zpow_neg_one, Perm.mul_apply,
        hinv]
    rfl

lemma zpow_permSumCongr_inr {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) (k : ℤ) (b : β) :
    ((permSumCongr π₁ π₂) ^ k) (Sum.inr b) = Sum.inr ((π₂ ^ k) b) := by
  have hinv : (permSumCongr π₁ π₂)⁻¹ = permSumCongr π₁⁻¹ π₂⁻¹ := by
    ext z; rcases z with x | y <;> rfl
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have h1 : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [h1, zpow_add, zpow_one, Perm.mul_apply, ih, zpow_add, zpow_one, Perm.mul_apply]
    rfl
  | pred n ih =>
    have h1 : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
    rw [h1, zpow_add, zpow_neg_one, Perm.mul_apply, ih, zpow_add, zpow_neg_one, Perm.mul_apply,
        hinv]
    rfl

lemma sameCycle_permSumCongr_inl_iff {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) (a₁ a₂ : α) :
    (permSumCongr π₁ π₂).SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ π₁.SameCycle a₁ a₂ := by
  constructor
  · rintro ⟨k, hk⟩
    rw [zpow_permSumCongr_inl] at hk
    exact ⟨k, Sum.inl.inj hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_permSumCongr_inl, hk]⟩

lemma sameCycle_permSumCongr_inr_iff {α β : Type*} (π₁ : Perm α) (π₂ : Perm β) (b₁ b₂ : β) :
    (permSumCongr π₁ π₂).SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ π₂.SameCycle b₁ b₂ := by
  constructor
  · rintro ⟨k, hk⟩
    rw [zpow_permSumCongr_inr] at hk
    exact ⟨k, Sum.inr.inj hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_permSumCongr_inr, hk]⟩

lemma not_sameCycle_permSumCongr_inl_inr {α β : Type*} (π₁ : Perm α) (π₂ : Perm β)
    (a : α) (b : β) :
    ¬ (permSumCongr π₁ π₂).SameCycle (Sum.inl a) (Sum.inr b) := by
  rintro ⟨k, hk⟩
  rw [zpow_permSumCongr_inl] at hk
  exact Sum.inl_ne_inr hk

lemma orbitFinset_permSumCongr_inl {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Perm α) (π₂ : Perm β) (a : α) :
    orbitFinset (permSumCongr π₁ π₂) (Sum.inl a) =
      (orbitFinset π₁ a).map (Function.Embedding.inl : α ↪ α ⊕ β) := by
  ext z
  rcases z with a' | b'
  · simp [sameCycle_permSumCongr_inl_iff]
  · simp [not_sameCycle_permSumCongr_inl_inr]

lemma orbitFinset_permSumCongr_inr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Perm α) (π₂ : Perm β) (b : β) :
    orbitFinset (permSumCongr π₁ π₂) (Sum.inr b) =
      (orbitFinset π₂ b).map (Function.Embedding.inr : β ↪ α ⊕ β) := by
  ext z
  rcases z with a' | b'
  · simp only [mem_orbitFinset, mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false,
      exists_false, iff_false]
    exact fun h => not_sameCycle_permSumCongr_inl_inr π₁ π₂ a' b h.symm
  · simp [sameCycle_permSumCongr_inr_iff]

lemma numOrbits_permSumCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (π₁ : Perm α) (π₂ : Perm β) :
    numOrbits (permSumCongr π₁ π₂) = numOrbits π₁ + numOrbits π₂ := by
  let embL : α ↪ α ⊕ β := Function.Embedding.inl
  let embR : β ↪ α ⊕ β := Function.Embedding.inr
  let L := (orbitsFinset π₁).image (fun O => O.map embL)
  let R := (orbitsFinset π₂).image (fun O => O.map embR)
  have hunion : orbitsFinset (permSumCongr π₁ π₂) = L ∪ R := by
    ext O
    simp only [orbitsFinset, L, R, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      rcases z with a | b
      · left; exact ⟨orbitFinset π₁ a, ⟨a, rfl⟩, (orbitFinset_permSumCongr_inl π₁ π₂ a).symm⟩
      · right; exact ⟨orbitFinset π₂ b, ⟨b, rfl⟩, (orbitFinset_permSumCongr_inr π₁ π₂ b).symm⟩
    · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl a, orbitFinset_permSumCongr_inl π₁ π₂ a⟩
      · exact ⟨Sum.inr b, orbitFinset_permSumCongr_inr π₁ π₂ b⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro O hL hR
    simp only [L, R, orbitsFinset, mem_image, mem_univ, true_and] at hL hR
    rcases hL with ⟨_, ⟨a, rfl⟩, rfl⟩
    rcases hR with ⟨_, ⟨b, rfl⟩, hEq⟩
    have hmem : (Sum.inr b : α ⊕ β) ∈ (orbitFinset π₁ a).map embL := by
      rw [← hEq]
      exact mem_map.mpr ⟨b, self_mem_orbitFinset π₂ b, rfl⟩
    simp [embL] at hmem
  have hL_card : L.card = numOrbits π₁ := by
    unfold L numOrbits
    refine card_image_of_injective _ fun O₁ O₂ hEq => ?_
    ext a
    have := Finset.ext_iff.mp hEq (Sum.inl a)
    simpa [embL] using this
  have hR_card : R.card = numOrbits π₂ := by
    unfold R numOrbits
    refine card_image_of_injective _ fun O₁ O₂ hEq => ?_
    ext b
    have := Finset.ext_iff.mp hEq (Sum.inr b)
    simpa [embR] using this
  change (orbitsFinset (permSumCongr π₁ π₂)).card = numOrbits π₁ + numOrbits π₂
  rw [hunion, card_union_of_disjoint hdisj, hL_card, hR_card]

lemma numComponents_eq_one_of_forall_conn {D : Type*} [Fintype D] [DecidableEq D]
    {e σ : Perm D} (he : Function.Involutive e) (d₀ : D)
    (hconn : ∀ x : D, DartConn e σ d₀ x) :
    numComponents e σ = 1 := by
  have heq : compsFinset e σ = {compFinset e σ d₀} := by
    ext K
    simp only [compsFinset, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      exact (compFinset_eq_iff he x d₀).mpr (dartConn_symm he (hconn x))
    · rintro rfl
      exact ⟨d₀, rfl⟩
  unfold numComponents
  rw [heq, card_singleton]

lemma forall_conn_of_numComponents_eq_one {D : Type*} [Fintype D] [DecidableEq D]
    {e σ : Perm D} (he : Function.Involutive e) (hc : numComponents e σ = 1) (x y : D) :
    DartConn e σ x y := by
  rw [numComponents, card_eq_one] at hc
  rcases hc with ⟨K, hK⟩
  have hx : compFinset e σ x ∈ compsFinset e σ := mem_image.mpr ⟨x, mem_univ x, rfl⟩
  have hy : compFinset e σ y ∈ compsFinset e σ := mem_image.mpr ⟨y, mem_univ y, rfl⟩
  rw [hK, mem_singleton] at hx hy
  exact (compFinset_eq_iff he x y).mp (hx.trans hy.symm)

lemma numOrbits_eq_card_of_no_isolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : Perm G.Dart}
    (hcyc : ∀ d₁ d₂ : G.Dart, σ.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1)
    (hnoniso : ∀ v : V, ∃ w : V, G.Adj v w) :
    numOrbits σ = Fintype.card V := by
  unfold numOrbits
  rw [← card_univ (α := V)]
  symm
  refine card_bij (fun (v : V) _ => univ.filter (fun d : G.Dart => v = d.toProd.1)) ?_ ?_ ?_
  · intro v _
    obtain ⟨w, hvw⟩ := hnoniso v
    let d : G.Dart := ⟨(v, w), hvw⟩
    refine mem_image.mpr ⟨d, mem_univ d, ?_⟩
    ext y
    simp [d, hcyc]
  · intro v₁ _ v₂ _ hEq
    obtain ⟨w, hv1w⟩ := hnoniso v₁
    let d : G.Dart := ⟨(v₁, w), hv1w⟩
    have hd : d ∈ univ.filter (fun y : G.Dart => v₂ = y.toProd.1) := by
      rw [← hEq]
      simp [d]
    simpa [d] using (mem_filter.mp hd).2.symm
  · intro O hO
    rw [orbitsFinset, mem_image] at hO
    rcases hO with ⟨d, _, rfl⟩
    refine ⟨d.toProd.1, mem_univ _, ?_⟩
    ext y
    simp [hcyc]

/-! ### Small graphs (`|V| ≤ 4`) are planar -/

lemma HasMinor.card_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : HasMinor G H) :
    Fintype.card W ≤ Fintype.card V := by
  rcases h with ⟨B, hdisj, hconn, _⟩
  let f : W → V := fun w => ((hconn w).nonempty.some).1
  have hf_mem : ∀ w : W, f w ∈ B w := fun w => ((hconn w).nonempty.some).2
  have hf : Function.Injective f := by
    intro w₁ w₂ hEq
    by_contra hne
    have hm1 : f w₁ ∈ B w₁ := hf_mem w₁
    have hm2 : f w₁ ∈ B w₂ := hEq ▸ hf_mem w₂
    exact Set.disjoint_left.mp (hdisj hne) hm1 hm2
  exact Fintype.card_le_of_injective f hf

lemma isPlanar_of_card_le_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : IsPlanar G := by
  refine ⟨?_, ?_⟩
  · intro hm
    have hle := hm.card_le
    simp at hle
    omega
  · intro hm
    have hle := hm.card_le
    have hc : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    rw [hc] at hle
    omega

/-! ### Bundled connected genus-0 rotation systems and facial triangles -/

structure ConnPlanarMap (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  decAdj : DecidableRel G.Adj
  σ : Perm G.Dart
  hcyc : ∀ d₁ d₂ : G.Dart, σ.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1
  hcomp : numComponents (dartSymm G) σ = 1
  hgenus : genus4 (dartSymm G) σ = 0

attribute [instance] ConnPlanarMap.decAdj

lemma ConnPlanarMap.isCombPlanar {V : Type*} [Fintype V] [DecidableEq V]
    (M : ConnPlanarMap V) : IsCombPlanar M.G :=
  ⟨M.σ, M.hcyc, M.hgenus⟩

lemma ConnPlanarMap.isPlanar {V : Type*} [Fintype V] [DecidableEq V]
    (M : ConnPlanarMap V) : IsPlanar M.G :=
  M.isCombPlanar.isPlanar

def IsFacialTriangle {V : Type*} [Fintype V] [DecidableEq V]
    (M : ConnPlanarMap V) (a b c : V) : Prop :=
  ∃ (hab : M.G.Adj a b) (hbc : M.G.Adj b c) (hca : M.G.Adj c a),
    let dab : M.G.Dart := ⟨(a, b), hab⟩
    let dbc : M.G.Dart := ⟨(b, c), hbc⟩
    let dca : M.G.Dart := ⟨(c, a), hca⟩
    (M.σ * dartSymm M.G) dab = dbc ∧
    (M.σ * dartSymm M.G) dbc = dca ∧
    (M.σ * dartSymm M.G) dca = dab

def ConnPlanarMap.ofIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (M : ConnPlanarMap V₁)
    (G₂ : SimpleGraph V₂) [hdec₂ : DecidableRel G₂.Adj] (iso : G₂ ≃g M.G) :
    ConnPlanarMap V₂ :=
  let f : M.G.Dart ≃ G₂.Dart :=
    { toFun := fun d => ⟨(iso.symm d.toProd.1, iso.symm d.toProd.2),
        iso.symm.map_rel_iff.mpr d.adj⟩
      invFun := fun d => ⟨(iso d.toProd.1, iso d.toProd.2),
        iso.map_rel_iff.mpr d.adj⟩
      left_inv := fun d => by ext <;> simp
      right_inv := fun d => by ext <;> simp }
  have hf_symm : f.permCongr (dartSymm M.G) = dartSymm G₂ := by
    ext d <;> simp [f, dartSymm, Equiv.permCongr_apply]
  { G := G₂
    decAdj := hdec₂
    σ := f.permCongr M.σ
    hcyc := by
      intro d₁ d₂
      have hd1 : d₁ = f (f.symm d₁) := (f.apply_symm_apply d₁).symm
      have hd2 : d₂ = f (f.symm d₂) := (f.apply_symm_apply d₂).symm
      nth_rw 1 [hd1, hd2]
      rw [sameCycle_permCongr_iff, M.hcyc]
      simp [f, iso.injective.eq_iff]
    hcomp := by
      rw [← hf_symm, numComponents_permCongr]
      exact M.hcomp
    hgenus := by
      rw [← hf_symm, genus4_permCongr]
      exact M.hgenus }

lemma IsFacialTriangle.ofIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {M : ConnPlanarMap V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (iso : G₂ ≃g M.G)
    {a b c : V₂} (hf : IsFacialTriangle M (iso a) (iso b) (iso c)) :
    IsFacialTriangle (M.ofIso G₂ iso) a b c := by
  rcases hf with ⟨hab, hbc, hca, h1, h2, h3⟩
  have hab₂ : G₂.Adj a b := iso.map_rel_iff.mp hab
  have hbc₂ : G₂.Adj b c := iso.map_rel_iff.mp hbc
  have hca₂ : G₂.Adj c a := iso.map_rel_iff.mp hca
  refine ⟨hab₂, hbc₂, hca₂, ?_, ?_, ?_⟩
  · ext
    · change iso.symm ((M.σ ⟨(iso b, iso a), hab.symm⟩).toProd.1) = b
      have := congrArg (fun d : M.G.Dart => iso.symm d.toProd.1) h1
      simpa [dartSymm] using this
    · change iso.symm ((M.σ ⟨(iso b, iso a), hab.symm⟩).toProd.2) = c
      have := congrArg (fun d : M.G.Dart => iso.symm d.toProd.2) h1
      simpa [dartSymm] using this
  · ext
    · change iso.symm ((M.σ ⟨(iso c, iso b), hbc.symm⟩).toProd.1) = c
      have := congrArg (fun d : M.G.Dart => iso.symm d.toProd.1) h2
      simpa [dartSymm] using this
    · change iso.symm ((M.σ ⟨(iso c, iso b), hbc.symm⟩).toProd.2) = a
      have := congrArg (fun d : M.G.Dart => iso.symm d.toProd.2) h2
      simpa [dartSymm] using this
  · ext
    · change iso.symm ((M.σ ⟨(iso a, iso c), hca.symm⟩).toProd.1) = a
      have := congrArg (fun d : M.G.Dart => iso.symm d.toProd.1) h3
      simpa [dartSymm] using this
    · change iso.symm ((M.σ ⟨(iso a, iso c), hca.symm⟩).toProd.2) = b
      have := congrArg (fun d : M.G.Dart => iso.symm d.toProd.2) h3
      simpa [dartSymm] using this

/-! ### Degree-3 facial triangle insertion (`insertFacialTriangle`) -/

def insertGraph {V : Type*} (G : SimpleGraph V) (a b c : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some u, some v => G.Adj u v
    | some u, none => u = a ∨ u = b ∨ u = c
    | none, some v => v = a ∨ v = b ∨ v = c
    | none, none => False
  symm := ⟨fun x y => by
    cases x <;> cases y
    · exact id
    · exact id
    · exact id
    · exact fun h => h.symm⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

instance instDecidableRelInsertGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V) :
    DecidableRel (insertGraph G a b c).Adj := by
  intro x y
  cases x <;> cases y
  · exact isFalse id
  · exact inferInstanceAs (Decidable (_ = a ∨ _ = b ∨ _ = c))
  · exact inferInstanceAs (Decidable (_ = a ∨ _ = b ∨ _ = c))
  · exact inferInstanceAs (Decidable (G.Adj _ _))

def insertDartEquiv {V : Type*} [DecidableEq V] (G : SimpleGraph V) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.Dart ⊕ Fin 6 ≃ (insertGraph G a b c).Dart where
  toFun s :=
    match s with
    | Sum.inl d => ⟨(some d.toProd.1, some d.toProd.2), d.adj⟩
    | Sum.inr 0 => ⟨(some a, none), Or.inl rfl⟩
    | Sum.inr 1 => ⟨(some b, none), Or.inr (Or.inl rfl)⟩
    | Sum.inr 2 => ⟨(some c, none), Or.inr (Or.inr rfl)⟩
    | Sum.inr 3 => ⟨(none, some a), Or.inl rfl⟩
    | Sum.inr 4 => ⟨(none, some b), Or.inr (Or.inl rfl)⟩
    | Sum.inr 5 => ⟨(none, some c), Or.inr (Or.inr rfl)⟩
  invFun d' :=
    match d'.toProd.1, d'.toProd.2, d'.adj with
    | some u, some v, huv => Sum.inl ⟨(u, v), huv⟩
    | some u, none, _ => if u = a then Sum.inr 0 else if u = b then Sum.inr 1 else Sum.inr 2
    | none, some v, _ => if v = a then Sum.inr 3 else if v = b then Sum.inr 4 else Sum.inr 5
    | none, none, h => False.elim h
  left_inv s := by
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ca : c ≠ a := G.ne_of_adj hca
    rcases s with d | i
    · rfl
    · fin_cases i <;> simp [hne_ab.symm, hne_bc.symm, hne_ca]
  right_inv d' := by
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ca : c ≠ a := G.ne_of_adj hca
    rcases d' with ⟨⟨x, y⟩, hxy⟩
    cases x <;> cases y
    · exact False.elim hxy
    · rcases hxy with rfl | rfl | rfl <;> simp [hne_ab.symm, hne_bc.symm, hne_ca]
    · rcases hxy with rfl | rfl | rfl <;> simp [hne_ab.symm, hne_bc.symm, hne_ca]
    · rfl

private def σFin6 : Perm (Fin 6) := Equiv.swap 3 4 * Equiv.swap 3 5
private def symmFin6 : Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
private def τFin6 : Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 0 5

private lemma numOrbits_σFin6 : numOrbits σFin6 = 4 := by
  let p₁ : Perm (Fin 6) := (1 : Perm (Fin 6)) * Equiv.swap 3 4
  have hn1 : ¬ (1 : Perm (Fin 6)).SameCycle 3 4 :=
    not_sameCycle_of_fixed_left rfl (by decide)
  have ho1 : numOrbits p₁ + 1 = numOrbits (1 : Perm (Fin 6)) :=
    (merge_cycle_of_not_sameCycle (1 : Perm (Fin 6)) (by decide) hn1).2.2.2
  have hp1_fix5 : p₁ 5 = 5 := by decide
  have hn2 : ¬ p₁.SameCycle 3 5 :=
    not_sameCycle_of_fixed_right hp1_fix5 (by decide)
  have ho2 : numOrbits (p₁ * Equiv.swap 3 5) + 1 = numOrbits p₁ :=
    (merge_cycle_of_not_sameCycle p₁ (by decide) hn2).2.2.2
  have hEq : p₁ * Equiv.swap 3 5 = σFin6 := by simp [p₁, σFin6]
  have hone : numOrbits (1 : Perm (Fin 6)) = 6 := by
    rw [numOrbits_one]; decide
  rw [← hEq]
  omega

private lemma numOrbits_τFin6 : numOrbits τFin6 = 3 := by
  let p₁ : Perm (Fin 6) := (1 : Perm (Fin 6)) * Equiv.swap 1 3
  have ho1 : numOrbits p₁ + 1 = numOrbits (1 : Perm (Fin 6)) :=
    (merge_cycle_of_not_sameCycle (1 : Perm (Fin 6)) (by decide)
      (not_sameCycle_of_fixed_left rfl (by decide))).2.2.2
  let p₂ : Perm (Fin 6) := p₁ * Equiv.swap 2 4
  have hp1_fix4 : p₁ 4 = 4 := by decide
  have ho2 : numOrbits p₂ + 1 = numOrbits p₁ :=
    (merge_cycle_of_not_sameCycle p₁ (by decide)
      (not_sameCycle_of_fixed_right hp1_fix4 (by decide))).2.2.2
  have hp2_fix5 : p₂ 5 = 5 := by decide
  have ho3 : numOrbits (p₂ * Equiv.swap 0 5) + 1 = numOrbits p₂ :=
    (merge_cycle_of_not_sameCycle p₂ (by decide)
      (not_sameCycle_of_fixed_right hp2_fix5 (by decide))).2.2.2
  have hEq : p₂ * Equiv.swap 0 5 = τFin6 := by simp [p₂, p₁, τFin6]
  have hone : numOrbits (1 : Perm (Fin 6)) = 6 := by
    rw [numOrbits_one]; decide
  rw [← hEq]
  omega

/-- Inserting a new degree-3 vertex `none : Option V` inside a facial triangle `(a, b, c)` of a
connected genus-0 planar map `M` produces a connected genus-0 planar map on `insertGraph M.G a b c`,
with `(some a, some b, none)` as a new facial triangle and preserving all non-colliding facial
triangles of `M`. -/
theorem exists_insertFacialTriangle {V : Type*} [Fintype V] [DecidableEq V]
    (M : ConnPlanarMap V) {a b c : V} (hface : IsFacialTriangle M a b c) :
    ∃ M' : ConnPlanarMap (Option V),
      M'.G = insertGraph M.G a b c ∧
      IsFacialTriangle M' (some a) (some b) none ∧
      ∀ a' b' c' : V,
        IsFacialTriangle M a' b' c' →
        (a', b') ≠ (a, b) → (a', b') ≠ (b, c) → (a', b') ≠ (c, a) →
        IsFacialTriangle M' (some a') (some b') (some c') := by
  rcases hface with ⟨hab, hbc, hca, hphi_ab, hphi_bc, hphi_ca⟩
  have hne_ab : a ≠ b := M.G.ne_of_adj hab
  have hne_bc : b ≠ c := M.G.ne_of_adj hbc
  have hne_ca : c ≠ a := M.G.ne_of_adj hca
  let G' := insertGraph M.G a b c
  let dab : M.G.Dart := ⟨(a, b), hab⟩
  let dbc : M.G.Dart := ⟨(b, c), hbc⟩
  let dca : M.G.Dart := ⟨(c, a), hca⟩
  let φ : Perm M.G.Dart := M.σ * dartSymm M.G
  change φ dab = dbc at hphi_ab
  change φ dbc = dca at hphi_bc
  change φ dca = dab at hphi_ca
  have hd_ab_bc : dab ≠ dbc := fun h => hne_ab (congrArg (·.toProd.1) h)
  have hd_bc_ca : dbc ≠ dca := fun h => hne_bc (congrArg (·.toProd.1) h)
  have hd_ca_ab : dca ≠ dab := fun h => hne_ca (congrArg (·.toProd.1) h)
  have hds_ab_bc : dab.symm ≠ dbc.symm := fun h => hne_bc (congrArg (·.toProd.1) h)
  have hds_bc_ca : dbc.symm ≠ dca.symm := fun h => hne_ca (congrArg (·.toProd.1) h)
  have hds_ca_ab : dca.symm ≠ dab.symm := fun h => hne_ab (congrArg (·.toProd.1) h)
  let f := insertDartEquiv M.G hab hbc hca
  let symmSum : Perm (M.G.Dart ⊕ Fin 6) := permSumCongr (dartSymm M.G) symmFin6
  have hsymmSum_inv : Function.Involutive symmSum := by
    intro x
    rcases x with d | i
    · exact congrArg Sum.inl (Dart.symm_symm d)
    · refine congrArg Sum.inr ?_
      revert i; decide
  have hf_symm : f.permCongr symmSum = dartSymm G' := by
    apply Equiv.ext; intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [Equiv.permCongr_apply, f.symm_apply_apply]
    rcases x with d | i
    · rfl
    · fin_cases i <;> rfl
  -- Define `σ₃` via 3 right-swaps on `σ₀ = permSumCongr M.σ σFin6`
  let σ₀ : Perm (M.G.Dart ⊕ Fin 6) := permSumCongr M.σ σFin6
  let σ₁ : Perm (M.G.Dart ⊕ Fin 6) := σ₀ * Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
  let σ₂ : Perm (M.G.Dart ⊕ Fin 6) := σ₁ * Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
  let σ₃ : Perm (M.G.Dart ⊕ Fin 6) := σ₂ * Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2)
  have hσFin6_0 : σFin6 0 = 0 := by decide
  have hσFin6_1 : σFin6 1 = 1 := by decide
  have hσFin6_2 : σFin6 2 = 2 := by decide
  have hσ0_fix0 : σ₀ (Sum.inr 0) = Sum.inr 0 := congrArg Sum.inr hσFin6_0
  have hσ1_fix1 : σ₁ (Sum.inr 1) = Sum.inr 1 := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0) (Sum.inr 1)) = Sum.inr 1
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
    exact congrArg Sum.inr hσFin6_1
  have hσ2_fix2 : σ₂ (Sum.inr 2) = Sum.inr 2 := by
    change σ₁ (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1) (Sum.inr 2)) = Sum.inr 2
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0) (Sum.inr 2)) = Sum.inr 2
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
    exact congrArg Sum.inr hσFin6_2
  -- Complete 10-point evaluation table of `σ₃`!
  have hσ₃_cas : σ₃ (Sum.inl dca.symm) = Sum.inr 0 := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inl dca.symm)))) = Sum.inr 0
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hds_bc_ca.symm) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hds_ca_ab) Sum.inl_ne_inr,
        Equiv.swap_apply_left]
    exact hσ0_fix0
  have hσ₃_abs : σ₃ (Sum.inl dab.symm) = Sum.inr 1 := by
    change σ₁ (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
      (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inl dab.symm))) = Sum.inr 1
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hds_ab_bc) Sum.inl_ne_inr,
        Equiv.swap_apply_left]
    exact hσ1_fix1
  have hσ₃_bcs : σ₃ (Sum.inl dbc.symm) = Sum.inr 2 := by
    change σ₂ (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inl dbc.symm)) = Sum.inr 2
    rw [Equiv.swap_apply_left]
    exact hσ2_fix2
  have hσ₃_other : ∀ d : M.G.Dart, d ≠ dca.symm → d ≠ dab.symm → d ≠ dbc.symm →
      σ₃ (Sum.inl d) = Sum.inl (M.σ d) := by
    intro d h1 h2 h3
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inl d)))) = Sum.inl (M.σ d)
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h3) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h2) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h1) Sum.inl_ne_inr]
    rfl
  have hσ₃_0 : σ₃ (Sum.inr 0) = Sum.inl (M.σ dca.symm) := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inr 0)))) = Sum.inl (M.σ dca.symm)
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_right]
    rfl
  have hσ₃_1 : σ₃ (Sum.inr 1) = Sum.inl (M.σ dab.symm) := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inr 1)))) = Sum.inl (M.σ dab.symm)
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hds_ca_ab.symm) Sum.inl_ne_inr]
    rfl
  have hσ₃_2 : σ₃ (Sum.inr 2) = Sum.inl (M.σ dbc.symm) := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inr 2)))) = Sum.inl (M.σ dbc.symm)
    rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hds_ab_bc.symm) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hds_bc_ca) Sum.inl_ne_inr]
    rfl
  have hσ₃_3 : σ₃ (Sum.inr 3) = Sum.inr 5 := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inr 3)))) = Sum.inr 5
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
    exact congrArg Sum.inr (by decide : σFin6 3 = 5)
  have hσ₃_4 : σ₃ (Sum.inr 4) = Sum.inr 3 := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inr 4)))) = Sum.inr 3
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
    exact congrArg Sum.inr (by decide : σFin6 4 = 3)
  have hσ₃_5 : σ₃ (Sum.inr 5) = Sum.inr 4 := by
    change σ₀ (Equiv.swap (Sum.inl dca.symm) (Sum.inr 0)
      (Equiv.swap (Sum.inl dab.symm) (Sum.inr 1)
        (Equiv.swap (Sum.inl dbc.symm) (Sum.inr 2) (Sum.inr 5)))) = Sum.inr 4
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
    exact congrArg Sum.inr (by decide : σFin6 5 = 4)
  have hne_s0 : (Sum.inl dca.symm : M.G.Dart ⊕ Fin 6) ≠ Sum.inr 0 := Sum.inl_ne_inr
  have hne_s1 : (Sum.inl dab.symm : M.G.Dart ⊕ Fin 6) ≠ Sum.inr 1 := Sum.inl_ne_inr
  have hne_s2 : (Sum.inl dbc.symm : M.G.Dart ⊕ Fin 6) ≠ Sum.inr 2 := Sum.inl_ne_inr
  have hm1 := merge_cycle_of_not_sameCycle σ₀ hne_s0
    (not_sameCycle_of_fixed_right hσ0_fix0 hne_s0)
  have hm2 := merge_cycle_of_not_sameCycle σ₁ hne_s1
    (not_sameCycle_of_fixed_right hσ1_fix1 hne_s1)
  have hm3 := merge_cycle_of_not_sameCycle σ₂ hne_s2
    (not_sameCycle_of_fixed_right hσ2_fix2 hne_s2)
  have hnum_σ₃ : numOrbits σ₃ = numOrbits M.σ + 1 := by
    have h0 : numOrbits σ₀ = numOrbits M.σ + 4 := by
      rw [numOrbits_permSumCongr, numOrbits_σFin6]
    have h1 : numOrbits σ₁ + 1 = numOrbits σ₀ := hm1.2.2.2
    have h2 : numOrbits σ₂ + 1 = numOrbits σ₁ := hm2.2.2.2
    have h3 : numOrbits σ₃ + 1 = numOrbits σ₂ := hm3.2.2.2
    omega
  -- Verify `hcyc₃ : σ₃.SameCycle x y ↔ (f x).toProd.1 = (f y).toProd.1`
  let vertOf : M.G.Dart ⊕ Fin 6 → Option V := fun x => (f x).toProd.1
  have hvert_inl : ∀ d : M.G.Dart, vertOf (Sum.inl d) = some d.toProd.1 := fun _ => rfl
  have hvert_0 : vertOf (Sum.inr 0) = some a := rfl
  have hvert_1 : vertOf (Sum.inr 1) = some b := rfl
  have hvert_2 : vertOf (Sum.inr 2) = some c := rfl
  have hvert_3 : vertOf (Sum.inr 3) = none := rfl
  have hvert_4 : vertOf (Sum.inr 4) = none := rfl
  have hvert_5 : vertOf (Sum.inr 5) = none := rfl
  have hvert_step : ∀ x : M.G.Dart ⊕ Fin 6, vertOf (σ₃ x) = vertOf x := by
    intro x
    rcases x with d | i
    · by_cases h1 : d = dca.symm
      · rw [h1, hσ₃_cas, hvert_0, hvert_inl]; rfl
      · by_cases h2 : d = dab.symm
        · rw [h2, hσ₃_abs, hvert_1, hvert_inl]; rfl
        · by_cases h3 : d = dbc.symm
          · rw [h3, hσ₃_bcs, hvert_2, hvert_inl]; rfl
          · rw [hσ₃_other d h1 h2 h3, hvert_inl, hvert_inl]
            exact congrArg some ((M.hcyc d (M.σ d)).mp ⟨1, rfl⟩).symm
    · fin_cases i
      · change vertOf (σ₃ (Sum.inr 0)) = vertOf (Sum.inr 0)
        rw [hσ₃_0, hvert_inl, hvert_0]
        exact congrArg some ((M.hcyc dca.symm (M.σ dca.symm)).mp ⟨1, rfl⟩).symm
      · change vertOf (σ₃ (Sum.inr 1)) = vertOf (Sum.inr 1)
        rw [hσ₃_1, hvert_inl, hvert_1]
        exact congrArg some ((M.hcyc dab.symm (M.σ dab.symm)).mp ⟨1, rfl⟩).symm
      · change vertOf (σ₃ (Sum.inr 2)) = vertOf (Sum.inr 2)
        rw [hσ₃_2, hvert_inl, hvert_2]
        exact congrArg some ((M.hcyc dbc.symm (M.σ dbc.symm)).mp ⟨1, rfl⟩).symm
      · change vertOf (σ₃ (Sum.inr 3)) = vertOf (Sum.inr 3)
        rw [hσ₃_3, hvert_5, hvert_3]
      · change vertOf (σ₃ (Sum.inr 4)) = vertOf (Sum.inr 4)
        rw [hσ₃_4, hvert_3, hvert_4]
      · change vertOf (σ₃ (Sum.inr 5)) = vertOf (Sum.inr 5)
        rw [hσ₃_5, hvert_4, hvert_5]
  have hvert_pow : ∀ (k : ℕ) (x : M.G.Dart ⊕ Fin 6), vertOf ((σ₃ ^ k) x) = vertOf x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, hvert_step, ih]
  have hcyc₃ : ∀ x y : M.G.Dart ⊕ Fin 6, σ₃.SameCycle x y ↔ vertOf x = vertOf y := by
    intro x y
    constructor
    · intro hsc
      obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle σ₃ hsc
      exact (hvert_pow k x).symm
    · intro hEq
      have hinl_sc : ∀ d₁ d₂ : M.G.Dart, d₁.toProd.1 = d₂.toProd.1 →
          σ₃.SameCycle (Sum.inl d₁) (Sum.inl d₂) := by
        intro d₁ d₂ hd12
        have h0 : σ₀.SameCycle (Sum.inl d₁) (Sum.inl d₂) :=
          (sameCycle_permSumCongr_inl_iff M.σ σFin6 d₁ d₂).mpr ((M.hcyc d₁ d₂).mpr hd12)
        have h0_sub_1 : ∀ u v, σ₀.SameCycle u v → σ₁.SameCycle u v := by
          intro u v huv
          by_cases hu : σ₀.SameCycle u (Sum.inl dca.symm)
          · have hu_in : u ∈ orbitFinset σ₁ (Sum.inl dca.symm) := by
              rw [hm1.2.1, mem_union, mem_orbitFinset]; exact Or.inl hu.symm
            have hv_in : v ∈ orbitFinset σ₁ (Sum.inl dca.symm) := by
              rw [hm1.2.1, mem_union, mem_orbitFinset]; exact Or.inl (huv.symm.trans hu).symm
            rw [mem_orbitFinset] at hu_in hv_in
            exact hu_in.symm.trans hv_in
          · by_cases hu0 : σ₀.SameCycle u (Sum.inr 0)
            · have hv0 : σ₀.SameCycle v (Sum.inr 0) := huv.symm.trans hu0
              have hu_in : u ∈ orbitFinset σ₁ (Sum.inl dca.symm) := by
                rw [hm1.2.1, mem_union, mem_orbitFinset, mem_orbitFinset]; exact Or.inr hu0.symm
              have hv_in : v ∈ orbitFinset σ₁ (Sum.inl dca.symm) := by
                rw [hm1.2.1, mem_union, mem_orbitFinset, mem_orbitFinset]; exact Or.inr hv0.symm
              rw [mem_orbitFinset] at hu_in hv_in
              exact hu_in.symm.trans hv_in
            · have horb := hm1.2.2.1 u hu hu0
              rw [← mem_orbitFinset σ₁ u v, horb, mem_orbitFinset]; exact huv
        have h1_sub_2 : ∀ u v, σ₁.SameCycle u v → σ₂.SameCycle u v := by
          intro u v huv
          by_cases hu : σ₁.SameCycle u (Sum.inl dab.symm)
          · have hu_in : u ∈ orbitFinset σ₂ (Sum.inl dab.symm) := by
              rw [hm2.2.1, mem_union, mem_orbitFinset]; exact Or.inl hu.symm
            have hv_in : v ∈ orbitFinset σ₂ (Sum.inl dab.symm) := by
              rw [hm2.2.1, mem_union, mem_orbitFinset]; exact Or.inl (huv.symm.trans hu).symm
            rw [mem_orbitFinset] at hu_in hv_in
            exact hu_in.symm.trans hv_in
          · by_cases hu1 : σ₁.SameCycle u (Sum.inr 1)
            · have hv1 : σ₁.SameCycle v (Sum.inr 1) := huv.symm.trans hu1
              have hu_in : u ∈ orbitFinset σ₂ (Sum.inl dab.symm) := by
                rw [hm2.2.1, mem_union, mem_orbitFinset, mem_orbitFinset]; exact Or.inr hu1.symm
              have hv_in : v ∈ orbitFinset σ₂ (Sum.inl dab.symm) := by
                rw [hm2.2.1, mem_union, mem_orbitFinset, mem_orbitFinset]; exact Or.inr hv1.symm
              rw [mem_orbitFinset] at hu_in hv_in
              exact hu_in.symm.trans hv_in
            · have horb := hm2.2.2.1 u hu hu1
              rw [← mem_orbitFinset σ₂ u v, horb, mem_orbitFinset]; exact huv
        have h2_sub_3 : ∀ u v, σ₂.SameCycle u v → σ₃.SameCycle u v := by
          intro u v huv
          by_cases hu : σ₂.SameCycle u (Sum.inl dbc.symm)
          · have hu_in : u ∈ orbitFinset σ₃ (Sum.inl dbc.symm) := by
              rw [hm3.2.1, mem_union, mem_orbitFinset]; exact Or.inl hu.symm
            have hv_in : v ∈ orbitFinset σ₃ (Sum.inl dbc.symm) := by
              rw [hm3.2.1, mem_union, mem_orbitFinset]; exact Or.inl (huv.symm.trans hu).symm
            rw [mem_orbitFinset] at hu_in hv_in
            exact hu_in.symm.trans hv_in
          · by_cases hu2 : σ₂.SameCycle u (Sum.inr 2)
            · have hv2 : σ₂.SameCycle v (Sum.inr 2) := huv.symm.trans hu2
              have hu_in : u ∈ orbitFinset σ₃ (Sum.inl dbc.symm) := by
                rw [hm3.2.1, mem_union, mem_orbitFinset, mem_orbitFinset]; exact Or.inr hu2.symm
              have hv_in : v ∈ orbitFinset σ₃ (Sum.inl dbc.symm) := by
                rw [hm3.2.1, mem_union, mem_orbitFinset, mem_orbitFinset]; exact Or.inr hv2.symm
              rw [mem_orbitFinset] at hu_in hv_in
              exact hu_in.symm.trans hv_in
            · have horb := hm3.2.2.1 u hu hu2
              rw [← mem_orbitFinset σ₃ u v, horb, mem_orbitFinset]; exact huv
        exact h2_sub_3 _ _ (h1_sub_2 _ _ (h0_sub_1 _ _ h0))
      have hinr0 : σ₃.SameCycle (Sum.inl dca.symm) (Sum.inr 0) := ⟨1, hσ₃_cas⟩
      have hinr1 : σ₃.SameCycle (Sum.inl dab.symm) (Sum.inr 1) := ⟨1, hσ₃_abs⟩
      have hinr2 : σ₃.SameCycle (Sum.inl dbc.symm) (Sum.inr 2) := ⟨1, hσ₃_bcs⟩
      have hinr_none : ∀ i : Fin 6, vertOf (Sum.inr i) = none →
          σ₃.SameCycle (Sum.inr 3) (Sum.inr i) := by
        intro i hi
        fin_cases i
        · exact False.elim (Option.some_ne_none _ hi)
        · exact False.elim (Option.some_ne_none _ hi)
        · exact False.elim (Option.some_ne_none _ hi)
        · exact SameCycle.rfl
        · exact ⟨2, by change σ₃ (σ₃ (Sum.inr 3)) = Sum.inr 4; rw [hσ₃_3, hσ₃_5]⟩
        · exact ⟨1, hσ₃_3⟩
      have hrep_some : ∀ z : M.G.Dart ⊕ Fin 6, ∀ u : V, vertOf z = some u →
          ∃ d : M.G.Dart, d.toProd.1 = u ∧ σ₃.SameCycle z (Sum.inl d) := by
        intro z u hzu
        rcases z with d | i
        · exact ⟨d, Option.some.inj hzu, SameCycle.rfl⟩
        · fin_cases i
          · exact ⟨dca.symm, Option.some.inj hzu, hinr0.symm⟩
          · exact ⟨dab.symm, Option.some.inj hzu, hinr1.symm⟩
          · exact ⟨dbc.symm, Option.some.inj hzu, hinr2.symm⟩
          · exact False.elim (Option.some_ne_none _ hzu.symm)
          · exact False.elim (Option.some_ne_none _ hzu.symm)
          · exact False.elim (Option.some_ne_none _ hzu.symm)
      cases hw : vertOf x with
      | none =>
        have hwy : vertOf y = none := hEq.symm.trans hw
        rcases x with d | ix
        · exact False.elim (Option.some_ne_none _ hw)
        · rcases y with d | iy
          · exact False.elim (Option.some_ne_none _ hwy)
          · exact (hinr_none ix hw).symm.trans (hinr_none iy hwy)
      | some u =>
        have hwy : vertOf y = some u := hEq.symm.trans hw
        obtain ⟨dx, hdx, hscx⟩ := hrep_some x u hw
        obtain ⟨dy, hdy, hscy⟩ := hrep_some y u hwy
        exact hscx.trans ((hinl_sc dx dy (hdx.trans hdy.symm)).trans hscy.symm)
  -- Swap factorization of `φ₃ := σ₃ * symmSum`
  let q₀ : Perm (M.G.Dart ⊕ Fin 6) := permSumCongr φ τFin6
  let q₁ : Perm (M.G.Dart ⊕ Fin 6) := q₀ * Equiv.swap (Sum.inl dab) (Sum.inl dca)
  let q₂ : Perm (M.G.Dart ⊕ Fin 6) := q₁ * Equiv.swap (Sum.inl dbc) (Sum.inl dca)
  let q₃ : Perm (M.G.Dart ⊕ Fin 6) := q₂ * Equiv.swap (Sum.inl dab) (Sum.inr 3)
  let q₄ : Perm (M.G.Dart ⊕ Fin 6) := q₃ * Equiv.swap (Sum.inl dbc) (Sum.inr 4)
  let q₅ : Perm (M.G.Dart ⊕ Fin 6) := q₄ * Equiv.swap (Sum.inl dca) (Sum.inr 5)
  have hq2_fix_ab : q₂ (Sum.inl dab) = Sum.inl dab := by
    change q₀ (Equiv.swap (Sum.inl dab) (Sum.inl dca)
      (Equiv.swap (Sum.inl dbc) (Sum.inl dca) (Sum.inl dab))) = Sum.inl dab
    have hin : (Equiv.swap (Sum.inl dbc) (Sum.inl dca) : Perm (M.G.Dart ⊕ Fin 6)) (Sum.inl dab) =
        Sum.inl dab :=
      Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ab_bc) (by simpa using hd_ca_ab.symm)
    rw [hin, Equiv.swap_apply_left]
    exact congrArg Sum.inl hphi_ca
  have hq2_fix_bc : q₂ (Sum.inl dbc) = Sum.inl dbc := by
    change q₀ (Equiv.swap (Sum.inl dab) (Sum.inl dca)
      (Equiv.swap (Sum.inl dbc) (Sum.inl dca) (Sum.inl dbc))) = Sum.inl dbc
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact congrArg Sum.inl hphi_ab
  have hq2_fix_ca : q₂ (Sum.inl dca) = Sum.inl dca := by
    change q₀ (Equiv.swap (Sum.inl dab) (Sum.inl dca)
      (Equiv.swap (Sum.inl dbc) (Sum.inl dca) (Sum.inl dca))) = Sum.inl dca
    rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ab_bc.symm) (by simpa using hd_bc_ca)]
    exact congrArg Sum.inl hphi_bc
  have hq2_other : ∀ d : M.G.Dart, d ≠ dab → d ≠ dbc → d ≠ dca →
      q₂ (Sum.inl d) = Sum.inl (φ d) := by
    intro d h1 h2 h3
    change q₀ (Equiv.swap (Sum.inl dab) (Sum.inl dca)
      (Equiv.swap (Sum.inl dbc) (Sum.inl dca) (Sum.inl d))) = Sum.inl (φ d)
    have hin : (Equiv.swap (Sum.inl dbc) (Sum.inl dca) : Perm (M.G.Dart ⊕ Fin 6)) (Sum.inl d) =
        Sum.inl d :=
      Equiv.swap_apply_of_ne_of_ne (by simpa using h2) (by simpa using h3)
    rw [hin, Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h3)]
    rfl
  have hq2_inr : ∀ i : Fin 6, q₂ (Sum.inr i) = Sum.inr (τFin6 i) := by
    intro i
    change q₀ (Equiv.swap (Sum.inl dab) (Sum.inl dca)
      (Equiv.swap (Sum.inl dbc) (Sum.inl dca) (Sum.inr i))) = Sum.inr (τFin6 i)
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
    rfl
  have hq5_ab : q₅ (Sum.inl dab) = Sum.inr 1 := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inl dab)))) = Sum.inr 1
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ca_ab.symm) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ab_bc) Sum.inl_ne_inr,
        Equiv.swap_apply_left, hq2_inr 3]
    exact congrArg Sum.inr (by decide : τFin6 3 = 1)
  have hq5_bc : q₅ (Sum.inl dbc) = Sum.inr 2 := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inl dbc)))) = Sum.inr 2
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hd_bc_ca) Sum.inl_ne_inr,
        Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)), hq2_inr 4]
    exact congrArg Sum.inr (by decide : τFin6 4 = 2)
  have hq5_ca : q₅ (Sum.inl dca) = Sum.inr 0 := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inl dca)))) = Sum.inr 0
    rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)), hq2_inr 5]
    exact congrArg Sum.inr (by decide : τFin6 5 = 0)
  have hq5_outside : ∀ d : M.G.Dart, (d ≠ dab ∧ d ≠ dbc ∧ d ≠ dca) →
      q₅ (Sum.inl d) = Sum.inl (φ d) := by
    intro d ⟨h1, h2, h3⟩
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inl d)))) = Sum.inl (φ d)
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h3) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h2) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h1) Sum.inl_ne_inr]
    exact hq2_other d h1 h2 h3
  have hq5_0 : q₅ (Sum.inr 0) = Sum.inr 5 := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inr 0)))) = Sum.inr 5
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)), hq2_inr 0]
    exact congrArg Sum.inr (by decide : τFin6 0 = 5)
  have hq5_1 : q₅ (Sum.inr 1) = Sum.inr 3 := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inr 1)))) = Sum.inr 3
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)), hq2_inr 1]
    exact congrArg Sum.inr (by decide : τFin6 1 = 3)
  have hq5_2 : q₅ (Sum.inr 2) = Sum.inr 4 := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inr 2)))) = Sum.inr 4
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)), hq2_inr 2]
    exact congrArg Sum.inr (by decide : τFin6 2 = 4)
  have hq5_3 : q₅ (Sum.inr 3) = Sum.inl dab := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inr 3)))) = Sum.inl dab
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_right, hq2_fix_ab]
  have hq5_4 : q₅ (Sum.inr 4) = Sum.inl dbc := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inr 4)))) = Sum.inl dbc
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ab_bc.symm) Sum.inl_ne_inr, hq2_fix_bc]
  have hq5_5 : q₅ (Sum.inr 5) = Sum.inl dca := by
    change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3)
      (Equiv.swap (Sum.inl dbc) (Sum.inr 4)
        (Equiv.swap (Sum.inl dca) (Sum.inr 5) (Sum.inr 5)))) = Sum.inl dca
    rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hd_bc_ca.symm) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ca_ab) Sum.inl_ne_inr, hq2_fix_ca]
  have hphi_eq_q5 : σ₃ * symmSum = q₅ := by
    ext x
    rcases x with d | i
    · by_cases h1 : d = dab
      · rw [h1, hq5_ab]; exact hσ₃_abs
      · by_cases h2 : d = dbc
        · rw [h2, hq5_bc]; exact hσ₃_bcs
        · by_cases h3 : d = dca
          · rw [h3, hq5_ca]; exact hσ₃_cas
          · have hs1 : d.symm ≠ dab.symm := fun h => h1 (by simpa using congrArg Dart.symm h)
            have hs2 : d.symm ≠ dbc.symm := fun h => h2 (by simpa using congrArg Dart.symm h)
            have hs3 : d.symm ≠ dca.symm := fun h => h3 (by simpa using congrArg Dart.symm h)
            rw [hq5_outside d ⟨h1, h2, h3⟩]
            exact hσ₃_other d.symm hs3 hs1 hs2
    · fin_cases i
      · change σ₃ (Sum.inr (symmFin6 0)) = q₅ (Sum.inr 0)
        rw [show symmFin6 0 = 3 from by decide, hσ₃_3, hq5_0]
      · change σ₃ (Sum.inr (symmFin6 1)) = q₅ (Sum.inr 1)
        rw [show symmFin6 1 = 4 from by decide, hσ₃_4, hq5_1]
      · change σ₃ (Sum.inr (symmFin6 2)) = q₅ (Sum.inr 2)
        rw [show symmFin6 2 = 5 from by decide, hσ₃_5, hq5_2]
      · change σ₃ (Sum.inr (symmFin6 3)) = q₅ (Sum.inr 3)
        rw [show symmFin6 3 = 0 from by decide, hσ₃_0, hq5_3]
        exact congrArg Sum.inl hphi_ca
      · change σ₃ (Sum.inr (symmFin6 4)) = q₅ (Sum.inr 4)
        rw [show symmFin6 4 = 1 from by decide, hσ₃_1, hq5_4]
        exact congrArg Sum.inl hphi_ab
      · change σ₃ (Sum.inr (symmFin6 5)) = q₅ (Sum.inr 5)
        rw [show symmFin6 5 = 2 from by decide, hσ₃_2, hq5_5]
        exact congrArg Sum.inl hphi_bc
  have hnum_q₅ : numOrbits (σ₃ * symmSum) = numOrbits φ + 2 := by
    rw [hphi_eq_q5]
    have h0 : numOrbits q₀ = numOrbits φ + 3 := by
      rw [numOrbits_permSumCongr, numOrbits_τFin6]
    have hsc1 : q₀.SameCycle (Sum.inl dab) (Sum.inl dca) :=
      (sameCycle_permSumCongr_inl_iff φ τFin6 dab dca).mpr
        ⟨2, by change φ (φ dab) = dca; rw [hphi_ab, hphi_bc]⟩
    have ho1 : numOrbits q₁ = numOrbits q₀ + 1 :=
      (split_cycle_of_sameCycle q₀ (by simpa using hd_ca_ab.symm) hsc1).2.2.2
    have hq1_bc : q₁ (Sum.inl dbc) = Sum.inl dca := by
      change q₀ (Equiv.swap (Sum.inl dab) (Sum.inl dca) (Sum.inl dbc)) = Sum.inl dca
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ab_bc.symm) (by simpa using hd_bc_ca)]
      exact congrArg Sum.inl hphi_bc
    have hsc2 : q₁.SameCycle (Sum.inl dbc) (Sum.inl dca) := ⟨1, hq1_bc⟩
    have ho2 : numOrbits q₂ = numOrbits q₁ + 1 :=
      (split_cycle_of_sameCycle q₁ (by simpa using hd_bc_ca) hsc2).2.2.2
    have hne_q3 : (Sum.inl dab : M.G.Dart ⊕ Fin 6) ≠ Sum.inr 3 := Sum.inl_ne_inr
    have hne_q4 : (Sum.inl dbc : M.G.Dart ⊕ Fin 6) ≠ Sum.inr 4 := Sum.inl_ne_inr
    have hne_q5 : (Sum.inl dca : M.G.Dart ⊕ Fin 6) ≠ Sum.inr 5 := Sum.inl_ne_inr
    have ho3 : numOrbits q₃ + 1 = numOrbits q₂ :=
      (merge_cycle_of_not_sameCycle q₂ hne_q3
        (not_sameCycle_of_fixed_left hq2_fix_ab hne_q3)).2.2.2
    have hq3_fix_bc : q₃ (Sum.inl dbc) = Sum.inl dbc := by
      change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3) (Sum.inl dbc)) = Sum.inl dbc
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ab_bc.symm) Sum.inl_ne_inr, hq2_fix_bc]
    have ho4 : numOrbits q₄ + 1 = numOrbits q₃ :=
      (merge_cycle_of_not_sameCycle q₃ hne_q4
        (not_sameCycle_of_fixed_left hq3_fix_bc hne_q4)).2.2.2
    have hq4_fix_ca : q₄ (Sum.inl dca) = Sum.inl dca := by
      change q₃ (Equiv.swap (Sum.inl dbc) (Sum.inr 4) (Sum.inl dca)) = Sum.inl dca
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hd_bc_ca.symm) Sum.inl_ne_inr]
      change q₂ (Equiv.swap (Sum.inl dab) (Sum.inr 3) (Sum.inl dca)) = Sum.inl dca
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hd_ca_ab) Sum.inl_ne_inr, hq2_fix_ca]
    have ho5 : numOrbits q₅ + 1 = numOrbits q₄ :=
      (merge_cycle_of_not_sameCycle q₄ hne_q5
        (not_sameCycle_of_fixed_left hq4_fix_ca hne_q5)).2.2.2
    omega
  -- Connectedness: `numComponents symmSum σ₃ = 1`
  have hcomp₃ : numComponents symmSum σ₃ = 1 := by
    refine numComponents_eq_one_of_forall_conn hsymmSum_inv (Sum.inl dab) ?_
    have hσ_lift : ∀ u : M.G.Dart, DartConn symmSum σ₃ (Sum.inl u) (Sum.inl (M.σ u)) := by
      intro u
      by_cases hca_u : u = dca.symm
      · rw [hca_u]
        exact dartConn_trans
          (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_cas.symm)))
          (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_0.symm)))
      · by_cases hab_u : u = dab.symm
        · rw [hab_u]
          exact dartConn_trans
            (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_abs.symm)))
            (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_1.symm)))
        · by_cases hbc_u : u = dbc.symm
          · rw [hbc_u]
            exact dartConn_trans
              (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_bcs.symm)))
              (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_2.symm)))
          · exact Relation.ReflTransGen.single
              (Or.inr (Or.inl (hσ₃_other u hca_u hab_u hbc_u).symm))
    have hinl_conn : ∀ d : M.G.Dart, DartConn symmSum σ₃ (Sum.inl dab) (Sum.inl d) := by
      intro d
      have hd := forall_conn_of_numComponents_eq_one (dartSymm_involutive M.G) M.hcomp dab d
      induction hd with
      | refl => exact dartConn_refl _ _ _
      | @tail u v _ huv ih =>
        refine dartConn_trans ih ?_
        rcases huv with rfl | rfl | rfl
        · exact Relation.ReflTransGen.single (Or.inl rfl)
        · exact hσ_lift u
        · have h1 := hσ_lift (M.σ⁻¹ u)
          have h2 : M.σ (M.σ⁻¹ u) = u := by simp
          rw [h2] at h1
          exact dartConn_symm hsymmSum_inv h1
    intro z
    rcases z with d | i
    · exact hinl_conn d
    · have hc0 : DartConn symmSum σ₃ (Sum.inl dab) (Sum.inr 0) :=
        dartConn_trans (hinl_conn dca.symm)
          (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_cas.symm)))
      have hc1 : DartConn symmSum σ₃ (Sum.inl dab) (Sum.inr 1) :=
        dartConn_trans (hinl_conn dab.symm)
          (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_abs.symm)))
      have hc2 : DartConn symmSum σ₃ (Sum.inl dab) (Sum.inr 2) :=
        dartConn_trans (hinl_conn dbc.symm)
          (Relation.ReflTransGen.single (Or.inr (Or.inl hσ₃_bcs.symm)))
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
      · exact dartConn_trans hc0 (Relation.ReflTransGen.single (Or.inl
          (congrArg Sum.inr (by decide : 3 = symmFin6 0))))
      · exact dartConn_trans hc1 (Relation.ReflTransGen.single (Or.inl
          (congrArg Sum.inr (by decide : 4 = symmFin6 1))))
      · exact dartConn_trans hc2 (Relation.ReflTransGen.single (Or.inl
          (congrArg Sum.inr (by decide : 5 = symmFin6 2))))
  -- Euler genus: `genus4 symmSum σ₃ = 0`
  have hgenus₃ : genus4 symmSum σ₃ = 0 := by
    have hcard : Fintype.card (M.G.Dart ⊕ Fin 6) = Fintype.card M.G.Dart + 6 := by
      rw [Fintype.card_sum, Fintype.card_fin]
    have hg0 := M.hgenus
    unfold genus4 at hg0 ⊢
    rw [M.hcomp] at hg0
    change (Fintype.card M.G.Dart : ℤ) + 4 * 1 - 2 * (numOrbits M.σ : ℤ) -
      2 * (numOrbits φ : ℤ) = 0 at hg0
    rw [hcard, hcomp₃, hnum_σ₃, hnum_q₅]
    push_cast
    linarith
  let M' : ConnPlanarMap (Option V) :=
    { G := G'
      decAdj := inferInstance
      σ := f.permCongr σ₃
      hcyc := fun d₁ d₂ => by
        have hd1 : d₁ = f (f.symm d₁) := (f.apply_symm_apply d₁).symm
        have hd2 : d₂ = f (f.symm d₂) := (f.apply_symm_apply d₂).symm
        nth_rw 1 [hd1, hd2]
        rw [sameCycle_permCongr_iff, hcyc₃]
        simp [vertOf, f.apply_symm_apply]
      hcomp := by
        rw [← hf_symm, numComponents_permCongr]
        exact hcomp₃
      hgenus := by
        rw [← hf_symm, genus4_permCongr]
        exact hgenus₃ }
  have hM'_phi : M'.σ * dartSymm G' = f.permCongr q₅ := by
    change f.permCongr σ₃ * dartSymm G' = f.permCongr q₅
    rw [← hf_symm, ← hphi_eq_q5]
    apply Equiv.ext; intro y
    simp [Perm.mul_apply, Equiv.permCongr_apply]
  refine ⟨M', rfl, ?_, ?_⟩
  · have hab' : G'.Adj (some a) (some b) := hab
    have hbw' : G'.Adj (some b) none := Or.inr (Or.inl rfl)
    have hwa' : G'.Adj none (some a) := Or.inl rfl
    refine ⟨hab', hbw', hwa', ?_, ?_, ?_⟩
    · change (M'.σ * dartSymm G') (f (Sum.inl dab)) = f (Sum.inr 1)
      rw [hM'_phi, Equiv.permCongr_apply, f.symm_apply_apply, hq5_ab]
    · change (M'.σ * dartSymm G') (f (Sum.inr 1)) = f (Sum.inr 3)
      rw [hM'_phi, Equiv.permCongr_apply, f.symm_apply_apply, hq5_1]
    · change (M'.σ * dartSymm G') (f (Sum.inr 3)) = f (Sum.inl dab)
      rw [hM'_phi, Equiv.permCongr_apply, f.symm_apply_apply, hq5_3]
  · intro a' b' c' hf' hne1 hne2 hne3
    rcases hf' with ⟨hab', hbc', hca', hf1, hf2, hf3⟩
    let d1 : M.G.Dart := ⟨(a', b'), hab'⟩
    let d2 : M.G.Dart := ⟨(b', c'), hbc'⟩
    let d3 : M.G.Dart := ⟨(c', a'), hca'⟩
    change φ d1 = d2 at hf1
    change φ d2 = d3 at hf2
    change φ d3 = d1 at hf3
    have hd1_not : d1 ≠ dab ∧ d1 ≠ dbc ∧ d1 ≠ dca :=
      ⟨fun h => hne1 (congrArg Dart.toProd h),
       fun h => hne2 (congrArg Dart.toProd h),
       fun h => hne3 (congrArg Dart.toProd h)⟩
    have hphi_pres : ∀ d : M.G.Dart, (d ≠ dab ∧ d ≠ dbc ∧ d ≠ dca) →
        (φ d ≠ dab ∧ φ d ≠ dbc ∧ φ d ≠ dca) := by
      intro d ⟨h_ab, h_bc, h_ca⟩
      refine ⟨fun h => h_ca (φ.injective (h.trans hphi_ca.symm)),
              fun h => h_ab (φ.injective (h.trans hphi_ab.symm)),
              fun h => h_bc (φ.injective (h.trans hphi_bc.symm))⟩
    have hd2_not : d2 ≠ dab ∧ d2 ≠ dbc ∧ d2 ≠ dca := hf1 ▸ hphi_pres d1 hd1_not
    have hd3_not : d3 ≠ dab ∧ d3 ≠ dbc ∧ d3 ≠ dca := hf2 ▸ hphi_pres d2 hd2_not
    refine ⟨hab', hbc', hca', ?_, ?_, ?_⟩
    · change (M'.σ * dartSymm G') (f (Sum.inl d1)) = f (Sum.inl d2)
      rw [hM'_phi, Equiv.permCongr_apply, f.symm_apply_apply, hq5_outside d1 hd1_not, hf1]
    · change (M'.σ * dartSymm G') (f (Sum.inl d2)) = f (Sum.inl d3)
      rw [hM'_phi, Equiv.permCongr_apply, f.symm_apply_apply, hq5_outside d2 hd2_not, hf2]
    · change (M'.σ * dartSymm G') (f (Sum.inl d3)) = f (Sum.inl d1)
      rw [hM'_phi, Equiv.permCongr_apply, f.symm_apply_apply, hq5_outside d3 hd3_not, hf3]

/-! ### Growing a chain of `m` degree-3 vertices inside a facial triangle (`chainGraph`) -/

def chainGraph {V : Type*} (G : SimpleGraph V) (a b c : V) (m : ℕ) :
    SimpleGraph (V ⊕ Fin m) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr r => u = a ∨ u = b ∨ (r.1 = 0 ∧ u = c)
    | Sum.inr r, Sum.inl v => v = a ∨ v = b ∨ (r.1 = 0 ∧ v = c)
    | Sum.inr r₁, Sum.inr r₂ => r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1
  symm := ⟨fun x y => by
    rcases x with u | r₁ <;> rcases y with v | r₂
    · exact fun h => h.symm
    · exact id
    · exact id
    · exact fun h => h.symm⟩
  loopless := ⟨fun x => by
    rcases x with u | r
    · exact G.loopless.irrefl u
    · dsimp; omega⟩

instance instDecidableRelChainGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V) (m : ℕ) :
    DecidableRel (chainGraph G a b c m).Adj := by
  intro x y
  rcases x with u | r₁ <;> rcases y with v | r₂
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable (u = a ∨ u = b ∨ (r₂.1 = 0 ∧ u = c)))
  · exact inferInstanceAs (Decidable (v = a ∨ v = b ∨ (r₁.1 = 0 ∧ v = c)))
  · exact inferInstanceAs (Decidable (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1))

def chainLast {V : Type*} (c : V) : (m : ℕ) → V ⊕ Fin m
  | 0 => Sum.inl c
  | m + 1 => Sum.inr (Fin.last m)

theorem exists_growChain {V : Type*} [Fintype V] [DecidableEq V]
    (M : ConnPlanarMap V) {a b c : V} (hface : IsFacialTriangle M a b c) (m : ℕ) :
    ∃ M_m : ConnPlanarMap (V ⊕ Fin m),
      M_m.G = chainGraph M.G a b c m ∧
      IsFacialTriangle M_m (Sum.inl a) (Sum.inl b) (chainLast c m) ∧
      ∀ a' b' c' : V,
        IsFacialTriangle M a' b' c' →
        (a', b') ≠ (a, b) → (a', b') ≠ (b, c) → (a', b') ≠ (c, a) →
        IsFacialTriangle M_m (Sum.inl a') (Sum.inl b') (Sum.inl c') := by
  induction m with
  | zero =>
    let iso₀ : chainGraph M.G a b c 0 ≃g M.G :=
      { toFun := fun x => match x with | Sum.inl u => u | Sum.inr r => r.elim0
        invFun := Sum.inl
        left_inv := fun x => by
          rcases x with u | r
          · rfl
          · exact r.elim0
        right_inv := fun _ => rfl
        map_rel_iff' := fun {x y} => by
          rcases x with u | r
          · rcases y with v | s
            · exact Iff.rfl
            · exact s.elim0
          · exact r.elim0 }
    refine ⟨M.ofIso (chainGraph M.G a b c 0) iso₀, rfl, ?_, ?_⟩
    · exact IsFacialTriangle.ofIso iso₀
        (a := Sum.inl a) (b := Sum.inl b) (c := Sum.inl c) hface
    · intro a' b' c' hf' _ _ _
      exact IsFacialTriangle.ofIso iso₀
        (a := Sum.inl a') (b := Sum.inl b') (c := Sum.inl c') hf'
  | succ m ih =>
    rcases ih with ⟨Mm, hGm, hact, hpres⟩
    obtain ⟨Mins, hGins, hnew_ins, hpres_ins⟩ := exists_insertFacialTriangle Mm hact
    let iso_succ : chainGraph M.G a b c (m + 1) ≃g Mins.G :=
      { toFun := fun x =>
          match x with
          | Sum.inl u => some (Sum.inl u)
          | Sum.inr r =>
              if h : r.1 < m then some (Sum.inr ⟨r.1, h⟩) else none
        invFun := fun y =>
          match y with
          | some (Sum.inl u) => Sum.inl u
          | some (Sum.inr r) => Sum.inr r.castSucc
          | none => Sum.inr (Fin.last m)
        left_inv := fun x => by
          rcases x with u | r
          · rfl
          · dsimp only
            by_cases h : r.1 < m
            · simp only [h, ↓reduceDIte]; congr 1
            · simp only [h, ↓reduceDIte]; congr 1; ext; simp [Fin.last]; omega
        right_inv := fun y => by
          rcases y with (_ | ⟨u | r⟩)
          · dsimp only; simp [Fin.last]
          · rfl
          · dsimp only; simp [r.2]
        map_rel_iff' := fun {x y} => by
          rw [hGins]
          rcases x with u | r₁ <;> rcases y with v | r₂
          · dsimp [insertGraph, chainGraph]; rw [hGm]; rfl
          · dsimp [insertGraph, chainGraph]
            by_cases h2 : r₂.1 < m
            · simp only [h2, ↓reduceDIte, hGm, chainGraph]
            · have hr2 : r₂.1 = m := by omega
              simp only [h2, ↓reduceDIte, Sum.inl.injEq]
              cases m with
              | zero => rw [hr2]; simp [chainLast]
              | succ m' =>
                simp only [chainLast, reduceCtorEq, hr2, Nat.succ_ne_zero, false_and]
          · dsimp [insertGraph, chainGraph]
            by_cases h1 : r₁.1 < m
            · simp only [h1, ↓reduceDIte, hGm, chainGraph]
            · have hr1 : r₁.1 = m := by omega
              simp only [h1, ↓reduceDIte, Sum.inl.injEq]
              cases m with
              | zero => rw [hr1]; simp [chainLast]
              | succ m' =>
                simp only [chainLast, reduceCtorEq, hr1, Nat.succ_ne_zero, false_and]
          · have hr1_lt := r₁.2
            have hr2_lt := r₂.2
            change (insertGraph Mm.G (Sum.inl a) (Sum.inl b) (chainLast c m)).Adj
                (if h : r₁.1 < m then some (Sum.inr ⟨r₁.1, h⟩) else none)
                (if h : r₂.1 < m then some (Sum.inr ⟨r₂.1, h⟩) else none) ↔
              (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1)
            by_cases h1 : r₁.1 < m <;> by_cases h2 : r₂.1 < m
            · simp only [h1, h2, ↓reduceDIte, insertGraph, hGm, chainGraph]
            · have hr2 : r₂.1 = m := by omega
              simp only [h1, h2, ↓reduceDIte, insertGraph]
              cases m with
              | zero => omega
              | succ m' =>
                dsimp [chainLast]
                simp only [reduceCtorEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_last, false_or]
                omega
            · have hr1 : r₁.1 = m := by omega
              simp only [h1, h2, ↓reduceDIte, insertGraph]
              cases m with
              | zero => omega
              | succ m' =>
                dsimp [chainLast]
                simp only [reduceCtorEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_last, false_or]
                omega
            · have hr1 : r₁.1 = m := by omega
              have hr2 : r₂.1 = m := by omega
              simp only [h1, h2, ↓reduceDIte, insertGraph, false_iff]
              omega }
    refine ⟨Mins.ofIso (chainGraph M.G a b c (m + 1)) iso_succ, rfl, ?_, ?_⟩
    · refine IsFacialTriangle.ofIso iso_succ ?_
      have hlast : iso_succ (chainLast c (m + 1)) = none := by
        dsimp [iso_succ, chainLast, Fin.last]
        simp
      rw [hlast]
      exact hnew_ins
    · intro a' b' c' hf' hne1 hne2 hne3
      refine IsFacialTriangle.ofIso iso_succ ?_
      refine hpres_ins (Sum.inl a') (Sum.inl b') (Sum.inl c') (hpres a' b' c' hf' hne1 hne2 hne3)
        ?_ ?_ ?_
      · intro h
        exact hne1 (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2))
      · cases m with
        | zero =>
          intro h
          exact hne2 (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2))
        | succ m' =>
          intro h
          exact Sum.inl_ne_inr (Prod.mk.inj h).2
      · cases m with
        | zero =>
          intro h
          exact hne3 (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2))
        | succ m' =>
          intro h
          exact Sum.inl_ne_inr (Prod.mk.inj h).1

/-! ### `K₃` planar map and planarity of the Windmill graph `windmillGraph m` -/

private def k3Next (u v : Fin 3) : Fin 3 :=
  if v = u + 1 then u + 2 else u + 1

private lemma k3Next_ne : ∀ u v : Fin 3, u ≠ v → u ≠ k3Next u v := by decide

private def k3Step (d : (completeGraph (Fin 3)).Dart) : (completeGraph (Fin 3)).Dart :=
  ⟨(d.toProd.1, k3Next d.toProd.1 d.toProd.2), k3Next_ne d.toProd.1 d.toProd.2 d.adj⟩

private lemma k3Step_invol : ∀ d : (completeGraph (Fin 3)).Dart, k3Step (k3Step d) = d := by
  decide

def k3Sigma : Perm (completeGraph (Fin 3)).Dart where
  toFun := k3Step
  invFun := k3Step
  left_inv := k3Step_invol
  right_inv := k3Step_invol

private lemma k3_hcyc :
    ∀ d₁ d₂ : (completeGraph (Fin 3)).Dart,
      k3Sigma.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1 := by
  have hper2 : ∀ d : (completeGraph (Fin 3)).Dart, (k3Sigma ^ 2) d = d := k3Step_invol
  have hcyc_dec : ∀ d₁ d₂ : (completeGraph (Fin 3)).Dart,
      (d₂ = d₁ ∨ d₂ = k3Sigma d₁) ↔ d₁.toProd.1 = d₂.toProd.1 := by decide
  intro d₁ d₂
  rw [← hcyc_dec d₁ d₂]
  constructor
  · intro h
    obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle k3Sigma h
    rw [pow_mod_of_period k3Sigma (hper2 d₁) k]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · rintro (rfl | rfl)
    · exact SameCycle.rfl
    · exact ⟨1, rfl⟩

private lemma k3_hcomp :
    numComponents (dartSymm (completeGraph (Fin 3))) k3Sigma = 1 := by
  let G := completeGraph (Fin 3)
  let d₀ : G.Dart := ⟨(0, 1), by decide⟩
  have hreach_dec : ∀ d : G.Dart,
      d = d₀ ∨ d = k3Sigma d₀ ∨ d = dartSymm G d₀ ∨
      d = k3Sigma (dartSymm G d₀) ∨ d = dartSymm G (k3Sigma d₀) ∨
      d = k3Sigma (dartSymm G (k3Sigma d₀)) := by decide
  refine numComponents_eq_one_of_forall_conn (dartSymm_involutive G) d₀ ?_
  intro d
  have hs1 : DartConn (dartSymm G) k3Sigma d₀ (k3Sigma d₀) :=
    Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
  have he1 : DartConn (dartSymm G) k3Sigma d₀ (dartSymm G d₀) :=
    Relation.ReflTransGen.single (Or.inl rfl)
  have hse : DartConn (dartSymm G) k3Sigma d₀ (k3Sigma (dartSymm G d₀)) :=
    dartConn_trans he1 (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
  have hes : DartConn (dartSymm G) k3Sigma d₀ (dartSymm G (k3Sigma d₀)) :=
    dartConn_trans hs1 (Relation.ReflTransGen.single (Or.inl rfl))
  have hses : DartConn (dartSymm G) k3Sigma d₀ (k3Sigma (dartSymm G (k3Sigma d₀))) :=
    dartConn_trans hes (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
  rcases hreach_dec d with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dartConn_refl _ _ _
  · exact hs1
  · exact he1
  · exact hse
  · exact hes
  · exact hses

private lemma k3_hgenus :
    genus4 (dartSymm (completeGraph (Fin 3))) k3Sigma = 0 := by
  have hnoniso : ∀ v : Fin 3, ∃ w : Fin 3, (completeGraph (Fin 3)).Adj v w := by decide
  have hnumV : numOrbits k3Sigma = 3 := by
    have := numOrbits_eq_card_of_no_isolated k3_hcyc hnoniso
    simpa using this
  let φ := k3Sigma * dartSymm (completeGraph (Fin 3))
  have hphi_per3 : ∀ d : (completeGraph (Fin 3)).Dart, (φ ^ 3) d = d := by
    intro d
    change φ (φ (φ d)) = d
    revert d; decide
  have hphi_ne : ∀ d : (completeGraph (Fin 3)).Dart,
      φ d ≠ d ∧ φ (φ d) ≠ d ∧ φ d ≠ φ (φ d) := by
    change ∀ d : (completeGraph (Fin 3)).Dart,
      (k3Sigma * dartSymm (completeGraph (Fin 3))) d ≠ d ∧
      (k3Sigma * dartSymm (completeGraph (Fin 3)))
        ((k3Sigma * dartSymm (completeGraph (Fin 3))) d) ≠ d ∧
      (k3Sigma * dartSymm (completeGraph (Fin 3))) d ≠
        (k3Sigma * dartSymm (completeGraph (Fin 3)))
          ((k3Sigma * dartSymm (completeGraph (Fin 3))) d)
    decide
  have horb3 : ∀ O ∈ orbitsFinset φ, O.card = 3 := by
    intro O hO
    rw [orbitsFinset, mem_image] at hO
    rcases hO with ⟨d, _, rfl⟩
    have hEq : orbitFinset φ d = {d, φ d, φ (φ d)} := by
      ext y
      simp only [mem_orbitFinset, mem_insert, mem_singleton]
      constructor
      · intro hy
        obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle φ hy
        rw [pow_mod_of_period φ (hphi_per3 d) k]
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · left; simp [h0]
        · right; left; simp [h1]
        · right; right; rw [h2]; rfl
      · rintro (rfl | rfl | rfl)
        · exact SameCycle.rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, by simp [pow_two]⟩
    obtain ⟨hne1, hne2, h12⟩ := hphi_ne d
    rw [hEq, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h12]
    · simp [hne1.symm, hne2.symm]
  have hcardD : Fintype.card (completeGraph (Fin 3)).Dart = 6 := by decide
  have hnumF : numOrbits φ = 2 := by
    have hsum := sum_card_orbitsFinset φ
    have hsum3 : ∑ O ∈ orbitsFinset φ, O.card = 3 * numOrbits φ := by
      calc ∑ O ∈ orbitsFinset φ, O.card
          = ∑ _O ∈ orbitsFinset φ, 3 := sum_congr rfl horb3
        _ = 3 * numOrbits φ := by simp [numOrbits, mul_comm]
    rw [hsum3, hcardD] at hsum
    omega
  unfold genus4
  change (Fintype.card (completeGraph (Fin 3)).Dart : ℤ) +
    4 * (numComponents (dartSymm (completeGraph (Fin 3))) k3Sigma : ℤ) -
    2 * (numOrbits k3Sigma : ℤ) - 2 * (numOrbits φ : ℤ) = 0
  rw [hcardD, k3_hcomp, hnumV, hnumF]
  norm_num

def k3PlanarMap : ConnPlanarMap (Fin 3) where
  G := completeGraph (Fin 3)
  decAdj := inferInstance
  σ := k3Sigma
  hcyc := k3_hcyc
  hcomp := k3_hcomp
  hgenus := k3_hgenus

lemma isFacialTriangle_k3 : IsFacialTriangle k3PlanarMap 0 1 2 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  all_goals decide

/-- The Windmill (friendship) graph of `m` triangles sharing apex `none : Option (Fin m × Bool)`. -/
def windmillGraph (m : ℕ) : SimpleGraph (Option (Fin m × Bool)) where
  Adj x y :=
    match x, y with
    | none, some _ => True
    | some _, none => True
    | some u, some v => u.1 = v.1 ∧ u.2 ≠ v.2
    | none, none => False
  symm := ⟨fun x y => by
    cases x <;> cases y
    · exact id
    · exact id
    · exact id
    · exact fun ⟨h1, h2⟩ => ⟨h1.symm, Ne.symm h2⟩⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

theorem isPlanar_windmillGraph (m : ℕ) : IsPlanar (windmillGraph m) := by
  obtain ⟨M_2m, hG, _, _⟩ := exists_growChain k3PlanarMap isFacialTriangle_k3 (2 * m)
  have hplan_chain : IsPlanar (chainGraph (completeGraph (Fin 3)) 0 1 2 (2 * m)) := by
    change IsPlanar (chainGraph k3PlanarMap.G 0 1 2 (2 * m))
    rw [← hG]; exact M_2m.isPlanar
  let emb : Option (Fin m × Bool) ↪ Fin 3 ⊕ Fin (2 * m) :=
    { toFun := fun x =>
        match x with
        | none => Sum.inl 0
        | some (j, false) => Sum.inr ⟨2 * j.1, by omega⟩
        | some (j, true) => Sum.inr ⟨2 * j.1 + 1, by omega⟩
      inj' := by
        intro x y hEq
        rcases x with (_ | ⟨jx, bx⟩) <;> rcases y with (_ | ⟨jy, by_⟩)
        · rfl
        · cases by_ <;> exact False.elim (Sum.inl_ne_inr hEq)
        · cases bx <;> exact False.elim (Sum.inr_ne_inl hEq)
        · cases bx <;> cases by_ <;> simp [Fin.ext_iff] at hEq ⊢ <;> omega }
  have hplan_pull : IsPlanar ((chainGraph (completeGraph (Fin 3)) 0 1 2 (2 * m)).comap emb) :=
    hplan_chain.comap emb
  refine hplan_pull.mono ?_
  intro x y hxy
  rcases x with (_ | ⟨jx, bx⟩) <;> rcases y with (_ | ⟨jy, by_⟩)
  · exact False.elim hxy
  · cases by_ <;> exact Or.inl rfl
  · cases bx <;> exact Or.inl rfl
  · rcases hxy with ⟨rfl, hb⟩
    cases bx <;> cases by_
    · exact False.elim (hb rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hb rfl)

end

end TLMC.P00000000163
