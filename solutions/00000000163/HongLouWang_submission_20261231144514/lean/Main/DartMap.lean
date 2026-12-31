import Main.PermOrbits

namespace TLMC.P00000000163

open Equiv Equiv.Perm Finset

noncomputable section

/-! ### Connected components and Euler genus of a combinatorial dart map `(e, σ)` -/

def DartStep {D : Type*} (e σ : Perm D) (x y : D) : Prop :=
  y = e x ∨ y = σ x ∨ y = σ⁻¹ x

def DartConn {D : Type*} (e σ : Perm D) : D → D → Prop :=
  Relation.ReflTransGen (DartStep e σ)

lemma dartStep_symm {D : Type*} {e σ : Perm D} (he : Function.Involutive e)
    {x y : D} (h : DartStep e σ x y) : DartStep e σ y x := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl (he x).symm
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inl (by simp))

lemma dartConn_refl {D : Type*} (e σ : Perm D) (x : D) : DartConn e σ x x :=
  Relation.ReflTransGen.refl

lemma dartConn_trans {D : Type*} {e σ : Perm D} {x y z : D}
    (h1 : DartConn e σ x y) (h2 : DartConn e σ y z) : DartConn e σ x z :=
  Relation.ReflTransGen.trans h1 h2

lemma dartConn_symm {D : Type*} {e σ : Perm D} (he : Function.Involutive e)
    {x y : D} (h : DartConn e σ x y) : DartConn e σ y x := by
  induction h with
  | refl => exact dartConn_refl _ _ _
  | @tail u v _ huv ih =>
    exact dartConn_trans (Relation.ReflTransGen.single (dartStep_symm he huv)) ih

lemma perm_inv_eq_iff {D : Type*} (σ : Perm D) (x y : D) : σ⁻¹ x = y ↔ x = σ y :=
  ⟨fun h => σ⁻¹.injective (by simp [h]), fun h => by rw [h]; simp⟩

def compFinset {D : Type*} [Fintype D] (e σ : Perm D) (x : D) : Finset D :=
  letI := Classical.decPred (DartConn e σ x)
  univ.filter (DartConn e σ x)

def compsFinset {D : Type*} [Fintype D] [DecidableEq D] (e σ : Perm D) : Finset (Finset D) :=
  univ.image (compFinset e σ)

def numComponents {D : Type*} [Fintype D] [DecidableEq D] (e σ : Perm D) : ℕ :=
  (compsFinset e σ).card

@[simp]
lemma mem_compFinset {D : Type*} [Fintype D] (e σ : Perm D) (x y : D) :
    y ∈ compFinset e σ x ↔ DartConn e σ x y := by
  classical
  simp [compFinset]

lemma self_mem_compFinset {D : Type*} [Fintype D] (e σ : Perm D) (x : D) :
    x ∈ compFinset e σ x :=
  (mem_compFinset e σ x x).mpr (dartConn_refl e σ x)

lemma compFinset_eq_iff {D : Type*} [Fintype D] {e σ : Perm D} (he : Function.Involutive e)
    (x y : D) : compFinset e σ x = compFinset e σ y ↔ DartConn e σ x y := by
  constructor
  · intro h
    have hy : y ∈ compFinset e σ x := h ▸ self_mem_compFinset e σ y
    exact (mem_compFinset e σ x y).mp hy
  · intro hxy
    ext z
    simp only [mem_compFinset]
    exact ⟨fun hxz => dartConn_trans (dartConn_symm he hxy) hxz,
           fun hyz => dartConn_trans hxy hyz⟩

/-- Four times the Euler genus `4g = |D| + 4C - 2V - 2F` of a dart map `(e, σ)`.
Planar (genus-0) dart maps satisfy `genus4 e σ = 0`. -/
def genus4 {D : Type*} [Fintype D] [DecidableEq D] (e σ : Perm D) : ℤ :=
  (Fintype.card D : ℤ) + 4 * (numComponents e σ : ℤ) -
    2 * (numOrbits σ : ℤ) - 2 * (numOrbits (σ * e) : ℤ)

/-! ### Invariance under `permCongr` and self-duality `(e, σ) ↔ (e, σ * e)` -/

lemma dartConn_permCongr_iff {D₁ D₂ : Type*} (f : D₁ ≃ D₂) (e σ : Perm D₁) (x y : D₁) :
    DartConn (f.permCongr e) (f.permCongr σ) (f x) (f y) ↔ DartConn e σ x y := by
  have hinv : (f.permCongr σ)⁻¹ = f.permCongr σ⁻¹ := by
    ext z; simp [Equiv.permCongr_def]
  constructor
  · intro h
    have hgen : ∀ a b : D₂, DartConn (f.permCongr e) (f.permCongr σ) a b →
        DartConn e σ (f.symm a) (f.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact dartConn_refl _ _ _
      | @tail u v _ huv ih =>
        refine dartConn_trans ih (Relation.ReflTransGen.single ?_)
        rcases huv with rfl | rfl | rfl
        · left; simp [Equiv.permCongr_apply]
        · right; left; simp [Equiv.permCongr_apply]
        · right; right; rw [hinv]; simp [Equiv.permCongr_apply]
    simpa using hgen (f x) (f y) h
  · intro h
    induction h with
    | refl => exact dartConn_refl _ _ _
    | @tail u v _ huv ih =>
      refine dartConn_trans ih (Relation.ReflTransGen.single ?_)
      rcases huv with rfl | rfl | rfl
      · left; simp [Equiv.permCongr_apply]
      · right; left; simp [Equiv.permCongr_apply]
      · right; right; rw [hinv]; simp [Equiv.permCongr_apply]

lemma numComponents_permCongr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (f : D₁ ≃ D₂) (e σ : Perm D₁) :
    numComponents (f.permCongr e) (f.permCongr σ) = numComponents e σ := by
  unfold numComponents compsFinset
  have hmap : ∀ x : D₁, compFinset (f.permCongr e) (f.permCongr σ) (f x) =
      (compFinset e σ x).map f.toEmbedding := by
    intro x; ext y
    simp only [mem_compFinset, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      rw [← dartConn_permCongr_iff f e σ, f.apply_symm_apply]; exact h
    · rintro ⟨z, hz, rfl⟩
      exact (dartConn_permCongr_iff f e σ x z).mpr hz
  refine card_bij (fun K _ => K.map f.symm.toEmbedding) ?_ ?_ ?_
  · intro K hK
    rw [mem_image] at hK ⊢
    rcases hK with ⟨y, _, rfl⟩
    refine ⟨f.symm y, mem_univ _, ?_⟩
    have := hmap (f.symm y); rw [f.apply_symm_apply] at this
    rw [this]; ext z; simp
  · intro K₁ _ K₂ _ hEq
    ext y; have := Finset.ext_iff.mp hEq (f.symm y); simpa using this
  · intro K hK
    rw [mem_image] at hK
    rcases hK with ⟨x, _, rfl⟩
    refine ⟨compFinset (f.permCongr e) (f.permCongr σ) (f x),
      mem_image.mpr ⟨f x, mem_univ _, rfl⟩, ?_⟩
    rw [hmap x]; ext z; simp

lemma genus4_permCongr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (f : D₁ ≃ D₂) (e σ : Perm D₁) :
    genus4 (f.permCongr e) (f.permCongr σ) = genus4 e σ := by
  have hmul : f.permCongr σ * f.permCongr e = f.permCongr (σ * e) := by
    ext y; simp [Equiv.permCongr_apply]
  unfold genus4
  rw [Fintype.card_congr f, numComponents_permCongr, numOrbits_permCongr, hmul,
      numOrbits_permCongr]

lemma mul_involutive_self {D : Type*} {e : Perm D} (he : Function.Involutive e) :
    e * e = 1 := by
  ext x; exact he x

lemma dartConn_dual_iff {D : Type*} {e : Perm D} (he : Function.Involutive e) (σ : Perm D)
    (x y : D) : DartConn e (σ * e) x y ↔ DartConn e σ x y := by
  have he_inv : e⁻¹ = e := by
    ext z; exact e.injective (by simp [he z])
  constructor
  · intro h
    induction h with
    | refl => exact dartConn_refl _ _ _
    | @tail u v _ huv ih =>
      refine dartConn_trans ih ?_
      rcases huv with rfl | rfl | rfl
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact dartConn_trans
          (Relation.ReflTransGen.single (Or.inl rfl))
          (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
      · have h1 : (σ * e)⁻¹ u = e (σ⁻¹ u) := by
          rw [mul_inv_rev, he_inv]; rfl
        rw [h1]
        exact dartConn_trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr rfl)))
          (Relation.ReflTransGen.single (Or.inl rfl))
  · intro h
    induction h with
    | refl => exact dartConn_refl _ _ _
    | @tail u v _ huv ih =>
      refine dartConn_trans ih ?_
      rcases huv with rfl | rfl | rfl
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · have h1 : σ u = (σ * e) (e u) := by simp [he u]
        rw [h1]
        exact dartConn_trans
          (Relation.ReflTransGen.single (Or.inl rfl))
          (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
      · have h1 : σ⁻¹ u = e ((σ * e)⁻¹ u) := by
          rw [mul_inv_rev, he_inv, Perm.mul_apply, he]
        rw [h1]
        exact dartConn_trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr rfl)))
          (Relation.ReflTransGen.single (Or.inl rfl))

lemma genus4_dual {D : Type*} [Fintype D] [DecidableEq D] {e : Perm D}
    (he : Function.Involutive e) (σ : Perm D) :
    genus4 e (σ * e) = genus4 e σ := by
  have hphi : (σ * e) * e = σ := by
    rw [mul_assoc, mul_involutive_self he, mul_one]
  have hcomp : numComponents e (σ * e) = numComponents e σ := by
    have hfun : compFinset e (σ * e) = compFinset e σ := by
      ext x y; simp [dartConn_dual_iff he σ]
    unfold numComponents compsFinset; rw [hfun]
  unfold genus4
  rw [hcomp, hphi]
  ring

/-! ### Component behavior under `splicePair` -/

lemma dartConn_splicePair_imp {D : Type*} [DecidableEq D] {e σ : Perm D}
    (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀)
    (x y : {z : D // z ≠ d₀ ∧ z ≠ e d₀})
    (h : DartConn (restrictInvolutionPair e he d₀) (splicePair σ hd₀) x y) :
    DartConn e σ x.1 y.1 := by
  let σ' := splicePair σ hd₀
  have hstep_sigma : ∀ u : {z : D // z ≠ d₀ ∧ z ≠ e d₀}, DartConn e σ u.1 (σ' u).1 := by
    intro u
    rw [splicePair_apply_val]
    let y₁ := if σ u.1 = d₀ then σ d₀ else σ u.1
    change DartConn e σ u.1 (if y₁ = e d₀ then if σ (e d₀) = d₀ then σ d₀ else σ (e d₀) else y₁)
    have hc1 : DartConn e σ u.1 y₁ := by
      dsimp only [y₁]
      by_cases h1 : σ u.1 = d₀
      · simp only [h1, ↓reduceIte]
        exact dartConn_trans
          (Relation.ReflTransGen.single (Or.inr (Or.inl h1.symm)))
          (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
      · simp only [h1, ↓reduceIte]
        exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
    by_cases h2 : y₁ = e d₀
    · simp only [h2, ↓reduceIte]
      by_cases h3 : σ (e d₀) = d₀
      · simp only [h3, ↓reduceIte]
        rw [h2] at hc1
        exact dartConn_trans hc1 (dartConn_trans
          (Relation.ReflTransGen.single (Or.inr (Or.inl h3.symm)))
          (Relation.ReflTransGen.single (Or.inr (Or.inl rfl))))
      · simp only [h3, ↓reduceIte]
        rw [h2] at hc1
        exact dartConn_trans hc1 (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
    · simp only [h2, ↓reduceIte]
      exact hc1
  induction h with
  | refl => exact dartConn_refl e σ x.1
  | @tail u v _ huv ih =>
    refine dartConn_trans ih ?_
    rcases huv with rfl | rfl | rfl
    · exact Relation.ReflTransGen.single (Or.inl rfl)
    · exact hstep_sigma u
    · have h1 := hstep_sigma (σ'⁻¹ u)
      have h2 : σ' (σ'⁻¹ u) = u := by simp
      rw [h2] at h1
      exact dartConn_symm he h1

lemma dartConn_outside_comp_iff {D : Type*} [Fintype D] [DecidableEq D] {e σ : Perm D}
    (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀)
    (x y : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) (hx : ¬ DartConn e σ x.1 d₀) :
    DartConn (restrictInvolutionPair e he d₀) (splicePair σ hd₀) x y ↔ DartConn e σ x.1 y.1 := by
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  constructor
  · exact dartConn_splicePair_imp he hd₀ x y
  · intro hxy
    have hwalk : ∀ a b : D, DartConn e σ a b → ¬ DartConn e σ a d₀ →
        ∀ (ha : a ≠ d₀ ∧ a ≠ e d₀) (hb : b ≠ d₀ ∧ b ≠ e d₀),
          DartConn e' σ' ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl =>
        intro _ ha _
        exact dartConn_refl _ _ _
      | @tail u v huv hstep ih =>
        intro hnot ha hv
        have hu_not : ¬ DartConn e σ u d₀ :=
          fun hud => hnot (dartConn_trans huv hud)
        have hu : u ≠ d₀ ∧ u ≠ e d₀ := by
          refine ⟨fun h => hu_not (h ▸ dartConn_refl _ _ _), ?_⟩
          intro h
          exact hu_not (h ▸ Relation.ReflTransGen.single (Or.inl (he d₀).symm))
        refine dartConn_trans (ih hnot ha hu) ?_
        rcases hstep with rfl | rfl | rfl
        · have hEq : (⟨e u, hv⟩ : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) = e' ⟨u, hu⟩ :=
            Subtype.ext rfl
          rw [hEq]; exact Relation.ReflTransGen.single (Or.inl rfl)
        · have hEq : (⟨σ u, hv⟩ : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) = σ' ⟨u, hu⟩ := by
            ext
            rw [splicePair_apply_val]
            simp [hv.1, hv.2]
          rw [hEq]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
        · have hEq : σ' ⟨σ⁻¹ u, hv⟩ = ⟨u, hu⟩ := by
            ext
            rw [splicePair_apply_val]
            simp [hu.1, hu.2]
          have hEq' : (⟨σ⁻¹ u, hv⟩ : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) = σ'⁻¹ ⟨u, hu⟩ :=
            σ'.injective (by rw [hEq]; simp)
          rw [hEq']; exact Relation.ReflTransGen.single (Or.inr (Or.inr rfl))
    exact hwalk x.1 y.1 hxy hx x.2 y.2

/-- First-hit lemma: every `x ∈ compFinset e σ d₀` outside `{d₀, e d₀}` reaches in `(e', σ')`
some element of `{σ⁻¹ d₀, σ d₀, σ⁻¹ (e d₀), σ (e d₀)} \ {d₀, e d₀}`. -/
lemma reach_boundary_of_dartConn_d0 {D : Type*} [DecidableEq D] {e σ : Perm D}
    (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀)
    (x : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) (hx : DartConn e σ x.1 d₀) :
    ∃ b : {z : D // z ≠ d₀ ∧ z ≠ e d₀},
      DartConn (restrictInvolutionPair e he d₀) (splicePair σ hd₀) x b ∧
      (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = e d₀ ∨ σ⁻¹ b.1 = e d₀) := by
  let d₁ := e d₀
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  have hgen : ∀ u v : D, DartConn e σ u v →
      ∀ (hu : u ≠ d₀ ∧ u ≠ d₁), (v = d₀ ∨ v = d₁) →
      ∃ b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        DartConn e' σ' ⟨u, hu⟩ b ∧
        (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hu hv
      rcases hv with h0 | h1
      · exact False.elim (hu.1 h0)
      · exact False.elim (hu.2 h1)
    | @head a c hac _ ih =>
      intro ha hv
      by_cases hc : c = d₀ ∨ c = d₁
      · refine ⟨⟨a, ha⟩, dartConn_refl _ _ _, ?_⟩
        rcases hac with rfl | h1 | h2
        · rcases hc with h0 | h1
          · exact False.elim (ha.2 (by rw [← he a, h0]))
          · exact False.elim (ha.1 (e.injective h1))
        · rcases hc with h0 | h1'
          · exact Or.inl (h1.symm.trans h0)
          · exact Or.inr (Or.inr (Or.inl (h1.symm.trans h1')))
        · rcases hc with h0 | h1'
          · exact Or.inr (Or.inl (h2.symm.trans h0))
          · exact Or.inr (Or.inr (Or.inr (h2.symm.trans h1')))
      · have hc' : c ≠ d₀ ∧ c ≠ d₁ := ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
        obtain ⟨b, hcb, hb⟩ := ih hc' hv
        have hstep' : DartConn e' σ' ⟨a, ha⟩ ⟨c, hc'⟩ := by
          rcases hac with rfl | rfl | rfl
          · have hEq : (⟨e a, hc'⟩ : {z : D // z ≠ d₀ ∧ z ≠ d₁}) = e' ⟨a, ha⟩ := Subtype.ext rfl
            rw [hEq]; exact Relation.ReflTransGen.single (Or.inl rfl)
          · have hEq : (⟨σ a, hc'⟩ : {z : D // z ≠ d₀ ∧ z ≠ d₁}) = σ' ⟨a, ha⟩ := by
              ext; rw [splicePair_apply_val]; simp [hc'.1, hc'.2, d₁]
            rw [hEq]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
          · have hEq : σ' ⟨σ⁻¹ a, hc'⟩ = ⟨a, ha⟩ := by
              ext; rw [splicePair_apply_val]; simp [ha.1, ha.2, d₁]
            have hEq' : (⟨σ⁻¹ a, hc'⟩ : {z : D // z ≠ d₀ ∧ z ≠ d₁}) = σ'⁻¹ ⟨a, ha⟩ :=
              σ'.injective (by rw [hEq]; simp)
            rw [hEq']; exact Relation.ReflTransGen.single (Or.inr (Or.inr rfl))
        exact ⟨b, dartConn_trans hstep' hcb, hb⟩
  exact hgen x.1 d₀ hx x.2 (Or.inl rfl)

/-- Counting components of `(e', σ')` vs components of `(e, σ)` outside `compFinset e σ d₀`. -/
lemma numComponents_outside_split {D : Type*} [Fintype D] [DecidableEq D]
    (e σ : Perm D) (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀) :
    let e' := restrictInvolutionPair e he d₀
    let σ' := splicePair σ hd₀
    let K₀ := compFinset e σ d₀
    let remComps := (univ.filter (fun x : {z : D // z ≠ d₀ ∧ z ≠ e d₀} => x.1 ∈ K₀)).image
      (compFinset e' σ')
    numComponents e' σ' + 1 = numComponents e σ + remComps.card := by
  intro e' σ' K₀ remComps
  let outD' := univ.filter (fun x : {z : D // z ≠ d₀ ∧ z ≠ e d₀} => x.1 ∉ K₀)
  let outComps' := outD'.image (compFinset e' σ')
  have hunion : compsFinset e' σ' = outComps' ∪ remComps := by
    ext K
    simp only [compsFinset, outComps', remComps, outD', mem_union, mem_image]
    constructor
    · rintro ⟨x, _, rfl⟩
      by_cases hx : x.1 ∈ K₀
      · exact Or.inr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, rfl⟩
      · exact Or.inl ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, rfl⟩
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩)
      · exact ⟨x, mem_univ x, rfl⟩
      · exact ⟨x, mem_univ x, rfl⟩
  have hdisj : Disjoint outComps' remComps := by
    rw [disjoint_left]
    intro K hK1 hK2
    rw [mem_image] at hK1 hK2
    rcases hK1 with ⟨x, hxmem, rfl⟩
    rcases hK2 with ⟨y, hymem, hEq⟩
    have hxnot : ¬ DartConn e σ x.1 d₀ := fun h =>
      (mem_filter.mp hxmem).2 ((mem_compFinset e σ d₀ x.1).mpr (dartConn_symm he h))
    have hyconn : DartConn e σ y.1 d₀ :=
      dartConn_symm he ((mem_compFinset e σ d₀ y.1).mp (mem_filter.mp hymem).2)
    have hy_in : y ∈ compFinset e' σ' x := hEq ▸ self_mem_compFinset e' σ' y
    have hxy := dartConn_splicePair_imp he hd₀ x y ((mem_compFinset e' σ' x y).mp hy_in)
    exact hxnot (dartConn_trans hxy hyconn)
  have hK₀_in : K₀ ∈ compsFinset e σ := mem_image.mpr ⟨d₀, mem_univ d₀, rfl⟩
  have hout_card : outComps'.card = ((compsFinset e σ).erase K₀).card := by
    refine card_bij (fun K _ => K.map (Function.Embedding.subtype _)) ?_ ?_ ?_
    · intro K hK
      rw [mem_image] at hK
      rcases hK with ⟨x, hxmem, rfl⟩
      have hxnot : ¬ DartConn e σ x.1 d₀ := fun h =>
        (mem_filter.mp hxmem).2 ((mem_compFinset e σ d₀ x.1).mpr (dartConn_symm he h))
      have hmap : (compFinset e' σ' x).map (Function.Embedding.subtype _) = compFinset e σ x.1 := by
        ext z
        simp only [mem_map, Function.Embedding.coe_subtype, mem_compFinset]
        constructor
        · rintro ⟨y, hxy, rfl⟩
          exact dartConn_splicePair_imp he hd₀ x y hxy
        · intro hxz
          have hz_not : ¬ DartConn e σ z d₀ :=
            fun hzd => hxnot (dartConn_trans hxz hzd)
          have hz : z ≠ d₀ ∧ z ≠ e d₀ :=
            ⟨fun h => hz_not (h ▸ dartConn_refl _ _ _),
             fun h => hz_not (h ▸ Relation.ReflTransGen.single (Or.inl (he d₀).symm))⟩
          exact ⟨⟨z, hz⟩, (dartConn_outside_comp_iff he hd₀ x ⟨z, hz⟩ hxnot).mpr hxz, rfl⟩
      rw [hmap, mem_erase]
      refine ⟨fun hEq => hxnot ((compFinset_eq_iff he x.1 d₀).mp hEq),
              mem_image.mpr ⟨x.1, mem_univ _, rfl⟩⟩
    · intro K₁ _ K₂ _ hEq
      ext x
      have h1 := Finset.ext_iff.mp hEq x.1
      simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists] at h1
      constructor
      · intro hx
        obtain ⟨y, hy, hyin, hyEq⟩ := h1.mp ⟨x.1, x.2, hx, rfl⟩
        have hxy : (⟨y, hy⟩ : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) = x := Subtype.ext hyEq
        rwa [← hxy]
      · intro hx
        obtain ⟨y, hy, hyin, hyEq⟩ := h1.mpr ⟨x.1, x.2, hx, rfl⟩
        have hxy : (⟨y, hy⟩ : {z : D // z ≠ d₀ ∧ z ≠ e d₀}) = x := Subtype.ext hyEq
        rwa [← hxy]
    · intro K hK
      rcases mem_erase.mp hK with ⟨hne, hKim⟩
      rw [compsFinset, mem_image] at hKim
      rcases hKim with ⟨z, _, rfl⟩
      have hz_not : ¬ DartConn e σ z d₀ :=
        fun hzd => hne ((compFinset_eq_iff he z d₀).mpr hzd)
      have hz : z ≠ d₀ ∧ z ≠ e d₀ :=
        ⟨fun h => hz_not (h ▸ dartConn_refl _ _ _),
         fun h => hz_not (h ▸ Relation.ReflTransGen.single (Or.inl (he d₀).symm))⟩
      let x : {w : D // w ≠ d₀ ∧ w ≠ e d₀} := ⟨z, hz⟩
      refine ⟨compFinset e' σ' x, ?_, ?_⟩
      · refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, ?_⟩, rfl⟩
        intro hmem
        exact hz_not (dartConn_symm he ((mem_compFinset e σ d₀ z).mp hmem))
      · ext w
        simp only [mem_map, Function.Embedding.coe_subtype, mem_compFinset]
        constructor
        · rintro ⟨y, hxy, rfl⟩
          exact dartConn_splicePair_imp he hd₀ x y hxy
        · intro hzw
          have hw_not : ¬ DartConn e σ w d₀ :=
            fun hwd => hz_not (dartConn_trans hzw hwd)
          have hw : w ≠ d₀ ∧ w ≠ e d₀ :=
            ⟨fun h => hw_not (h ▸ dartConn_refl _ _ _),
             fun h => hw_not (h ▸ Relation.ReflTransGen.single (Or.inl (he d₀).symm))⟩
          exact ⟨⟨w, hw⟩, (dartConn_outside_comp_iff he hd₀ x ⟨w, hw⟩ hz_not).mpr hzw, rfl⟩
  have h1 : (compsFinset e' σ').card = outComps'.card + remComps.card := by
    rw [hunion, card_union_of_disjoint hdisj]
  have h2 := card_erase_add_one hK₀_in
  unfold numComponents
  omega

/-- Universal bound `numComponents e' σ' ≤ numComponents e σ + 1`. -/
lemma numComponents_splicePair_le_succ {D : Type*} [Fintype D] [DecidableEq D]
    {e σ : Perm D} (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀) :
    numComponents (restrictInvolutionPair e he d₀) (splicePair σ hd₀) ≤
      numComponents e σ + 1 := by
  let d₁ := e d₀
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  have hsplit := numComponents_outside_split e σ he hd₀
  dsimp only at hsplit
  let S := univ.filter (fun x : {z : D // z ≠ d₀ ∧ z ≠ d₁} => x.1 ∈ compFinset e σ d₀)
  have hside0 : ∀ b₁ b₂ : {z : D // z ≠ d₀ ∧ z ≠ d₁},
      (σ b₁.1 = d₀ ∨ σ⁻¹ b₁.1 = d₀) → (σ b₂.1 = d₀ ∨ σ⁻¹ b₂.1 = d₀) →
      DartConn e' σ' b₁ b₂ := by
    have hconn_pair : ∀ a b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        σ a.1 = d₀ → σ⁻¹ b.1 = d₀ → DartConn e' σ' a b := by
      intro a b ha hb
      have hbd0 : σ d₀ = b.1 := ((perm_inv_eq_iff σ b.1 d₀).mp hb).symm
      have happ : σ' a = b := by
        ext; rw [splicePair_apply_val]
        simp [ha, hbd0, b.2.2, d₁]
      rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
    intro b₁ b₂ h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · have : b₁ = b₂ := Subtype.ext (σ.injective (h1a.trans h2a.symm))
      subst this; exact dartConn_refl _ _ _
    · exact hconn_pair b₁ b₂ h1a h2b
    · exact dartConn_symm (fun x => Subtype.ext (he x.1)) (hconn_pair b₂ b₁ h2a h1b)
    · have : b₁ = b₂ := Subtype.ext (σ⁻¹.injective (h1b.trans h2b.symm))
      subst this; exact dartConn_refl _ _ _
  have hside1 : ∀ b₁ b₂ : {z : D // z ≠ d₀ ∧ z ≠ d₁},
      (σ b₁.1 = d₁ ∨ σ⁻¹ b₁.1 = d₁) → (σ b₂.1 = d₁ ∨ σ⁻¹ b₂.1 = d₁) →
      DartConn e' σ' b₁ b₂ := by
    have hconn_pair : ∀ a b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        σ a.1 = d₁ → σ⁻¹ b.1 = d₁ → DartConn e' σ' a b := by
      intro a b ha hb
      have hbd1 : σ (e d₀) = b.1 := ((perm_inv_eq_iff σ b.1 (e d₀)).mp hb).symm
      have happ : σ' a = b := by
        ext; rw [splicePair_apply_val]
        simp [ha, hd₀.symm, hbd1, b.2.1, d₁]
      rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
    intro b₁ b₂ h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · have : b₁ = b₂ := Subtype.ext (σ.injective (h1a.trans h2a.symm))
      subst this; exact dartConn_refl _ _ _
    · exact hconn_pair b₁ b₂ h1a h2b
    · exact dartConn_symm (fun x => Subtype.ext (he x.1)) (hconn_pair b₂ b₁ h2a h1b)
    · have : b₁ = b₂ := Subtype.ext (σ⁻¹.injective (h1b.trans h2b.symm))
      subst this; exact dartConn_refl _ _ _
  have he'_inv : Function.Involutive e' := fun x => Subtype.ext (he x.1)
  let B₀ := univ.filter (fun b : {z : D // z ≠ d₀ ∧ z ≠ d₁} => σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀)
  let B₁ := univ.filter (fun b : {z : D // z ≠ d₀ ∧ z ≠ d₁} => σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁)
  have hB₀_le : (B₀.image (compFinset e' σ')).card ≤ 1 := by
    rw [card_le_one]
    intro K₁ hK₁ K₂ hK₂
    rw [mem_image] at hK₁ hK₂
    rcases hK₁ with ⟨b₁, hb₁, rfl⟩
    rcases hK₂ with ⟨b₂, hb₂, rfl⟩
    exact (compFinset_eq_iff he'_inv b₁ b₂).mpr
      (hside0 b₁ b₂ (mem_filter.mp hb₁).2 (mem_filter.mp hb₂).2)
  have hB₁_le : (B₁.image (compFinset e' σ')).card ≤ 1 := by
    rw [card_le_one]
    intro K₁ hK₁ K₂ hK₂
    rw [mem_image] at hK₁ hK₂
    rcases hK₁ with ⟨b₁, hb₁, rfl⟩
    rcases hK₂ with ⟨b₂, hb₂, rfl⟩
    exact (compFinset_eq_iff he'_inv b₁ b₂).mpr
      (hside1 b₁ b₂ (mem_filter.mp hb₁).2 (mem_filter.mp hb₂).2)
  have hsub_im : S.image (compFinset e' σ') ⊆
      B₀.image (compFinset e' σ') ∪ B₁.image (compFinset e' σ') := by
    intro K hK
    rw [mem_image] at hK
    rcases hK with ⟨x, hxm, rfl⟩
    have hx : DartConn e σ x.1 d₀ :=
      dartConn_symm he ((mem_compFinset e σ d₀ x.1).mp (mem_filter.mp hxm).2)
    obtain ⟨b, hxb, hb⟩ := reach_boundary_of_dartConn_d0 he hd₀ x hx
    have hEqK : compFinset e' σ' x = compFinset e' σ' b :=
      (compFinset_eq_iff he'_inv x b).mpr hxb
    rw [hEqK, mem_union]
    rcases hb with h1 | h2 | h3 | h4
    · left; exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Or.inl h1⟩, rfl⟩
    · left; exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Or.inr h2⟩, rfl⟩
    · right; exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Or.inl h3⟩, rfl⟩
    · right; exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Or.inr h4⟩, rfl⟩
  have hcard_le2 : (S.image (compFinset e' σ')).card ≤ 2 := by
    calc (S.image (compFinset e' σ')).card
        ≤ (B₀.image (compFinset e' σ') ∪ B₁.image (compFinset e' σ')).card :=
            card_le_card hsub_im
      _ ≤ (B₀.image (compFinset e' σ')).card + (B₁.image (compFinset e' σ')).card :=
            card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hB₀_le hB₁_le
      _ = 2 := rfl
  change numComponents e' σ' ≤ numComponents e σ + 1
  change numComponents e' σ' + 1 = numComponents e σ + (S.image (compFinset e' σ')).card at hsplit
  omega

/-- When `{d₀, e d₀}` is an isolated 2-dart component, deleting it drops `numComponents` by `1`. -/
lemma numComponents_splicePair_isolated {D : Type*} [Fintype D] [DecidableEq D]
    {e σ : Perm D} (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀)
    (hiso : (σ d₀ = d₀ ∧ σ (e d₀) = e d₀) ∨ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀)) :
    numComponents (restrictInvolutionPair e he d₀) (splicePair σ hd₀) + 1 =
      numComponents e σ := by
  have hsplit := numComponents_outside_split e σ he hd₀
  dsimp only at hsplit
  suffices hrem0 :
      ((univ.filter (fun x : {z : D // z ≠ d₀ ∧ z ≠ e d₀} => x.1 ∈ compFinset e σ d₀)).image
        (compFinset (restrictInvolutionPair e he d₀) (splicePair σ hd₀))).card = 0 by
    omega
  rw [card_eq_zero, image_eq_empty, filter_eq_empty_iff]
  intro x _ hxm
  have hx : DartConn e σ x.1 d₀ :=
    dartConn_symm he ((mem_compFinset e σ d₀ x.1).mp hxm)
  obtain ⟨b, _, hb⟩ := reach_boundary_of_dartConn_d0 he hd₀ x hx
  rcases hiso with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rcases hb with hb1 | hb2 | hb3 | hb4
    · exact b.2.1 (σ.injective (hb1.trans h0.symm))
    · exact b.2.1 (((perm_inv_eq_iff σ b.1 d₀).mp hb2).trans h0)
    · exact b.2.2 (σ.injective (hb3.trans h1.symm))
    · exact b.2.2 (((perm_inv_eq_iff σ b.1 (e d₀)).mp hb4).trans h1)
  · rcases hb with hb1 | hb2 | hb3 | hb4
    · exact b.2.2 (σ.injective (hb1.trans h1.symm))
    · exact b.2.2 (((perm_inv_eq_iff σ b.1 d₀).mp hb2).trans h0)
    · exact b.2.1 (σ.injective (hb3.trans h0.symm))
    · exact b.2.1 (((perm_inv_eq_iff σ b.1 (e d₀)).mp hb4).trans h1)

/-- When one endpoint is a leaf (`σ d₀ = d₀ ∨ σ (e d₀) = e d₀`), `numComponents e' σ' ≤ numComponents e σ`. -/
lemma numComponents_splicePair_le_of_leaf {D : Type*} [Fintype D] [DecidableEq D]
    {e σ : Perm D} (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀)
    (hleaf : σ d₀ = d₀ ∨ σ (e d₀) = e d₀) :
    numComponents (restrictInvolutionPair e he d₀) (splicePair σ hd₀) ≤
      numComponents e σ := by
  let d₁ := e d₀
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  have he'_inv : Function.Involutive e' := fun x => Subtype.ext (he x.1)
  have hsplit := numComponents_outside_split e σ he hd₀
  dsimp only at hsplit
  let S := univ.filter (fun x : {z : D // z ≠ d₀ ∧ z ≠ d₁} => x.1 ∈ compFinset e σ d₀)
  suffices hle1 : (S.image (compFinset e' σ')).card ≤ 1 by
    change numComponents e' σ' ≤ numComponents e σ
    change numComponents e' σ' + 1 = numComponents e σ + (S.image (compFinset e' σ')).card at hsplit
    omega
  rw [card_le_one]
  intro K₁ hK₁ K₂ hK₂
  rw [mem_image] at hK₁ hK₂
  rcases hK₁ with ⟨x₁, hxm₁, rfl⟩
  rcases hK₂ with ⟨x₂, hxm₂, rfl⟩
  have hx₁ : DartConn e σ x₁.1 d₀ :=
    dartConn_symm he ((mem_compFinset e σ d₀ x₁.1).mp (mem_filter.mp hxm₁).2)
  have hx₂ : DartConn e σ x₂.1 d₀ :=
    dartConn_symm he ((mem_compFinset e σ d₀ x₂.1).mp (mem_filter.mp hxm₂).2)
  obtain ⟨b₁, hxb₁, hb₁⟩ := reach_boundary_of_dartConn_d0 he hd₀ x₁ hx₁
  obtain ⟨b₂, hxb₂, hb₂⟩ := reach_boundary_of_dartConn_d0 he hd₀ x₂ hx₂
  rw [(compFinset_eq_iff he'_inv x₁ b₁).mpr hxb₁,
      (compFinset_eq_iff he'_inv x₂ b₂).mpr hxb₂]
  apply (compFinset_eq_iff he'_inv b₁ b₂).mpr
  rcases hleaf with h0 | h1
  · have hto1 : ∀ b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) →
        (σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) := by
      intro b hb
      rcases hb with hb1 | hb2 | hb3 | hb4
      · exact False.elim (b.2.1 (σ.injective (hb1.trans h0.symm)))
      · exact False.elim (b.2.1 (((perm_inv_eq_iff σ b.1 d₀).mp hb2).trans h0))
      · exact Or.inl hb3
      · exact Or.inr hb4
    have hconn_pair : ∀ a b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        σ a.1 = d₁ → σ⁻¹ b.1 = d₁ → DartConn e' σ' a b := by
      intro a b ha hb
      have hbd1 : σ (e d₀) = b.1 := ((perm_inv_eq_iff σ b.1 (e d₀)).mp hb).symm
      have happ : σ' a = b := by ext; rw [splicePair_apply_val]; simp [ha, hd₀.symm, hbd1, b.2.1, d₁]
      rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
    rcases hto1 b₁ hb₁ with h1a | h1b <;> rcases hto1 b₂ hb₂ with h2a | h2b
    · have : b₁ = b₂ := Subtype.ext (σ.injective (h1a.trans h2a.symm))
      subst this; exact dartConn_refl _ _ _
    · exact hconn_pair b₁ b₂ h1a h2b
    · exact dartConn_symm he'_inv (hconn_pair b₂ b₁ h2a h1b)
    · have : b₁ = b₂ := Subtype.ext (σ⁻¹.injective (h1b.trans h2b.symm))
      subst this; exact dartConn_refl _ _ _
  · have hto0 : ∀ b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) →
        (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀) := by
      intro b hb
      rcases hb with hb1 | hb2 | hb3 | hb4
      · exact Or.inl hb1
      · exact Or.inr hb2
      · exact False.elim (b.2.2 (σ.injective (hb3.trans h1.symm)))
      · exact False.elim (b.2.2 (((perm_inv_eq_iff σ b.1 (e d₀)).mp hb4).trans h1))
    have hconn_pair : ∀ a b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
        σ a.1 = d₀ → σ⁻¹ b.1 = d₀ → DartConn e' σ' a b := by
      intro a b ha hb
      have hbd0 : σ d₀ = b.1 := ((perm_inv_eq_iff σ b.1 d₀).mp hb).symm
      have happ : σ' a = b := by ext; rw [splicePair_apply_val]; simp [ha, hbd0, b.2.2, d₁]
      rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
    rcases hto0 b₁ hb₁ with h1a | h1b <;> rcases hto0 b₂ hb₂ with h2a | h2b
    · have : b₁ = b₂ := Subtype.ext (σ.injective (h1a.trans h2a.symm))
      subst this; exact dartConn_refl _ _ _
    · exact hconn_pair b₁ b₂ h1a h2b
    · exact dartConn_symm he'_inv (hconn_pair b₂ b₁ h2a h1b)
    · have : b₁ = b₂ := Subtype.ext (σ⁻¹.injective (h1b.trans h2b.symm))
      subst this; exact dartConn_refl _ _ _

/-- Non-bridge lemma: when `¬ (σ * e).SameCycle d₀ (e d₀)`, deleting `{d₀, e d₀}` cannot
disconnect its component (`numComponents e' σ' ≤ numComponents e σ`). -/
lemma numComponents_splicePair_le_of_not_sameCycle_face {D : Type*} [Fintype D] [DecidableEq D]
    {e σ : Perm D} (he : Function.Involutive e) {d₀ : D} (hd₀ : d₀ ≠ e d₀)
    (h0 : σ d₀ ≠ d₀) (h1 : σ (e d₀) ≠ e d₀) (hnswap : ¬ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀))
    (hnsc : ¬ (σ * e).SameCycle d₀ (e d₀)) :
    numComponents (restrictInvolutionPair e he d₀) (splicePair σ hd₀) ≤
      numComponents e σ := by
  let d₁ := e d₀
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  let φ := σ * e
  have he'_inv : Function.Involutive e' := fun x => Subtype.ext (he x.1)
  have hsplit := numComponents_outside_split e σ he hd₀
  dsimp only at hsplit
  let S := univ.filter (fun x : {z : D // z ≠ d₀ ∧ z ≠ d₁} => x.1 ∈ compFinset e σ d₀)
  suffices hle1 : (S.image (compFinset e' σ')).card ≤ 1 by
    change numComponents e' σ' ≤ numComponents e σ
    change numComponents e' σ' + 1 = numComponents e σ + (S.image (compFinset e' σ')).card at hsplit
    omega
  have hbridge : ∀ b₁ b₂ : {z : D // z ≠ d₀ ∧ z ≠ d₁},
      (σ b₁.1 = d₀ ∨ σ⁻¹ b₁.1 = d₀ ∨ σ b₁.1 = d₁ ∨ σ⁻¹ b₁.1 = d₁) →
      (σ b₂.1 = d₀ ∨ σ⁻¹ b₂.1 = d₀ ∨ σ b₂.1 = d₁ ∨ σ⁻¹ b₂.1 = d₁) →
      DartConn e' σ' b₁ b₂ := by
    by_cases h01 : σ d₀ = e d₀
    · have h10 : σ (e d₀) ≠ d₀ := fun h => hnswap ⟨h01, h⟩
      let p : {z : D // z ≠ d₀ ∧ z ≠ d₁} :=
        ⟨σ⁻¹ d₀, fun h => h0 ((perm_inv_eq_iff σ d₀ d₀).mp h).symm,
                 fun h => h10 ((perm_inv_eq_iff σ d₀ (e d₀)).mp h).symm⟩
      let q : {z : D // z ≠ d₀ ∧ z ≠ d₁} := ⟨σ (e d₀), h10, h1⟩
      have hpq : DartConn e' σ' p q := by
        have happ : σ' p = q := by
          ext; rw [splicePair_apply_val]; simp [p, q, h01, h10, hd₀.symm]
        rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
      have hchar : ∀ b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
          (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) → (b = p ∨ b = q) := by
        intro b hb
        rcases hb with hb1 | hb2 | hb3 | hb4
        · left; ext; exact ((perm_inv_eq_iff σ d₀ b.1).mpr hb1.symm).symm
        · exact False.elim (b.2.2 (((perm_inv_eq_iff σ b.1 d₀).mp hb2).trans h01))
        · exact False.elim (b.2.1 (σ.injective (hb3.trans h01.symm)))
        · right; ext; exact (perm_inv_eq_iff σ b.1 (e d₀)).mp hb4
      intro b₁ b₂ hb₁ hb₂
      rcases hchar b₁ hb₁ with rfl | rfl <;> rcases hchar b₂ hb₂ with rfl | rfl
      · exact dartConn_refl _ _ _
      · exact hpq
      · exact dartConn_symm he'_inv hpq
      · exact dartConn_refl _ _ _
    · by_cases h10 : σ (e d₀) = d₀
      · let p : {z : D // z ≠ d₀ ∧ z ≠ d₁} :=
          ⟨σ⁻¹ (e d₀), fun h => h01 ((perm_inv_eq_iff σ (e d₀) d₀).mp h).symm,
                       fun h => h1 ((perm_inv_eq_iff σ (e d₀) (e d₀)).mp h).symm⟩
        let q : {z : D // z ≠ d₀ ∧ z ≠ d₁} := ⟨σ d₀, h0, h01⟩
        have hpq : DartConn e' σ' p q := by
          have happ : σ' p = q := by
            ext; rw [splicePair_apply_val]; simp [p, q, hd₀.symm, h10, h01]
          rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
        have hchar : ∀ b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
            (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) → (b = p ∨ b = q) := by
          intro b hb
          rcases hb with hb1 | hb2 | hb3 | hb4
          · exact False.elim (b.2.2 (σ.injective (hb1.trans h10.symm)))
          · right; ext; exact (perm_inv_eq_iff σ b.1 d₀).mp hb2
          · left; ext; exact ((perm_inv_eq_iff σ (e d₀) b.1).mpr hb3.symm).symm
          · exact False.elim (b.2.1 (((perm_inv_eq_iff σ b.1 (e d₀)).mp hb4).trans h10))
        intro b₁ b₂ hb₁ hb₂
        rcases hchar b₁ hb₁ with rfl | rfl <;> rcases hchar b₂ hb₂ with rfl | rfl
        · exact dartConn_refl _ _ _
        · exact hpq
        · exact dartConn_symm he'_inv hpq
        · exact dartConn_refl _ _ _
      · let u₀ : {z : D // z ≠ d₀ ∧ z ≠ d₁} :=
          ⟨σ⁻¹ d₀, fun h => h0 ((perm_inv_eq_iff σ d₀ d₀).mp h).symm,
                   fun h => h10 ((perm_inv_eq_iff σ d₀ (e d₀)).mp h).symm⟩
        let v₀ : {z : D // z ≠ d₀ ∧ z ≠ d₁} := ⟨σ d₀, h0, h01⟩
        let u₁ : {z : D // z ≠ d₀ ∧ z ≠ d₁} :=
          ⟨σ⁻¹ (e d₀), fun h => h01 ((perm_inv_eq_iff σ (e d₀) d₀).mp h).symm,
                       fun h => h1 ((perm_inv_eq_iff σ (e d₀) (e d₀)).mp h).symm⟩
        let v₁ : {z : D // z ≠ d₀ ∧ z ≠ d₁} := ⟨σ (e d₀), h10, h1⟩
        have hconn0 : DartConn e' σ' u₀ v₀ := by
          have happ : σ' u₀ = v₀ := by ext; rw [splicePair_apply_val]; simp [u₀, v₀, h01]
          rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
        have hconn1 : DartConn e' σ' u₁ v₁ := by
          have happ : σ' u₁ = v₁ := by
            ext; rw [splicePair_apply_val]; simp [u₁, v₁, hd₀.symm, h10, h1]
          rw [← happ]; exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
        have hex_per := exists_pos_pow_eq_of_sameCycle φ (SameCycle.refl φ d₀)
        let m := Nat.find hex_per
        have hm_spec : 0 < m ∧ (φ ^ m) d₀ = d₀ := Nat.find_spec hex_per
        have hm_min : ∀ k < m, 0 < k → (φ ^ k) d₀ ≠ d₀ :=
          fun k hk hkpos hEq => Nat.find_min hex_per hk ⟨hkpos, hEq⟩
        have hm_ge2 : 2 ≤ m := by
          by_contra hlt2
          have hm1 : m = 1 := by omega
          have : φ d₀ = d₀ := by simpa [hm1] using hm_spec.2
          change σ (e d₀) = d₀ at this
          exact h10 this
        have hm_sub1_ge : 1 ≤ m - 1 := Nat.le_sub_of_add_le hm_ge2
        have hm_sub1_lt : m - 1 < m := Nat.sub_lt hm_spec.1 zero_lt_one
        have hmid : ∀ i : ℕ, 1 ≤ i → i < m → (φ ^ i) d₀ ≠ d₀ ∧ (φ ^ i) d₀ ≠ d₁ := by
          intro i hi1 him
          exact ⟨hm_min i him (by omega),
                 fun hEq => hnsc ⟨(i : ℤ), by simpa using hEq⟩⟩
        have hphi_walk : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi : i < m) →
            DartConn e' σ' v₁ ⟨(φ ^ i) d₀, hmid i hi1 hi⟩ := by
          intro i
          induction i with
          | zero => intro hi1; omega
          | succ k ih =>
            intro _ hk1m
            by_cases hk0 : k = 0
            · subst hk0
              have hv1_eq : (⟨(φ ^ 1) d₀, hmid 1 le_rfl hk1m⟩ : {z : D // z ≠ d₀ ∧ z ≠ d₁}) = v₁ := by
                ext; simp [φ, v₁]
              rw [hv1_eq]; exact dartConn_refl _ _ _
            · have hk1 : 1 ≤ k := by omega
              have hkm : k < m := Nat.lt_of_succ_lt hk1m
              let y : {z : D // z ≠ d₀ ∧ z ≠ d₁} := ⟨(φ ^ k) d₀, hmid k hk1 hkm⟩
              let z : {z : D // z ≠ d₀ ∧ z ≠ d₁} := ⟨(φ ^ (k + 1)) d₀, hmid (k + 1) (Nat.le_add_left 1 k) hk1m⟩
              refine dartConn_trans (ih hk1 hkm) ?_
              have hz_eq : σ (e' y).1 = z.1 := by
                change σ (e ((φ ^ k) d₀)) = (φ ^ (k + 1)) d₀
                rw [pow_succ', Perm.mul_apply]; rfl
              have hσ'_ey : σ' (e' y) = z := by
                ext; rw [splicePair_apply_val]; simp [hz_eq, z.2.1, z.2.2, d₁]
              refine dartConn_trans
                (Relation.ReflTransGen.single (Or.inl rfl))
                ?_
              change DartConn e' σ' (e' y) z
              rw [← hσ'_ey]
              exact Relation.ReflTransGen.single (Or.inr (Or.inl rfl))
        let w_last : {z : D // z ≠ d₀ ∧ z ≠ d₁} :=
          ⟨(φ ^ (m - 1)) d₀, hmid (m - 1) hm_sub1_ge hm_sub1_lt⟩
        have he_wlast : e' w_last = u₀ := by
          ext
          change e ((φ ^ (m - 1)) d₀) = σ⁻¹ d₀
          have htop : σ (e ((φ ^ (m - 1)) d₀)) = d₀ := by
            change φ ((φ ^ (m - 1)) d₀) = d₀
            have hm_add : (m - 1) + 1 = m := Nat.sub_add_cancel hm_spec.1
            rw [← Perm.mul_apply, ← pow_succ', hm_add, hm_spec.2]
          exact ((perm_inv_eq_iff σ d₀ _).mpr htop.symm).symm
        have hv1_u0 : DartConn e' σ' v₁ u₀ := by
          refine dartConn_trans (hphi_walk (m - 1) hm_sub1_ge hm_sub1_lt) ?_
          rw [← he_wlast]
          exact Relation.ReflTransGen.single (Or.inl rfl)
        have hall : ∀ b : {z : D // z ≠ d₀ ∧ z ≠ d₁},
            (σ b.1 = d₀ ∨ σ⁻¹ b.1 = d₀ ∨ σ b.1 = d₁ ∨ σ⁻¹ b.1 = d₁) →
            DartConn e' σ' v₁ b := by
          intro b hb
          rcases hb with hb1 | hb2 | hb3 | hb4
          · have hbu : b = u₀ := Subtype.ext ((perm_inv_eq_iff σ d₀ b.1).mpr hb1.symm).symm
            rw [hbu]; exact hv1_u0
          · have hbv : b = v₀ := Subtype.ext ((perm_inv_eq_iff σ b.1 d₀).mp hb2)
            rw [hbv]; exact dartConn_trans hv1_u0 hconn0
          · have hbu1 : b = u₁ := Subtype.ext ((perm_inv_eq_iff σ (e d₀) b.1).mpr hb3.symm).symm
            rw [hbu1]; exact dartConn_symm he'_inv hconn1
          · have hbv1 : b = v₁ := Subtype.ext ((perm_inv_eq_iff σ b.1 (e d₀)).mp hb4)
            rw [hbv1]; exact dartConn_refl _ _ _
        intro b₁ b₂ hb₁ hb₂
        exact dartConn_trans (dartConn_symm he'_inv (hall b₁ hb₁)) (hall b₂ hb₂)
  rw [card_le_one]
  intro K₁ hK₁ K₂ hK₂
  rw [mem_image] at hK₁ hK₂
  rcases hK₁ with ⟨x₁, hxm₁, rfl⟩
  rcases hK₂ with ⟨x₂, hxm₂, rfl⟩
  have hx₁ : DartConn e σ x₁.1 d₀ :=
    dartConn_symm he ((mem_compFinset e σ d₀ x₁.1).mp (mem_filter.mp hxm₁).2)
  have hx₂ : DartConn e σ x₂.1 d₀ :=
    dartConn_symm he ((mem_compFinset e σ d₀ x₂.1).mp (mem_filter.mp hxm₂).2)
  obtain ⟨b₁, hxb₁, hb₁⟩ := reach_boundary_of_dartConn_d0 he hd₀ x₁ hx₁
  obtain ⟨b₂, hxb₂, hb₂⟩ := reach_boundary_of_dartConn_d0 he hd₀ x₂ hx₂
  rw [(compFinset_eq_iff he'_inv x₁ b₁).mpr hxb₁,
      (compFinset_eq_iff he'_inv x₂ b₂).mpr hxb₂]
  exact (compFinset_eq_iff he'_inv b₁ b₂).mpr (hbridge b₁ b₂ hb₁ hb₂)

/-! ### Main Genus Monotonicity Theorem (`genus4 e' σ' ≤ genus4 e σ`) and `0 ≤ genus4` -/

theorem genus4_splicePair_le {D : Type*} [Fintype D] [DecidableEq D]
    {e : Perm D} (he : Function.Involutive e) (σ : Perm D) {d₀ : D} (hd₀ : d₀ ≠ e d₀) :
    genus4 (restrictInvolutionPair e he d₀) (splicePair σ hd₀) ≤ genus4 e σ := by
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  let φ := σ * e
  let ψ := φ * Equiv.swap d₀ (e d₀)
  have hcardD' : Fintype.card {x : D // x ≠ d₀ ∧ x ≠ e d₀} + 2 = Fintype.card D := by
    have hsub : univ.filter (fun x : D => x ≠ d₀ ∧ x ≠ e d₀) = (univ.erase d₀).erase (e d₀) := by
      ext x; simp [mem_erase, and_comm]
    have hd1_mem : e d₀ ∈ univ.erase d₀ := mem_erase.mpr ⟨hd₀.symm, mem_univ _⟩
    rw [Fintype.card_subtype, hsub]
    have h1 := card_erase_add_one hd1_mem
    have h2 := card_erase_add_one (mem_univ d₀)
    rw [card_univ] at h2; omega
  have hface_eq : numOrbits (σ' * e') = numOrbits (splicePair ψ hd₀) := by
    rw [face_perm_splicePair e σ he d₀ hd₀]
  have hψ0 : ψ d₀ = σ d₀ := by simp [ψ, φ, he d₀]
  have hψ1 : ψ (e d₀) = σ (e d₀) := by simp [ψ, φ]
  have hV : numOrbits σ' =
      if σ d₀ = d₀ ∧ σ (e d₀) = e d₀ then numOrbits σ - 2
      else if (σ d₀ = d₀ ∨ σ (e d₀) = e d₀) ∨ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀) then numOrbits σ - 1
      else numOrbits σ := numOrbits_splicePair σ hd₀
  have hF : numOrbits (splicePair ψ hd₀) =
      if σ d₀ = d₀ ∧ σ (e d₀) = e d₀ then numOrbits ψ - 2
      else if (σ d₀ = d₀ ∨ σ (e d₀) = e d₀) ∨ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀) then numOrbits ψ - 1
      else numOrbits ψ := by
    have := numOrbits_splicePair ψ hd₀
    rwa [hψ0, hψ1] at this
  have hVpos : 1 ≤ numOrbits σ := by
    by_contra h0; exact ((numOrbits_eq_zero_iff σ).mp (by omega)).false d₀
  have hFpos : 1 ≤ numOrbits φ := by
    by_contra h0; exact ((numOrbits_eq_zero_iff φ).mp (by omega)).false d₀
  have hgoal_form :
      genus4 e' σ' = (Fintype.card {x : D // x ≠ d₀ ∧ x ≠ e d₀} : ℤ) +
        4 * (numComponents e' σ' : ℤ) - 2 * (numOrbits σ' : ℤ) -
        2 * (numOrbits (splicePair ψ hd₀) : ℤ) := by
    unfold genus4; rw [hface_eq]
  have hrhs_form :
      genus4 e σ = (Fintype.card D : ℤ) + 4 * (numComponents e σ : ℤ) -
        2 * (numOrbits σ : ℤ) - 2 * (numOrbits φ : ℤ) := rfl
  rw [hgoal_form, hrhs_form]
  by_cases hfix01 : σ d₀ = d₀ ∧ σ (e d₀) = e d₀
  · have hsc_phi : φ.SameCycle d₀ (e d₀) := ⟨1, by simp [φ, hfix01.2]⟩
    have hψ_num : numOrbits ψ = numOrbits φ + 1 :=
      (split_cycle_of_sameCycle φ hd₀ hsc_phi).2.2.2
    have hV2 : 2 ≤ numOrbits σ := by
      have hneO : orbitFinset σ d₀ ≠ orbitFinset σ (e d₀) := by
        intro hEq
        rcases (orbitFinset_eq_iff σ d₀ (e d₀)).mp hEq with ⟨k, hk⟩
        have hEq0 := zpow_of_fixed hfix01.1 k
        rw [hEq0] at hk
        exact hd₀ hk
      have hm0 : orbitFinset σ d₀ ∈ orbitsFinset σ := mem_image.mpr ⟨d₀, mem_univ _, rfl⟩
      have hm1 : orbitFinset σ (e d₀) ∈ (orbitsFinset σ).erase (orbitFinset σ d₀) :=
        mem_erase.mpr ⟨hneO.symm, mem_image.mpr ⟨e d₀, mem_univ _, rfl⟩⟩
      have := card_pos.mpr ⟨_, hm1⟩; have := card_erase_add_one hm0; unfold numOrbits; omega
    have hC : numComponents e' σ' + 1 = numComponents e σ :=
      numComponents_splicePair_isolated he hd₀ (Or.inl hfix01)
    rw [if_pos hfix01] at hV hF
    omega
  · by_cases hswap : σ d₀ = e d₀ ∧ σ (e d₀) = d₀
    · have hnsc_phi : ¬ φ.SameCycle d₀ (e d₀) := by
        rintro ⟨k, hk⟩
        have hfix_phi0 : φ d₀ = d₀ := by simp [φ, hswap.2]
        have hEq0 := zpow_of_fixed hfix_phi0 k
        rw [hEq0] at hk
        exact hd₀ hk
      have hψ_num : numOrbits ψ + 1 = numOrbits φ :=
        (merge_cycle_of_not_sameCycle φ hd₀ hnsc_phi).2.2.2
      have hpos_ψ : 1 ≤ numOrbits ψ := by
        by_contra h0; exact ((numOrbits_eq_zero_iff ψ).mp (by omega)).false d₀
      have hC : numComponents e' σ' + 1 = numComponents e σ :=
        numComponents_splicePair_isolated he hd₀ (Or.inr hswap)
      have hcond2 : (σ d₀ = d₀ ∨ σ (e d₀) = e d₀) ∨ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀) :=
        Or.inr hswap
      rw [if_neg hfix01, if_pos hcond2] at hV hF
      omega
    · by_cases hleaf : σ d₀ = d₀ ∨ σ (e d₀) = e d₀
      · have hsc_phi : φ.SameCycle d₀ (e d₀) := by
          rcases hleaf with h0 | h1
          · exact SameCycle.symm ⟨1, by simp [φ, he d₀, h0]⟩
          · exact ⟨1, by simp [φ, h1]⟩
        have hψ_num : numOrbits ψ = numOrbits φ + 1 :=
          (split_cycle_of_sameCycle φ hd₀ hsc_phi).2.2.2
        have hC : numComponents e' σ' ≤ numComponents e σ :=
          numComponents_splicePair_le_of_leaf he hd₀ hleaf
        have hcond2 : (σ d₀ = d₀ ∨ σ (e d₀) = e d₀) ∨ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀) :=
          Or.inl hleaf
        rw [if_neg hfix01, if_pos hcond2] at hV hF
        omega
      · have h0 : σ d₀ ≠ d₀ := fun h => hleaf (Or.inl h)
        have h1 : σ (e d₀) ≠ e d₀ := fun h => hleaf (Or.inr h)
        have hcond2 : ¬ ((σ d₀ = d₀ ∨ σ (e d₀) = e d₀) ∨ (σ d₀ = e d₀ ∧ σ (e d₀) = d₀)) := by
          tauto
        rw [if_neg hfix01, if_neg hcond2] at hV hF
        by_cases hsc_phi : φ.SameCycle d₀ (e d₀)
        · have hψ_num : numOrbits ψ = numOrbits φ + 1 :=
            (split_cycle_of_sameCycle φ hd₀ hsc_phi).2.2.2
          have hC : numComponents e' σ' ≤ numComponents e σ + 1 :=
            numComponents_splicePair_le_succ he hd₀
          omega
        · have hψ_num : numOrbits ψ + 1 = numOrbits φ :=
            (merge_cycle_of_not_sameCycle φ hd₀ hsc_phi).2.2.2
          have hC : numComponents e' σ' ≤ numComponents e σ :=
            numComponents_splicePair_le_of_not_sameCycle_face he hd₀ h0 h1 hswap hsc_phi
          omega

/-- Universal nonnegativity of the Euler genus `4g ≥ 0` for every fixed-point-free involution `e`. -/
theorem genus4_nonneg :
    ∀ (n : ℕ) {D : Type*} [Fintype D] [DecidableEq D] {e : Perm D}
      (_he : Function.Involutive e) (_hfree : ∀ d : D, d ≠ e d) (σ : Perm D),
      Fintype.card D = n → 0 ≤ genus4 e σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D _ _ e he hfree σ hcard
    by_cases hemp : IsEmpty D
    · have hc0 : Fintype.card D = 0 := Fintype.card_eq_zero
      have hV0 : numOrbits σ = 0 := (numOrbits_eq_zero_iff σ).mpr hemp
      have hF0 : numOrbits (σ * e) = 0 := (numOrbits_eq_zero_iff (σ * e)).mpr hemp
      have hC0 : numComponents e σ = 0 := by
        have : (univ : Finset D) = ∅ := univ_eq_empty_iff.mpr hemp
        simp [numComponents, compsFinset, this]
      unfold genus4; rw [hc0, hV0, hF0, hC0]; norm_num
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨d₀⟩ := hemp
      have hd₀ : d₀ ≠ e d₀ := hfree d₀
      let e' := restrictInvolutionPair e he d₀
      let σ' := splicePair σ hd₀
      have he' : Function.Involutive e' := fun x => Subtype.ext (he x.1)
      have hfree' : ∀ x : {z : D // z ≠ d₀ ∧ z ≠ e d₀}, x ≠ e' x :=
        fun x hEq => hfree x.1 (congrArg Subtype.val hEq)
      have hcard' : Fintype.card {z : D // z ≠ d₀ ∧ z ≠ e d₀} + 2 = n := by
        have hsub : univ.filter (fun x : D => x ≠ d₀ ∧ x ≠ e d₀) = (univ.erase d₀).erase (e d₀) := by
          ext x; simp [mem_erase, and_comm]
        have hd1_mem : e d₀ ∈ univ.erase d₀ := mem_erase.mpr ⟨hd₀.symm, mem_univ _⟩
        rw [Fintype.card_subtype, hsub]
        have h1 := card_erase_add_one hd1_mem
        have h2 := card_erase_add_one (mem_univ d₀)
        rw [card_univ, hcard] at h2; omega
      have h0le := ih (Fintype.card {z : D // z ≠ d₀ ∧ z ≠ e d₀}) (by omega)
        he' hfree' σ' rfl
      exact le_trans h0le (genus4_splicePair_le he σ hd₀)

/-- Deleting any edge `{d₀, e d₀}` from a genus-0 dart map preserves `genus4 = 0`. -/
theorem genus4_splicePair_eq_zero {D : Type*} [Fintype D] [DecidableEq D]
    {e : Perm D} (he : Function.Involutive e) (hfree : ∀ d : D, d ≠ e d)
    (σ : Perm D) {d₀ : D} (hg0 : genus4 e σ = 0) :
    genus4 (restrictInvolutionPair e he d₀) (splicePair σ (hfree d₀)) = 0 := by
  have hd₀ := hfree d₀
  let e' := restrictInvolutionPair e he d₀
  let σ' := splicePair σ hd₀
  have he' : Function.Involutive e' := fun x => Subtype.ext (he x.1)
  have hfree' : ∀ x : {z : D // z ≠ d₀ ∧ z ≠ e d₀}, x ≠ e' x :=
    fun x hEq => hfree x.1 (congrArg Subtype.val hEq)
  have hle : genus4 e' σ' ≤ 0 := hg0 ▸ genus4_splicePair_le he σ hd₀
  have hge : 0 ≤ genus4 e' σ' := genus4_nonneg _ he' hfree' σ' rfl
  exact le_antisymm hle hge

/-- Dual contraction theorem: splicing `{d₀, e d₀}` out of the face permutation `φ = σ * e`
yields a new vertex permutation `σ_contract := splicePair (σ * Equiv.swap d₀ (e d₀))`
which ALSO has `genus4 = 0`! -/
theorem genus4_contractPair_eq_zero {D : Type*} [Fintype D] [DecidableEq D]
    {e : Perm D} (he : Function.Involutive e) (hfree : ∀ d : D, d ≠ e d)
    (σ : Perm D) {d₀ : D} (hg0 : genus4 e σ = 0) :
    genus4 (restrictInvolutionPair e he d₀)
      (splicePair (σ * Equiv.swap d₀ (e d₀)) (hfree d₀)) = 0 := by
  have hd₀ := hfree d₀
  let e' := restrictInvolutionPair e he d₀
  let φ := σ * e
  have hdual_g0 : genus4 e φ = 0 := by rw [genus4_dual he σ]; exact hg0
  have hdel_phi : genus4 e' (splicePair φ hd₀) = 0 :=
    genus4_splicePair_eq_zero he hfree φ hdual_g0
  have he' : Function.Involutive e' := fun x => Subtype.ext (he x.1)
  have hdual' : genus4 e' (splicePair φ hd₀ * e') = 0 := by
    rw [genus4_dual he' (splicePair φ hd₀)]; exact hdel_phi
  have hface := face_perm_splicePair e φ he d₀ hd₀
  have hφe : φ * e = σ := by dsimp [φ]; rw [mul_assoc, mul_involutive_self he, mul_one]
  rw [hφe] at hface
  rwa [hface] at hdual'

end

end TLMC.P00000000163
