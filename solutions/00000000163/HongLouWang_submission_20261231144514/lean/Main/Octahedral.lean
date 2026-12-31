import Main.FacialTriang

namespace TLMC.P00000000163

open SimpleGraph Equiv Equiv.Perm Finset

noncomputable section

/-! ### Part 1: The 6-vertex octahedron `K_{2,2,2}` as a connected genus-0 planar map -/

def octGraph : SimpleGraph (Fin 3 × Bool) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance instDecidableRelOctGraph : DecidableRel octGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1))

def octNextNeighbor (g : Fin 3) (b : Bool) (ng : Fin 3) (nb : Bool) : Fin 3 × Bool :=
  if !b then
    if ng = g + 1 ∧ !nb then (g + 2, false)
    else if ng = g + 2 ∧ !nb then (g + 1, true)
    else if ng = g + 1 ∧ nb then (g + 2, true)
    else (g + 1, false)
  else
    if ng = g + 1 ∧ !nb then (g + 2, true)
    else if ng = g + 2 ∧ nb then (g + 1, true)
    else if ng = g + 1 ∧ nb then (g + 2, false)
    else (g + 1, false)

private lemma octNextNeighbor_adj :
    ∀ u v : Fin 3 × Bool, octGraph.Adj u v →
      octGraph.Adj u (octNextNeighbor u.1 u.2 v.1 v.2) := by
  decide

def octStep (d : octGraph.Dart) : octGraph.Dart :=
  ⟨(d.toProd.1, octNextNeighbor d.toProd.1.1 d.toProd.1.2 d.toProd.2.1 d.toProd.2.2),
   octNextNeighbor_adj d.toProd.1 d.toProd.2 d.adj⟩

private lemma octStep_pow4 :
    ∀ d : octGraph.Dart, octStep (octStep (octStep (octStep d))) = d := by
  decide

def octSigma : Perm octGraph.Dart where
  toFun := octStep
  invFun d := octStep (octStep (octStep d))
  left_inv := octStep_pow4
  right_inv := octStep_pow4

private lemma oct_hcyc :
    ∀ d₁ d₂ : octGraph.Dart, octSigma.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1 := by
  have hper4 : ∀ d : octGraph.Dart, (octSigma ^ 4) d = d := by
    intro d
    change octStep (octStep (octStep (octStep d))) = d
    exact octStep_pow4 d
  have hcyc_dec : ∀ d₁ d₂ : octGraph.Dart,
      (d₂ = d₁ ∨ d₂ = octSigma d₁ ∨ d₂ = octSigma (octSigma d₁) ∨
        d₂ = octSigma (octSigma (octSigma d₁))) ↔
      d₁.toProd.1 = d₂.toProd.1 := by
    decide
  intro d₁ d₂
  rw [← hcyc_dec d₁ d₂]
  constructor
  · intro h
    obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle octSigma h
    rw [pow_mod_of_period octSigma (hper4 d₁) k]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · left; simp [h0]
    · right; left; simp [h1]
    · right; right; left; rw [h2]; rfl
    · right; right; right; rw [h3]; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact SameCycle.rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private def octReachStep (S : Finset octGraph.Dart) : Finset octGraph.Dart :=
  S ∪ S.image octSigma ∪ S.image (dartSymm octGraph)

private lemma octReachStep_conn (d₀ : octGraph.Dart) {S : Finset octGraph.Dart}
    (hS : ∀ x ∈ S, DartConn (dartSymm octGraph) octSigma d₀ x) :
    ∀ x ∈ octReachStep S, DartConn (dartSymm octGraph) octSigma d₀ x := by
  intro x hx
  simp only [octReachStep, mem_union, mem_image] at hx
  rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact hS x hx
  · exact dartConn_trans (hS y hy) (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))
  · exact dartConn_trans (hS y hy) (Relation.ReflTransGen.single (Or.inl rfl))

private lemma oct_hcomp : numComponents (dartSymm octGraph) octSigma = 1 := by
  let d₀ : octGraph.Dart := ⟨((0, false), (1, false)), by decide⟩
  have hcover :
      octReachStep (octReachStep (octReachStep (octReachStep
        (octReachStep (octReachStep ({d₀} : Finset octGraph.Dart)))))) = univ := by
    decide
  refine numComponents_eq_one_of_forall_conn (dartSymm_involutive octGraph) d₀ ?_
  have h0 : ∀ x ∈ ({d₀} : Finset octGraph.Dart),
      DartConn (dartSymm octGraph) octSigma d₀ x := by
    intro x hx
    rw [mem_singleton.mp hx]
    exact dartConn_refl _ _ _
  have h6 := octReachStep_conn d₀ (octReachStep_conn d₀ (octReachStep_conn d₀
    (octReachStep_conn d₀ (octReachStep_conn d₀ (octReachStep_conn d₀ h0)))))
  rw [hcover] at h6
  exact fun x => h6 x (mem_univ x)

private lemma oct_hgenus : genus4 (dartSymm octGraph) octSigma = 0 := by
  have hnoniso : ∀ v : Fin 3 × Bool, ∃ w : Fin 3 × Bool, octGraph.Adj v w := by decide
  have hcardV : Fintype.card (Fin 3 × Bool) = 6 := by decide
  have hnumV : numOrbits octSigma = 6 := by
    rw [numOrbits_eq_card_of_no_isolated oct_hcyc hnoniso, hcardV]
  let φ := octSigma * dartSymm octGraph
  have hphi_per3 : ∀ d : octGraph.Dart, (φ ^ 3) d = d := by
    intro d
    change φ (φ (φ d)) = d
    revert d; decide
  have hphi_ne : ∀ d : octGraph.Dart, φ d ≠ d ∧ φ (φ d) ≠ d ∧ φ d ≠ φ (φ d) := by
    change ∀ d : octGraph.Dart,
      (octSigma * dartSymm octGraph) d ≠ d ∧
      (octSigma * dartSymm octGraph) ((octSigma * dartSymm octGraph) d) ≠ d ∧
      (octSigma * dartSymm octGraph) d ≠
        (octSigma * dartSymm octGraph) ((octSigma * dartSymm octGraph) d)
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
  have hcardD : Fintype.card octGraph.Dart = 24 := by decide
  have hnumF : numOrbits φ = 8 := by
    have hsum := sum_card_orbitsFinset φ
    have hsum3 : ∑ O ∈ orbitsFinset φ, O.card = 3 * numOrbits φ := by
      calc ∑ O ∈ orbitsFinset φ, O.card
          = ∑ _O ∈ orbitsFinset φ, 3 := sum_congr rfl horb3
        _ = 3 * numOrbits φ := by simp [numOrbits, mul_comm]
    rw [hsum3, hcardD] at hsum
    omega
  unfold genus4
  change (Fintype.card octGraph.Dart : ℤ) +
    4 * (numComponents (dartSymm octGraph) octSigma : ℤ) -
    2 * (numOrbits octSigma : ℤ) - 2 * (numOrbits φ : ℤ) = 0
  rw [hcardD, oct_hcomp, hnumV, hnumF]
  norm_num

def octPlanarMap : ConnPlanarMap (Fin 3 × Bool) where
  G := octGraph
  decAdj := inferInstance
  σ := octSigma
  hcyc := oct_hcyc
  hcomp := oct_hcomp
  hgenus := oct_hgenus

/-! ### Part 2: Growing 6 chains inside the 6 non-monochromatic faces of `octPlanarMap` -/

def chainGrp (i : Fin 6) : Fin 3 :=
  match i with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 | 5 => 2

def chainSgn (i : Fin 6) : Bool :=
  match i with
  | 0 | 2 | 4 => false
  | 1 | 3 | 5 => true

def mkChainIdx (g : Fin 3) (s : Bool) : Fin 6 :=
  match g, s with
  | 0, false => 0
  | 0, true => 1
  | 1, false => 2
  | 1, true => 3
  | 2, false => 4
  | 2, true => 5

lemma chainGrp_mkChainIdx : ∀ (g : Fin 3) (s : Bool), chainGrp (mkChainIdx g s) = g := by
  decide

lemma chainSgn_mkChainIdx : ∀ (g : Fin 3) (s : Bool), chainSgn (mkChainIdx g s) = s := by
  decide

lemma mkChainIdx_inj : ∀ (g₁ g₂ : Fin 3) (s₁ s₂ : Bool),
    mkChainIdx g₁ s₁ = mkChainIdx g₂ s₂ → g₁ = g₂ ∧ s₁ = s₂ := by
  decide

def octFaceA (tip : Bool) (i : Fin 6) : Fin 3 × Bool :=
  let g := chainGrp i
  if !(chainSgn i) then
    if !tip then (g + 1, false) else (g + 2, true)
  else
    if !tip then (g + 2, false) else (g + 1, true)

def octFaceB (tip : Bool) (i : Fin 6) : Fin 3 × Bool :=
  let g := chainGrp i
  if !(chainSgn i) then
    if !tip then (g + 2, true) else (g + 1, false)
  else
    if !tip then (g + 1, true) else (g + 2, false)

def octFaceC (tip : Bool) (i : Fin 6) : Fin 3 × Bool :=
  (chainGrp i, if !(chainSgn i) then tip else !tip)

lemma octFace_isFacial (tip : Bool) (i : Fin 6) :
    IsFacialTriangle octPlanarMap (octFaceA tip i) (octFaceB tip i) (octFaceC tip i) := by
  cases tip <;> fin_cases i <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma octFace_noncollide :
    ∀ (tip : Bool) (i j : Fin 6), i ≠ j →
      (octFaceA tip i, octFaceB tip i) ≠ (octFaceA tip j, octFaceB tip j) ∧
      (octFaceA tip i, octFaceB tip i) ≠ (octFaceB tip j, octFaceC tip j) ∧
      (octFaceA tip i, octFaceB tip i) ≠ (octFaceC tip j, octFaceA tip j) := by
  decide

lemma octFaceAB_iff :
    ∀ (tip : Bool) (i : Fin 6) (u : Fin 3 × Bool),
      (u = octFaceA tip i ∨ u = octFaceB tip i) ↔
        (if !(chainSgn i) then
           u = (chainGrp i + 1, false) ∨ u = (chainGrp i + 2, true)
         else
           u = (chainGrp i + 1, true) ∨ u = (chainGrp i + 2, false)) := by
  decide

def octStepGraph (c : ℕ) (hc : c ≤ 6) (m : ℕ) (tip : Bool) :
    SimpleGraph ((Fin 3 × Bool) ⊕ (Fin c × Fin m)) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => u.1 ≠ v.1
    | Sum.inl u, Sum.inr (i, r) =>
        let i6 : Fin 6 := ⟨i.1, Nat.lt_of_lt_of_le i.2 hc⟩
        u = octFaceA tip i6 ∨ u = octFaceB tip i6 ∨ (r.1 = 0 ∧ u = octFaceC tip i6)
    | Sum.inr (i, r), Sum.inl v =>
        let i6 : Fin 6 := ⟨i.1, Nat.lt_of_lt_of_le i.2 hc⟩
        v = octFaceA tip i6 ∨ v = octFaceB tip i6 ∨ (r.1 = 0 ∧ v = octFaceC tip i6)
    | Sum.inr (i₁, r₁), Sum.inr (i₂, r₂) =>
        i₁ = i₂ ∧ (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1)
  symm := ⟨fun x y => by
    rcases x with u | ⟨i₁, r₁⟩ <;> rcases y with v | ⟨i₂, r₂⟩
    · exact fun h => h.symm
    · exact id
    · exact id
    · exact fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x => by
    rcases x with u | ⟨i, r⟩
    · exact fun h => h rfl
    · dsimp; omega⟩

instance instDecidableRelOctStepGraph (c : ℕ) (hc : c ≤ 6) (m : ℕ) (tip : Bool) :
    DecidableRel (octStepGraph c hc m tip).Adj := by
  intro x y
  rcases x with u | ⟨i₁, r₁⟩ <;> rcases y with v | ⟨i₂, r₂⟩
  · exact inferInstanceAs (Decidable (u.1 ≠ v.1))
  · exact inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  · exact inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  · exact inferInstanceAs (Decidable (i₁ = i₂ ∧ (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1)))

theorem exists_octStepPlanarMap (m : ℕ) (tip : Bool) :
    ∀ (c : ℕ) (hc : c ≤ 6),
      ∃ M : ConnPlanarMap ((Fin 3 × Bool) ⊕ (Fin c × Fin m)),
        M.G = octStepGraph c hc m tip ∧
        ∀ j : Fin 6, c ≤ j.1 →
          IsFacialTriangle M
            (Sum.inl (octFaceA tip j))
            (Sum.inl (octFaceB tip j))
            (Sum.inl (octFaceC tip j)) := by
  intro c
  induction c with
  | zero =>
    intro hc
    let iso₀ : octStepGraph 0 hc m tip ≃g octPlanarMap.G :=
      { toFun := fun x => match x with | Sum.inl u => u | Sum.inr p => p.1.elim0
        invFun := Sum.inl
        left_inv := fun x => by
          rcases x with u | p
          · rfl
          · exact p.1.elim0
        right_inv := fun _ => rfl
        map_rel_iff' := fun {x y} => by
          rcases x with u | p
          · rcases y with v | q
            · exact Iff.rfl
            · exact q.1.elim0
          · exact p.1.elim0 }
    refine ⟨octPlanarMap.ofIso (octStepGraph 0 hc m tip) iso₀, rfl, ?_⟩
    intro j _
    exact IsFacialTriangle.ofIso iso₀
      (a := Sum.inl (octFaceA tip j))
      (b := Sum.inl (octFaceB tip j))
      (c := Sum.inl (octFaceC tip j))
      (octFace_isFacial tip j)
  | succ c ih =>
    intro hc1
    have hc : c ≤ 6 := Nat.le_of_succ_le hc1
    rcases ih hc with ⟨Mc, hGMc, hfaces⟩
    let i₀ : Fin 6 := ⟨c, hc1⟩
    have hface₀ : IsFacialTriangle Mc
        (Sum.inl (octFaceA tip i₀))
        (Sum.inl (octFaceB tip i₀))
        (Sum.inl (octFaceC tip i₀)) :=
      hfaces i₀ le_rfl
    obtain ⟨Mgrow, hGgrow, _, hpres⟩ := exists_growChain Mc hface₀ m
    let iso_c : octStepGraph (c + 1) hc1 m tip ≃g Mgrow.G :=
      { toFun := fun x =>
          match x with
          | Sum.inl u => Sum.inl (Sum.inl u)
          | Sum.inr (i, r) =>
              if h : i.1 < c then Sum.inl (Sum.inr (⟨i.1, h⟩, r)) else Sum.inr r
        invFun := fun y =>
          match y with
          | Sum.inl (Sum.inl u) => Sum.inl u
          | Sum.inl (Sum.inr (i, r)) => Sum.inr (i.castSucc, r)
          | Sum.inr r => Sum.inr (Fin.last c, r)
        left_inv := fun x => by
          rcases x with u | ⟨i, r⟩
          · rfl
          · dsimp only
            have hi_lt := i.2
            by_cases h : i.1 < c
            · simp only [h, ↓reduceDIte]; congr 1
            · simp only [h, ↓reduceDIte]; congr 1; ext <;> simp [Fin.last] <;> omega
        right_inv := fun y => by
          rcases y with (⟨u | ⟨i, r⟩⟩ | r)
          · rfl
          · dsimp only; simp [i.2]
          · dsimp only; simp [Fin.last]
        map_rel_iff' := fun {x y} => by
          rw [hGgrow]
          rcases x with u | ⟨i₁, r₁⟩ <;> rcases y with v | ⟨i₂, r₂⟩
          · change Mc.G.Adj (Sum.inl u) (Sum.inl v) ↔ u.1 ≠ v.1
            rw [hGMc]; rfl
          · have hi2_lt := i₂.2
            change (chainGraph Mc.G (Sum.inl (octFaceA tip i₀))
                (Sum.inl (octFaceB tip i₀)) (Sum.inl (octFaceC tip i₀)) m).Adj
                (Sum.inl (Sum.inl u))
                (if h : i₂.1 < c then Sum.inl (Sum.inr (⟨i₂.1, h⟩, r₂)) else Sum.inr r₂) ↔
              (octStepGraph (c + 1) hc1 m tip).Adj (Sum.inl u) (Sum.inr (i₂, r₂))
            by_cases h2 : i₂.1 < c
            · simp only [h2, ↓reduceDIte, chainGraph, hGMc, octStepGraph]
            · have hi2_eq : (⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hc1⟩ : Fin 6) = i₀ := by
                ext; dsimp [i₀]; omega
              simp only [h2, ↓reduceDIte, chainGraph, Sum.inl.injEq, octStepGraph, hi2_eq]
          · have hi1_lt := i₁.2
            change (chainGraph Mc.G (Sum.inl (octFaceA tip i₀))
                (Sum.inl (octFaceB tip i₀)) (Sum.inl (octFaceC tip i₀)) m).Adj
                (if h : i₁.1 < c then Sum.inl (Sum.inr (⟨i₁.1, h⟩, r₁)) else Sum.inr r₁)
                (Sum.inl (Sum.inl v)) ↔
              (octStepGraph (c + 1) hc1 m tip).Adj (Sum.inr (i₁, r₁)) (Sum.inl v)
            by_cases h1 : i₁.1 < c
            · simp only [h1, ↓reduceDIte, chainGraph, hGMc, octStepGraph]
            · have hi1_eq : (⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 hc1⟩ : Fin 6) = i₀ := by
                ext; dsimp [i₀]; omega
              simp only [h1, ↓reduceDIte, chainGraph, Sum.inl.injEq, octStepGraph, hi1_eq]
          · have hi1_lt := i₁.2
            have hi2_lt := i₂.2
            change (chainGraph Mc.G (Sum.inl (octFaceA tip i₀))
                (Sum.inl (octFaceB tip i₀)) (Sum.inl (octFaceC tip i₀)) m).Adj
                (if h : i₁.1 < c then Sum.inl (Sum.inr (⟨i₁.1, h⟩, r₁)) else Sum.inr r₁)
                (if h : i₂.1 < c then Sum.inl (Sum.inr (⟨i₂.1, h⟩, r₂)) else Sum.inr r₂) ↔
              (i₁ = i₂ ∧ (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1))
            by_cases h1 : i₁.1 < c <;> by_cases h2 : i₂.1 < c
            · simp only [h1, h2, ↓reduceDIte, chainGraph, hGMc, octStepGraph, Fin.ext_iff]
            · simp only [h1, h2, ↓reduceDIte, chainGraph, reduceCtorEq, and_false, or_self,
                false_iff, not_and]
              intro hEq; rw [hEq] at h1; exact False.elim (h2 h1)
            · simp only [h1, h2, ↓reduceDIte, chainGraph, reduceCtorEq, and_false, or_self,
                false_iff, not_and]
              intro hEq; rw [← hEq] at h2; exact False.elim (h1 h2)
            · have hi12 : i₁ = i₂ := by ext; omega
              simp only [h1, h2, ↓reduceDIte, chainGraph, hi12, true_and] }
    refine ⟨Mgrow.ofIso (octStepGraph (c + 1) hc1 m tip) iso_c, rfl, ?_⟩
    intro j hj
    have hne : j ≠ i₀ := by
      intro hEq
      have : j.1 = c := congrArg Fin.val hEq
      omega
    obtain ⟨hne1, hne2, hne3⟩ := octFace_noncollide tip j i₀ hne
    refine IsFacialTriangle.ofIso iso_c
      (a := Sum.inl (octFaceA tip j))
      (b := Sum.inl (octFaceB tip j))
      (c := Sum.inl (octFaceC tip j)) ?_
    exact hpres (Sum.inl (octFaceA tip j)) (Sum.inl (octFaceB tip j)) (Sum.inl (octFaceC tip j))
      (hfaces j (by omega))
      (fun h => hne1 (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)))
      (fun h => hne2 (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)))
      (fun h => hne3 (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)))

theorem isPlanar_octStepGraph6 (m : ℕ) (tip : Bool) :
    IsPlanar (octStepGraph 6 le_rfl m tip) := by
  obtain ⟨M, hG, _⟩ := exists_octStepPlanarMap m tip 6 le_rfl
  rw [← hG]
  exact M.isPlanar

/-! ### Part 3: Closed-form zig-zag sequence `zigSeq`, inverse `zigInv`, and sign bit `zigBit` -/

def zigOffset (n r : ℕ) : ℕ :=
  if r % 2 = 0 then r / 2 else n - (r + 1) / 2

def zigSeq (n k r : ℕ) : ℕ :=
  let off := zigOffset n r
  if k + off < n then k + off else k + off - n

def zigInv (n k x : ℕ) : ℕ :=
  let d := if k ≤ x then x - k else x + n - k
  if d = 0 then 0 else if 2 * d < n then 2 * d else 2 * (n - d) - 1

lemma zigSeq_zero {n k : ℕ} (hk : k < n) : zigSeq n k 0 = k := by
  unfold zigSeq zigOffset; dsimp; split_ifs <;> omega

lemma zigInv_lt {n k x : ℕ} (hk : k < n) (hx : x < n) : zigInv n k x < n := by
  unfold zigInv; dsimp; split_ifs <;> omega

lemma zigInv_pos_of_ne {n k x : ℕ} (hk : k < n) (hx : x < n) (hne : x ≠ k) :
    1 ≤ zigInv n k x := by
  unfold zigInv; dsimp; split_ifs <;> omega

lemma zigSeq_lt {n k r : ℕ} (hk : k < n) (hr : r < n) : zigSeq n k r < n := by
  unfold zigSeq zigOffset; dsimp; split_ifs <;> omega

lemma zigSeq_zigInv {n k x : ℕ} (hk : k < n) (hx : x < n) :
    zigSeq n k (zigInv n k x) = x := by
  unfold zigSeq zigOffset zigInv; dsimp; split_ifs <;> omega

lemma zigInv_zigSeq {n k r : ℕ} (hk : k < n) (hr : r < n) :
    zigInv n k (zigSeq n k r) = r := by
  unfold zigInv zigSeq zigOffset; dsimp; split_ifs <;> omega

def zigBitProp (n k x : ℕ) : Prop :=
  if k = x then
    n % 2 = 0 ∧ (k < (n - 1) / 2 ∨ k = n - 1)
  else
    (if k ≤ x then k else x) < (n - 1) / 2 ∧
    (n - 1) / 2 ≤ (if k ≤ x then x else k) ∧
    (if k ≤ x then x else k) - (if k ≤ x then k else x) ≤ (n - 1) / 2

instance instDecidableZigBitProp (n k x : ℕ) : Decidable (zigBitProp n k x) := by
  unfold zigBitProp; infer_instance

def zigBit (n k x : ℕ) : Bool := decide (zigBitProp n k x)

lemma zigBit_symm_of_ne {n k x : ℕ} (_hne : k ≠ x) : zigBit n k x = zigBit n x k := by
  simp only [zigBit, decide_eq_decide]
  unfold zigBitProp
  split_ifs <;> omega

private lemma zigSeq_step {n k r : ℕ} (hk : k < n) (hr : r + 1 < n) :
    let u := zigSeq n k r
    let v := zigSeq n k (r + 1)
    if r % 2 = 0 then
      (u = if k + r / 2 < n then k + r / 2 else k + r / 2 - n) ∧
      (v = if k + n - (r / 2 + 1) < n then k + n - (r / 2 + 1) else k - (r / 2 + 1))
    else
      (u = if k + n - (r + 1) / 2 < n then k + n - (r + 1) / 2 else k - (r + 1) / 2) ∧
      (v = if k + (r + 1) / 2 < n then k + (r + 1) / 2 else k + (r + 1) / 2 - n) := by
  dsimp only
  unfold zigSeq zigOffset; dsimp
  split_ifs <;> omega

lemma zigSeq_witness1 {n x y : ℕ} (hxy : x < y) (hyn : y < n) :
    let k₁ := (x + y + 1) / 2
    let r₁ := y - x - 1
    k₁ < n ∧ r₁ + 1 < n ∧
    ((zigSeq n k₁ r₁ = x ∧ zigSeq n k₁ (r₁ + 1) = y) ∨
     (zigSeq n k₁ r₁ = y ∧ zigSeq n k₁ (r₁ + 1) = x)) := by
  dsimp only
  unfold zigSeq zigOffset; dsimp
  split_ifs <;> omega

lemma zigSeq_witness2 {n x y : ℕ} (hxy : x < y) (hyn : y < n) :
    ∃ k₂ r₂ : ℕ,
      k₂ = (if (x + y + n + 1) / 2 < n then (x + y + n + 1) / 2 else (x + y + n + 1) / 2 - n) ∧
      r₂ = n - (y - x) - 1 ∧
      k₂ < n ∧ r₂ + 1 < n ∧
      ((zigSeq n k₂ r₂ = x ∧ zigSeq n k₂ (r₂ + 1) = y) ∨
       (zigSeq n k₂ r₂ = y ∧ zigSeq n k₂ (r₂ + 1) = x)) := by
  let k₂ := if (x + y + n + 1) / 2 < n then (x + y + n + 1) / 2 else (x + y + n + 1) / 2 - n
  let r₂ := n - (y - x) - 1
  have hk2_def : ((x + y + n + 1) / 2 < n ∧ k₂ = (x + y + n + 1) / 2) ∨
      (n ≤ (x + y + n + 1) / 2 ∧ k₂ = (x + y + n + 1) / 2 - n) := by
    dsimp [k₂]; split_ifs <;> omega
  have hr2_def : r₂ = n - (y - x) - 1 := rfl
  have hk2_lt : k₂ < n := by omega
  have hr2_lt : r₂ + 1 < n := by omega
  refine ⟨k₂, r₂, rfl, rfl, hk2_lt, hr2_lt, ?_⟩
  have hst := zigSeq_step hk2_lt hr2_lt
  dsimp only at hst
  split_ifs at hst <;> omega

private lemma bne_decide_ne_iff (P Q R S : Prop)
    [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
    (decide P != decide Q) ≠ (decide R != decide S) ↔ ((P ↔ Q) ↔ ¬ (R ↔ S)) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
    simp [hP, hQ, hR, hS]

lemma zigBit_witnesses_opp {n x y : ℕ} (hxy : x < y) (hyn : y < n) :
    let k₁ := (x + y + 1) / 2
    let k₂ := if (x + y + n + 1) / 2 < n then (x + y + n + 1) / 2 else (x + y + n + 1) / 2 - n
    (zigBit n k₁ x != zigBit n k₁ y) ≠ (zigBit n k₂ x != zigBit n k₂ y) := by
  intro k₁ k₂
  have hk1_bounds : x < k₁ ∧ k₁ ≤ y := by dsimp [k₁]; omega
  have hk2_def : ((x + y + n + 1) / 2 < n ∧ k₂ = (x + y + n + 1) / 2) ∨
      (n ≤ (x + y + n + 1) / 2 ∧ k₂ = (x + y + n + 1) / 2 - n) := by
    dsimp [k₂]; split_ifs <;> omega
  dsimp only [zigBit]
  rw [bne_decide_ne_iff]
  have hP : zigBitProp n k₁ x ↔ (x < (n - 1) / 2 ∧ (n - 1) / 2 ≤ k₁ ∧ k₁ - x ≤ (n - 1) / 2) := by
    unfold zigBitProp; split_ifs <;> omega
  have hQ : zigBitProp n k₁ y ↔
      (if k₁ = y then n % 2 = 0 ∧ (k₁ < (n - 1) / 2 ∨ k₁ = n - 1)
       else k₁ < (n - 1) / 2 ∧ (n - 1) / 2 ≤ y ∧ y - k₁ ≤ (n - 1) / 2) := by
    unfold zigBitProp; split_ifs <;> omega
  rw [hP, hQ]
  rcases hk2_def with ⟨h1, hk2⟩ | ⟨h1, hk2⟩
  · have h2 : y < k₂ := by omega
    have hR : zigBitProp n k₂ x ↔ (x < (n - 1) / 2 ∧ (n - 1) / 2 ≤ k₂ ∧ k₂ - x ≤ (n - 1) / 2) := by
      unfold zigBitProp; split_ifs <;> omega
    have hS : zigBitProp n k₂ y ↔ (y < (n - 1) / 2 ∧ (n - 1) / 2 ≤ k₂ ∧ k₂ - y ≤ (n - 1) / 2) := by
      unfold zigBitProp; split_ifs <;> omega
    rw [hR, hS]; split_ifs <;> omega
  · have h2 : k₂ ≤ x := by omega
    have hR : zigBitProp n k₂ x ↔
        (if k₂ = x then n % 2 = 0 ∧ (k₂ < (n - 1) / 2 ∨ k₂ = n - 1)
         else k₂ < (n - 1) / 2 ∧ (n - 1) / 2 ≤ x ∧ x - k₂ ≤ (n - 1) / 2) := by
      unfold zigBitProp; split_ifs <;> omega
    have hS : zigBitProp n k₂ y ↔ (k₂ < (n - 1) / 2 ∧ (n - 1) / 2 ≤ y ∧ y - k₂ ≤ (n - 1) / 2) := by
      unfold zigBitProp; split_ifs <;> omega
    rw [hR, hS]; split_ifs <;> omega

/-! ### Part 4: Decomposition of `K_{6n+1}` (`1 ≤ n`) into `n + 1` planar subgraphs -/

abbrev Vert6n1 (n : ℕ) := Option (Fin 3 × Fin n × Bool)

def layerEmb (n : ℕ) (hn : 1 ≤ n) (k : Fin n) :
    Vert6n1 n ↪ (Fin 3 × Bool) ⊕ (Fin 6 × Fin n) where
  toFun v :=
    match v with
    | none => Sum.inr (0, ⟨n - 1, by omega⟩)
    | some (g, x, b) =>
        if h : x = k then
          Sum.inl (g, b)
        else
          let s := (b != zigBit n k.1 x.1)
          let r := zigInv n k.1 x.1
          Sum.inr (mkChainIdx g s,
            ⟨r - 1, by have := zigInv_lt k.2 x.2; omega⟩)
  inj' := by
    intro v₁ v₂ hEq
    rcases v₁ with (_ | ⟨g₁, x₁, b₁⟩) <;> rcases v₂ with (_ | ⟨g₂, x₂, b₂⟩)
    · rfl
    · dsimp only at hEq
      by_cases h2 : x₂ = k
      · simp only [h2, ↓reduceDIte] at hEq
        exact False.elim (Sum.inr_ne_inl hEq)
      · simp only [h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
        have hlt := zigInv_lt k.2 x₂.2
        have hpos := zigInv_pos_of_ne k.2 x₂.2 (fun h => h2 (Fin.ext h))
        omega
    · dsimp only at hEq
      by_cases h1 : x₁ = k
      · simp only [h1, ↓reduceDIte] at hEq
        exact False.elim (Sum.inl_ne_inr hEq)
      · simp only [h1, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
        have hlt := zigInv_lt k.2 x₁.2
        have hpos := zigInv_pos_of_ne k.2 x₁.2 (fun h => h1 (Fin.ext h))
        omega
    · dsimp only at hEq
      by_cases h1 : x₁ = k <;> by_cases h2 : x₂ = k
      · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        rw [h1, h2]
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exact False.elim (Sum.inl_ne_inr hEq)
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exact False.elim (Sum.inr_ne_inl hEq)
      · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
        rcases hEq with ⟨hidx, hr⟩
        obtain ⟨hg, hs⟩ := mkChainIdx_inj _ _ _ _ (Fin.ext hidx)
        subst hg
        have hpos1 := zigInv_pos_of_ne k.2 x₁.2 (fun h => h1 (Fin.ext h))
        have hpos2 := zigInv_pos_of_ne k.2 x₂.2 (fun h => h2 (Fin.ext h))
        have hinv_eq : zigInv n k.1 x₁.1 = zigInv n k.1 x₂.1 := by omega
        have hx_eq : x₁ = x₂ := by
          ext
          rw [← zigSeq_zigInv k.2 x₁.2, ← zigSeq_zigInv k.2 x₂.2, hinv_eq]
        subst hx_eq
        have hb_eq : b₁ = b₂ := by
          cases b₁ <;> cases b₂ <;> cases zigBit n k.1 x₁.1 <;> simp at hs ⊢
        subst hb_eq
        rfl

def layerGraph (n : ℕ) (hn : 1 ≤ n) (k : Fin n) : SimpleGraph (Vert6n1 n) where
  Adj x y :=
    x.isSome = true ∧ y.isSome = true ∧
    (octStepGraph 6 le_rfl n (zigBit n k.1 k.1)).Adj (layerEmb n hn k x) (layerEmb n hn k y)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h3⟩ => (octStepGraph 6 le_rfl n _).loopless.irrefl _ h3⟩

lemma layerEmb_at_base (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (g : Fin 3) (b : Bool) :
    layerEmb n hn k (some (g, k, b)) = Sum.inl (g, b) := by
  change (if h : k = k then Sum.inl (g, b) else _) = Sum.inl (g, b)
  simp

lemma layerEmb_at_chain (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (g : Fin 3)
    {x : Fin n} (hx : x ≠ k) (b : Bool) :
    layerEmb n hn k (some (g, x, b)) =
      Sum.inr (mkChainIdx g (b != zigBit n k.1 x.1),
        ⟨zigInv n k.1 x.1 - 1, by have := zigInv_lt k.2 x.2; omega⟩) := by
  change (if h : x = k then Sum.inl (g, b) else _) = _
  simp [hx]

lemma isPlanar_layerGraph (n : ℕ) (hn : 1 ≤ n) (k : Fin n) :
    IsPlanar (layerGraph n hn k) :=
  ((isPlanar_octStepGraph6 n (zigBit n k.1 k.1)).comap (layerEmb n hn k)).mono
    (fun _ _ h => h.2.2)

lemma layerGraph_adj_base {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {g₁ g₂ : Fin 3} (hg : g₁ ≠ g₂) (b₁ b₂ : Bool) :
    (layerGraph n hn k).Adj (some (g₁, k, b₁)) (some (g₂, k, b₂)) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [layerEmb, octStepGraph, hg]

lemma layerGraph_adj_fan {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (g : Fin 3) {x : Fin n} (hx : x ≠ k) (bx : Bool) :
    let s := (bx != zigBit n k.1 x.1)
    if !s then
      (layerGraph n hn k).Adj (some (g, x, bx)) (some (g + 1, k, false)) ∧
      (layerGraph n hn k).Adj (some (g, x, bx)) (some (g + 2, k, true))
    else
      (layerGraph n hn k).Adj (some (g, x, bx)) (some (g + 1, k, true)) ∧
      (layerGraph n hn k).Adj (some (g, x, bx)) (some (g + 2, k, false)) := by
  intro s
  have h1 : layerEmb n hn k (some (g, x, bx)) =
      Sum.inr (mkChainIdx g s,
        ⟨zigInv n k.1 x.1 - 1, by have := zigInv_lt k.2 x.2; omega⟩) :=
    layerEmb_at_chain n hn k g hx bx
  cases hs : s
  · rw [hs] at h1
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩⟩
    · change (octStepGraph 6 le_rfl n (zigBit n k.1 k.1)).Adj
        (layerEmb n hn k (some (g, x, bx))) (layerEmb n hn k (some (g + 1, k, false)))
      rw [h1, layerEmb_at_base]; dsimp only [octStepGraph]
      have hab := (octFaceAB_iff (zigBit n k.1 k.1) (mkChainIdx g false) (g + 1, false)).mpr
      rw [chainSgn_mkChainIdx, chainGrp_mkChainIdx] at hab
      rcases hab (Or.inl rfl) with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
    · change (octStepGraph 6 le_rfl n (zigBit n k.1 k.1)).Adj
        (layerEmb n hn k (some (g, x, bx))) (layerEmb n hn k (some (g + 2, k, true)))
      rw [h1, layerEmb_at_base]; dsimp only [octStepGraph]
      have hab := (octFaceAB_iff (zigBit n k.1 k.1) (mkChainIdx g false) (g + 2, true)).mpr
      rw [chainSgn_mkChainIdx, chainGrp_mkChainIdx] at hab
      rcases hab (Or.inr rfl) with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
  · rw [hs] at h1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩⟩
    · change (octStepGraph 6 le_rfl n (zigBit n k.1 k.1)).Adj
        (layerEmb n hn k (some (g, x, bx))) (layerEmb n hn k (some (g + 1, k, true)))
      rw [h1, layerEmb_at_base]; dsimp only [octStepGraph]
      have hab := (octFaceAB_iff (zigBit n k.1 k.1) (mkChainIdx g true) (g + 1, true)).mpr
      rw [chainSgn_mkChainIdx, chainGrp_mkChainIdx] at hab
      rcases hab (Or.inl rfl) with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
    · change (octStepGraph 6 le_rfl n (zigBit n k.1 k.1)).Adj
        (layerEmb n hn k (some (g, x, bx))) (layerEmb n hn k (some (g + 2, k, false)))
      rw [h1, layerEmb_at_base]; dsimp only [octStepGraph]
      have hab := (octFaceAB_iff (zigBit n k.1 k.1) (mkChainIdx g true) (g + 2, false)).mpr
      rw [chainSgn_mkChainIdx, chainGrp_mkChainIdx] at hab
      rcases hab (Or.inr rfl) with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)

lemma layerGraph_adj_chain {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (g : Fin 3) (s : Bool) {r : ℕ} (hr : r + 1 < n) :
    let x : Fin n := ⟨zigSeq n k.1 r, zigSeq_lt k.2 (by omega)⟩
    let y : Fin n := ⟨zigSeq n k.1 (r + 1), zigSeq_lt k.2 hr⟩
    let bx : Bool := if s then !(zigBit n k.1 x.1) else zigBit n k.1 x.1
    let by_ : Bool := if s then !(zigBit n k.1 y.1) else zigBit n k.1 y.1
    (layerGraph n hn k).Adj (some (g, x, bx)) (some (g, y, by_)) := by
  intro x y bx by_
  have hsx : (bx != zigBit n k.1 x.1) = s := by
    dsimp [bx]; cases s <;> cases zigBit n k.1 x.1 <;> rfl
  have hsy : (by_ != zigBit n k.1 y.1) = s := by
    dsimp [by_]; cases s <;> cases zigBit n k.1 y.1 <;> rfl
  have hinv_y : zigInv n k.1 y.1 = r + 1 := zigInv_zigSeq k.2 hr
  have hy_ne : y ≠ k := by
    intro hEq
    have h0 : zigInv n k.1 k.1 = 0 := by
      have := zigInv_zigSeq k.2 (by omega : 0 < n)
      rwa [zigSeq_zero k.2] at this
    have : zigInv n k.1 y.1 = 0 := by rw [hEq, h0]
    omega
  have hemb_y : layerEmb n hn k (some (g, y, by_)) =
      Sum.inr (mkChainIdx g s, ⟨r, by omega⟩) := by
    rw [layerEmb_at_chain n hn k g hy_ne by_]
    congr 1
    refine Prod.ext (by rw [hsy]) ?_
    ext; simp [hinv_y]
  refine ⟨rfl, rfl, ?_⟩
  change (octStepGraph 6 le_rfl n (zigBit n k.1 k.1)).Adj
    (layerEmb n hn k (some (g, x, bx))) (layerEmb n hn k (some (g, y, by_)))
  rw [hemb_y]
  by_cases hr0 : r = 0
  · subst hr0
    have hx_eq : x = k := by ext; exact zigSeq_zero k.2
    have hbx_eq : bx = (if !s then zigBit n k.1 k.1 else !(zigBit n k.1 k.1)) := by
      dsimp [bx]; rw [hx_eq]; cases s <;> rfl
    have hemb_x : layerEmb n hn k (some (g, x, bx)) =
        Sum.inl (octFaceC (zigBit n k.1 k.1) (mkChainIdx g s)) := by
      rw [hx_eq, layerEmb_at_base, hbx_eq]
      simp [octFaceC, chainGrp_mkChainIdx, chainSgn_mkChainIdx]
    rw [hemb_x]
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · have hinv_x : zigInv n k.1 x.1 = r := zigInv_zigSeq k.2 (by omega)
    have hx_ne : x ≠ k := by
      intro hEq
      have h0 : zigInv n k.1 k.1 = 0 := by
        have := zigInv_zigSeq k.2 (by omega : 0 < n)
        rwa [zigSeq_zero k.2] at this
      have : zigInv n k.1 x.1 = 0 := by rw [hEq, h0]
      omega
    have hemb_x : layerEmb n hn k (some (g, x, bx)) =
        Sum.inr (mkChainIdx g s, ⟨r - 1, by omega⟩) := by
      rw [layerEmb_at_chain n hn k g hx_ne bx]
      congr 1
      refine Prod.ext (by rw [hsx]) ?_
      ext; simp [hinv_x]
    rw [hemb_x]
    exact ⟨rfl, Or.inl (by dsimp; omega)⟩

def windmillEmb (n : ℕ) : Vert6n1 n ↪ Option (Fin (3 * n) × Bool) where
  toFun v :=
    match v with
    | none => none
    | some (g, x, b) =>
        some (⟨g.1 * n + x.1, by have := g.2; have := x.2; nlinarith⟩, b)
  inj' := by
    intro v₁ v₂ hEq
    rcases v₁ with (_ | ⟨g₁, x₁, b₁⟩) <;> rcases v₂ with (_ | ⟨g₂, x₂, b₂⟩)
    · rfl
    · exact False.elim (Option.some_ne_none _ hEq.symm)
    · exact False.elim (Option.some_ne_none _ hEq)
    · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
      rcases hEq with ⟨hval, rfl⟩
      have hg1 := g₁.2; have hg2 := g₂.2; have hx1 := x₁.2; have hx2 := x₂.2
      have hgeq : g₁.1 = g₂.1 := by nlinarith
      have hxeq : x₁.1 = x₂.1 := by nlinarith
      congr 1; exact Prod.ext (Fin.ext hgeq) (Prod.ext (Fin.ext hxeq) rfl)

def windmillLayer (n : ℕ) : SimpleGraph (Vert6n1 n) :=
  (windmillGraph (3 * n)).comap (windmillEmb n)

lemma isPlanar_windmillLayer (n : ℕ) : IsPlanar (windmillLayer n) :=
  (isPlanar_windmillGraph (3 * n)).comap (windmillEmb n)

private lemma bool_recover_left (ba u : Bool) :
    ba = (if (ba != u) then !u else u) := by
  cases ba <;> cases u <;> rfl

private lemma bool_recover_right {ba bb u v : Bool} (h : (u != v) = (ba != bb)) :
    bb = (if (ba != u) then !v else v) := by
  cases ba <;> cases bb <;> cases u <;> cases v <;> simp at h ⊢

private lemma bool_or_of_ne {u v : Bool} (w : Bool) (h : u ≠ v) :
    u = w ∨ v = w := by
  cases u <;> cases v <;> cases w <;> simp at h ⊢

private lemma bool_bne_flip {bx by_ u : Bool} (h : ¬ (bx != u) = by_) :
    (by_ != u) = !bx := by
  cases bx <;> cases by_ <;> cases u <;> simp at h ⊢

/-- Complete planar decomposition of `completeGraph (Vert6n1 n)` into `n + 1` planar subgraphs
for every `n ≥ 1`. -/
theorem hasPlanarDecomposition_vert6n1 {n : ℕ} (hn : 1 ≤ n) :
    HasPlanarDecomposition (completeGraph (Vert6n1 n)) (n + 1) := by
  let H : Fin (n + 1) → SimpleGraph (Vert6n1 n) := fun i =>
    if h : i.1 < n then layerGraph n hn ⟨i.1, h⟩ else windmillLayer n
  refine ⟨H, ?_, ?_⟩
  · intro i
    dsimp only [H]
    by_cases h : i.1 < n
    · simp only [h, ↓reduceDIte]; exact isPlanar_layerGraph n hn ⟨i.1, h⟩
    · simp only [h, ↓reduceDIte]; exact isPlanar_windmillLayer n
  · apply le_antisymm le_top
    intro u v huv
    rw [SimpleGraph.iSup_adj]
    -- Case 1: one endpoint is `none`
    rcases u with (_ | ⟨g₁, x₁, b₁⟩)
    · refine ⟨Fin.last n, ?_⟩
      dsimp only [H, Fin.val_last]
      simp only [lt_self_iff_false, ↓reduceDIte]
      rcases v with (_ | ⟨g₂, x₂, b₂⟩)
      · exact False.elim (huv rfl)
      · trivial
    · rcases v with (_ | ⟨g₂, x₂, b₂⟩)
      · refine ⟨Fin.last n, ?_⟩
        dsimp only [H, Fin.val_last]
        simp only [lt_self_iff_false, ↓reduceDIte]
        trivial
      · -- Both endpoints are `some (g₁, x₁, b₁)` and `some (g₂, x₂, b₂)`
        by_cases hg : g₁ = g₂
        · subst hg
          by_cases hx : x₁ = x₂
          · subst hx
            have hb : b₁ ≠ b₂ := fun h => huv (by rw [h])
            refine ⟨Fin.last n, ?_⟩
            dsimp only [H, Fin.val_last]
            simp only [lt_self_iff_false, ↓reduceDIte]
            exact ⟨rfl, hb⟩
          · -- Same group `g₁`, distinct indices `x₁ ≠ x₂`: use our 2 opposite-parity witnesses!
            have hcov_lt : ∀ (a b : Fin n) (ba bb : Bool), a.1 < b.1 →
                ∃ i : Fin (n + 1), (H i).Adj (some (g₁, a, ba)) (some (g₁, b, bb)) := by
              intro a b ba bb hab
              obtain ⟨hk1, hr1, hseq1⟩ := zigSeq_witness1 hab b.2
              obtain ⟨k₂, r₂, hk2_eq, _, hk2, hr2, hseq2⟩ := zigSeq_witness2 hab b.2
              have hopp := zigBit_witnesses_opp hab b.2
              dsimp only at hopp
              rw [← hk2_eq] at hopp
              let k1f : Fin n := ⟨(a.1 + b.1 + 1) / 2, hk1⟩
              let k2f : Fin n := ⟨k₂, hk2⟩
              -- Helper: whenever `(zigBit n kf.1 a.1 != zigBit n kf.1 b.1) = (ba != bb)`
              -- and `{zigSeq r, zigSeq (r+1)} = {a, b}`, `layerGraph n hn kf` covers the edge!
              have hhit : ∀ (kf : Fin n) (rf : ℕ) (hrf : rf + 1 < n),
                  ((zigSeq n kf.1 rf = a.1 ∧ zigSeq n kf.1 (rf + 1) = b.1) ∨
                   (zigSeq n kf.1 rf = b.1 ∧ zigSeq n kf.1 (rf + 1) = a.1)) →
                  (zigBit n kf.1 a.1 != zigBit n kf.1 b.1) = (ba != bb) →
                  (layerGraph n hn kf).Adj (some (g₁, a, ba)) (some (g₁, b, bb)) := by
                intro kf rf hrf hseq hpar
                let s : Bool := (ba != zigBit n kf.1 a.1)
                let x0 : Fin n := ⟨zigSeq n kf.1 rf, zigSeq_lt kf.2 (by omega)⟩
                let y0 : Fin n := ⟨zigSeq n kf.1 (rf + 1), zigSeq_lt kf.2 hrf⟩
                have hch : (layerGraph n hn kf).Adj
                    (some (g₁, x0, if s then !(zigBit n kf.1 x0.1) else zigBit n kf.1 x0.1))
                    (some (g₁, y0, if s then !(zigBit n kf.1 y0.1) else zigBit n kf.1 y0.1)) :=
                  layerGraph_adj_chain hn kf g₁ s hrf
                have hba : ba = (if s then !(zigBit n kf.1 a.1) else zigBit n kf.1 a.1) :=
                  bool_recover_left ba (zigBit n kf.1 a.1)
                have hbb : bb = (if s then !(zigBit n kf.1 b.1) else zigBit n kf.1 b.1) :=
                  bool_recover_right hpar
                rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hx0 : x0 = a := Fin.ext h1
                  have hy0 : y0 = b := Fin.ext h2
                  rw [hx0, hy0, ← hba, ← hbb] at hch
                  exact hch
                · have hx0 : x0 = b := Fin.ext h1
                  have hy0 : y0 = a := Fin.ext h2
                  rw [hx0, hy0, ← hbb, ← hba] at hch
                  exact hch.symm
              have hor : (zigBit n k1f.1 a.1 != zigBit n k1f.1 b.1) = (ba != bb) ∨
                  (zigBit n k2f.1 a.1 != zigBit n k2f.1 b.1) = (ba != bb) :=
                bool_or_of_ne (ba != bb) hopp
              rcases hor with hp1 | hp2
              · refine ⟨k1f.castSucc, ?_⟩
                dsimp only [H, Fin.val_castSucc]
                simp only [k1f.2, ↓reduceDIte]
                exact hhit k1f (b.1 - a.1 - 1) hr1 hseq1 hp1
              · refine ⟨k2f.castSucc, ?_⟩
                dsimp only [H, Fin.val_castSucc]
                simp only [k2f.2, ↓reduceDIte]
                exact hhit k2f r₂ hr2 hseq2 hp2
            by_cases hlt : x₁.1 < x₂.1
            · exact hcov_lt x₁ x₂ b₁ b₂ hlt
            · have hlt' : x₂.1 < x₁.1 := by
                have hne_val : x₁.1 ≠ x₂.1 := fun h => hx (Fin.ext h)
                omega
              obtain ⟨i, hi⟩ := hcov_lt x₂ x₁ b₂ b₁ hlt'
              exact ⟨i, hi.symm⟩
        · -- Distinct groups `g₁ ≠ g₂`
          by_cases hx : x₁ = x₂
          · subst hx
            refine ⟨x₁.castSucc, ?_⟩
            dsimp only [H, Fin.val_castSucc]
            simp only [x₁.2, ↓reduceDIte]
            exact layerGraph_adj_base hn x₁ hg b₁ b₂
          · -- Distinct groups `g₁ ≠ g₂` and distinct indices `x₁ ≠ x₂`
            have hstep_grp : g₂ = g₁ + 1 ∨ g₁ = g₂ + 1 :=
              (show ∀ u v : Fin 3, u ≠ v → v = u + 1 ∨ u = v + 1 from by decide) g₁ g₂ hg
            have hfan_pair : ∀ (g : Fin 3) (x y : Fin n) (bx by_ : Bool), x ≠ y →
                ∃ i : Fin (n + 1),
                  (H i).Adj (some (g, x, bx)) (some (g + 1, y, by_)) := by
              intro g x y bx by_ hxy
              have hsym := zigBit_symm_of_ne (n := n) (fun h => hxy (Fin.ext h.symm))
              by_cases hcase : (bx != zigBit n y.1 x.1) = by_
              · refine ⟨y.castSucc, ?_⟩
                dsimp only [H, Fin.val_castSucc]
                simp only [y.2, ↓reduceDIte]
                have hf := layerGraph_adj_fan hn y g hxy bx
                dsimp only at hf
                cases by_
                · rw [hcase] at hf; exact hf.1
                · rw [hcase] at hf; exact hf.1
              · refine ⟨x.castSucc, ?_⟩
                dsimp only [H, Fin.val_castSucc]
                simp only [x.2, ↓reduceDIte]
                have hf := layerGraph_adj_fan hn x (g + 1) (Ne.symm hxy) by_
                dsimp only at hf
                have hg2 : (g + 1 : Fin 3) + 2 = g :=
                  (show ∀ u : Fin 3, u + 1 + 2 = u from by decide) g
                rw [hg2] at hf
                have hs' : (by_ != zigBit n x.1 y.1) = !bx := by
                  rw [← hsym]
                  exact bool_bne_flip hcase
                rw [hs'] at hf
                cases bx
                · exact hf.2.symm
                · exact hf.2.symm
            rcases hstep_grp with rfl | rfl
            · exact hfan_pair g₁ x₁ x₂ b₁ b₂ hx
            · obtain ⟨i, hi⟩ := hfan_pair g₂ x₂ x₁ b₂ b₁ (Ne.symm hx)
              exact ⟨i, hi.symm⟩

/-! ### Part 5: Embedding monotonicity and upper bound for `completeGraph (Fin p)` at prime `p` -/

lemma HasPlanarDecomposition.completeGraph_of_embedding {V W : Type*}
    (f : W ↪ V) {m : ℕ}
    (h : HasPlanarDecomposition (completeGraph V) m) :
    HasPlanarDecomposition (completeGraph W) m := by
  rcases h with ⟨H, hplan, hsup⟩
  refine ⟨fun i => (H i).comap f, fun i => (hplan i).comap f, ?_⟩
  ext w₁ w₂
  simp only [SimpleGraph.iSup_adj, comap_adj]
  change (∃ i : Fin m, (H i).Adj (f w₁) (f w₂)) ↔ w₁ ≠ w₂
  constructor
  · rintro ⟨i, hi⟩ hEq
    exact (H i).ne_of_adj hi (congrArg f hEq)
  · intro hne
    have htop : (completeGraph V).Adj (f w₁) (f w₂) := f.injective.ne hne
    rw [← hsup, SimpleGraph.iSup_adj] at htop
    exact htop

theorem hasPlanarDecomposition_completeGraph_of_le {n p : ℕ} (hn : 1 ≤ n) (hp : p ≤ 6 * n + 1) :
    HasPlanarDecomposition (completeGraph (Fin p)) (n + 1) := by
  have hcard : Fintype.card (Vert6n1 n) = 6 * n + 1 := by
    simp [Vert6n1]; ring
  let e : Fin (6 * n + 1) ≃ Vert6n1 n :=
    (Fintype.equivFinOfCardEq hcard).symm
  let emb : Fin p ↪ Vert6n1 n :=
    (Fin.castLEEmb hp).trans e.toEmbedding
  exact (hasPlanarDecomposition_vert6n1 hn).completeGraph_of_embedding emb

theorem upper_bound_planar_decomposition_completeGraph_prime {p : ℕ} (hp : Nat.Prime p) :
    HasPlanarDecomposition (completeGraph (Fin p)) ⌈((p : ℚ) + 2) / 6⌉₊ := by
  rw [ceil_add_two_div_six_eq]
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hp5 : p < 5
  · have hdiv : (p + 7) / 6 = 1 := by omega
    rw [hdiv]
    refine ⟨fun _ => completeGraph (Fin p), ?_, ?_⟩
    · intro _
      exact isPlanar_of_card_le_four (completeGraph (Fin p)) (by rw [Fintype.card_fin]; omega)
    · ext u v
      simp [SimpleGraph.iSup_adj]
  · have hmod2 : p % 2 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hmod3 : p % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    let n : ℕ := (p + 7) / 6 - 1
    have hn_pos : 1 ≤ n := by omega
    have hn_succ : n + 1 = (p + 7) / 6 := by omega
    have hp_le : p ≤ 6 * n + 1 := by omega
    rw [← hn_succ]
    exact hasPlanarDecomposition_completeGraph_of_le hn_pos hp_le

end

end TLMC.P00000000163
