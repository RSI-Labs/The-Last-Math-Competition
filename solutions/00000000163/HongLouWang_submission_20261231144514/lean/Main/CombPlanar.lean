import Main.Defs
import Main.MinorBound
import Main.DartMap
import Mathlib.Combinatorics.SimpleGraph.Dart

namespace TLMC.P00000000163

open SimpleGraph Equiv Equiv.Perm Finset

noncomputable section

/-! ### Combinatorial genus-0 rotation systems on `SimpleGraph` -/

def dartSymm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

lemma dartSymm_involutive {V : Type*} (G : SimpleGraph V) :
    Function.Involutive (dartSymm G) :=
  Dart.symm_symm

lemma dartSymm_free {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    d ≠ dartSymm G d := by
  intro h
  have h1 : d.toProd.1 = (dartSymm G d).toProd.1 := congrArg (fun x : G.Dart => x.toProd.1) h
  exact G.ne_of_adj d.adj h1

/-- A finite simple graph `G` is combinatorially planar if its dart set admits a vertex rotation
system `σ` (whose cycles correspond bijectively to the non-isolated vertices of `G`) of Euler
genus `0` (`genus4 (dartSymm G) σ = 0`). -/
def IsCombPlanar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ σ : Perm G.Dart,
    (∀ d₁ d₂ : G.Dart, σ.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1) ∧
    genus4 (dartSymm G) σ = 0

/-! ### Functoriality: isomorphism, edge deletion, subgraphs, isolated-vertex removal, contraction -/

lemma IsCombPlanar.of_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (h : IsCombPlanar G₂) : IsCombPlanar G₁ := by
  rcases h with ⟨σ₂, hcyc₂, hg₂⟩
  let f : G₂.Dart ≃ G₁.Dart :=
    { toFun := fun d => ⟨(e.symm d.toProd.1, e.symm d.toProd.2),
        e.symm.map_rel_iff.mpr d.adj⟩
      invFun := fun d => ⟨(e d.toProd.1, e d.toProd.2),
        e.map_rel_iff.mpr d.adj⟩
      left_inv := fun d => by ext <;> simp
      right_inv := fun d => by ext <;> simp }
  have hf_symm : f.permCongr (dartSymm G₂) = dartSymm G₁ := by
    ext d <;> simp [f, dartSymm, Equiv.permCongr_apply]
  refine ⟨f.permCongr σ₂, ?_, ?_⟩
  · intro d₁ d₂
    have hd1 : d₁ = f (f.symm d₁) := (f.apply_symm_apply d₁).symm
    have hd2 : d₂ = f (f.symm d₂) := (f.apply_symm_apply d₂).symm
    nth_rw 1 [hd1, hd2]
    rw [sameCycle_permCongr_iff, hcyc₂]
    simp [f, e.injective.eq_iff]
  · rw [← hf_symm, genus4_permCongr]
    exact hg₂

lemma IsCombPlanar.deleteOneEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (h : IsCombPlanar G) : IsCombPlanar (TLMC.P00000000163.deleteOneEdge G u v) := by
  rcases h with ⟨σ, hcyc, hg⟩
  let G' := TLMC.P00000000163.deleteOneEdge G u v
  let d₀ : G.Dart := ⟨(u, v), huv⟩
  have hd₀ := dartSymm_free G d₀
  let f : {d : G.Dart // d ≠ d₀ ∧ d ≠ dartSymm G d₀} ≃ G'.Dart :=
    { toFun := fun d =>
        ⟨d.1.toProd, d.1.adj, by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact d.2.1 (by ext <;> simp [d₀, h1, h2])
          · exact d.2.2 (by ext <;> simp [d₀, dartSymm, h1, h2])⟩
      invFun := fun d =>
        ⟨⟨d.toProd, d.adj.1⟩,
          fun h => d.adj.2 (Or.inl ⟨congrArg (·.toProd.1) h, congrArg (·.toProd.2) h⟩),
          fun h => d.adj.2 (Or.inr ⟨congrArg (·.toProd.1) h, congrArg (·.toProd.2) h⟩)⟩
      left_inv := fun d => by ext <;> rfl
      right_inv := fun d => by ext <;> rfl }
  have hf_symm :
      f.permCongr (restrictInvolutionPair (dartSymm G) (dartSymm_involutive G) d₀) =
        dartSymm G' := by
    ext d <;> rfl
  refine ⟨f.permCongr (splicePair σ hd₀), ?_, ?_⟩
  · intro x y
    have hx : x = f (f.symm x) := (f.apply_symm_apply x).symm
    have hy : y = f (f.symm y) := (f.apply_symm_apply y).symm
    nth_rw 1 [hx, hy]
    rw [sameCycle_permCongr_iff, sameCycle_splicePair_iff, hcyc]
    rfl
  · rw [← hf_symm, genus4_permCongr]
    exact genus4_splicePair_eq_zero (dartSymm_involutive G) (dartSymm_free G) σ hg

lemma IsCombPlanar.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hle : G₁ ≤ G₂) (h : IsCombPlanar G₂) : IsCombPlanar G₁ := by
  suffices ∀ k : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      G₁ ≤ H → H.edgeFinset.card - G₁.edgeFinset.card = k → IsCombPlanar H → IsCombPlanar G₁ by
    exact this (G₂.edgeFinset.card - G₁.edgeFinset.card) G₂ hle rfl h
  intro k
  induction k with
  | zero =>
    intro H _ hleH hdiff hH
    -- Check if `H ≤ G₁`; if not, `H.edgeFinset` strictly contains `G₁.edgeFinset`!
    by_cases hEq : ∀ a b : V, G₁.Adj a b ↔ H.Adj a b
    · let iso : G₁ ≃g H :=
        { toFun := id
          invFun := id
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => (hEq a b).symm }
      exact hH.of_iso iso
    · push Not at hEq
      rcases hEq with ⟨a, b, hab⟩
      have hH_ab : H.Adj a b := by tauto
      have hnG_ab : ¬ G₁.Adj a b := by tauto
      have hsub : G₁.edgeFinset ⊆ (TLMC.P00000000163.deleteOneEdge H a b).edgeFinset := by
        intro e he
        rw [mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeSet] at he ⊢
          refine ⟨hleH he, ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnG_ab he
          · exact hnG_ab he.symm
      have hle_card := card_le_card hsub
      have hdel_card := card_edgeFinset_deleteOneEdge H hH_ab
      omega
  | succ k ih =>
    intro H _ hleH hdiff hH
    have hnot : ¬ ∀ a b : V, G₁.Adj a b ↔ H.Adj a b := by
      intro hEq
      have heqE : G₁.edgeFinset = H.edgeFinset := by
        ext e; rw [mem_edgeFinset, mem_edgeFinset]
        induction e using Sym2.ind with
        | _ x y => exact hEq x y
      rw [heqE] at hdiff; omega
    push Not at hnot
    rcases hnot with ⟨a, b, hab⟩
    have hH_ab : H.Adj a b := by tauto
    have hnG_ab : ¬ G₁.Adj a b := by tauto
    let H' := TLMC.P00000000163.deleteOneEdge H a b
    have hle' : G₁ ≤ H' := by
      intro x y hxy
      refine ⟨hleH hxy, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnG_ab hxy
      · exact hnG_ab hxy.symm
    have hcard' : H'.edgeFinset.card + 1 = H.edgeFinset.card :=
      card_edgeFinset_deleteOneEdge H hH_ab
    have hle_card : G₁.edgeFinset.card ≤ H'.edgeFinset.card := by
      refine card_le_card fun e he => ?_
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ x y => exact hle' he
    exact ih H' hle' (by omega) (hH.deleteOneEdge hH_ab)

lemma IsCombPlanar.dropIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0)
    (h : IsCombPlanar G) :
    IsCombPlanar (G.comap (Function.Embedding.subtype (fun z : V => z ≠ v))) := by
  let emb : {z : V // z ≠ v} ↪ V := Function.Embedding.subtype _
  rcases h with ⟨σ, hcyc, hg⟩
  have hno_adj : ∀ x : V, ¬ G.Adj v x := by
    intro x hvx
    have : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hvx
    have : 0 < G.degree v := card_pos.mpr ⟨x, this⟩
    omega
  let f : G.Dart ≃ (G.comap emb).Dart :=
    { toFun := fun d =>
        ⟨(⟨d.toProd.1, fun hEq => hno_adj d.toProd.2 (hEq ▸ d.adj)⟩,
          ⟨d.toProd.2, fun hEq => hno_adj d.toProd.1 (hEq ▸ d.adj.symm)⟩),
         d.adj⟩
      invFun := fun d => ⟨(d.toProd.1.1, d.toProd.2.1), d.adj⟩
      left_inv := fun d => by ext <;> rfl
      right_inv := fun d => by ext <;> rfl }
  have hf_symm : f.permCongr (dartSymm G) = dartSymm (G.comap emb) := by
    ext d <;> rfl
  refine ⟨f.permCongr σ, ?_, ?_⟩
  · intro d₁ d₂
    have hd1 : d₁ = f (f.symm d₁) := (f.apply_symm_apply d₁).symm
    have hd2 : d₂ = f (f.symm d₂) := (f.apply_symm_apply d₂).symm
    nth_rw 1 [hd1, hd2]
    rw [sameCycle_permCongr_iff, hcyc]
    simp [f, Subtype.ext_iff]
  · rw [← hf_symm, genus4_permCongr]
    exact hg

/-- Contracting an edge `u ~ v` when `u` and `v` share NO common neighbors preserves
combinatorial planarity (`IsCombPlanar`). -/
lemma IsCombPlanar.contractEdge_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdisj : G.neighborFinset u ∩ G.neighborFinset v = ∅)
    (h : IsCombPlanar G) : IsCombPlanar (contractEdge G u v) := by
  rcases h with ⟨σ, hcyc, hg⟩
  let G' := contractEdge G u v
  let π := contractProj huv
  let d₀ : G.Dart := ⟨(u, v), huv⟩
  let d₁ : G.Dart := dartSymm G d₀
  have hd₀ : d₀ ≠ d₁ := dartSymm_free G d₀
  have hno_common : ∀ z : V, ¬ (G.Adj u z ∧ G.Adj v z) := by
    intro z ⟨huz, hvz⟩
    have : z ∈ G.neighborFinset u ∩ G.neighborFinset v :=
      mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr huz, (G.mem_neighborFinset v z).mpr hvz⟩
    rw [hdisj] at this; exact notMem_empty z this
  -- Establish the exact dart equivalence `{d : G.Dart // d ≠ d₀ ∧ d ≠ d₁} ≃ G'.Dart`
  have hfwd_adj : ∀ d : {x : G.Dart // x ≠ d₀ ∧ x ≠ d₁},
      G'.Adj (π d.1.toProd.1) (π d.1.toProd.2) := by
    intro d
    rcases d with ⟨⟨⟨a, b⟩, hab⟩, hne0, hne1⟩
    have hnot_uv : ¬ (a = u ∧ b = v) := fun ⟨ha, hb⟩ => hne0 (by ext <;> simp [d₀, ha, hb])
    have hnot_vu : ¬ (a = v ∧ b = u) := fun ⟨ha, hb⟩ => hne1 (by ext <;> simp [d₁, d₀, dartSymm, ha, hb])
    have hπne : π a ≠ π b := by
      intro hEq
      have hval := congrArg Subtype.val hEq
      by_cases hav : a = v <;> by_cases hbv : b = v
      · exact G.ne_of_adj hab (hav.trans hbv.symm)
      · simp [π, contractProj, hav, hbv] at hval
        exact hnot_vu ⟨hav, hval.symm⟩
      · simp [π, contractProj, hav, hbv] at hval
        exact hnot_uv ⟨hval, hbv⟩
      · simp [π, contractProj, hav, hbv] at hval
        exact G.ne_of_adj hab hval
    refine ⟨hπne, ?_⟩
    by_cases hav : a = v
    · right; left
      have hbv : b ≠ v := fun h => G.ne_of_adj hab (hav.trans h.symm)
      simp [π, contractProj, hav, hbv]; subst hav; exact hab
    · by_cases hbv : b = v
      · right; right
        simp [π, contractProj, hav, hbv]; subst hbv; exact hab
      · left
        simp [π, contractProj, hav, hbv]; exact hab
  let fwd : {x : G.Dart // x ≠ d₀ ∧ x ≠ d₁} → G'.Dart :=
    fun d => ⟨(π d.1.toProd.1, π d.1.toProd.2), hfwd_adj d⟩
  have hfwd_bij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · -- Injective!
      rintro ⟨⟨⟨a₁, b₁⟩, h1⟩, hn10, hn11⟩ ⟨⟨⟨a₂, b₂⟩, h2⟩, hn20, hn21⟩ hEq
      have hp1 : π a₁ = π a₂ := by
        have := congrArg (fun d : G'.Dart => d.toProd.1) hEq; exact this
      have hp2 : π b₁ = π b₂ := by
        have := congrArg (fun d : G'.Dart => d.toProd.2) hEq; exact this
      have hnot1 : ¬ (a₁ ∈ ({u, v} : Set V) ∧ b₁ ∈ ({u, v} : Set V)) := by
        rintro ⟨(rfl | rfl), (rfl | rfl)⟩
        · exact G.loopless.irrefl _ h1
        · exact hn10 (by ext <;> rfl)
        · exact hn11 (by ext <;> rfl)
        · exact G.loopless.irrefl _ h1
      have hπ_uv : ∀ z : V, (π z).1 = u ↔ (z = u ∨ z = v) := by
        intro z; by_cases hzv : z = v <;> simp [π, contractProj, hzv]
      have hπ_other : ∀ z₁ z₂ : V, (π z₁).1 ≠ u → π z₁ = π z₂ → z₁ = z₂ := by
        intro z₁ z₂ hnu hEqz
        have hz1v : z₁ ≠ v := fun h => hnu (by simp [π, contractProj, h])
        have hz2v : z₂ ≠ v := by
          intro h
          have := congrArg Subtype.val hEqz
          simp [π, contractProj, hz1v, h] at this
          exact hnu (by rw [this]; simp [π, contractProj, G.ne_of_adj huv])
        have := congrArg Subtype.val hEqz
        simpa [π, contractProj, hz1v, hz2v] using this
      by_cases hau : (π a₁).1 = u
      · have hbu : (π b₁).1 ≠ u := fun hb =>
          hnot1 ⟨(hπ_uv a₁).mp hau, (hπ_uv b₁).mp hb⟩
        have hb_eq : b₁ = b₂ := hπ_other b₁ b₂ hbu hp2
        subst hb_eq
        have ha1_uv := (hπ_uv a₁).mp hau
        have ha2_uv := (hπ_uv a₂).mp (hp1 ▸ hau)
        have ha_eq : a₁ = a₂ := by
          rcases ha1_uv with rfl | rfl <;> rcases ha2_uv with rfl | rfl
          · rfl
          · exact False.elim (hno_common b₁ ⟨h1, h2⟩)
          · exact False.elim (hno_common b₁ ⟨h2, h1⟩)
          · rfl
        subst ha_eq; rfl
      · have ha_eq : a₁ = a₂ := hπ_other a₁ a₂ hau hp1
        subst ha_eq
        by_cases hbu : (π b₁).1 = u
        · have hb1_uv := (hπ_uv b₁).mp hbu
          have hb2_uv := (hπ_uv b₂).mp (hp2 ▸ hbu)
          have hb_eq : b₁ = b₂ := by
            rcases hb1_uv with rfl | rfl <;> rcases hb2_uv with rfl | rfl
            · rfl
            · exact False.elim (hno_common a₁ ⟨h1.symm, h2.symm⟩)
            · exact False.elim (hno_common a₁ ⟨h2.symm, h1.symm⟩)
            · rfl
          subst hb_eq; rfl
        · have hb_eq : b₁ = b₂ := hπ_other b₁ b₂ hbu hp2
          subst hb_eq; rfl
    · -- Surjective!
      intro d'
      obtain ⟨a, b, ha, hb, hab⟩ := contractEdge_adj_lifts huv d'.adj
      have hne0 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀ := by
        intro hEq
        have ha' : a = u := congrArg (·.toProd.1) hEq
        have hb' : b = v := congrArg (·.toProd.2) hEq
        have hπeq : π a = π b := by subst ha'; subst hb'; ext; simp [π, contractProj, G.ne_of_adj huv]
        exact (G'.ne_of_adj d'.adj) (ha ▸ hb ▸ hπeq)
      have hne1 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₁ := by
        intro hEq
        have ha' : a = v := congrArg (·.toProd.1) hEq
        have hb' : b = u := congrArg (·.toProd.2) hEq
        have hπeq : π a = π b := by subst ha'; subst hb'; ext; simp [π, contractProj, G.ne_of_adj huv]
        exact (G'.ne_of_adj d'.adj) (ha ▸ hb ▸ hπeq)
      refine ⟨⟨⟨(a, b), hab⟩, hne0, hne1⟩, ?_⟩
      ext
      · exact congrArg Subtype.val ha
      · exact congrArg Subtype.val hb
  let f : {x : G.Dart // x ≠ d₀ ∧ x ≠ d₁} ≃ G'.Dart := Equiv.ofBijective fwd hfwd_bij
  have hf_apply : ∀ x, f x = fwd x := fun _ => rfl
  have hf_symm :
      f.permCongr (restrictInvolutionPair (dartSymm G) (dartSymm_involutive G) d₀) =
        dartSymm G' := by
    apply Equiv.ext; intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [Equiv.permCongr_apply, f.symm_apply_apply]
    ext <;> rfl
  let σ_m := splicePair (σ * Equiv.swap d₀ d₁) hd₀
  refine ⟨f.permCongr σ_m, ?_, ?_⟩
  · -- Check vertex-cycle property of `f.permCongr σ_m`!
    have hnsc : ¬ σ.SameCycle d₀ d₁ := by
      rw [hcyc]; exact G.ne_of_adj huv
    obtain ⟨hsc', hunion, hother, _⟩ := merge_cycle_of_not_sameCycle σ hd₀ hnsc
    let σ₁ := σ * Equiv.swap d₀ d₁
    intro y₁ y₂
    obtain ⟨x₁, rfl⟩ := f.surjective y₁
    obtain ⟨x₂, rfl⟩ := f.surjective y₂
    rw [sameCycle_permCongr_iff, sameCycle_splicePair_iff]
    -- Need: `σ₁.SameCycle x₁.1 x₂.1 ↔ π x₁.1.toProd.1 = π x₂.1.toProd.1`
    change σ₁.SameCycle x₁.1 x₂.1 ↔ π x₁.1.toProd.1 = π x₂.1.toProd.1
    have horb_d0 : ∀ z : G.Dart, z ∈ orbitFinset σ₁ d₀ ↔
        (z.toProd.1 = u ∨ z.toProd.1 = v) := by
      intro z
      rw [hunion, mem_union, mem_orbitFinset, mem_orbitFinset, hcyc, hcyc]
      change (u = z.toProd.1 ∨ v = z.toProd.1) ↔ _
      tauto
    by_cases hx1 : x₁.1.toProd.1 = u ∨ x₁.1.toProd.1 = v
    · have hx1_in : x₁.1 ∈ orbitFinset σ₁ d₀ := (horb_d0 x₁.1).mpr hx1
      have hx1_sc : σ₁.SameCycle d₀ x₁.1 := (mem_orbitFinset σ₁ d₀ x₁.1).mp hx1_in
      have hπ1 : (π x₁.1.toProd.1).1 = u := by
        rcases hx1 with h | h <;> simp [π, contractProj, h, G.ne_of_adj huv]
      constructor
      · intro h12
        have hx2_in : x₂.1 ∈ orbitFinset σ₁ d₀ :=
          (mem_orbitFinset σ₁ d₀ x₂.1).mpr (hx1_sc.trans h12)
        have hx2 := (horb_d0 x₂.1).mp hx2_in
        ext; rw [hπ1]
        rcases hx2 with h | h <;> simp [π, contractProj, h, G.ne_of_adj huv]
      · intro hπ12
        have hπ2 : (π x₂.1.toProd.1).1 = u := congrArg Subtype.val hπ12 ▸ hπ1
        have hx2 : x₂.1.toProd.1 = u ∨ x₂.1.toProd.1 = v := by
          by_cases hv2 : x₂.1.toProd.1 = v
          · exact Or.inr hv2
          · left; simpa [π, contractProj, hv2] using hπ2
        have hx2_sc : σ₁.SameCycle d₀ x₂.1 :=
          (mem_orbitFinset σ₁ d₀ x₂.1).mp ((horb_d0 x₂.1).mpr hx2)
        exact hx1_sc.symm.trans hx2_sc
    · have hnot0 : ¬ σ.SameCycle x₁.1 d₀ := by
        rw [hcyc]; exact fun h => hx1 (Or.inl h)
      have hnot1 : ¬ σ.SameCycle x₁.1 d₁ := by
        rw [hcyc]; exact fun h => hx1 (Or.inr h)
      have horb_eq : orbitFinset σ₁ x₁.1 = orbitFinset σ x₁.1 := hother x₁.1 hnot0 hnot1
      rw [← mem_orbitFinset σ₁ x₁.1 x₂.1, horb_eq, mem_orbitFinset, hcyc]
      have hv1 : x₁.1.toProd.1 ≠ v := fun h => hx1 (Or.inr h)
      have hu1 : x₁.1.toProd.1 ≠ u := fun h => hx1 (Or.inl h)
      constructor
      · intro hEq; rw [hEq]
      · intro hπ12
        have hval := congrArg Subtype.val hπ12
        by_cases hv2 : x₂.1.toProd.1 = v
        · simp [π, contractProj, hv1, hv2] at hval
          exact False.elim (hu1 hval)
        · simpa [π, contractProj, hv1, hv2] using hval
  · rw [← hf_symm, genus4_permCongr]
    exact genus4_contractPair_eq_zero (dartSymm_involutive G) (dartSymm_free G) σ hg

/-! ### `K₅` and `K₃,₃` are not combinatorially planar -/

lemma numOrbits_le_card_of_vertex_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : Perm G.Dart}
    (hcyc : ∀ d₁ d₂ : G.Dart, σ.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1) :
    numOrbits σ ≤ Fintype.card V := by
  unfold numOrbits
  let fibers : Finset (Finset G.Dart) :=
    (univ : Finset V).image (fun v => univ.filter (fun d : G.Dart => v = d.toProd.1))
  have hsub : orbitsFinset σ ⊆ fibers := by
    intro O hO
    rw [orbitsFinset, mem_image] at hO
    rcases hO with ⟨d, _, rfl⟩
    refine mem_image.mpr ⟨d.toProd.1, mem_univ _, ?_⟩
    ext d₂
    simp [hcyc]
  calc (orbitsFinset σ).card
      ≤ fibers.card := card_le_card hsub
    _ ≤ (univ : Finset V).card := card_image_le
    _ = Fintype.card V := card_univ

lemma face_step_fst {V : Type*} {G : SimpleGraph V} {σ : Perm G.Dart}
    (hcyc : ∀ d₁ d₂ : G.Dart, σ.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1)
    (d : G.Dart) :
    ((σ * dartSymm G) d).toProd.1 = d.toProd.2 := by
  have hsc : σ.SameCycle (dartSymm G d) ((σ * dartSymm G) d) := ⟨1, rfl⟩
  exact ((hcyc (dartSymm G d) ((σ * dartSymm G) d)).mp hsc).symm

lemma face_no_one_or_two_cycle {V : Type*} {G : SimpleGraph V} {σ : Perm G.Dart}
    (hcyc : ∀ d₁ d₂ : G.Dart, σ.SameCycle d₁ d₂ ↔ d₁.toProd.1 = d₂.toProd.1)
    (hno_fix : ∀ x : G.Dart, σ x ≠ x) (d : G.Dart) :
    let φ := σ * dartSymm G
    φ d ≠ d ∧ φ (φ d) ≠ d := by
  intro φ
  refine ⟨?_, ?_⟩
  · intro h1
    have hfst := face_step_fst hcyc d
    change (φ d).toProd.1 = d.toProd.2 at hfst
    rw [h1] at hfst
    exact G.ne_of_adj d.adj hfst
  · intro h2
    let d₁ := φ d
    have hf1 : d₁.toProd.1 = d.toProd.2 := face_step_fst hcyc d
    have hf2 : (φ d₁).toProd.1 = d₁.toProd.2 := face_step_fst hcyc d₁
    rw [h2] at hf2
    have hd1_eq : d₁ = dartSymm G d := by
      ext
      · exact hf1
      · exact hf2.symm
    exact hno_fix (dartSymm G d) hd1_eq

lemma not_isCombPlanar_K5 : ¬ IsCombPlanar (completeGraph (Fin 5)) := by
  rintro ⟨σ, hcyc, hg⟩
  let G := completeGraph (Fin 5)
  let φ := σ * dartSymm G
  have hcardD : Fintype.card G.Dart = 20 := by decide
  have hd0 : G.Dart := ⟨(0, 1), by decide⟩
  have hC : 1 ≤ numComponents (dartSymm G) σ :=
    card_pos.mpr ⟨compFinset (dartSymm G) σ hd0, mem_image.mpr ⟨hd0, mem_univ _, rfl⟩⟩
  have hV : numOrbits σ ≤ 5 := by
    have := numOrbits_le_card_of_vertex_cycles hcyc
    simpa using this
  have hex_other : ∀ d : G.Dart, ∃ d' : G.Dart, d'.toProd.1 = d.toProd.1 ∧ d' ≠ d := by decide
  have hno_fix : ∀ d : G.Dart, σ d ≠ d := by
    intro d hfix
    obtain ⟨d', h1, hne⟩ := hex_other d
    rcases (hcyc d d').mpr h1.symm with ⟨k, hk⟩
    have hEq0 := zpow_of_fixed hfix k
    rw [hEq0] at hk
    exact hne hk.symm
  -- Every face orbit of `φ` has size ≥ 3
  have hcard3 : ∀ O ∈ orbitsFinset φ, 3 ≤ O.card := by
    intro O hO
    rw [orbitsFinset, mem_image] at hO
    rcases hO with ⟨d, _, rfl⟩
    obtain ⟨hne1, hne2⟩ := face_no_one_or_two_cycle hcyc hno_fix d
    change φ d ≠ d at hne1
    change φ (φ d) ≠ d at hne2
    have h12 : φ d ≠ φ (φ d) := fun h => hne1 (φ.injective h).symm
    have hsub : ({d, φ d, φ (φ d)} : Finset G.Dart) ⊆ orbitFinset φ d := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_orbitFinset]
      rcases hx with rfl | rfl | rfl
      · exact SameCycle.rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, by simp [pow_two]⟩
    have hc3 : ({d, φ d, φ (φ d)} : Finset G.Dart).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h12]
      · simp [hne1.symm, hne2.symm]
    calc 3 = ({d, φ d, φ (φ d)} : Finset G.Dart).card := hc3.symm
      _ ≤ (orbitFinset φ d).card := card_le_card hsub
  have hsum : 3 * numOrbits φ ≤ 20 := by
    calc 3 * numOrbits φ
        = ∑ _O ∈ orbitsFinset φ, 3 := by simp [numOrbits, mul_comm]
      _ ≤ ∑ O ∈ orbitsFinset φ, O.card := sum_le_sum hcard3
      _ = Fintype.card G.Dart := sum_card_orbitsFinset φ
      _ = 20 := hcardD
  unfold genus4 at hg
  change (Fintype.card G.Dart : ℤ) + 4 * (numComponents (dartSymm G) σ : ℤ) -
    2 * (numOrbits σ : ℤ) - 2 * (numOrbits φ : ℤ) = 0 at hg
  rw [hcardD] at hg
  omega

instance instDecidableRelCompleteBipartiteAdj {α β : Type*} :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun v w => inferInstanceAs (Decidable ((v.isLeft ∧ w.isRight) ∨ (v.isRight ∧ w.isLeft)))

lemma not_isCombPlanar_K33 : ¬ IsCombPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rintro ⟨σ, hcyc, hg⟩
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let φ := σ * dartSymm G
  have hcardD : Fintype.card G.Dart = 18 := by decide
  have hd0 : G.Dart := ⟨(Sum.inl 0, Sum.inr 0), by decide⟩
  have hC : 1 ≤ numComponents (dartSymm G) σ :=
    card_pos.mpr ⟨compFinset (dartSymm G) σ hd0, mem_image.mpr ⟨hd0, mem_univ _, rfl⟩⟩
  have hV : numOrbits σ ≤ 6 := by
    have h1 := numOrbits_le_card_of_vertex_cycles hcyc
    have h2 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    omega
  have hex_other : ∀ d : G.Dart, ∃ d' : G.Dart, d'.toProd.1 = d.toProd.1 ∧ d' ≠ d := by decide
  have hno_fix : ∀ d : G.Dart, σ d ≠ d := by
    intro d hfix
    obtain ⟨d', h1, hne⟩ := hex_other d
    rcases (hcyc d d').mpr h1.symm with ⟨k, hk⟩
    have hEq0 := zpow_of_fixed hfix k
    rw [hEq0] at hk
    exact hne hk.symm
  -- Bipartite parity flips at every `φ`-step, forbidding 3-cycles too!
  let side : Fin 3 ⊕ Fin 3 → Bool := fun v => match v with | Sum.inl _ => true | Sum.inr _ => false
  have hflip : ∀ d : G.Dart, side d.toProd.2 = !side d.toProd.1 := by decide
  have hphi_flip : ∀ d : G.Dart, side (φ d).toProd.1 = !side d.toProd.1 := by
    intro d; rw [face_step_fst hcyc d]; exact hflip d
  -- Every face orbit of `φ` has size ≥ 4
  have hcard4 : ∀ O ∈ orbitsFinset φ, 4 ≤ O.card := by
    intro O hO
    rw [orbitsFinset, mem_image] at hO
    rcases hO with ⟨d, _, rfl⟩
    obtain ⟨hne1, hne2⟩ := face_no_one_or_two_cycle hcyc hno_fix d
    change φ d ≠ d at hne1
    change φ (φ d) ≠ d at hne2
    have hne3 : φ (φ (φ d)) ≠ d := by
      intro h3
      have hs := congrArg (fun x : G.Dart => side x.toProd.1) h3
      rw [hphi_flip, hphi_flip, hphi_flip] at hs
      cases side d.toProd.1 <;> simp at hs
    have hsub : ({d, φ d, φ (φ d), φ (φ (φ d))} : Finset G.Dart) ⊆ orbitFinset φ d := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_orbitFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · exact SameCycle.rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, by simp [pow_two]⟩
      · exact ⟨3, by change (φ * (φ * φ)) d = _; rfl⟩
    have h12 : φ d ≠ φ (φ d) := fun h => hne1 (φ.injective h).symm
    have h13 : φ d ≠ φ (φ (φ d)) := fun h => hne2 (φ.injective h).symm
    have h23 : φ (φ d) ≠ φ (φ (φ d)) := fun h => hne1 (φ.injective (φ.injective h)).symm
    have hc4 : ({d, φ d, φ (φ d), φ (φ (φ d))} : Finset G.Dart).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [hne1.symm, hne2.symm, hne3.symm]
    calc 4 = ({d, φ d, φ (φ d), φ (φ (φ d))} : Finset G.Dart).card := hc4.symm
      _ ≤ (orbitFinset φ d).card := card_le_card hsub
  have hsum : 4 * numOrbits φ ≤ 18 := by
    calc 4 * numOrbits φ
        = ∑ _O ∈ orbitsFinset φ, 4 := by simp [numOrbits, mul_comm]
      _ ≤ ∑ O ∈ orbitsFinset φ, O.card := sum_le_sum hcard4
      _ = Fintype.card G.Dart := sum_card_orbitsFinset φ
      _ = 18 := hcardD
  unfold genus4 at hg
  change (Fintype.card G.Dart : ℤ) + 4 * (numComponents (dartSymm G) σ : ℤ) -
    2 * (numOrbits σ : ℤ) - 2 * (numOrbits φ : ℤ) = 0 at hg
  rw [hcardD] at hg
  omega

/-! ### Minor exclusion for combinatorially planar graphs (`IsCombPlanar G → IsPlanar G`) -/

/-- Helper subgraph removing edges `{b, z}` for common neighbors `z` of `a` and `b`. -/
def clearCommonNeighbors {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ ((x = b ∧ G.Adj a y) ∨ (y = b ∧ G.Adj a x))
  symm := ⟨fun _ _ => by
    rintro ⟨hxy, hnot⟩
    refine ⟨hxy.symm, ?_⟩
    tauto⟩
  loopless := ⟨fun x hx => G.loopless.irrefl x hx.1⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (clearCommonNeighbors G a b).Adj :=
  fun x y => inferInstanceAs
    (Decidable (G.Adj x y ∧ ¬ ((x = b ∧ G.Adj a y) ∨ (y = b ∧ G.Adj a x))))

theorem IsCombPlanar.not_hasMinor {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hnotH : ¬ IsCombPlanar H) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → IsCombPlanar G → ¬ HasMinor G H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hcard hG hminor
    rcases hminor with ⟨B, hdisj, hconn, hadj⟩
    -- Case 1: some vertex `v : V` lies outside all branch sets `B w`
    by_cases hout : ∃ v : V, ∀ w : W, v ∉ B w
    · rcases hout with ⟨v, hv_out⟩
      let G₁ : SimpleGraph V :=
        { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
          symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          loopless := ⟨fun x hx => G.loopless.irrefl x hx.1⟩ }
      let _ : DecidableRel G₁.Adj := fun x y =>
        inferInstanceAs (Decidable (G.Adj x y ∧ x ≠ v ∧ y ≠ v))
      have hG₁ : IsCombPlanar G₁ := hG.mono (fun _ _ h => h.1)
      have hv0 : G₁.degree v = 0 := by
        rw [degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        exact ((G₁.mem_neighborFinset v y).mp hy).2.1 rfl
      let emb : {z : V // z ≠ v} ↪ V := Function.Embedding.subtype _
      have hG' : IsCombPlanar (G₁.comap emb) := hG₁.dropIsolated hv0
      have hcard' : Fintype.card {z : V // z ≠ v} = n - 1 := by rw [card_subtype_ne, hcard]
      have hn_pos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      refine ih (n - 1) (by omega) hcard' hG' ?_
      refine ⟨fun w => emb ⁻¹' B w, ?_, ?_, ?_⟩
      · intro w₁ w₂ hne; exact (hdisj hne).preimage emb
      · intro w
        have hne_w : Nonempty ↑(emb ⁻¹' B w) := by
          obtain ⟨⟨x, hx⟩⟩ := (hconn w).nonempty
          exact ⟨⟨⟨x, fun hEq => hv_out w (hEq ▸ hx)⟩, hx⟩⟩
        refine { preconnected := fun x y => ?_, nonempty := hne_w }
        obtain ⟨p⟩ := (hconn w).preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
        let g : (G.induce (B w)) →g ((G₁.comap emb).induce (emb ⁻¹' B w)) :=
          { toFun := fun z => ⟨⟨z.1, fun hEq => hv_out w (hEq ▸ z.2)⟩, z.2⟩
            map_rel' := fun {z₁ z₂} hz =>
              ⟨hz, fun hEq => hv_out w (hEq ▸ z₁.2), fun hEq => hv_out w (hEq ▸ z₂.2)⟩ }
        exact ⟨p.map g⟩
      · intro w₁ w₂ hw
        rcases hadj hw with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
        have hnv1 : v₁ ≠ v := fun hEq => hv_out w₁ (hEq ▸ hv₁)
        have hnv2 : v₂ ≠ v := fun hEq => hv_out w₂ (hEq ▸ hv₂)
        exact ⟨⟨v₁, hnv1⟩, hv₁, ⟨v₂, hnv2⟩, hv₂, ⟨hv12, hnv1, hnv2⟩⟩
    · push Not at hout
      -- Case 2: some branch set `B w₀` contains at least two distinct vertices
      by_cases hbig : ∃ w₀ : W, ∃ u v : V, u ∈ B w₀ ∧ v ∈ B w₀ ∧ u ≠ v
      · rcases hbig with ⟨w₀, u, v, hu, hv, huv_ne⟩
        -- Extract an adjacent pair `a ~_G b` inside `B w₀`
        obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : V, a ∈ B w₀ ∧ b ∈ B w₀ ∧ G.Adj a b := by
          obtain ⟨p⟩ := (hconn w₀).preconnected ⟨u, hu⟩ ⟨v, hv⟩
          cases p with
          | nil => exact False.elim (huv_ne rfl)
          | @cons _ y _ hxy _ => exact ⟨u, y.1, hu, y.2, hxy⟩
        let Gstar := clearCommonNeighbors G a b
        have hGstar : IsCombPlanar Gstar := hG.mono (fun _ _ h => h.1)
        have hab_star : Gstar.Adj a b := by
          refine ⟨hab, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact G.ne_of_adj hab h1
          · exact G.loopless.irrefl a h2
        have hdisj_ab : Gstar.neighborFinset a ∩ Gstar.neighborFinset b = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro z hz
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
          exact hz.2.2 (Or.inl ⟨rfl, hz.1.1⟩)
        have hG' : IsCombPlanar (contractEdge Gstar a b) :=
          hGstar.contractEdge_disjoint hab_star hdisj_ab
        have hcard' : Fintype.card {z : V // z ≠ b} = n - 1 := by rw [card_subtype_ne, hcard]
        have hn_pos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨b⟩
        refine ih (n - 1) (by omega) hcard' hG' ?_
        -- Show `HasMinor (contractEdge Gstar a b) H` via `B' w := π '' B w`
        let π := contractProj hab_star
        have hb_unique : ∀ w : W, b ∈ B w → w = w₀ := by
          intro w hbw
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hbw hb
        have hGstar_az : ∀ z : V, G.Adj a z → Gstar.Adj a z := by
          intro z haz
          refine ⟨haz, ?_⟩
          rintro (⟨hab_eq, _⟩ | ⟨_, haa⟩)
          · exact G.ne_of_adj hab hab_eq
          · exact G.loopless.irrefl a haa
        -- First note `Gstar.induce (B w)` is connected for all `w`!
        have hconn_star : ∀ w : W, (Gstar.induce (B w)).Connected := by
          intro w
          refine { preconnected := fun x y => ?_, nonempty := (hconn w).nonempty }
          obtain ⟨p⟩ := (hconn w).preconnected x y
          have hwalk_star : ∀ {s t : ↑(B w)}, (G.induce (B w)).Walk s t →
              (Gstar.induce (B w)).Reachable s t := by
            intro s t pw
            induction pw with
            | nil => exact Reachable.refl _
            | @cons x₁ x₂ x₃ hx12 _ ihp =>
              refine Reachable.trans ?_ ihp
              by_cases hst : Gstar.Adj x₁.1 x₂.1
              · exact Adj.reachable hst
              · have hbad : (x₁.1 = b ∧ G.Adj a x₂.1) ∨ (x₂.1 = b ∧ G.Adj a x₁.1) := by
                  dsimp [Gstar, clearCommonNeighbors] at hst
                  tauto
                rcases hbad with ⟨hx1b, hax2⟩ | ⟨hx2b, hax1⟩
                · have hww : w = w₀ := hb_unique w (hx1b ▸ x₁.2)
                  have ha_w : a ∈ B w := hww ▸ ha
                  have hs1 : (Gstar.induce (B w)).Adj x₁ ⟨a, ha_w⟩ := by
                    change Gstar.Adj x₁.1 a; rw [hx1b]; exact hab_star.symm
                  have hs2 : (Gstar.induce (B w)).Adj ⟨a, ha_w⟩ x₂ := hGstar_az x₂.1 hax2
                  exact hs1.reachable.trans hs2.reachable
                · have hww : w = w₀ := hb_unique w (hx2b ▸ x₂.2)
                  have ha_w : a ∈ B w := hww ▸ ha
                  have hs1 : (Gstar.induce (B w)).Adj x₁ ⟨a, ha_w⟩ := (hGstar_az x₁.1 hax1).symm
                  have hs2 : (Gstar.induce (B w)).Adj ⟨a, ha_w⟩ x₂ := by
                    change Gstar.Adj a x₂.1; rw [hx2b]; exact hab_star
                  exact hs1.reachable.trans hs2.reachable
          exact hwalk_star p
        have hπ_adj : ∀ {x y : V}, Gstar.Adj x y → π x ≠ π y →
            (contractEdge Gstar a b).Adj (π x) (π y) := by
          intro x y hxy hπne
          refine ⟨hπne, ?_⟩
          by_cases hxb : x = b
          · right; left
            have hyb : y ≠ b := fun hy => Gstar.ne_of_adj hxy (hxb.trans hy.symm)
            simp [π, contractProj, hxb, hyb]; subst hxb; exact hxy
          · by_cases hyb : y = b
            · right; right
              simp [π, contractProj, hxb, hyb]; subst hyb; exact hxy
            · left
              simp [π, contractProj, hxb, hyb]; exact hxy
        have hdisj' : Pairwise (fun w₁ w₂ => Disjoint (π '' B w₁) (π '' B w₂)) := by
          intro w₁ w₂ hne
          rw [Set.disjoint_left]
          rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
          have hval := congrArg Subtype.val hEq
          by_cases hx1b : x₁ = b <;> by_cases hx2b : x₂ = b
          · exact Set.disjoint_left.mp (hdisj hne) (hx1b ▸ hx₁) (hx2b ▸ hx₂)
          · have hw1 : w₁ = w₀ := hb_unique w₁ (hx1b ▸ hx₁)
            simp [π, contractProj, hx1b, hx2b] at hval
            exact Set.disjoint_left.mp (hdisj hne) (hw1 ▸ ha) (hval ▸ hx₂)
          · have hw2 : w₂ = w₀ := hb_unique w₂ (hx2b ▸ hx₂)
            simp [π, contractProj, hx1b, hx2b] at hval
            exact Set.disjoint_left.mp (hdisj hne) (hval.symm ▸ hx₁) (hw2 ▸ ha)
          · simp [π, contractProj, hx1b, hx2b] at hval
            exact Set.disjoint_left.mp (hdisj hne) hx₁ (hval ▸ hx₂)
        refine ⟨fun w => π '' B w, hdisj', ?_, ?_⟩
        · intro w
          have hne' : Nonempty ↑(π '' B w) := by
            obtain ⟨⟨x, hx⟩⟩ := (hconn_star w).nonempty
            exact ⟨⟨π x, Set.mem_image_of_mem π hx⟩⟩
          refine { preconnected := fun p₁ p₂ => ?_, nonempty := hne' }
          rcases p₁ with ⟨_, x₁, hx₁, rfl⟩
          rcases p₂ with ⟨_, x₂, hx₂, rfl⟩
          obtain ⟨pw⟩ := (hconn_star w).preconnected ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
          have hpush : ∀ {s t : ↑(B w)}, (Gstar.induce (B w)).Walk s t →
              ((contractEdge Gstar a b).induce (π '' B w)).Reachable
                ⟨π s.1, Set.mem_image_of_mem π s.2⟩
                ⟨π t.1, Set.mem_image_of_mem π t.2⟩ := by
            intro s t q
            induction q with
            | nil => exact Reachable.refl _
            | @cons z₁ z₂ z₃ hz12 _ ihq =>
              refine Reachable.trans ?_ ihq
              by_cases hπeq : π z₁.1 = π z₂.1
              · have hsub_eq :
                    (⟨π z₁.1, Set.mem_image_of_mem π z₁.2⟩ : ↑(π '' B w)) =
                    ⟨π z₂.1, Set.mem_image_of_mem π z₂.2⟩ := Subtype.ext hπeq
                rw [hsub_eq]
              · exact Adj.reachable (hπ_adj hz12 hπeq)
          exact hpush pw
        · intro w₁ w₂ hw
          have hw_ne : w₁ ≠ w₂ := H.ne_of_adj hw
          rcases hadj hw with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
          obtain ⟨v₁', hv₁', v₂', hv₂', hv12_star⟩ :
              ∃ v₁' ∈ B w₁, ∃ v₂' ∈ B w₂, Gstar.Adj v₁' v₂' := by
            by_cases hst : Gstar.Adj v₁ v₂
            · exact ⟨v₁, hv₁, v₂, hv₂, hst⟩
            · have hbad : (v₁ = b ∧ G.Adj a v₂) ∨ (v₂ = b ∧ G.Adj a v₁) := by
                dsimp [Gstar, clearCommonNeighbors] at hst; tauto
              rcases hbad with ⟨hv1b, hav2⟩ | ⟨hv2b, hav1⟩
              · have hw1 : w₁ = w₀ := hb_unique w₁ (hv1b ▸ hv₁)
                exact ⟨a, hw1 ▸ ha, v₂, hv₂, hGstar_az v₂ hav2⟩
              · have hw2 : w₂ = w₀ := hb_unique w₂ (hv2b ▸ hv₂)
                exact ⟨v₁, hv₁, a, hw2 ▸ ha, (hGstar_az v₁ hav1).symm⟩
          have hπne : π v₁' ≠ π v₂' := by
            intro hEq
            exact Set.disjoint_left.mp (hdisj' hw_ne)
              (Set.mem_image_of_mem π hv₁') (hEq ▸ Set.mem_image_of_mem π hv₂')
          exact ⟨π v₁', Set.mem_image_of_mem π hv₁',
                 π v₂', Set.mem_image_of_mem π hv₂', hπ_adj hv12_star hπne⟩
      · -- Case 3: every `v : V` belongs to some `B w`, and every `B w` is a singleton!
        push Not at hbig
        let g : W → V := fun w => ((hconn w).nonempty.some).1
        have hg_mem : ∀ w : W, g w ∈ B w := fun w => ((hconn w).nonempty.some).2
        have hg_bij : Function.Bijective g := by
          refine ⟨?_, ?_⟩
          · intro w₁ w₂ hEq
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) (hg_mem w₁) (hEq ▸ hg_mem w₂)
          · intro v
            obtain ⟨w, hvw⟩ := hout v
            exact ⟨w, hbig w (g w) v (hg_mem w) hvw⟩
        let e : W ≃ V := Equiv.ofBijective g hg_bij
        let G_pull : SimpleGraph W := G.comap e
        let iso : G_pull ≃g G :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        have hG_pull : IsCombPlanar G_pull := hG.of_iso iso
        have hle : H ≤ G_pull := by
          intro w₁ w₂ hw
          rcases hadj hw with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
          have hv1_eq : v₁ = e w₁ := hbig w₁ v₁ (g w₁) hv₁ (hg_mem w₁)
          have hv2_eq : v₂ = e w₂ := hbig w₂ v₂ (g w₂) hv₂ (hg_mem w₂)
          change G.Adj (e w₁) (e w₂)
          rwa [← hv1_eq, ← hv2_eq]
        exact hnotH (hG_pull.mono hle)

/-- Every combinatorially planar finite simple graph is planar (`¬ HasMinor K₅ ∧ ¬ HasMinor K₃,₃`). -/
theorem IsCombPlanar.isPlanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsCombPlanar G) : IsPlanar G :=
  ⟨h.not_hasMinor not_isCombPlanar_K5 (Fintype.card V) rfl,
   h.not_hasMinor not_isCombPlanar_K33 (Fintype.card V) rfl⟩

end

end TLMC.P00000000163
