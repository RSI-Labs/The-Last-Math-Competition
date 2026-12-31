import Main.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic

namespace TLMC.P00000000163

open SimpleGraph Finset

/-! ### Basic monotonicity and functoriality of `HasMinor` and `IsPlanar` -/

lemma connected_mono {α : Type*} {G₁ G₂ : SimpleGraph α} (hle : G₁ ≤ G₂) (hc : G₁.Connected) :
    G₂.Connected :=
  { preconnected := fun x y => by
      obtain ⟨p⟩ := hc.preconnected x y
      exact ⟨p.mapLe hle⟩
    nonempty := hc.nonempty }

lemma induce_mono_le {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (s : Set V) :
    G₁.induce s ≤ G₂.induce s :=
  fun _ _ h => hle h

lemma HasMinor.mono {V W : Type*} {G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}
    (hle : G₁ ≤ G₂) (h : HasMinor G₁ H) : HasMinor G₂ H := by
  rcases h with ⟨B, hdisj, hconn, hadj⟩
  refine ⟨B, hdisj, fun w => connected_mono (induce_mono_le hle (B w)) (hconn w), ?_⟩
  intro w₁ w₂ hw
  rcases hadj hw with ⟨v₁, hv₁, v₂, hv₂, hv⟩
  exact ⟨v₁, hv₁, v₂, hv₂, hle hv⟩

lemma IsPlanar.mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (h : IsPlanar G₂) :
    IsPlanar G₁ :=
  ⟨fun h5 => h.1 (h5.mono hle), fun h33 => h.2 (h33.mono hle)⟩

lemma HasMinor.comap {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : U ↪ V) (h : HasMinor (G.comap f) H) : HasMinor G H := by
  rcases h with ⟨B, hdisj, hconn, hadj⟩
  refine ⟨fun w => f '' B w, ?_, ?_, ?_⟩
  · intro w₁ w₂ hne
    exact Set.disjoint_image_of_injective f.injective (hdisj hne)
  · intro w
    have hne : Nonempty ↑(f '' B w) := by
      obtain ⟨⟨x, hx⟩⟩ := (hconn w).nonempty
      exact ⟨⟨f x, Set.mem_image_of_mem f hx⟩⟩
    refine { preconnected := fun a b => ?_, nonempty := hne }
    rcases a with ⟨_, x, hx, rfl⟩
    rcases b with ⟨_, y, hy, rfl⟩
    have hreach : ((G.comap f).induce (B w)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
      (hconn w).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨p⟩ := hreach
    let g : ((G.comap f).induce (B w)) →g (G.induce (f '' B w)) :=
      { toFun := fun z => ⟨f z.1, Set.mem_image_of_mem f z.2⟩
        map_rel' := fun {_ _} hab => hab }
    exact ⟨p.map g⟩
  · intro w₁ w₂ hw
    rcases hadj hw with ⟨u₁, hu₁, u₂, hu₂, hu⟩
    exact ⟨f u₁, Set.mem_image_of_mem f hu₁, f u₂, Set.mem_image_of_mem f hu₂, hu⟩

lemma IsPlanar.comap {U V : Type*} {G : SimpleGraph V} (f : U ↪ V) (h : IsPlanar G) :
    IsPlanar (G.comap f) :=
  ⟨fun h5 => h.1 (h5.comap f), fun h33 => h.2 (h33.comap f)⟩

lemma HasMinor.iso_right {V W₁ W₂ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₂ ≃g H₁) (h : HasMinor G H₁) :
    HasMinor G H₂ := by
  rcases h with ⟨B, hdisj, hconn, hadj⟩
  refine ⟨fun w => B (e w), ?_, fun w => hconn (e w), ?_⟩
  · intro w₁ w₂ hne
    exact hdisj (e.injective.ne hne)
  · intro w₁ w₂ hw
    exact hadj (e.map_rel_iff.mpr hw)

/-! ### Deleting a single edge -/

def deleteOneEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨fun _ _ => by
    rintro ⟨hab, hne⟩
    refine ⟨hab.symm, ?_⟩
    tauto⟩
  loopless := ⟨fun a ha => G.loopless.irrefl a ha.1⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (deleteOneEdge G u v).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))))

lemma deleteOneEdge_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    deleteOneEdge G u v ≤ G :=
  fun _ _ h => h.1

lemma neighborFinset_deleteOneEdge_u {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (deleteOneEdge G u v).neighborFinset u = (G.neighborFinset u).erase v := by
  have hunv : u ≠ v := G.ne_of_adj huv
  ext x
  simp only [mem_erase, mem_neighborFinset]
  dsimp only [deleteOneEdge]
  constructor
  · rintro ⟨hux, hnot⟩
    exact ⟨fun hxv => hnot (Or.inl ⟨rfl, hxv⟩), hux⟩
  · rintro ⟨hxv, hux⟩
    refine ⟨hux, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨huv', _⟩)
    · exact hxv rfl
    · exact hunv huv'

lemma neighborFinset_deleteOneEdge_v {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (deleteOneEdge G u v).neighborFinset v = (G.neighborFinset v).erase u := by
  have hunv : u ≠ v := G.ne_of_adj huv
  ext x
  simp only [mem_erase, mem_neighborFinset]
  dsimp only [deleteOneEdge]
  constructor
  · rintro ⟨hvx, hnot⟩
    exact ⟨fun hxu => hnot (Or.inr ⟨rfl, hxu⟩), hvx⟩
  · rintro ⟨hxu, hvx⟩
    refine ⟨hvx, ?_⟩
    rintro (⟨hvu, _⟩ | ⟨_, rfl⟩)
    · exact hunv hvu.symm
    · exact hxu rfl

lemma neighborFinset_deleteOneEdge_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (deleteOneEdge G u v).neighborFinset w = G.neighborFinset w := by
  ext x
  simp only [mem_neighborFinset]
  dsimp only [deleteOneEdge]
  constructor
  · exact fun h => h.1
  · intro hwx
    refine ⟨hwx, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hwu rfl
    · exact hwv rfl

lemma card_edgeFinset_deleteOneEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (deleteOneEdge G u v).edgeFinset.card + 1 = G.edgeFinset.card := by
  have hunv : u ≠ v := G.ne_of_adj huv
  let G' := deleteOneEdge G u v
  have hdu : G'.degree u + 1 = G.degree u := by
    simp only [G', degree, neighborFinset_deleteOneEdge_u G huv]
    exact card_erase_add_one ((G.mem_neighborFinset u v).mpr huv)
  have hdv : G'.degree v + 1 = G.degree v := by
    simp only [G', degree, neighborFinset_deleteOneEdge_v G huv]
    exact card_erase_add_one ((G.mem_neighborFinset v u).mpr huv.symm)
  have hdo : ∀ w : V, w ≠ u → w ≠ v → G'.degree w = G.degree w := by
    intro w hwu hwv
    simp only [G', degree, neighborFinset_deleteOneEdge_other G hwu hwv]
  have hsumG : ∑ x : V, G.degree x = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsumG' : ∑ x : V, G'.degree x = 2 * G'.edgeFinset.card :=
    G'.sum_degrees_eq_twice_card_edges
  have hsplit : ∀ f : V → ℕ,
      ∑ x : V, f x = f u + f v + ∑ x ∈ (univ.erase u).erase v, f x := by
    intro f
    have h1 : ∑ x : V, f x = f u + ∑ x ∈ univ.erase u, f x :=
      (add_sum_erase univ f (mem_univ u)).symm
    have hvmem : v ∈ univ.erase u := mem_erase.mpr ⟨hunv.symm, mem_univ v⟩
    have h2 : ∑ x ∈ univ.erase u, f x = f v + ∑ x ∈ (univ.erase u).erase v, f x :=
      (add_sum_erase (univ.erase u) f hvmem).symm
    omega
  have hrest : ∑ x ∈ (univ.erase u).erase v, G'.degree x =
      ∑ x ∈ (univ.erase u).erase v, G.degree x := by
    refine sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := (mem_erase.mp hx).1
    have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
    exact hdo x hxu hxv
  have h1 := hsplit (fun x => G.degree x)
  have h2 := hsplit (fun x => G'.degree x)
  change G'.edgeFinset.card + 1 = G.edgeFinset.card
  omega

lemma exists_adj_of_edgeFinset_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 < G.edgeFinset.card) :
    ∃ u v : V, G.Adj u v := by
  by_contra! hno
  have hdeg : ∀ u : V, G.degree u = 0 := by
    intro u
    rw [degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    exact hno u v ((G.mem_neighborFinset u v).mp hv)
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hzero : ∑ x : V, G.degree x = 0 := sum_eq_zero fun x _ => hdeg x
  omega

lemma exists_subgraph_card_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, k ≤ G.edgeFinset.card →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧ @card _ G'.edgeFinset = k := by
  intro k hk
  suffices ∀ d : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = k + d →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ H ∧ G'.edgeFinset.card = k by
    obtain ⟨G', hdec, hle, hcard⟩ := this (G.edgeFinset.card - k) G (by omega)
    exact ⟨G', hdec, hle, hcard⟩
  intro d
  induction d with
  | zero =>
    intro H _ hH
    exact ⟨H, inferInstance, le_rfl, by omega⟩
  | succ d ih =>
    intro H _ hH
    have hpos : 0 < H.edgeFinset.card := by omega
    obtain ⟨u, v, huv⟩ := exists_adj_of_edgeFinset_pos H hpos
    have hcard₁ : (deleteOneEdge H u v).edgeFinset.card = k + d := by
      have := card_edgeFinset_deleteOneEdge H huv
      omega
    obtain ⟨G', hdec, hle, hcard⟩ := ih (deleteOneEdge H u v) hcard₁
    refine ⟨G', hdec, ?_, hcard⟩
    exact hle.trans (deleteOneEdge_le H u v)

/-! ### Edge contraction `contractEdge G u v` -/

def contractProj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (z : V) : {x : V // x ≠ v} :=
  if h : z = v then ⟨u, G.ne_of_adj huv⟩ else ⟨z, h⟩

def contractEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    SimpleGraph {x : V // x ≠ v} where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj x.1 v))
  symm := ⟨fun _ _ => by
    rintro ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | ⟨hx, hv⟩ | ⟨hy, hv⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨hx, hv.symm⟩)
    · exact Or.inr (Or.inl ⟨hy, hv.symm⟩)⟩
  loopless := ⟨fun x hx => hx.1 rfl⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (contractEdge G u v).Adj :=
  fun x y => inferInstanceAs (Decidable
    (x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj x.1 v))))

lemma contractEdge_adj_lifts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {x y : {z : V // z ≠ v}} (hxy : (contractEdge G u v).Adj x y) :
    ∃ a b : V, contractProj huv a = x ∧ contractProj huv b = y ∧ G.Adj a b := by
  rcases hxy with ⟨_, h1 | ⟨hx, hv⟩ | ⟨hy, hv⟩⟩
  · refine ⟨x.1, y.1, ?_, ?_, h1⟩
    · simp [contractProj, x.2]
    · simp [contractProj, y.2]
  · refine ⟨v, y.1, ?_, ?_, hv⟩
    · ext; simp [contractProj, hx]
    · simp [contractProj, y.2]
  · refine ⟨x.1, v, ?_, ?_, hv⟩
    · simp [contractProj, x.2]
    · ext; simp [contractProj, hy]

lemma reachable_same_fiber {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {S : Set {z : V // z ≠ v}}
    {a b : ↑(contractProj huv ⁻¹' S)} (hEq : contractProj huv a.1 = contractProj huv b.1) :
    (G.induce (contractProj huv ⁻¹' S)).Reachable a b := by
  by_cases ha : a.1 = v
  · by_cases hb : b.1 = v
    · have : a = b := Subtype.ext (ha.trans hb.symm)
      subst this; exact Reachable.refl _
    · have hbu : b.1 = u := by
        have := congrArg Subtype.val hEq
        simp [contractProj, ha, hb] at this
        exact this.symm
      have hadj : (G.induce (contractProj huv ⁻¹' S)).Adj a b := by
        change G.Adj a.1 b.1
        rw [ha, hbu]; exact huv.symm
      exact hadj.reachable
  · by_cases hb : b.1 = v
    · have hau : a.1 = u := by
        have := congrArg Subtype.val hEq
        simp [contractProj, ha, hb] at this
        exact this
      have hadj : (G.induce (contractProj huv ⁻¹' S)).Adj a b := by
        change G.Adj a.1 b.1
        rw [hau, hb]; exact huv
      exact hadj.reachable
    · have hab : a.1 = b.1 := by
        have := congrArg Subtype.val hEq
        simp [contractProj, ha, hb] at this
        exact this
      have : a = b := Subtype.ext hab
      subst this; exact Reachable.refl _

lemma HasMinor.of_contractEdge {V W : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V} (huv : G.Adj u v)
    (h : HasMinor (contractEdge G u v) H) : HasMinor G H := by
  rcases h with ⟨B', hdisj', hconn', hadj'⟩
  let π := contractProj huv
  refine ⟨fun w => π ⁻¹' B' w, ?_, ?_, ?_⟩
  · intro w₁ w₂ hne
    exact (hdisj' hne).preimage π
  · intro w
    have hne : Nonempty ↑(π ⁻¹' B' w) := by
      obtain ⟨⟨x, hx⟩⟩ := (hconn' w).nonempty
      have hπx : π x.1 = x := by simp [π, contractProj, x.2]
      exact ⟨⟨x.1, by simp [Set.mem_preimage, hπx, hx]⟩⟩
    refine { preconnected := fun a b => ?_, nonempty := hne }
    have ha' : π a.1 ∈ B' w := a.2
    have hb' : π b.1 ∈ B' w := b.2
    obtain ⟨p⟩ := (hconn' w).preconnected ⟨π a.1, ha'⟩ ⟨π b.1, hb'⟩
    have hwalk : ∀ {x y : ↑(B' w)},
        ((contractEdge G u v).induce (B' w)).Walk x y →
        ∀ (a₀ b₀ : ↑(π ⁻¹' B' w)), π a₀.1 = x.1 → π b₀.1 = y.1 →
          (G.induce (π ⁻¹' B' w)).Reachable a₀ b₀ := by
      intro x y pw
      induction pw with
      | nil =>
        intro a₀ b₀ ha₀ hb₀
        exact reachable_same_fiber huv (ha₀.trans hb₀.symm)
      | @cons x y z hxy rest ih =>
        intro a₀ b₀ ha₀ hb₀
        obtain ⟨c, d, hc, hd, hcd⟩ := contractEdge_adj_lifts huv hxy
        have hc_mem : c ∈ π ⁻¹' B' w := by simp [Set.mem_preimage, π, hc, x.2]
        have hd_mem : d ∈ π ⁻¹' B' w := by simp [Set.mem_preimage, π, hd, y.2]
        have h1 : (G.induce (π ⁻¹' B' w)).Reachable a₀ ⟨c, hc_mem⟩ :=
          reachable_same_fiber huv (ha₀.trans hc.symm)
        have h2 : (G.induce (π ⁻¹' B' w)).Reachable ⟨c, hc_mem⟩ ⟨d, hd_mem⟩ :=
          Adj.reachable hcd
        have h3 : (G.induce (π ⁻¹' B' w)).Reachable ⟨d, hd_mem⟩ b₀ :=
          ih ⟨d, hd_mem⟩ b₀ hd hb₀
        exact (h1.trans h2).trans h3
    exact hwalk p a b rfl rfl
  · intro w₁ w₂ hw
    rcases hadj' hw with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
    obtain ⟨a, b, ha, hb, hab⟩ := contractEdge_adj_lifts huv hx12
    exact ⟨a, by simp [Set.mem_preimage, π, ha, hx₁],
           b, by simp [Set.mem_preimage, π, hb, hx₂], hab⟩

lemma card_edgeFinset_contractEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.edgeFinset.card =
      (contractEdge G u v).edgeFinset.card + 1 +
        (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have hunv : u ≠ v := G.ne_of_adj huv
  let G' := contractEdge G u v
  let u' : {z : V // z ≠ v} := ⟨u, hunv⟩
  let C := G.neighborFinset u ∩ G.neighborFinset v
  -- 1. Degree of u' in G'
  have hdeg_u' : G'.degree u' + 2 + C.card = G.degree u + G.degree v := by
    let S := (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u
    have hbij : G'.neighborFinset u' =
        univ.filter (fun y : {z : V // z ≠ v} => y.1 ∈ S) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, S, mem_union, mem_erase, G', u', mem_neighborFinset]
      dsimp only [contractEdge]
      constructor
      · rintro ⟨hy, h1 | ⟨_, hv⟩ | ⟨hyu, _⟩⟩
        · exact Or.inl ⟨y.2, h1⟩
        · exact Or.inr ⟨fun hyu => hy (Subtype.ext hyu).symm, hv⟩
        · exact False.elim (hy (Subtype.ext hyu).symm)
      · intro hmem
        have hyu : y ≠ u' := by
          intro hEq
          rcases hmem with ⟨_, huu⟩ | ⟨hyu', _⟩
          · rw [hEq] at huu; exact G.loopless.irrefl u huu
          · rw [hEq] at hyu'; exact hyu' rfl
        refine ⟨hyu.symm, ?_⟩
        rcases hmem with ⟨_, huy⟩ | ⟨_, hvy⟩
        · exact Or.inl huy
        · exact Or.inr (Or.inl ⟨rfl, hvy⟩)
    have hcardS : (univ.filter (fun y : {z : V // z ≠ v} => y.1 ∈ S)).card = S.card := by
      refine card_bij (fun y _ => y.1) (fun y hy => (mem_filter.mp hy).2)
        (fun a _ b _ h => Subtype.ext h) ?_
      intro z hz
      have hzv : z ≠ v := by
        rcases mem_union.mp hz with h1 | h2
        · exact (mem_erase.mp h1).1
        · exact G.ne_of_adj ((G.mem_neighborFinset v z).mp (mem_erase.mp h2).2) |>.symm
      exact ⟨⟨z, hzv⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
    have hinter : (G.neighborFinset u).erase v ∩ (G.neighborFinset v).erase u = C := by
      ext z
      simp only [mem_inter, mem_erase, mem_neighborFinset, C]
      constructor
      · rintro ⟨⟨_, huz⟩, ⟨_, hvz⟩⟩; exact ⟨huz, hvz⟩
      · rintro ⟨huz, hvz⟩
        exact ⟨⟨(G.ne_of_adj hvz).symm, huz⟩, ⟨(G.ne_of_adj huz).symm, hvz⟩⟩
    have hu_er : ((G.neighborFinset u).erase v).card + 1 = G.degree u := by
      rw [degree]
      exact card_erase_add_one ((G.mem_neighborFinset u v).mpr huv)
    have hv_er : ((G.neighborFinset v).erase u).card + 1 = G.degree v := by
      rw [degree]
      exact card_erase_add_one ((G.mem_neighborFinset v u).mpr huv.symm)
    have hunion := card_union_add_card_inter
      ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u)
    rw [hinter] at hunion
    have hgu : G'.degree u' = S.card := by
      rw [degree, hbij, hcardS]
    dsimp only [S] at hgu
    omega
  -- 2. Degree of x != u' in G'
  have hdeg_other : ∀ x : {z : V // z ≠ v}, x ≠ u' →
      G'.degree x + (if x.1 ∈ C then 1 else 0) = G.degree x.1 := by
    intro x hxu
    have hxu1 : x.1 ≠ u := fun h => hxu (Subtype.ext h)
    by_cases hxv : G.Adj x.1 v
    · have hu'_mem : u' ∈ G'.neighborFinset x := by
        rw [mem_neighborFinset]
        exact ⟨hxu, Or.inr (Or.inr ⟨rfl, hxv⟩)⟩
      by_cases hxu_adj : G.Adj x.1 u
      · have hxC : x.1 ∈ C := mem_inter.mpr
          ⟨(G.mem_neighborFinset u x.1).mpr hxu_adj.symm,
           (G.mem_neighborFinset v x.1).mpr hxv.symm⟩
        simp only [hxC, ↓reduceIte]
        have hcard_eq : G'.degree x = ((G.neighborFinset x.1).erase v).card := by
          rw [degree]
          refine card_bij (fun y _ => y.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
          · intro y hy
            rw [mem_neighborFinset] at hy
            rw [mem_erase, mem_neighborFinset]
            refine ⟨y.2, ?_⟩
            rcases hy.2 with h1 | ⟨h1, _⟩ | ⟨hy1, _⟩
            · exact h1
            · exact False.elim (hxu1 h1)
            · rw [hy1]; exact hxu_adj
          · intro z hz
            rcases mem_erase.mp hz with ⟨hzv, hxz⟩
            rw [mem_neighborFinset] at hxz
            refine ⟨⟨z, hzv⟩, ?_, rfl⟩
            rw [mem_neighborFinset]
            exact ⟨fun h => G.ne_of_adj hxz (congrArg Subtype.val h), Or.inl hxz⟩
        have her := card_erase_add_one ((G.mem_neighborFinset x.1 v).mpr hxv)
        rw [hcard_eq, degree]; exact her
      · have hxC : x.1 ∉ C := by
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
          intro h; exact hxu_adj h.1.symm
        simp only [hxC, ↓reduceIte, add_zero]
        have h1 : ((G'.neighborFinset x).erase u').card =
            ((G.neighborFinset x.1).erase v).card := by
          refine card_bij (fun y _ => y.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
          · intro y hy
            rcases mem_erase.mp hy with ⟨hyu', hyadj⟩
            rw [mem_neighborFinset] at hyadj
            rw [mem_erase, mem_neighborFinset]
            refine ⟨y.2, ?_⟩
            rcases hyadj.2 with h1 | ⟨h1, _⟩ | ⟨hy1, _⟩
            · exact h1
            · exact False.elim (hxu1 h1)
            · exact False.elim (hyu' (Subtype.ext hy1))
          · intro z hz
            rcases mem_erase.mp hz with ⟨hzv, hxz⟩
            rw [mem_neighborFinset] at hxz
            have hzu : z ≠ u := fun h => hxu_adj (h ▸ hxz)
            refine ⟨⟨z, hzv⟩, ?_, rfl⟩
            rw [mem_erase, mem_neighborFinset]
            exact ⟨fun h => hzu (congrArg Subtype.val h),
              ⟨fun h => G.ne_of_adj hxz (congrArg Subtype.val h), Or.inl hxz⟩⟩
        have her1 := card_erase_add_one hu'_mem
        have her2 := card_erase_add_one ((G.mem_neighborFinset x.1 v).mpr hxv)
        change G'.degree x = G.degree x.1
        rw [degree, degree]; omega
    · have hxC : x.1 ∉ C := by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        intro h; exact hxv h.2.symm
      simp only [hxC, ↓reduceIte, add_zero, degree]
      refine card_bij (fun y _ => y.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
      · intro y hy
        rw [mem_neighborFinset] at hy ⊢
        rcases hy.2 with h1 | ⟨h1, _⟩ | ⟨_, hv'⟩
        · exact h1
        · exact False.elim (hxu1 h1)
        · exact False.elim (hxv hv')
      · intro z hz
        rw [mem_neighborFinset] at hz
        have hzv : z ≠ v := fun h => hxv (h ▸ hz)
        refine ⟨⟨z, hzv⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        exact ⟨fun h => G.ne_of_adj hz (congrArg Subtype.val h), Or.inl hz⟩
  -- 3. Sum over all vertices
  have hsumG := G.sum_degrees_eq_twice_card_edges
  have hsumG' := G'.sum_degrees_eq_twice_card_edges
  have hsplitG' : ∑ x : {z : V // z ≠ v}, G'.degree x =
      G'.degree u' + ∑ x ∈ univ.erase u', G'.degree x :=
    (add_sum_erase univ (fun x => G'.degree x) (mem_univ u')).symm
  have hC_sub : ∀ z ∈ C, z ≠ u ∧ z ≠ v := by
    intro z hz
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    exact ⟨(G.ne_of_adj hz.1).symm, (G.ne_of_adj hz.2).symm⟩
  have hsumC : ∑ x ∈ univ.erase u', (if x.1 ∈ C then (1 : ℕ) else 0) = C.card := by
    rw [sum_boole]
    refine card_bij (fun y _ => y.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
    · intro y hy; exact (mem_filter.mp hy).2
    · intro z hz
      obtain ⟨hzu, hzv⟩ := hC_sub z hz
      refine ⟨⟨z, hzv⟩, ?_, rfl⟩
      rw [mem_filter, mem_erase]
      exact ⟨⟨fun h => hzu (congrArg Subtype.val h), mem_univ _⟩, hz⟩
  have hsum_rest : ∑ x ∈ univ.erase u', G'.degree x + C.card =
      ∑ x ∈ univ.erase u', G.degree x.1 := by
    rw [← hsumC, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    exact hdeg_other x (mem_erase.mp hx).1
  have hsplitG : ∑ z : V, G.degree z =
      G.degree u + G.degree v + ∑ x ∈ univ.erase u', G.degree x.1 := by
    have h1 : ∑ z : V, G.degree z = G.degree v + ∑ z ∈ univ.erase v, G.degree z :=
      (add_sum_erase univ (fun z => G.degree z) (mem_univ v)).symm
    have hbij2 : ∑ x : {z : V // z ≠ v}, G.degree x.1 = ∑ z ∈ univ.erase v, G.degree z :=
      sum_bij (fun x _ => x.1) (fun x _ => mem_erase.mpr ⟨x.2, mem_univ _⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (mem_erase.mp hz).1⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have h2 : ∑ x : {z : V // z ≠ v}, G.degree x.1 =
        G.degree u + ∑ x ∈ univ.erase u', G.degree x.1 :=
      (add_sum_erase univ (fun x : {z : V // z ≠ v} => G.degree x.1) (mem_univ u')).symm
    omega
  change G.edgeFinset.card = G'.edgeFinset.card + 1 + C.card
  omega

/-! ### Neighborhood suspension for `completeGraph` minors -/

lemma hasMinor_completeGraph_succ_of_neighborSet {V : Type*} {G : SimpleGraph V}
    (v : V) {m : ℕ}
    (h : HasMinor (G.induce (G.neighborSet v)) (completeGraph (Fin m))) :
    HasMinor G (completeGraph (Fin (m + 1))) := by
  rcases h with ⟨B, hdisj, hconn, hadj⟩
  let B' : Fin (m + 1) → Set V := Fin.cases ({v} : Set V) (fun i => Subtype.val '' B i)
  refine ⟨B', ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (hij rfl)
      | succ j =>
        simp only [B', Fin.cases_zero, Fin.cases_succ, Set.disjoint_singleton_left]
        rintro ⟨⟨w, hw⟩, _, hEq⟩
        exact G.ne_of_adj hw hEq.symm
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [B', Fin.cases_zero, Fin.cases_succ, Set.disjoint_singleton_right]
        rintro ⟨⟨w, hw⟩, _, hEq⟩
        exact G.ne_of_adj hw hEq.symm
      | succ j =>
        simp only [B', Fin.cases_succ]
        have hij' : i ≠ j := fun h => hij (congrArg Fin.succ h)
        exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij')
  · intro i
    induction i using Fin.cases with
    | zero =>
      simp only [B', Fin.cases_zero]
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v, Set.mem_singleton v⟩⟩ }
      have : a = b := Subtype.ext (a.2.trans b.2.symm)
      subst this; exact Reachable.refl _
    | succ i =>
      simp only [B', Fin.cases_succ]
      have hne : Nonempty ↑(Subtype.val '' B i) := by
        obtain ⟨⟨x, hx⟩⟩ := (hconn i).nonempty
        exact ⟨⟨x.1, Set.mem_image_of_mem Subtype.val hx⟩⟩
      refine { preconnected := fun a b => ?_, nonempty := hne }
      rcases a with ⟨_, x, hx, rfl⟩
      rcases b with ⟨_, y, hy, rfl⟩
      obtain ⟨p⟩ := (hconn i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
      let g : ((G.induce (G.neighborSet v)).induce (B i)) →g
          (G.induce (Subtype.val '' B i)) :=
        { toFun := fun z => ⟨z.1.1, Set.mem_image_of_mem Subtype.val z.2⟩
          map_rel' := fun {_ _} hab => hab }
      exact ⟨p.map g⟩
  · intro i j hij
    have hne : i ≠ j := hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (hne rfl)
      | succ j =>
        simp only [B', Fin.cases_zero, Fin.cases_succ]
        obtain ⟨⟨x, hx⟩⟩ := (hconn j).nonempty
        exact ⟨v, Set.mem_singleton v, x.1, Set.mem_image_of_mem Subtype.val hx, x.2⟩
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [B', Fin.cases_zero, Fin.cases_succ]
        obtain ⟨⟨x, hx⟩⟩ := (hconn i).nonempty
        exact ⟨x.1, Set.mem_image_of_mem Subtype.val hx, v, Set.mem_singleton v, x.2.symm⟩
      | succ j =>
        simp only [B', Fin.cases_succ]
        have hij' : (completeGraph (Fin m)).Adj i j := fun h => hne (congrArg Fin.succ h)
        rcases hadj hij' with ⟨u₁, hu₁, u₂, hu₂, hu⟩
        exact ⟨u₁.1, Set.mem_image_of_mem Subtype.val hu₁,
               u₂.1, Set.mem_image_of_mem Subtype.val hu₂, hu⟩

lemma degree_induce_neighborSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [Fintype (G.neighborSet v)]
    [DecidableRel (G.induce (G.neighborSet v)).Adj]
    (u : G.neighborSet v) :
    (G.induce (G.neighborSet v)).degree u =
      (G.neighborFinset u.1 ∩ G.neighborFinset v).card := by
  rw [degree]
  refine card_bij (fun w _ => w.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
  · intro w hw
    rw [mem_neighborFinset] at hw
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    exact ⟨hw, w.2⟩
  · intro z hz
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    refine ⟨⟨z, hz.2⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hz.1

lemma card_neighborSet_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [Fintype (G.neighborSet v)] :
    Fintype.card (G.neighborSet v) = G.degree v := by
  rw [degree, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun (x : G.neighborSet v) =>
        (⟨x.1, (G.mem_neighborFinset v x.1).mpr x.2⟩ : G.neighborFinset v)
      invFun := fun (x : G.neighborFinset v) =>
        (⟨x.1, (G.mem_neighborFinset v x.1).mp x.2⟩ : G.neighborSet v)
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {z : V // z ≠ v} = Fintype.card V - 1 := by
  have h1 : (univ.filter (fun z : V => z ≠ v)) = univ.erase v := by
    ext z; simp [mem_erase, and_comm]
  rw [Fintype.card_subtype, h1, card_erase_of_mem (mem_univ v), card_univ]

/-! ### Three-stage Mader edge bounds for `K₃`-, `K₄`-, and `K₅`-minor-free graphs -/

/-- Every `K₃`-minor-free graph on `n ≥ 1` vertices has at most `n - 1` edges. -/
theorem card_edgeFinset_le_of_no_K3_minor :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      ¬ HasMinor G (completeGraph (Fin 3)) →
      G.edgeFinset.card ≤ n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ _ G _ hcard hno
    by_cases hsmall : n ≤ 2
    · have hchoose := G.card_edgeFinset_le_card_choose_two
      rw [hcard] at hchoose
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · have hc : (1 : ℕ).choose 2 = 0 := by decide
        omega
      · have hc : (2 : ℕ).choose 2 = 1 := by decide
        omega
    · by_contra! hgt
      have hpos : 0 < G.edgeFinset.card := by omega
      obtain ⟨u, v, huv⟩ := exists_adj_of_edgeFinset_pos G hpos
      have hno' : ¬ HasMinor (contractEdge G u v) (completeGraph (Fin 3)) :=
        fun hm => hno (hm.of_contractEdge huv)
      have hcard' : Fintype.card {z : V // z ≠ v} = n - 1 := by
        rw [card_subtype_ne, hcard]
      have hle' := ih (n - 1) (by omega) (by omega) (contractEdge G u v) hcard' hno'
      have hce := card_edgeFinset_contractEdge G huv
      have hinter_pos : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
      obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      apply hno
      have hunv : u ≠ v := G.ne_of_adj huv
      have huw : u ≠ w := G.ne_of_adj hw.1
      have hvw : v ≠ w := G.ne_of_adj hw.2
      let f : Fin 3 → V := ![u, v, w]
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
      refine ⟨fun i => {f i}, ?_, ?_, ?_⟩
      · intro i j hij
        simp [hfinj.ne hij]
      · intro i
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨f i, Set.mem_singleton _⟩⟩ }
        have : a = b := Subtype.ext (a.2.trans b.2.symm)
        subst this; exact Reachable.refl _
      · intro i j hij
        refine ⟨f i, rfl, f j, rfl, ?_⟩
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact huv
        · exact hw.1
        · exact huv.symm
        · exact hw.2
        · exact hw.1.symm
        · exact hw.2.symm

/-- Every `K₄`-minor-free graph on `n ≥ 2` vertices has at most `2n - 3` edges. -/
theorem card_edgeFinset_le_of_no_K4_minor :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      ¬ HasMinor G (completeGraph (Fin 4)) →
      G.edgeFinset.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ _ G _ hcard hno
    by_cases hsmall : n ≤ 3
    · have hchoose := G.card_edgeFinset_le_card_choose_two
      rw [hcard] at hchoose
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl
      · have hc : (2 : ℕ).choose 2 = 1 := by decide
        omega
      · have hc : (3 : ℕ).choose 2 = 3 := by decide
        omega
    · by_contra! hgt
      obtain ⟨G₀, hdec₀, hle₀, hcardE₀⟩ :=
        exists_subgraph_card_edgeFinset_eq G (2 * n - 2) (by omega)
      let _ : DecidableRel G₀.Adj := hdec₀
      have hno₀ : ¬ HasMinor G₀ (completeGraph (Fin 4)) := fun hm => hno (hm.mono hle₀)
      have hcommon : ∀ {a b : V}, G₀.Adj a b →
          2 ≤ (G₀.neighborFinset a ∩ G₀.neighborFinset b).card := by
        intro a b hab
        have hno' : ¬ HasMinor (contractEdge G₀ a b) (completeGraph (Fin 4)) :=
          fun hm => hno₀ (hm.of_contractEdge hab)
        have hcard' : Fintype.card {z : V // z ≠ b} = n - 1 := by
          rw [card_subtype_ne, hcard]
        have hle' := ih (n - 1) (by omega) (by omega) (contractEdge G₀ a b) hcard' hno'
        have hce := card_edgeFinset_contractEdge G₀ hab
        omega
      have hpos : 0 < G₀.edgeFinset.card := by omega
      obtain ⟨u, v, huv⟩ := exists_adj_of_edgeFinset_pos G₀ hpos
      let H := G₀.induce (G₀.neighborSet v)
      have hnoH : ¬ HasMinor H (completeGraph (Fin 3)) :=
        fun hm => hno₀ (hasMinor_completeGraph_succ_of_neighborSet v hm)
      let m := Fintype.card (G₀.neighborSet v)
      have hm_eq : m = G₀.degree v := card_neighborSet_eq_degree G₀ v
      have hu_in : u ∈ G₀.neighborFinset v := (G₀.mem_neighborFinset v u).mpr huv.symm
      have hm_ge : 3 ≤ m := by
        have hsub : G₀.neighborFinset u ∩ G₀.neighborFinset v ⊆
            (G₀.neighborFinset v).erase u := by
          intro z hz
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
          rw [mem_erase, mem_neighborFinset]
          exact ⟨(G₀.ne_of_adj hz.1).symm, hz.2⟩
        have h1 := card_le_card hsub
        have h2 := card_erase_add_one hu_in
        have h3 := hcommon huv
        rw [hm_eq, degree]
        omega
      have hEH_le : H.edgeFinset.card ≤ m - 1 :=
        card_edgeFinset_le_of_no_K3_minor m (by omega) H rfl hnoH
      have hdegH : ∀ x : G₀.neighborSet v, 2 ≤ H.degree x := by
        intro x
        rw [degree_induce_neighborSet G₀ v x]
        exact hcommon x.2.symm
      have hsumH : 2 * m ≤ ∑ x : G₀.neighborSet v, H.degree x := by
        calc 2 * m = ∑ _x : G₀.neighborSet v, 2 := by
              simp [m, mul_comm]
          _ ≤ ∑ x : G₀.neighborSet v, H.degree x :=
              sum_le_sum fun x _ => hdegH x
      have h2E := H.sum_degrees_eq_twice_card_edges
      omega

/-- Every `K₅`-minor-free graph on `n ≥ 3` vertices has at most `3n - 6` edges (Mader's theorem). -/
theorem card_edgeFinset_le_of_no_K5_minor :
    ∀ (n : ℕ), 3 ≤ n →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      ¬ HasMinor G (completeGraph (Fin 5)) →
      G.edgeFinset.card ≤ 3 * n - 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ _ G _ hcard hno
    by_cases hsmall : n ≤ 4
    · have hchoose := G.card_edgeFinset_le_card_choose_two
      rw [hcard] at hchoose
      have : n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl
      · have hc : (3 : ℕ).choose 2 = 3 := by decide
        omega
      · have hc : (4 : ℕ).choose 2 = 6 := by decide
        omega
    · by_contra! hgt
      obtain ⟨G₀, hdec₀, hle₀, hcardE₀⟩ :=
        exists_subgraph_card_edgeFinset_eq G (3 * n - 5) (by omega)
      let _ : DecidableRel G₀.Adj := hdec₀
      have hno₀ : ¬ HasMinor G₀ (completeGraph (Fin 5)) := fun hm => hno (hm.mono hle₀)
      -- 1. No vertex of G₀ is isolated
      have hnoniso : ∀ v : V, 0 < G₀.degree v := by
        intro v
        by_contra hzero
        have hv0 : G₀.degree v = 0 := by omega
        let emb : {z : V // z ≠ v} ↪ V := Function.Embedding.subtype _
        let G₁ := G₀.comap emb
        have hno₁ : ¬ HasMinor G₁ (completeGraph (Fin 5)) :=
          fun hm => hno₀ (hm.comap emb)
        have hcard₁ : Fintype.card {z : V // z ≠ v} = n - 1 := by
          rw [card_subtype_ne, hcard]
        have hdeg_eq : ∀ x : {z : V // z ≠ v}, G₁.degree x = G₀.degree x.1 := by
          intro x
          rw [degree, degree]
          refine card_bij (fun y _ => y.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            exact hy
          · intro z hz
            rw [mem_neighborFinset] at hz
            have hzv : z ≠ v := by
              intro hEq; subst hEq
              have : x.1 ∈ G₀.neighborFinset z := (G₀.mem_neighborFinset z x.1).mpr hz.symm
              have : 0 < G₀.degree z := card_pos.mpr ⟨x.1, this⟩
              omega
            refine ⟨⟨z, hzv⟩, ?_, rfl⟩
            rw [mem_neighborFinset]
            exact hz
        have hsum₁ : 2 * G₁.edgeFinset.card = 2 * G₀.edgeFinset.card := by
          rw [← G₁.sum_degrees_eq_twice_card_edges, ← G₀.sum_degrees_eq_twice_card_edges]
          rw [(add_sum_erase univ (fun z => G₀.degree z) (mem_univ v)).symm, hv0, zero_add]
          calc ∑ x : {z : V // z ≠ v}, G₁.degree x
              = ∑ x : {z : V // z ≠ v}, G₀.degree x.1 :=
                  sum_congr rfl fun x _ => hdeg_eq x
            _ = ∑ z ∈ univ.erase v, G₀.degree z :=
                  sum_bij (fun x _ => x.1) (fun x _ => mem_erase.mpr ⟨x.2, mem_univ _⟩)
                    (fun a _ b _ h => Subtype.ext h)
                    (fun z hz => ⟨⟨z, (mem_erase.mp hz).1⟩, mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
        have hle₁ := ih (n - 1) (by omega) (by omega) G₁ hcard₁ hno₁
        omega
      -- 2. Every edge of G₀ has at least 3 common neighbors
      have hcommon : ∀ {a b : V}, G₀.Adj a b →
          3 ≤ (G₀.neighborFinset a ∩ G₀.neighborFinset b).card := by
        intro a b hab
        have hno' : ¬ HasMinor (contractEdge G₀ a b) (completeGraph (Fin 5)) :=
          fun hm => hno₀ (hm.of_contractEdge hab)
        have hcard' : Fintype.card {z : V // z ≠ b} = n - 1 := by
          rw [card_subtype_ne, hcard]
        have hle' := ih (n - 1) (by omega) (by omega) (contractEdge G₀ a b) hcard' hno'
        have hce := card_edgeFinset_contractEdge G₀ hab
        omega
      -- 3. Every vertex of G₀ has degree ≥ 6
      have hdeg6 : ∀ v : V, 6 ≤ G₀.degree v := by
        intro v
        obtain ⟨u, hu⟩ := card_pos.mp (hnoniso v)
        have huv : G₀.Adj u v := ((G₀.mem_neighborFinset v u).mp hu).symm
        let H := G₀.induce (G₀.neighborSet v)
        have hnoH : ¬ HasMinor H (completeGraph (Fin 4)) :=
          fun hm => hno₀ (hasMinor_completeGraph_succ_of_neighborSet v hm)
        let m := Fintype.card (G₀.neighborSet v)
        have hm_eq : m = G₀.degree v := card_neighborSet_eq_degree G₀ v
        have hm_ge : 4 ≤ m := by
          have hsub : G₀.neighborFinset u ∩ G₀.neighborFinset v ⊆
              (G₀.neighborFinset v).erase u := by
            intro z hz
            rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
            rw [mem_erase, mem_neighborFinset]
            exact ⟨(G₀.ne_of_adj hz.1).symm, hz.2⟩
          have h1 := card_le_card hsub
          have h2 := card_erase_add_one hu
          have h3 := hcommon huv
          rw [hm_eq, degree]
          omega
        have hEH_le : H.edgeFinset.card ≤ 2 * m - 3 :=
          card_edgeFinset_le_of_no_K4_minor m (by omega) H rfl hnoH
        have hdegH : ∀ x : G₀.neighborSet v, 3 ≤ H.degree x := by
          intro x
          rw [degree_induce_neighborSet G₀ v x]
          exact hcommon x.2.symm
        have hsumH : 3 * m ≤ ∑ x : G₀.neighborSet v, H.degree x := by
          calc 3 * m = ∑ _x : G₀.neighborSet v, 3 := by
                simp [m, mul_comm]
            _ ≤ ∑ x : G₀.neighborSet v, H.degree x :=
                sum_le_sum fun x _ => hdegH x
        have h2E := H.sum_degrees_eq_twice_card_edges
        omega
      -- 4. Handshaking lemma on G₀ yields 2 * (3n - 5) ≥ 6n, contradiction!
      have hsumG₀ : 6 * n ≤ ∑ v : V, G₀.degree v := by
        calc 6 * n = ∑ _v : V, 6 := by simp [hcard, mul_comm]
          _ ≤ ∑ v : V, G₀.degree v := sum_le_sum fun v _ => hdeg6 v
      have h2EG₀ := G₀.sum_degrees_eq_twice_card_edges
      omega

theorem IsPlanar.card_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) (hG : IsPlanar G) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 :=
  card_edgeFinset_le_of_no_K5_minor (Fintype.card V) hV G rfl hG.1

/-! ### Lower bound on `HasPlanarDecomposition (completeGraph (Fin p)) k` -/

lemma ceil_add_two_div_six_eq (n : ℕ) :
    ⌈((n : ℚ) + 2) / 6⌉₊ = (n + 7) / 6 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h1 : (n : ℚ) + 2 ≤ 6 * (((n + 7) / 6 : ℕ) : ℚ) := by
      exact_mod_cast (show n + 2 ≤ 6 * ((n + 7) / 6) by omega)
    linarith
  · by_cases hk : (n + 7) / 6 = 0
    · omega
    · have hlt : ((((n + 7) / 6 - 1 : ℕ) : ℚ)) < ((n : ℚ) + 2) / 6 := by
        have h1 : 6 * (((n + 7) / 6 - 1 : ℕ) : ℚ) < (n : ℚ) + 2 := by
          exact_mod_cast (show 6 * ((n + 7) / 6 - 1) < n + 2 by omega)
        linarith
      have h2 : (n + 7) / 6 - 1 < ⌈((n : ℚ) + 2) / 6⌉₊ := Nat.lt_ceil.mpr hlt
      omega

theorem lower_bound_planar_decomposition_completeGraph {p k : ℕ} (hp : 2 ≤ p)
    (hdecomp : HasPlanarDecomposition (completeGraph (Fin p)) k) :
    ⌈((p : ℚ) + 2) / 6⌉₊ ≤ k := by
  rw [ceil_add_two_div_six_eq]
  rcases hdecomp with ⟨H, hplan, hsup⟩
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk0 : k = 0
    · subst hk0
      have hbot : (⨆ i : Fin 0, H i) = ⊥ := iSup_of_empty H
      rw [hbot] at hsup
      have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
      rw [← hsup] at hadj
      exact False.elim hadj
    · omega
  · have hp3 : 3 ≤ p := by omega
    classical
    have hdeg_le : ∀ v : Fin p, (completeGraph (Fin p)).degree v ≤ ∑ i : Fin k, (H i).degree v := by
      intro v
      have hsub : (completeGraph (Fin p)).neighborFinset v ⊆
          Finset.biUnion univ (fun i : Fin k => (H i).neighborFinset v) := by
        intro w hw
        rw [mem_neighborFinset, ← hsup, SimpleGraph.iSup_adj] at hw
        obtain ⟨i, hi⟩ := hw
        exact mem_biUnion.mpr ⟨i, mem_univ i, ((H i).mem_neighborFinset v w).mpr hi⟩
      calc (completeGraph (Fin p)).degree v
          ≤ (Finset.biUnion univ (fun i : Fin k => (H i).neighborFinset v)).card :=
              card_le_card hsub
        _ ≤ ∑ i ∈ univ, ((H i).neighborFinset v).card := card_biUnion_le
        _ = ∑ i : Fin k, (H i).degree v := rfl
    have hsum_top : p * (p - 1) ≤ 2 * ∑ i : Fin k, (H i).edgeFinset.card := by
      have hdeg_top : ∀ v : Fin p, (completeGraph (Fin p)).degree v = p - 1 := by
        intro v
        have hnf : (completeGraph (Fin p)).neighborFinset v = univ.erase v := by
          ext w; simp [ne_comm]
        rw [degree, hnf, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      have htop : ∑ v : Fin p, (completeGraph (Fin p)).degree v = p * (p - 1) := by
        simp [hdeg_top]
      calc p * (p - 1)
          = ∑ v : Fin p, (completeGraph (Fin p)).degree v := htop.symm
        _ ≤ ∑ v : Fin p, ∑ i : Fin k, (H i).degree v := sum_le_sum fun v _ => hdeg_le v
        _ = ∑ i : Fin k, ∑ v : Fin p, (H i).degree v := sum_comm
        _ = ∑ i : Fin k, 2 * (H i).edgeFinset.card :=
              sum_congr rfl fun i _ => (H i).sum_degrees_eq_twice_card_edges
        _ = 2 * ∑ i : Fin k, (H i).edgeFinset.card := (mul_sum univ _ 2).symm
    have hsum_bound : ∑ i : Fin k, (H i).edgeFinset.card ≤ k * (3 * p - 6) := by
      calc ∑ i : Fin k, (H i).edgeFinset.card
          ≤ ∑ _i : Fin k, (3 * p - 6) := by
              refine sum_le_sum fun i _ => ?_
              have hb := IsPlanar.card_edgeFinset_le (H i) (by rw [Fintype.card_fin]; exact hp3) (hplan i)
              simpa [Fintype.card_fin] using hb
        _ = k * (3 * p - 6) := by simp
    have hineq : p * (p - 1) ≤ 6 * k * (p - 2) := by
      have hmul2 : 2 * (k * (3 * p - 6)) = 6 * k * (p - 2) := by
        have hp2_le : 2 ≤ p := by omega
        have hp6_le : 6 ≤ 3 * p := by omega
        zify [hp2_le, hp6_le]
        ring
      omega
    by_contra! hlt
    have hk_le : 6 * k ≤ p + 1 := by omega
    have hmul : 6 * k * (p - 2) ≤ (p + 1) * (p - 2) := Nat.mul_le_mul_right (p - 2) hk_le
    have hquad : (p + 1) * (p - 2) + 2 = p * (p - 1) := by
      have hp1_le : 1 ≤ p := by omega
      have hp2_le : 2 ≤ p := by omega
      zify [hp1_le, hp2_le]
      ring
    omega

end TLMC.P00000000163
