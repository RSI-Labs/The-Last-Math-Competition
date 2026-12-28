import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
First simplicial homology of a finite abstract complex. Oriented edge
coefficients are stored in skew matrices with zero diagonal. The row sums
give the negative of the usual vertex boundary. We explicitly quotient
the cycle space by the span of the oriented triangle boundaries.
-/

noncomputable section
open scoped Classical
open Module

namespace TLMC.P00000009916

/-- A complex on a finite ground set. Some vertices may be absent. -/
structure Cx (V : Type) where
  face : Set V → Prop
  empty : face ∅
  down : ∀ {s t}, s ⊆ t → face t → face s

variable {V : Type} {X Y Z : Cx V}

instance : PartialOrder (Cx V) where
  le K L := ∀ s, K.face s → L.face s
  le_refl _ _ := id
  le_trans _ _ _ f g s hs := g s (f s hs)
  le_antisymm K L f g := by
    have e : K.face = L.face := funext fun s => propext ⟨f s, g s⟩
    cases K
    cases L
    congr

def Cx.Edge (K : Cx V) (x y : V) : Prop := x ≠ y ∧ K.face {x, y}

theorem Cx.Edge.symm {x y : V} (h : X.Edge x y) : X.Edge y x :=
  ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩

def Cx.Tri (K : Cx V) (x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ K.face {x, y, z}

theorem Cx.Tri.edges {x y z : V} (h : X.Tri x y z) :
    X.Edge x y ∧ X.Edge y z ∧ X.Edge z x := by
  obtain ⟨xy, yz, zx, face⟩ := h
  refine ⟨⟨xy, X.down ?_ face⟩, ⟨yz, X.down ?_ face⟩, ⟨zx, X.down ?_ face⟩⟩
  all_goals
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl <;> simp

variable (F : Type) [Field F]

def delta (u x : V) : F := if u = x then 1 else 0

/-- The oriented edge from x to y, considered in the ambient matrix space. -/
def arc (x y : V) : V → V → F :=
  fun u v => delta F u x * delta F v y - delta F v x * delta F u y

theorem arc_flip (x y u v : V) : arc F x y u v = -arc F x y v u := by
  simp only [arc, neg_sub]

theorem arc_support {x y u v : V} (e : X.Edge x y) (off : ¬ X.Edge u v) :
    arc F x y u v = 0 := by
  have vanishes (a b : V) (h : ¬ X.Edge a b) : delta F a x * delta F b y = 0 := by
    by_cases ax : a = x
    · have ne : b ≠ y := fun by' => h (ax.symm ▸ by'.symm ▸ e)
      simp [delta, ne]
    · simp [delta, ax]
  exact sub_eq_zero.mpr ((vanishes u v off).trans
    (vanishes v u (fun edge => off edge.symm)).symm)

variable [Fintype V]

theorem arc_sum (x y u : V) :
    ∑ v, arc F x y u v = delta F u x - delta F u y := by
  have one (a : V) : ∑ v, delta F v a = 1 := by simp [delta]
  simp only [arc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    one, mul_one, one_mul]

/-- Simplicial 1-cycles. The support condition also excludes the diagonal
in characteristic two. -/
def cycles (K : Cx V) : Submodule F (V → V → F) where
  carrier := {c | (∀ u v, c u v = -c v u) ∧
    (∀ u v, ¬ K.Edge u v → c u v = 0) ∧ ∀ u, ∑ v, c u v = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro c d ⟨hc, sc, zc⟩ ⟨hd, sd, zd⟩
    refine ⟨fun u v => ?_, fun u v h => ?_, fun u => ?_⟩
    · simp only [Pi.add_apply, hc u v, hd u v, neg_add]
    · simp [sc u v h, sd u v h]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, zc, zd, add_zero]
  smul_mem' := by
    rintro a c ⟨hc, sc, zc⟩
    refine ⟨fun u v => ?_, fun u v h => ?_, fun u => ?_⟩
    · simp only [Pi.smul_apply, hc u v, smul_neg]
    · simp [sc u v h]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, zc, mul_zero]

/-- Each 2-simplex has oriented boundary xy + yz + zx. -/
def triCycle {x y z : V} (h : X.Tri x y z) : cycles F X := by
  refine ⟨arc F x y + arc F y z + arc F z x, ?_⟩
  refine ⟨fun u v => ?_, fun u v off => ?_, fun u => ?_⟩
  · simp only [Pi.add_apply, arc_flip F x y u v, arc_flip F y z u v,
      arc_flip F z x u v, neg_add]
  · obtain ⟨e, f, g⟩ := h.edges
    simp only [Pi.add_apply, arc_support F e off, arc_support F f off,
      arc_support F g off, add_zero]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, arc_sum]
    abel

def boundaries (K : Cx V) : Submodule F (cycles F K) :=
  Submodule.span F { c | ∃ x y z : V, ∃ h : K.Tri x y z, c = triCycle F h }

abbrev H1 (K : Cx V) := (cycles F K) ⧸ boundaries F K

theorem cycles_mono (h : X ≤ Y) : cycles F X ≤ cycles F Y := by
  rintro c ⟨skew, supp, zero⟩
  exact ⟨skew, fun u v off => supp u v (fun e => off ⟨e.1, h _ e.2⟩), zero⟩

/-- The linear map on H₁ induced by inclusion of faces. -/
def includeH1 (h : X ≤ Y) : H1 F X →ₗ[F] H1 F Y :=
  (boundaries F X).mapQ (boundaries F Y) (Submodule.inclusion (cycles_mono F h)) (by
    apply Submodule.span_le.mpr
    rintro c ⟨x, y, z, t, rfl⟩
    have t' : Y.Tri x y z := ⟨t.1, t.2.1, t.2.2.1, h _ t.2.2.2⟩
    exact Submodule.subset_span ⟨x, y, z, t', rfl⟩)

theorem includeH1_refl (K : Cx V) :
    includeH1 F (le_refl K) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := (boundaries F K).mkQ_surjective x
  rfl

theorem includeH1_comp (h : X ≤ Y) (g : Y ≤ Z) :
    (includeH1 F g).comp (includeH1 F h) = includeH1 F (h.trans g) := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := (boundaries F X).mkQ_surjective x
  rfl

theorem boundaries_zero (h : ∀ x y z, ¬ X.Tri x y z) : boundaries F X = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro c ⟨x, y, z, t, _⟩
  exact (h x y z t).elim

/-- Taking a cycle to its class at a later triangle-free stage is injective. -/
theorem survives (h : X ≤ Y) (free : ∀ x y z, ¬ Y.Tri x y z) :
    Function.Injective ((includeH1 F h).comp (boundaries F X).mkQ) := by
  have inj : Function.Injective (boundaries F Y).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, boundaries_zero F free]
  exact inj.comp (Submodule.inclusion_injective (cycles_mono F h))

section Edges

/-- Order the vertices by an arbitrary numbering, so each unordered
edge is represented once, with no order required on the input type. -/
abbrev EdgeIndex (K : Cx V) :=
  {p : V × V // Fintype.equivFin V p.1 < Fintype.equivFin V p.2 ∧ K.Edge p.1 p.2}

def edgeCount (K : Cx V) := Fintype.card (EdgeIndex K)

theorem edgeCount_le (K : Cx V) : edgeCount K ≤ (Fintype.card V)^2 := by
  have h := Fintype.card_le_of_injective (fun e : EdgeIndex K => e.val)
    Subtype.val_injective
  simpa only [edgeCount, Fintype.card_prod, pow_two] using h

def readEdges (K : Cx V) : cycles F K →ₗ[F] (EdgeIndex K → F) where
  toFun c e := c.val e.val.1 e.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readEdges_injective (K : Cx V) : Function.Injective (readEdges F K) := by
  intro c d h
  apply Subtype.ext
  funext u v
  by_cases e : K.Edge u v
  · rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne e.1) with lt | gt
    · exact congrFun h ⟨(u,v), lt, e⟩
    · have eq : c.val v u = d.val v u := congrFun h ⟨(v,u), gt, e.symm⟩
      rw [c.property.1 u v, d.property.1 u v, eq]
  · exact (c.property.2.1 u v e).trans (d.property.2.1 u v e).symm

theorem h1_le_edges (K : Cx V) : finrank F (H1 F K) ≤ edgeCount K :=
  calc
    _ ≤ finrank F (cycles F K) := Submodule.finrank_quotient_le _
    _ ≤ finrank F (EdgeIndex K → F) :=
      LinearMap.finrank_le_finrank_of_injective (readEdges_injective F K)
    _ = _ := Module.finrank_pi F

end Edges
end TLMC.P00000009916
