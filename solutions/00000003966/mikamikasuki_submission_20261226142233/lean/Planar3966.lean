import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Planar3966

open SimpleGraph

/-- The complete graph on five vertices. -/
def K5 : SimpleGraph (Fin 5) := ⊤

/-- A Kuratowski subdivision, with internally disjoint paths for distinct edges.
The final field says two routes may meet only at a branch vertex common to both
source edges; the preceding field prevents branch vertices internal to a route. -/
structure Subdivision {U V : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (G : SimpleGraph V) where
  branch : U → V
  branch_injective : Function.Injective branch
  route : ∀ {u v : U}, H.Adj u v → G.Walk (branch u) (branch v)
  route_isPath : ∀ {u v : U} (h : H.Adj u v), (route h).IsPath
  branch_on_route : ∀ {u v : U} (h : H.Adj u v) (w : U),
    branch w ∈ (route h).support → w = u ∨ w = v
  routes_intersect : ∀ {u v x y : U} (h₁ : H.Adj u v) (h₂ : H.Adj x y),
    s(u, v) ≠ s(x, y) → ∀ (z : V),
    z ∈ (route h₁).support → z ∈ (route h₂).support →
    ∃ w : U, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ branch w = z

def ContainsSubdivision {U V : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  Nonempty (Subdivision H G)

/-- The complete bipartite graph with parts of size three. -/
def K33 : SimpleGraph (Bool × Fin 3) where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun a b h => h.symm⟩
  loopless := ⟨fun a h => h rfl⟩

/-- Kuratowski's forbidden-subdivision characterization, used as the formal
combinatorial definition of planarity in this file. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ContainsSubdivision K5 G ∧ ¬ ContainsSubdivision K33 G

private theorem identity_subdivision {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) : ContainsSubdivision H H := by
  classical
  refine ⟨{ branch := id
            branch_injective := fun _ _ h => h
            route := ?_
            route_isPath := ?_
            branch_on_route := ?_
            routes_intersect := ?_ }⟩
  · intro u v h
    exact h.toWalk
  · intro u v h
    exact h.isPath_toWalk
  · intro u v h w hw
    change w ∈ [u, v] at hw
    simp at hw
    rcases hw with hwu | hwv
    · exact Or.inl hwu
    · exact Or.inr hwv
  · intro u v x y h₁ h₂ hne z hz₁ hz₂
    change z ∈ [u, v] at hz₁
    change z ∈ [x, y] at hz₂
    simp at hz₁ hz₂
    rcases hz₁ with hzu | hzv
    · rcases hz₂ with hzx | hzy
      · subst z
        subst x
        exact ⟨u, Or.inl rfl, Or.inl rfl, rfl⟩
      · subst z
        subst y
        exact ⟨u, Or.inl rfl, Or.inr rfl, rfl⟩
    · rcases hz₂ with hzx | hzy
      · subst z
        subst x
        exact ⟨v, Or.inr rfl, Or.inl rfl, rfl⟩
      · subst z
        subst y
        exact ⟨v, Or.inr rfl, Or.inr rfl, rfl⟩

private theorem k5_subdivision : ContainsSubdivision K5 K5 := identity_subdivision K5
private theorem k33_subdivision : ContainsSubdivision K33 K33 := identity_subdivision K33

theorem K5_not_planar : ¬ IsPlanar K5 := by
  intro h
  exact h.1 k5_subdivision

theorem K33_not_planar : ¬ IsPlanar K33 := by
  intro h
  exact h.2 k33_subdivision

end Planar3966
