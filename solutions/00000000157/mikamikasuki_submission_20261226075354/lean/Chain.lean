import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Lean.Elab.Tactic.Omega

/-!
Abstract gluing lemma for a chain of graphs. Each block remains connected after
deleting at most two vertices, and a three-vertex overlap guarantees a surviving
vertex at every seam. The finite block list is represented as an initial segment
of a sequence; hypotheses are stated for the whole sequence for a clean
induction, while only indices at most `n` are used.
-/

namespace Rings157

variable {α : Type*} [DecidableEq α]

/-- An element set has at least three distinct vertices. -/
def AtLeastThree (S : Set α) : Prop :=
  ∃ a b c : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem exists_survivor_of_atLeastThree {S : Set α} (D : Finset α)
    (hD : D.card ≤ 2) (hS : AtLeastThree S) :
    ∃ z, z ∈ S ∧ z ∉ D := by
  classical
  rcases hS with ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  by_contra h
  have hall : ∀ z, z ∈ S → z ∈ D := by
    intro z hz
    by_contra hzD
    exact h ⟨z, hz, hzD⟩
  have hsub : ({a, b, c} : Finset α) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb | hzc
    · subst z; exact hall a ha
    · subst z; exact hall b hb
    · subst z; exact hall c hc
  have htriple : ({a, b, c} : Finset α).card = 3 := by
    simp [hab, hac, hbc]
  have hcard : 3 ≤ D.card := by
    rw [← htriple]
    exact Finset.card_le_card hsub
  omega

def SurvivingEdge (Adj : α → α → Prop) (D : Finset α) (u v : α) : Prop :=
  Adj u v ∧ u ∉ D ∧ v ∉ D

def Reach (Adj : α → α → Prop) (D : Finset α) : α → α → Prop :=
  Relation.ReflTransGen (SurvivingEdge Adj D)

def BlockConnected (Adj : α → α → Prop) (D : Finset α) (B : Set α) : Prop :=
  ∀ u v, u ∈ B → u ∉ D → v ∈ B → v ∉ D → Reach Adj D u v

def blockUnion (n : ℕ) (blocks : ℕ → Set α) : Set α :=
  {x | ∃ i, i ≤ n ∧ x ∈ blocks i}

/-- The union of a finite chain of blocks stays connected after deleting at most
two vertices, provided every block is locally connected and each consecutive
intersection contains three distinct vertices. -/
theorem chain_connected (Adj : α → α → Prop) (D : Finset α) (n : ℕ)
    (blocks : ℕ → Set α) (hD : D.card ≤ 2)
    (hlocal : ∀ i, BlockConnected Adj D (blocks i))
    (hseam : ∀ i, AtLeastThree (blocks i ∩ blocks (i + 1))) :
    BlockConnected Adj D (blockUnion n blocks) := by
  induction n with
  | zero =>
      intro u v hu huD hv hvD
      rcases hu with ⟨i, hi, hui⟩
      rcases hv with ⟨j, hj, hvj⟩
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst i
      subst j
      exact hlocal 0 u v hui huD hvj hvD
  | succ n ih =>
      intro u v hu huD hv hvD
      rcases hu with ⟨i, hi, hui⟩
      rcases hv with ⟨j, hj, hvj⟩
      by_cases hip : i ≤ n
      · by_cases hjp : j ≤ n
        · exact ih u v ⟨i, hip, hui⟩ huD ⟨j, hjp, hvj⟩ hvD
        · have hjEq : j = n + 1 := by omega
          subst j
          obtain ⟨z, hz, hzD⟩ := exists_survivor_of_atLeastThree D hD (hseam n)
          have hzin : z ∈ blocks n := hz.1
          have hzout : z ∈ blocks (n + 1) := by simpa using hz.2
          have hleft : Reach Adj D u z :=
            ih u z ⟨i, hip, hui⟩ huD ⟨n, le_rfl, hzin⟩ hzD
          have hright : Reach Adj D z v :=
            hlocal (n + 1) z v hzout hzD hvj hvD
          exact hleft.trans hright
      · have hiEq : i = n + 1 := by omega
        subst i
        by_cases hjp : j ≤ n
        · obtain ⟨z, hz, hzD⟩ := exists_survivor_of_atLeastThree D hD (hseam n)
          have hzin : z ∈ blocks n := hz.1
          have hzout : z ∈ blocks (n + 1) := by simpa using hz.2
          have hleft : Reach Adj D u z :=
            hlocal (n + 1) u z hui huD hzout hzD
          have hright : Reach Adj D z v :=
            ih z v ⟨n, le_rfl, hzin⟩ hzD ⟨j, hjp, hvj⟩ hvD
          exact hleft.trans hright
        · have hjEq : j = n + 1 := by omega
          subst j
          exact hlocal (n + 1) u v hui huD hvj hvD

/-- If a graph's vertex set is exactly the union of the blocks, the chain lemma
gives connectivity for every pair of surviving global vertices. -/
theorem covered_vertices_connected (Adj : α → α → Prop) (D : Finset α) (n : ℕ)
    (blocks : ℕ → Set α) (V : Set α)
    (hcover : ∀ x, x ∈ V ↔ ∃ i, i ≤ n ∧ x ∈ blocks i)
    (hD : D.card ≤ 2)
    (hlocal : ∀ i, BlockConnected Adj D (blocks i))
    (hseam : ∀ i, AtLeastThree (blocks i ∩ blocks (i + 1))) :
    ∀ u v, u ∈ V → u ∉ D → v ∈ V → v ∉ D → Reach Adj D u v := by
  intro u v hu huD hv hvD
  have hu' : u ∈ blockUnion n blocks := (hcover u).mp hu
  have hv' : v ∈ blockUnion n blocks := (hcover v).mp hv
  exact chain_connected Adj D n blocks hD hlocal hseam u v hu' huD hv' hvD

end Rings157
