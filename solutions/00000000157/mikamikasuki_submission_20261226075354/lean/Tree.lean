import Chain

/-!
Soundness of a finite rooted-parent certificate for connectivity after deletions.

For each surviving vertex, the certificate either designates the root or gives
a surviving adjacent parent of strictly smaller natural-number rank. The rank
descent proves that every vertex reaches the root; symmetry of adjacency then
gives connectivity between any pair of surviving vertices.
-/

namespace Rings157

variable {α : Type*} [DecidableEq α]

/-- A rooted parent/rank certificate for the surviving part of `V`. -/
def RootedParentCertificate (Adj : α → α → Prop) (D : Finset α)
    (V : Set α) (root : α) (parent : α → Option α) (rank : α → ℕ) : Prop :=
  root ∈ V ∧ root ∉ D ∧
    parent root = none ∧
    ∀ x, x ∈ V → x ∉ D →
      (x = root ∨
        ∃ y, parent x = some y ∧ y ∈ V ∧ y ∉ D ∧
          Adj y x ∧ rank y < rank x)

/-- Reversal of a reflexive-transitive path when each edge can be reversed. -/
theorem reflTransGen_symm_of_symmetric {R : α → α → Prop}
    (hR : ∀ ⦃a b⦄, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
      exact (Relation.ReflTransGen.single (hR hbc)).trans ih

/-- Every surviving vertex covered by a rooted parent/rank certificate reaches
the root through surviving graph edges. -/
theorem parent_certificate_reaches_root (Adj : α → α → Prop)
    (D : Finset α) (V : Set α) (root : α) (parent : α → Option α)
    (rank : α → ℕ) (hcert : RootedParentCertificate Adj D V root parent rank)
    (hsymm : ∀ ⦃a b⦄, Adj a b → Adj b a)
    {x : α} (hx : x ∈ V) (hxD : x ∉ D) :
    Reach Adj D x root := by
  rcases hcert with ⟨hrootV, hrootD, hrootParent, hparent⟩
  have hdesc : ∀ n x, rank x = n → x ∈ V → x ∉ D → Reach Adj D x root := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro x hxn hxV hxD
        rcases hparent x hxV hxD with hxr | ⟨y, hpar, hyV, hyD, hAdj, hlt⟩
        · subst x
          exact Relation.ReflTransGen.refl
        · have hedge : SurvivingEdge Adj D x y :=
            ⟨hsymm hAdj, hxD, hyD⟩
          have hltN : rank y < n := by omega
          have hyt : Reach Adj D y root := ih (rank y) hltN y rfl hyV hyD
          exact (Relation.ReflTransGen.single hedge).trans hyt
  exact hdesc (rank x) x rfl hx hxD

/-- A rooted parent/rank certificate proves that every surviving pair in `V`
is connected. -/
theorem parent_certificate_connected (Adj : α → α → Prop)
    (D : Finset α) (V : Set α) (root : α) (parent : α → Option α)
    (rank : α → ℕ) (hcert : RootedParentCertificate Adj D V root parent rank)
    (hsymm : ∀ ⦃a b⦄, Adj a b → Adj b a)
    {u v : α} (hu : u ∈ V) (hv : v ∈ V)
    (huD : u ∉ D) (hvD : v ∉ D) : Reach Adj D u v := by
  have huRoot := parent_certificate_reaches_root Adj D V root parent rank
    hcert hsymm hu huD
  have hvRoot := parent_certificate_reaches_root Adj D V root parent rank
    hcert hsymm hv hvD
  have hrootV : Reach Adj D root v :=
    reflTransGen_symm_of_symmetric
      (by
        intro a b hab
        rcases hab with ⟨hab, haD, hbD⟩
        exact ⟨hsymm hab, hbD, haD⟩)
      hvRoot
  exact huRoot.trans hrootV

end Rings157
