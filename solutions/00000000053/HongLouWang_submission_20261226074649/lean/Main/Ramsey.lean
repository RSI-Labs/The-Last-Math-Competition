module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000053
open Finset
open scoped Classical

/-- An independent set of at least k vertices inside S. -/
def HasInd {V : Type} (R : V → V → Prop) (S : Finset V) (k : ℕ) :=
  ∃ A ⊆ S, k ≤ A.card ∧ ∀ v ∈ A, ∀ w ∈ A, ¬ R v w

/-- The Ramsey property at a threshold N, testing only graphs without a four-clique. -/
def Forces (k N : ℕ) : Prop :=
  ∀ (V : Type) (S : Finset V) (R : V → V → Prop), N ≤ S.card →
    (∀ a b, R a b → R b a) → (∀ a, ¬ R a a) →
    (∀ a b c d, R a b → R a c → R a d → R b c → R b d → R c d → False) → HasInd R S k

variable {V : Type} (R : V → V → Prop) (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬ R a a)
include sym irr

private lemma stepInd (S : Finset V) (v : V) (hv : v ∈ S) (k m : ℕ)
    (hs : m + (S.filter (R v)).card + 1 ≤ S.card)
    (ih : ∀ T ⊆ S, m ≤ T.card → HasInd R T k) : HasInd R S (k+1) := by
  let T := (S.filter fun w ↦ ¬ R v w).erase v
  have sub : T ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have ht : m ≤ T.card := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mpr ⟨hv,irr v⟩)]
    have := card_filter_add_card_filter_not (s := S) (R v)
    omega
  obtain ⟨A,hA,hk,ind⟩ := ih T sub ht
  have ha (w) (hw : w ∈ A) : w ≠ v ∧ ¬ R v w := by
    have e := mem_erase.mp (hA hw)
    exact ⟨e.1,(mem_filter.mp e.2).2⟩
  have nv : v ∉ A := fun e ↦ (ha v e).1 rfl
  refine ⟨insert v A,insert_subset hv (hA.trans sub), by simpa [nv], ?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|i <;> rcases mem_insert.mp hy with rfl|j
  · exact irr _
  · exact (ha _ j).2
  · exact fun h ↦ (ha _ i).2 (sym _ _ h)
  · exact ind _ i _ j

private lemma triInd (k : ℕ) (S : Finset V) (hs : k^2 ≤ S.card)
    (tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, R a b → R a c → R b c → False) : HasInd R S k := by
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
    by_cases h : k+1 ≤ (S.filter (R v)).card
    · refine ⟨_, filter_subset _ _, h, ?_⟩
      intro x hx y hy
      obtain ⟨i,j⟩ := mem_filter.mp hx
      obtain ⟨l,m⟩ := mem_filter.mp hy
      exact tri v hv x i y l j m
    · refine stepInd R sym irr S v hv k (k^2) (by nlinarith) ?_
      exact fun T sub ht ↦ ih T ht fun a i b j c l ↦ tri a (sub i) b (sub j) c (sub l)

omit sym irr in
theorem cubic (k : ℕ) : Forces k (k^3) := by
  intro V S R hs sym irr free
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
    by_cases h : (k+1)^2 ≤ (S.filter (R v)).card
    · have tri := triInd R sym irr (k+1) _ h (fun a i b j c l ↦
        free v a b c (mem_filter.mp i).2 (mem_filter.mp j).2 (mem_filter.mp l).2)
      obtain ⟨A,hA,rest⟩ := tri
      exact ⟨A,hA.trans (filter_subset _ _),rest⟩
    · exact stepInd R sym irr S v hv k (k^3) (by nlinarith) fun T _ ht ↦ ih T ht

/-- The least order forcing a four-clique or a k-element independent set. -/
noncomputable def R4 (k : ℕ) : ℕ := Nat.find (show ∃ N, Forces k N from ⟨_,cubic k⟩)

omit sym irr in
theorem R4_spec (k : ℕ) : Forces k (R4 k) := Nat.find_spec _

omit sym irr in
theorem R4_upper (k : ℕ) : R4 k ≤ k^3 := Nat.find_min' _ (cubic k)

end TLMC.P00000000053
