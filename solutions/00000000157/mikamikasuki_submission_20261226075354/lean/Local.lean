import Tree
import Block
import Mathlib.Data.Finset.Powerset

/-! Concrete, locally generated parent/rank certificates for every deletion
set of size at most two in the 12-vertex block. -/

namespace TLMC157

open Rings157

structure TreeWitness where
  deleted : Finset Vertex
  root : Vertex
  parents : List (Option Vertex)
  ranks : List ℕ
  deriving DecidableEq

def parentAt (w : TreeWitness) (v : Vertex) : Option Vertex :=
  if v = w.root then none else w.parents.getD v.val none

def rankAt (w : TreeWitness) (v : Vertex) : ℕ := w.ranks.getD v.val 0

def validWitness (w : TreeWitness) : Prop :=
  w.root ∉ w.deleted ∧ parentAt w w.root = none ∧
    ∀ x, x ∉ w.deleted →
      (x = w.root ∨
        ∃ y, parentAt w x = some y ∧ y ∉ w.deleted ∧
          adjacent y x ∧ rankAt w y < rankAt w x)

def vertexCheck (w : TreeWitness) (x : Vertex) : Bool :=
  if x ∈ w.deleted then true else
  if x = w.root then true else
    match parentAt w x with
    | none => false
    | some y => decide (y ∉ w.deleted) && decide (adjacent y x) &&
        decide (rankAt w y < rankAt w x)

def witnessValidBool (w : TreeWitness) : Bool :=
  decide (w.root ∉ w.deleted) &&
    (decide (parentAt w w.root = none) && decide (∀ x, vertexCheck w x = true))

theorem validWitness_of_bool (w : TreeWitness)
    (h : witnessValidBool w = true) : validWitness w := by
  have hp : decide (w.root ∉ w.deleted) = true ∧
      decide (parentAt w w.root = none) = true ∧
      decide (∀ x, vertexCheck w x = true) = true := by
    simpa [witnessValidBool, Bool.and_eq_true] using h
  have hall : ∀ x, vertexCheck w x = true := of_decide_eq_true hp.2.2
  refine ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2.1, ?_⟩
  intro x hxD
  by_cases hxroot : x = w.root
  · exact Or.inl hxroot
  · have hxcheck := hall x
    cases hpar : parentAt w x with
    | none => simp [vertexCheck, hxD, hxroot, hpar] at hxcheck
    | some y =>
        have hparts : (decide (y ∉ w.deleted) = true ∧
            decide (adjacent y x) = true) ∧
              decide (rankAt w y < rankAt w x) = true := by
          simpa [vertexCheck, hxD, hxroot, hpar, Bool.and_eq_true] using hxcheck
        rcases hparts with ⟨⟨hyD, hAdj⟩, hlt⟩
        exact Or.inr ⟨y, rfl, of_decide_eq_true hyD,
          of_decide_eq_true hAdj, of_decide_eq_true hlt⟩

theorem rootedCertificate_of_validWitness (w : TreeWitness)
    (h : validWitness w) :
    RootedParentCertificate adjacent w.deleted Set.univ w.root
      (parentAt w) (rankAt w) := by
  rcases h with ⟨hrootD, hrootParent, hparent⟩
  refine ⟨Set.mem_univ _, hrootD, hrootParent, ?_⟩
  intro x hx hxD
  rcases hparent x hxD with hxr | ⟨y, hpar, hyD, hAdj, hlt⟩
  · exact Or.inl hxr
  · exact Or.inr ⟨y, hpar, Set.mem_univ _, hyD, hAdj, hlt⟩

def treeWitnesses : List TreeWitness := [
  { deleted := (∅ : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 4, some 6, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 3, 4, 3] },
  { deleted := ({0} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 5, some 2, some 7, some 4, some 6, some 8], ranks := [0, 0, 1, 3, 2, 1, 2, 2, 3, 3, 3, 4] },
  { deleted := ({1} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 7, some 2, some 3, some 4, some 6, some 8], ranks := [0, 0, 1, 1, 2, 3, 3, 2, 2, 3, 4, 3] },
  { deleted := ({2} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 5, some 8, some 3, some 4, some 6, some 8], ranks := [0, 1, 0, 1, 2, 2, 3, 3, 2, 3, 4, 3] },
  { deleted := ({3} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 5, some 2, some 7, some 4, some 6, some 8], ranks := [0, 1, 1, 0, 3, 2, 3, 2, 3, 4, 4, 4] },
  { deleted := ({4} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 5, some 2, some 3, some 11, some 6, some 8], ranks := [0, 1, 1, 1, 0, 2, 3, 2, 2, 4, 4, 3] },
  { deleted := ({5} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 7, some 2, some 3, some 4, some 6, some 8], ranks := [0, 1, 1, 1, 2, 0, 3, 2, 2, 3, 4, 3] },
  { deleted := ({6} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 6, some 2, some 3, some 4, some 9, some 8], ranks := [0, 1, 1, 1, 2, 2, 0, 2, 2, 3, 4, 3] },
  { deleted := ({7} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 7, some 3, some 4, some 6, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 0, 2, 3, 4, 3] },
  { deleted := ({8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 8, some 4, some 6, some 9], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 0, 3, 4, 4] },
  { deleted := ({9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 9, some 6, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 0, 4, 3] },
  { deleted := ({10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 4, some 10, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 3, 0, 3] },
  { deleted := ({11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 4, some 6, some 11], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 3, 4, 0] },
  { deleted := ({0, 1} : Finset Vertex), root := 2, parents := [some 0, some 1, some 2, some 8, some 5, some 6, some 7, some 2, some 7, some 10, some 6, some 8], ranks := [0, 0, 0, 3, 4, 3, 2, 1, 2, 4, 3, 3] },
  { deleted := ({0, 2} : Finset Vertex), root := 1, parents := [some 0, some 1, some 2, some 4, some 5, some 1, some 5, some 6, some 3, some 4, some 6, some 9], ranks := [0, 0, 0, 3, 2, 1, 2, 3, 4, 3, 3, 4] },
  { deleted := ({0, 3} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 3, some 5, some 1, some 5, some 2, some 7, some 4, some 6, some 8], ranks := [0, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 4] },
  { deleted := ({0, 4} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 8, some 4, some 1, some 5, some 2, some 7, some 10, some 6, some 8], ranks := [0, 0, 1, 4, 0, 1, 2, 2, 3, 4, 3, 4] },
  { deleted := ({0, 5} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 8, some 3, some 5, some 7, some 2, some 7, some 10, some 6, some 8], ranks := [0, 0, 1, 4, 5, 0, 3, 2, 3, 5, 4, 4] },
  { deleted := ({0, 6} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 6, some 2, some 7, some 4, some 9, some 8], ranks := [0, 0, 1, 3, 2, 1, 0, 2, 3, 3, 4, 4] },
  { deleted := ({0, 7} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 5, some 7, some 3, some 4, some 6, some 9], ranks := [0, 0, 1, 3, 2, 1, 2, 0, 4, 3, 3, 4] },
  { deleted := ({0, 8} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 5, some 2, some 8, some 4, some 6, some 9], ranks := [0, 0, 1, 3, 2, 1, 2, 2, 0, 3, 3, 4] },
  { deleted := ({0, 9} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 5, some 2, some 7, some 9, some 6, some 8], ranks := [0, 0, 1, 3, 2, 1, 2, 2, 3, 0, 3, 4] },
  { deleted := ({0, 10} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 5, some 2, some 7, some 4, some 10, some 8], ranks := [0, 0, 1, 3, 2, 1, 2, 2, 3, 3, 0, 4] },
  { deleted := ({0, 11} : Finset Vertex), root := 1, parents := [some 0, some 1, some 1, some 4, some 5, some 1, some 5, some 2, some 7, some 4, some 6, some 11], ranks := [0, 0, 1, 3, 2, 1, 2, 2, 3, 3, 3, 0] },
  { deleted := ({1, 2} : Finset Vertex), root := 0, parents := [some 0, some 1, some 2, some 0, some 3, some 4, some 5, some 8, some 3, some 4, some 9, some 8], ranks := [0, 0, 0, 1, 2, 3, 4, 3, 2, 3, 4, 3] },
  { deleted := ({1, 3} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 3, some 5, some 6, some 7, some 2, some 7, some 10, some 6, some 8], ranks := [0, 0, 1, 0, 5, 4, 3, 2, 3, 5, 4, 4] },
  { deleted := ({1, 4} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 4, some 6, some 7, some 2, some 3, some 11, some 6, some 8], ranks := [0, 0, 1, 1, 0, 4, 3, 2, 2, 4, 4, 3] },
  { deleted := ({1, 5} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 5, some 7, some 2, some 3, some 4, some 6, some 8], ranks := [0, 0, 1, 1, 2, 0, 3, 2, 2, 3, 4, 3] },
  { deleted := ({1, 6} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 6, some 2, some 3, some 4, some 9, some 8], ranks := [0, 0, 1, 1, 2, 3, 0, 2, 2, 3, 4, 3] },
  { deleted := ({1, 7} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 5, some 7, some 3, some 4, some 9, some 8], ranks := [0, 0, 1, 1, 2, 3, 4, 0, 2, 3, 4, 3] },
  { deleted := ({1, 8} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 7, some 2, some 8, some 4, some 6, some 9], ranks := [0, 0, 1, 1, 2, 3, 3, 2, 0, 3, 4, 4] },
  { deleted := ({1, 9} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 7, some 2, some 3, some 9, some 6, some 8], ranks := [0, 0, 1, 1, 2, 3, 3, 2, 2, 0, 4, 3] },
  { deleted := ({1, 10} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 7, some 2, some 3, some 4, some 10, some 8], ranks := [0, 0, 1, 1, 2, 3, 3, 2, 2, 3, 0, 3] },
  { deleted := ({1, 11} : Finset Vertex), root := 0, parents := [some 0, some 1, some 0, some 0, some 3, some 4, some 7, some 2, some 3, some 4, some 6, some 11], ranks := [0, 0, 1, 1, 2, 3, 3, 2, 2, 3, 4, 0] },
  { deleted := ({2, 3} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 3, some 5, some 1, some 5, some 6, some 7, some 4, some 6, some 9], ranks := [0, 1, 0, 0, 3, 2, 3, 4, 5, 4, 4, 5] },
  { deleted := ({2, 4} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 4, some 1, some 5, some 8, some 3, some 11, some 6, some 8], ranks := [0, 1, 0, 1, 0, 2, 3, 3, 2, 4, 4, 3] },
  { deleted := ({2, 5} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 5, some 7, some 8, some 3, some 4, some 9, some 8], ranks := [0, 1, 0, 1, 2, 0, 4, 3, 2, 3, 4, 3] },
  { deleted := ({2, 6} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 6, some 8, some 3, some 4, some 9, some 8], ranks := [0, 1, 0, 1, 2, 2, 0, 3, 2, 3, 4, 3] },
  { deleted := ({2, 7} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 5, some 7, some 3, some 4, some 6, some 8], ranks := [0, 1, 0, 1, 2, 2, 3, 0, 2, 3, 4, 3] },
  { deleted := ({2, 8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 5, some 6, some 8, some 4, some 6, some 9], ranks := [0, 1, 0, 1, 2, 2, 3, 4, 0, 3, 4, 4] },
  { deleted := ({2, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 5, some 8, some 3, some 9, some 6, some 8], ranks := [0, 1, 0, 1, 2, 2, 3, 3, 2, 0, 4, 3] },
  { deleted := ({2, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 5, some 8, some 3, some 4, some 10, some 8], ranks := [0, 1, 0, 1, 2, 2, 3, 3, 2, 3, 0, 3] },
  { deleted := ({2, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 2, some 0, some 3, some 1, some 5, some 8, some 3, some 4, some 6, some 11], ranks := [0, 1, 0, 1, 2, 2, 3, 3, 2, 3, 4, 0] },
  { deleted := ({3, 4} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 4, some 1, some 5, some 2, some 7, some 10, some 6, some 8], ranks := [0, 1, 1, 0, 0, 2, 3, 2, 3, 5, 4, 4] },
  { deleted := ({3, 5} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 9, some 5, some 7, some 2, some 7, some 10, some 6, some 8], ranks := [0, 1, 1, 0, 6, 0, 3, 2, 3, 5, 4, 4] },
  { deleted := ({3, 6} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 6, some 2, some 7, some 4, some 9, some 8], ranks := [0, 1, 1, 0, 3, 2, 0, 2, 3, 4, 5, 4] },
  { deleted := ({3, 7} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 5, some 7, some 11, some 4, some 6, some 9], ranks := [0, 1, 1, 0, 3, 2, 3, 0, 6, 4, 4, 5] },
  { deleted := ({3, 8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 5, some 2, some 8, some 4, some 6, some 9], ranks := [0, 1, 1, 0, 3, 2, 3, 2, 0, 4, 4, 5] },
  { deleted := ({3, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 5, some 2, some 7, some 9, some 6, some 8], ranks := [0, 1, 1, 0, 3, 2, 3, 2, 3, 0, 4, 4] },
  { deleted := ({3, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 5, some 2, some 7, some 4, some 10, some 8], ranks := [0, 1, 1, 0, 3, 2, 3, 2, 3, 4, 0, 4] },
  { deleted := ({3, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 3, some 5, some 1, some 5, some 2, some 7, some 4, some 6, some 11], ranks := [0, 1, 1, 0, 3, 2, 3, 2, 3, 4, 4, 0] },
  { deleted := ({4, 5} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 5, some 7, some 2, some 3, some 11, some 6, some 8], ranks := [0, 1, 1, 1, 0, 0, 3, 2, 2, 4, 4, 3] },
  { deleted := ({4, 6} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 6, some 2, some 3, some 11, some 11, some 8], ranks := [0, 1, 1, 1, 0, 2, 0, 2, 2, 4, 4, 3] },
  { deleted := ({4, 7} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 5, some 7, some 3, some 11, some 6, some 8], ranks := [0, 1, 1, 1, 0, 2, 3, 0, 2, 4, 4, 3] },
  { deleted := ({4, 8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 5, some 2, some 8, some 10, some 6, some 10], ranks := [0, 1, 1, 1, 0, 2, 3, 2, 0, 5, 4, 5] },
  { deleted := ({4, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 5, some 2, some 3, some 9, some 6, some 8], ranks := [0, 1, 1, 1, 0, 2, 3, 2, 2, 0, 4, 3] },
  { deleted := ({4, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 5, some 2, some 3, some 11, some 10, some 8], ranks := [0, 1, 1, 1, 0, 2, 3, 2, 2, 4, 0, 3] },
  { deleted := ({4, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 4, some 1, some 5, some 2, some 3, some 10, some 6, some 11], ranks := [0, 1, 1, 1, 0, 2, 3, 2, 2, 5, 4, 0] },
  { deleted := ({5, 6} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 6, some 2, some 3, some 4, some 9, some 8], ranks := [0, 1, 1, 1, 2, 0, 0, 2, 2, 3, 4, 3] },
  { deleted := ({5, 7} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 10, some 7, some 3, some 4, some 9, some 8], ranks := [0, 1, 1, 1, 2, 0, 5, 0, 2, 3, 4, 3] },
  { deleted := ({5, 8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 7, some 2, some 8, some 4, some 6, some 9], ranks := [0, 1, 1, 1, 2, 0, 3, 2, 0, 3, 4, 4] },
  { deleted := ({5, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 7, some 2, some 3, some 9, some 6, some 8], ranks := [0, 1, 1, 1, 2, 0, 3, 2, 2, 0, 4, 3] },
  { deleted := ({5, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 7, some 2, some 3, some 4, some 10, some 8], ranks := [0, 1, 1, 1, 2, 0, 3, 2, 2, 3, 0, 3] },
  { deleted := ({5, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 5, some 7, some 2, some 3, some 4, some 6, some 11], ranks := [0, 1, 1, 1, 2, 0, 3, 2, 2, 3, 4, 0] },
  { deleted := ({6, 7} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 6, some 7, some 3, some 4, some 9, some 8], ranks := [0, 1, 1, 1, 2, 2, 0, 0, 2, 3, 4, 3] },
  { deleted := ({6, 8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 6, some 2, some 8, some 4, some 9, some 9], ranks := [0, 1, 1, 1, 2, 2, 0, 2, 0, 3, 4, 4] },
  { deleted := ({6, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 6, some 2, some 3, some 9, some 11, some 8], ranks := [0, 1, 1, 1, 2, 2, 0, 2, 2, 0, 4, 3] },
  { deleted := ({6, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 6, some 2, some 3, some 4, some 10, some 8], ranks := [0, 1, 1, 1, 2, 2, 0, 2, 2, 3, 0, 3] },
  { deleted := ({6, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 6, some 2, some 3, some 4, some 9, some 11], ranks := [0, 1, 1, 1, 2, 2, 0, 2, 2, 3, 4, 0] },
  { deleted := ({7, 8} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 7, some 8, some 4, some 6, some 9], ranks := [0, 1, 1, 1, 2, 2, 3, 0, 0, 3, 4, 4] },
  { deleted := ({7, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 7, some 3, some 9, some 6, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 0, 2, 0, 4, 3] },
  { deleted := ({7, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 7, some 3, some 4, some 10, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 0, 2, 3, 0, 3] },
  { deleted := ({7, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 7, some 3, some 4, some 6, some 11], ranks := [0, 1, 1, 1, 2, 2, 3, 0, 2, 3, 4, 0] },
  { deleted := ({8, 9} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 8, some 9, some 6, some 10], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 0, 0, 4, 5] },
  { deleted := ({8, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 8, some 4, some 10, some 9], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 0, 3, 0, 4] },
  { deleted := ({8, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 8, some 4, some 6, some 11], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 0, 3, 4, 0] },
  { deleted := ({9, 10} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 9, some 10, some 8], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 0, 0, 3] },
  { deleted := ({9, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 9, some 6, some 11], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 0, 4, 0] },
  { deleted := ({10, 11} : Finset Vertex), root := 0, parents := [some 0, some 0, some 0, some 0, some 3, some 1, some 5, some 2, some 3, some 4, some 10, some 11], ranks := [0, 1, 1, 1, 2, 2, 3, 2, 2, 3, 0, 0] }
]

def allWitnessesValid : Bool := treeWitnesses.all witnessValidBool

def hasWitnessForIn (ws : List TreeWitness) (D : Finset Vertex) : Bool :=
  ws.any (fun w => decide (w.deleted = D))

def hasWitnessFor (D : Finset Vertex) : Bool := hasWitnessForIn treeWitnesses D

theorem allWitnessesValid_eq_true : allWitnessesValid = true := by decide

theorem hasWitnessFor_empty : hasWitnessFor (∅ : Finset Vertex) = true := by decide

theorem hasWitnessFor_single : ∀ x : Vertex,
    hasWitnessFor ({x} : Finset Vertex) = true := by decide

theorem hasWitnessFor_pair : ∀ x y : Vertex, x ≠ y →
    hasWitnessFor ({x, y} : Finset Vertex) = true := by decide

theorem hasWitnessFor_small_deletion {D : Finset Vertex} (hD : D.card ≤ 2) :
    hasWitnessFor D = true := by
  by_cases h0 : D.card = 0
  · have hEq : D = ∅ := Finset.card_eq_zero.mp h0
    subst D
    exact hasWitnessFor_empty
  by_cases h1 : D.card = 1
  · obtain ⟨x, hEq⟩ := Finset.card_eq_one.mp h1
    rw [hEq]
    exact hasWitnessFor_single x
  have h2 : D.card = 2 := by omega
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
  rw [hEq]
  exact hasWitnessFor_pair x y hxy

private theorem valid_of_mem_all {ws : List TreeWitness} {w : TreeWitness}
    (hvalid : ws.all witnessValidBool = true) (hw : w ∈ ws) :
    validWitness w := by
  induction ws with
  | nil => simp at hw
  | cons a rest ih =>
      have hp : witnessValidBool a = true ∧ rest.all witnessValidBool = true := by
        simpa [List.all_cons, Bool.and_eq_true] using hvalid
      rcases List.mem_cons.mp hw with rfl | hw
      · exact validWitness_of_bool w hp.1
      · exact ih hp.2 hw

private theorem witness_exists_of_hasWitnessForIn {ws : List TreeWitness}
    {D : Finset Vertex} (h : hasWitnessForIn ws D = true) :
    ∃ w, w ∈ ws ∧ w.deleted = D := by
  induction ws with
  | nil => simp [hasWitnessForIn] at h
  | cons a rest ih =>
      cases heq : decide (a.deleted = D) with
      | true =>
          exact ⟨a, by simp, of_decide_eq_true heq⟩
      | false =>
          have htail : hasWitnessForIn rest D = true := by
            simpa [hasWitnessForIn, heq] using h
          obtain ⟨w, hw, hwd⟩ := ih htail
          exact ⟨w, by simp [hw], hwd⟩

theorem adjacent_symmetric {a b : Vertex} (h : adjacent a b) : adjacent b a := by
  rcases h with hab | hba
  · exact Or.inr hab
  · exact Or.inl hba

theorem block_connected_after_two_deletions :
    ∀ D : Finset Vertex, D.card ≤ 2 → BlockConnected adjacent D Set.univ := by
  intro D hD u v hu huD hv hvD
  obtain ⟨w, hw, hwd⟩ := witness_exists_of_hasWitnessForIn
    (ws := treeWitnesses) (hasWitnessFor_small_deletion (D := D) hD)
  subst D
  have hcert : RootedParentCertificate adjacent w.deleted Set.univ w.root
      (parentAt w) (rankAt w) :=
    rootedCertificate_of_validWitness w
      (valid_of_mem_all allWitnessesValid_eq_true hw)
  have hs : ∀ ⦃a b : Vertex⦄, adjacent a b → adjacent b a := by
    intro a b hab
    exact adjacent_symmetric hab
  exact parent_certificate_connected adjacent w.deleted Set.univ w.root
    (parentAt w) (rankAt w) hcert hs (Set.mem_univ u) (Set.mem_univ v) huD hvD

end TLMC157
