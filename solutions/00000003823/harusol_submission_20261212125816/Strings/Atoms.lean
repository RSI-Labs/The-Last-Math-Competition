import Std

/-!
  Classify irreducible points of two explicit systems of inequalities.
  The equalities of these systems with the path cones are proved in
  Strings.lean. There is no bound on the coordinates.
-/
namespace Strings

structure Pt where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving DecidableEq, Repr

def O : Pt := ⟨0,0,0,0,0,0⟩
def plus (x y : Pt) : Pt :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩
def diff (x y : Pt) : Pt :=
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d,x.e-y.e,x.f-y.f⟩

/-- A nonzero member of C with no decomposition into two nonzero members. -/
def Atom (C : Pt → Prop) (x : Pt) :=
  C x ∧ x ≠ O ∧ ∀ y z, C y → C z → x = plus y z → y = O ∨ z = O

def C₁ (x : Pt) :=
  x.a ≥ 0 ∧ x.b ≥ x.c ∧ x.c ≥ 0 ∧ x.d ≥ x.e ∧ x.e ≥ x.f ∧ x.f ≥ 0

def C₂ (x : Pt) :=
  x.a ≥ 0 ∧ x.b ≥ x.f ∧ x.c ≥ x.d+x.f ∧ x.d ≥ 0 ∧ x.e ≥ x.f ∧ x.f ≥ 0 ∧ x.b+x.d ≥ x.e

def S₁ : List Pt :=
  [⟨1,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,1,1,0,0,0⟩,
   ⟨0,0,0,1,0,0⟩,⟨0,0,0,1,1,0⟩,⟨0,0,0,1,1,1⟩]
def S₂ : List Pt :=
  [⟨1,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,1,0,0,1,0⟩,⟨0,0,1,0,0,0⟩,
   ⟨0,0,1,1,0,0⟩,⟨0,0,1,1,1,0⟩,⟨0,1,1,0,1,1⟩]

/-- A nonzero point admits subtraction of some listed point. If the
    original point was irreducible, the remainder must therefore be zero. -/
theorem exactList (C : Pt → Prop) (S : List Pt)
    (peel : ∀ x, C x → x ≠ O → ∃ v ∈ S, C (diff x v))
    (sound : ∀ v ∈ S, Atom C v) (x : Pt) : Atom C x ↔ x ∈ S := by
  refine ⟨fun ⟨hx, hn, irr⟩ ↦ ?_, sound x⟩
  obtain ⟨v, hv, hrest⟩ := peel x hx hn
  have h := sound v hv
  have hxv : x = plus v (diff x v) := by
    cases x
    simp [plus, diff]
    omega
  have hz := (irr v (diff x v) h.1 hrest hxv).resolve_left h.2.1
  rw [hz] at hxv
  simpa [hxv, plus, O] using hv

set_option maxHeartbeats 2000000

theorem first (x : Pt) : Atom C₁ x ↔ x ∈ S₁ := by
  apply exactList
  · rintro ⟨a,b,c,d,e,f⟩ hx hn
    simp [C₁,O] at hx hn
    by_cases h : a > 0
    · exact ⟨⟨1,0,0,0,0,0⟩, by decide, by simp [diff,C₁]; omega⟩
    by_cases h : b > c
    · exact ⟨⟨0,1,0,0,0,0⟩, by decide, by simp [diff,C₁]; omega⟩
    by_cases h : c > 0
    · exact ⟨⟨0,1,1,0,0,0⟩, by decide, by simp [diff,C₁]; omega⟩
    by_cases h : d > e
    · exact ⟨⟨0,0,0,1,0,0⟩, by decide, by simp [diff,C₁]; omega⟩
    by_cases h : e > f
    · exact ⟨⟨0,0,0,1,1,0⟩, by decide, by simp [diff,C₁]; omega⟩
    exact ⟨⟨0,0,0,1,1,1⟩, by decide, by simp [diff,C₁]; omega⟩
  · intro v hv
    simp [S₁] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨by simp [C₁], by decide, ?_⟩ <;>
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ <;> simp [C₁,plus,O] <;> omega

theorem second (x : Pt) : Atom C₂ x ↔ x ∈ S₂ := by
  apply exactList
  · rintro ⟨a,b,c,d,e,f⟩ hx hn
    simp [C₂,O] at hx hn
    by_cases h : a > 0
    · exact ⟨⟨1,0,0,0,0,0⟩, by decide, by simp [diff,C₂]; omega⟩
    by_cases h : f > 0
    · exact ⟨⟨0,1,1,0,1,1⟩, by decide, by simp [diff,C₂]; omega⟩
    by_cases h : c > d + f
    · exact ⟨⟨0,0,1,0,0,0⟩, by decide, by simp [diff,C₂]; omega⟩
    by_cases hb : b > f
    · by_cases he : e > f
      · exact ⟨⟨0,1,0,0,1,0⟩, by decide, by simp [diff,C₂]; omega⟩
      exact ⟨⟨0,1,0,0,0,0⟩, by decide, by simp [diff,C₂]; omega⟩
    by_cases he : e > f
    · exact ⟨⟨0,0,1,1,1,0⟩, by decide, by simp [diff,C₂]; omega⟩
    exact ⟨⟨0,0,1,1,0,0⟩, by decide, by simp [diff,C₂]; omega⟩
  · intro v hv
    simp [S₂] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨by simp [C₂], by decide, ?_⟩ <;>
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ <;> simp [C₂,plus,O] <;> omega

theorem unequal :
    (∀ x, Atom C₁ x ↔ x ∈ S₁) ∧ (∀ x, Atom C₂ x ↔ x ∈ S₂) ∧
    S₁.Nodup ∧ S₂.Nodup ∧ S₁.length = 6 ∧ S₂.length = 7 ∧ S₁.length ≠ S₂.length :=
  ⟨first, second, by decide⟩

#print axioms Strings.unequal
end Strings
