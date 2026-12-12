import Strings.Geometry
import Strings.Atoms

/-!
  TLMC 3823. In type A₃ the two reduced words w₁ and w₂ for the longest
  element give different numbers of irreducible generators. This refutes
  the first conjunct, leaving no need for a C versus D comparison.
-/
namespace Strings

/-- Coordinates in crossing order for a reduced word of length six. -/
def Pt.coord (x : Pt) : Nat → Int
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | 4 => x.e
  | 5 => x.f
  | _ => 0

/-- The sum of the signed coordinates at all turns of the path. -/
def value (x : Pt) : Form → Int
  | [] => 0
  | (k,pos) :: p => (if pos then x.coord k else -x.coord k) + value x p

/-- Integral points in the type A₃ string cone, using the GP path definition.
    Only evaluated on reduced words for the longest element. -/
def StringCone (w : Word) (x : Pt) : Prop :=
  ∀ p, Rigorous w p → value x p ≥ 0

theorem reduced_length {w : Word} (h : ReducedLongest w) : w.length = 6 :=
  Nat.le_antisymm (h.2 w₁ reduced₁.1) (minimal w h.1)

theorem cone₁ : StringCone w₁ = C₁ := by
  funext x
  apply propext
  simp only [StringCone, paths₁, forms₁, List.forall_mem_cons, value, Pt.coord, C₁]
  simp
  omega

theorem cone₂ : StringCone w₂ = C₂ := by
  funext x
  apply propext
  simp only [StringCone, paths₂, forms₂, List.forall_mem_cons, value, Pt.coord, C₂]
  simp
  omega

/-- A finite cardinality with an exact enumeration as witness. -/
def HasAtomCount (w : Word) (n : Nat) : Prop :=
  ∃ S : List Pt, S.Nodup ∧ S.length = n ∧ ∀ x, Atom (StringCone w) x ↔ x ∈ S

theorem count_unique {w : Word} {m n : Nat}
    (h : HasAtomCount w m) (k : HasAtomCount w n) : m = n := by
  obtain ⟨s,hs,rfl,es⟩ := h
  obtain ⟨t,ht,rfl,et⟩ := k
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro a
  have e := (es a).symm.trans (et a)
  rw [hs.count, ht.count]
  by_cases ha : a ∈ s
  · simp [ha,e.mp ha]
  · simp [ha,mt e.mpr ha]

theorem six : HasAtomCount w₁ 6 := by
  unfold HasAtomCount
  rw [cone₁]
  exact ⟨S₁, by decide, rfl, first⟩

theorem seven : HasAtomCount w₂ 7 := by
  unfold HasAtomCount
  rw [cone₂]
  exact ⟨S₂, by decide, rfl, second⟩

/- The word "generators" can be taken literally. Every nonzero integral
   point in either cone is a sum of indecomposables. Each of those
   indecomposables belongs to every generating set. -/

inductive SumOf (G : Pt → Prop) : Pt → Prop where
  | zero : SumOf G O
  | single {x} : G x → SumOf G x
  | add {x y} : SumOf G x → SumOf G y → SumOf G (plus x y)

def Generates (G C : Pt → Prop) : Prop := ∀ x, SumOf G x ↔ C x

def MinimalGenerators (G C : Pt → Prop) : Prop :=
  Generates G C ∧ ∀ H, Generates H C → ∀ x, G x → H x

def weight (x : Pt) : Int := x.a + x.b + x.c + x.d + x.e + x.f

theorem add_weight (x y : Pt) : weight (plus x y) = weight x + weight y := by
  simp only [plus,weight]
  omega

theorem sum_of_atoms (C : Pt → Prop)
    (pos : ∀ x, C x → x ≠ O → 0 < weight x) (x : Pt) (hx : C x) :
    SumOf (Atom C) x := by
  classical
  generalize hn : (weight x).toNat = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h0 : x = O
    · rw [h0]
      exact .zero
    by_cases ha : Atom C x
    · exact .single ha
    have split : ∃ y z, C y ∧ C z ∧ x = plus y z ∧ y ≠ O ∧ z ≠ O := by
      apply Classical.byContradiction
      intro h
      apply ha
      refine ⟨hx,h0,?_⟩
      intro y z hy hz eq
      by_cases h1 : y = O
      · exact .inl h1
      exact .inr (Classical.byContradiction fun h2 => h ⟨y,z,hy,hz,eq,h1,h2⟩)
    obtain ⟨y,z,hy,hz,rfl,hy',hz'⟩ := split
    have hpy := pos y hy hy'
    have hpz := pos z hz hz'
    rw [add_weight] at hn
    exact .add (ih (weight y).toNat (by omega) y hy rfl)
               (ih (weight z).toNat (by omega) z hz rfl)

theorem mandatory {C H : Pt → Prop} (h : Generates H C) (x : Pt)
    (hx : Atom C x) : H x := by
  have hs := (h x).mpr hx.1
  induction hs with
  | zero => exact False.elim (hx.2.1 rfl)
  | single hg => exact hg
  | @add u v hu hv iu iv =>
    rcases hx.2.2 u v ((h u).mp hu) ((h v).mp hv) rfl with h0 | h0
    · subst u
      simp [plus,O] at hx ⊢
      exact iv hx
    · subst v
      simp [plus,O] at hx ⊢
      exact iu hx

theorem minimal_generators (C : Pt → Prop) (zero : C O)
    (closed : ∀ x y, C x → C y → C (plus x y))
    (pos : ∀ x, C x → x ≠ O → 0 < weight x) :
    MinimalGenerators (Atom C) C := by
  refine ⟨fun x => ⟨?_,sum_of_atoms C pos x⟩,fun _ h => mandatory h⟩
  intro hs
  induction hs with
  | zero => exact zero
  | single hx => exact hx.1
  | add _ _ h k => exact closed _ _ h k

theorem generators₁ : MinimalGenerators (Atom (StringCone w₁)) (StringCone w₁) := by
  rw [cone₁]
  apply minimal_generators
  · simp [C₁,O]
  · intros
    simp only [C₁,plus] at *
    omega
  · rintro ⟨a,b,c,d,e,f⟩ h h0
    simp [C₁,O,weight] at *
    omega

theorem generators₂ : MinimalGenerators (Atom (StringCone w₂)) (StringCone w₂) := by
  rw [cone₂]
  apply minimal_generators
  · simp [C₂,O]
  · intros
    simp only [C₂,plus] at *
    omega
  · rintro ⟨a,b,c,d,e,f⟩ h h0
    simp [C₂,O,weight] at *
    omega

theorem counterexample :
    ∃ u v : Word, ReducedLongest u ∧ ReducedLongest v ∧ pairIndex u ∧ pairIndex v ∧
      MinimalGenerators (Atom (StringCone u)) (StringCone u) ∧
      MinimalGenerators (Atom (StringCone v)) (StringCone v) ∧
      HasAtomCount u 6 ∧ HasAtomCount v 7 ∧
      ¬ ∃ n, HasAtomCount u n ∧ HasAtomCount v n := by
  refine ⟨w₁,w₂,reduced₁,reduced₂,pairIndex₁,pairIndex₂,generators₁,generators₂,six,seven,?_⟩
  rintro ⟨n,h,k⟩
  have : (6 : Nat) = 7 := (count_unique six h).trans (count_unique k seven)
  contradiction

/-- The A₃ specialization of word independence in the question. -/
def WordIndependentA3 : Prop :=
  ∃ n, ∀ w : Word, ReducedLongest w → HasAtomCount w n

theorem disproof : ¬ WordIndependentA3 := by
  obtain ⟨u,v,hu,hv,_,_,_,_,_,_,different⟩ := counterexample
  rintro ⟨n,h⟩
  exact different ⟨n,h u hu,h v hv⟩

#print axioms Strings.counterexample
#print axioms Strings.disproof
end Strings
