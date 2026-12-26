import Local88
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Period88

def signR (s : Bool) : ℝ := if s then -1 else 1

theorem sign_mul (s t : Bool) : signR (s ^^ t) = signR s * signR t := by
  cases s <;> cases t <;> simp [signR]

theorem sign_abs (s : Bool) : |signR s| = 1 := by cases s <;> simp [signR]

/-- Unoriented expanding axis on the regular surface. At each point choose
a reference direction independently. The bit records whether the chart's
positive axis disagrees with it. There need not be a continuous choice. -/
structure SignedAtlas (X I : Type) [TopologicalSpace X] where
  chart : I → OpenPartialHomeomorph X (ℝ × ℝ)
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  connected : ∀ i, IsPreconnected (chart i).source
  axis : I → X → Bool
  bound : ℝ
  bounded : ∀ i x, x ∈ (chart i).source → |(chart i x).1| ≤ bound
  shifts : Set ℝ
  finite : shifts.Finite
  transition : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    signR (axis i x) * (chart i x).1 - signR (axis j x) * (chart j x).1 ∈ shifts
  varies : ∃ i x y, x ∈ (chart i).source ∧ y ∈ (chart i).source ∧
    (chart i x).1 ≠ (chart i y).1

variable {X I : Type} [TopologicalSpace X]

def SignedAtlas.lift (F : SignedAtlas X I) : Atlas (X × Bool) (I × Bool) where
  patch i := {x | x.1 ∈ (F.chart i.1).source ∧ (x.2 ^^ F.axis i.1 x.1) = i.2}
  coord i x := signR i.2 * (F.chart i.1 x.1).1
  cover x := by
    obtain ⟨i,h⟩ := F.cover x.1
    exact ⟨(i,x.2 ^^ F.axis i x.1),h,rfl⟩
  bound := F.bound
  bounded i x hx := by
    rw [abs_mul,sign_abs,one_mul]
    exact F.bounded _ _ hx.1
  shifts := F.shifts ∪ (fun r => -r) '' F.shifts
  finite := F.finite.union (F.finite.image _)
  transition := by
    rintro ⟨i,s⟩ ⟨j,t⟩ ⟨x,b⟩ ⟨hi,hs⟩ ⟨hj,ht⟩
    change (b ^^ F.axis i x) = s at hs
    change (b ^^ F.axis j x) = t at ht
    subst s; subst t
    have h := F.transition i j x hi hj
    simp only [sign_mul, mul_assoc, ← mul_sub]
    cases b
    · exact Or.inl (by simpa [signR] using h)
    · exact Or.inr ⟨_,h,by rw [show signR true = -1 by rfl, neg_one_mul]⟩
  varies := by
    obtain ⟨i,x,y,hx,hy,h⟩ := F.varies
    refine ⟨(i,false),(x,F.axis i x),(y,F.axis i y),⟨hx,by simp⟩,⟨hy,by simp⟩,?_⟩
    simpa [signR] using h

end Period88
