import Signs88

namespace Period88
variable {X I : Type} [TopologicalSpace X] {F : SignedAtlas X I}

def directed (f : X → X) (m : X → Bool) (x : X × Bool) : X × Bool :=
  (f x.1, x.2 ^^ m x.1)

def liftedMap (f : X ≃ₜ X) (m : X → Bool) : (X × Bool) ≃ (X × Bool) where
  toFun := directed f m
  invFun := directed f.symm (fun y => m (f.symm y))
  left_inv := by rintro ⟨x,b⟩; simp [directed]
  right_inv := by rintro ⟨x,b⟩; simp [directed]

/-- The relative sign of the transverse slope is computed in local axes
from its sign in the arbitrary pointwise reference frames. -/
def SignedAffine (F : SignedAtlas X I) (f : X → X) (m : X → Bool) (p : ℝ) :=
  ∀ i x, x ∈ (F.chart i).source → ∃ j e c, ∃ U : Set X,
    IsOpen U ∧ x ∈ U ∧ U ⊆ (F.chart i).source ∧
    ∀ y ∈ U, f y ∈ (F.chart j).source ∧
      (F.axis i y ^^ m y ^^ F.axis j (f y)) = e ∧
      (F.chart j (f y)).1 = signR e * p * (F.chart i y).1 + c

def sheet (F : SignedAtlas X I) (i : I) (s : Bool) (x : X) : X × Bool :=
  (x, s ^^ F.axis i x)

theorem chart_step {f : X → X} {m : X → Bool} {p : ℝ}
    (h : SignedAffine F f m p) (i : I) (s : Bool) (x : X) (hx : x ∈ (F.chart i).source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (F.chart i).source ∧
      ∀ y ∈ U, Travel F.lift (directed f m (sheet F i s x)) (directed f m (sheet F i s y))
        (p * (signR s * (F.chart i y).1 - signR s * (F.chart i x).1)) := by
  obtain ⟨j,e,c,U,ho,hu,hs,he⟩ := h i x hx
  refine ⟨U,ho,hu,hs,?_⟩
  have mem (z : X) (hz : z ∈ U) :
      directed f m (sheet F i s z) ∈ F.lift.patch (j,s ^^ e) := by
    refine ⟨(he z hz).1,?_⟩
    change (s ^^ F.axis i z ^^ m z ^^ F.axis j (f z)) = (s ^^ e)
    rw [← (he z hz).2.1]
    simp only [Bool.xor_assoc]
  intro y hy
  have t := Travel.segment (A := F.lift) (j,s ^^ e) _ _ (mem x hu) (mem y hy)
  convert t using 1
  change _ = signR (s ^^ e) * (F.chart j (f y)).1 - signR (s ^^ e) * (F.chart j (f x)).1
  rw [(he y hy).2.2,(he x hu).2.2,sign_mul]
  cases e <;> simp only [signR, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem SignedAffine.scales {f : X → X} {m : X → Bool} {p : ℝ}
    (h : SignedAffine F f m p) : Scales F.lift (directed f m) p := by
  rintro ⟨i,s⟩ ⟨a,u⟩ ⟨b,v⟩ ⟨ha,hu⟩ ⟨hb,hv⟩
  change (u ^^ F.axis i a) = s at hu
  change (v ^^ F.axis i b) = s at hv
  have eu : u = (s ^^ F.axis i a) := by rw [← hu]; simp
  have ev : v = (s ^^ F.axis i b) := by rw [← hv]; simp
  subst u; subst v
  let g := fun x => directed f m (sheet F i s x)
  let d := fun x => signR s * (F.chart i x).1
  refine propagate (F.connected i) (fun y => Travel F.lift (g a) (g y) (p * (d y - d a)))
    ?_ ha hb ?_
  · intro x hx
    obtain ⟨U,ho,ht,hs,he⟩ := chart_step h i s x hx
    refine ⟨U,ho,ht,hs,?_⟩
    intro y hy
    have t : Travel F.lift (g x) (g y) (p * (d y - d x)) := he y hy
    constructor
    · intro k
      convert k.join t using 1
      ring
    · intro k
      convert k.join t.reverse using 1
      ring
  · rw [sub_self,mul_zero]
    exact (periods F.lift (g a)).zero_mem

end Period88
#print axioms Period88.SignedAffine.scales
