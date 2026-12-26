import Period88
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace Period88
variable {X I : Type} {A : Atlas X I} {x y : X} {r t : ℝ}

/-- An image of a chart segment may pass through several target charts. -/
def Scales (A : Atlas X I) (f : X → X) (t : ℝ) :=
  ∀ i x y, x ∈ A.patch i → y ∈ A.patch i →
    Travel A (f x) (f y) (t * (A.coord i y - A.coord i x))

theorem Scales.travel {f : X → X} (hf : Scales A f t) (h : Travel A x y r) :
    Travel A (f x) (f y) (t * r) := by
  induction h with
  | segment i a b ha hb => exact hf i a b ha hb
  | join _ _ ih ij => rw [mul_add]; exact .join ih ij

theorem Scales.iterate {f : X → X} (hf : Scales A f t) (h : Travel A x y r) (n : ℕ) :
    Travel A (f^[n] x) (f^[n] y) (t ^ n * r) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact hf.travel ih

theorem unbounded {f : X → X} (hf : Scales A f t) (ht : 1 < t) (B : ℝ) :
    ∃ x y r, Travel A x y r ∧ B < |r| := by
  obtain ⟨i,x,y,hx,hy,hn⟩ := A.varies
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (B / |A.coord i y - A.coord i x|) ht
  refine ⟨_,_,_,hf.iterate (.segment i x y hx hy) n,?_⟩
  rw [abs_mul, abs_of_pos (pow_pos (lt_trans zero_lt_one ht) n)]
  exact (div_lt_iff₀ hpos).mp hn'

end Period88
