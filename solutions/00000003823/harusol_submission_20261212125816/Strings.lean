import Strings.Crystal

/- Integral points obtained from finite nonnegative rational combinations:
   after clearing denominators, a positive multiple of a point is a sum. -/
namespace Strings

def scale (k : Int) (x : Pt) : Pt :=
  ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f⟩

def IntegralHull (G : Pt → Prop) (x : Pt) :=
  ∃ k : Int, 0 < k ∧ SumOf G (scale k x)

theorem saturation (w : Word) : IntegralHull (StringCone w) = StringCone w := by
  have coord (k : Int) (x : Pt) (i : Nat) : (scale k x).coord i = k*x.coord i := by
    unfold Pt.coord
    split <;> simp [scale]
  have linear (k : Int) (x : Pt) (p : Form) : value (scale k x) p = k * value x p := by
    induction p with
    | nil => simp [value]
    | cons a p ih =>
      obtain ⟨i,b⟩ := a
      cases b <;> simp [value,ih,coord,Int.mul_add,Int.mul_neg]
  have sums (x : Pt) (hx : SumOf (StringCone w) x) : StringCone w x := by
    intro p hp
    have zero : value O p = 0 := by
      have h : scale 0 O = O := by simp [scale,O]
      rw [← h, linear, Int.zero_mul]
    have add (u v : Pt) : value (plus u v) p = value u p + value v p := by
      have e (i : Nat) : (plus u v).coord i = u.coord i + v.coord i := by
        unfold Pt.coord
        split <;> simp [plus]
      clear hp zero
      induction p with
      | nil => simp [value]
      | cons a p ih =>
        obtain ⟨i,b⟩ := a
        cases b <;> simp [value,ih,e] <;> omega
    induction hx with
    | zero => omega
    | single h => exact h p hp
    | add _ _ h₁ h₂ => rw [add]; omega
  funext x
  apply propext
  constructor
  · rintro ⟨k,hk,h⟩ p hp
    have hn := sums _ h p hp
    rw [linear] at hn
    by_cases hneg : value x p < 0
    · have := Int.mul_neg_of_pos_of_neg hk hneg
      omega
    · omega
  · intro h
    have one : scale 1 x = x := by simp [scale]
    exact ⟨1, by decide, one.symm ▸ (show SumOf (StringCone w) x from .single h)⟩


/-- Integral points of the rational conical hull of string parameters. -/
def IntegralPoints (w : Word) := IntegralHull (Crystal.Image w)

theorem integral₁ : IntegralPoints w₁ = StringCone w₁ := by
  rw [IntegralPoints, Crystal.agreement.1, saturation]
theorem integral₂ : IntegralPoints w₂ = StringCone w₂ := by
  rw [IntegralPoints, Crystal.agreement.2, saturation]

def Counts (w : Word) (n : Nat) : Prop :=
  ∃ S : List Pt, S.Nodup ∧ S.length = n ∧
    ∀ x, Atom (IntegralPoints w) x ↔ x ∈ S

theorem integral_counterexample :
    ReducedLongest w₁ ∧ ReducedLongest w₂ ∧
    MinimalGenerators (Atom (IntegralPoints w₁)) (IntegralPoints w₁) ∧
    MinimalGenerators (Atom (IntegralPoints w₂)) (IntegralPoints w₂) ∧
    Counts w₁ 6 ∧ Counts w₂ 7 ∧ ¬ ∃ n, Counts w₁ n ∧ Counts w₂ n := by
  simp only [Counts, integral₁, integral₂]
  refine ⟨reduced₁, reduced₂, generators₁, generators₂, six, seven, ?_⟩
  rintro ⟨n,h,k⟩
  have : (6 : Nat) = 7 := (count_unique six h).trans (count_unique k seven)
  contradiction

theorem integral_disproof :
    ¬ ∃ n, ∀ w : Word, ReducedLongest w → Counts w n := by
  obtain ⟨h₁,h₂,_,_,_,_,hne⟩ := integral_counterexample
  rintro ⟨n,h⟩
  exact hne ⟨n,h w₁ h₁,h w₂ h₂⟩

#print axioms Strings.integral_counterexample
#print axioms Strings.integral_disproof
end Strings
