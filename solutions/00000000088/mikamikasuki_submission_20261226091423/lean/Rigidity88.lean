import Germ88
namespace Period88
theorem measure_affine {X : Type} (U : Set X) (u v : X → ℝ) (p : ℝ) (hp : 0 < p)
    (h : ∀ x ∈ U, ∀ y ∈ U, |v x - v y| = p * |u x - u y|) :
    ∃ e : Bool, ∃ c : ℝ, ∀ x ∈ U, v x = signR e * p * u x + c := by
  by_cases hu : U.Nonempty
  · obtain ⟨x,hx⟩ := hu
    let a := fun y => p * u y
    have ha : ∀ y ∈ U, ∀ z ∈ U, |v y - v z| = |a y - a z| := by
      intro y hy z hz
      rw [h y hy z hz]
      simp only [a,← mul_sub,abs_mul,abs_of_pos hp]
    have alt : ∀ y ∈ U, v y - v x = a y - a x ∨ v y - v x = -(a y - a x) :=
      fun y hy => abs_eq_abs.mp (ha y hy x hx)
    by_cases hall : ∀ y ∈ U, v y - v x = a y - a x
    · refine ⟨false,v x - a x,fun y hy => ?_⟩
      rw [show signR false = 1 from rfl,one_mul]
      change v y = a y + _
      linarith [hall y hy]
    push Not at hall
    obtain ⟨z,hz,hn⟩ := hall
    have hz' := (alt z hz).resolve_left hn
    refine ⟨true,v x + a x,fun y hy => ?_⟩
    rw [show signR true = -1 from rfl,neg_one_mul,neg_mul]
    change v y = -a y + _
    rcases alt y hy with h1 | h1
    · rcases abs_eq_abs.mp (ha y hy z hz) with h2 | h2
      · exfalso
        apply hn
        linarith
      · linarith
    · linarith
  exact ⟨false,0,fun x hx => (hu ⟨x,hx⟩).elim⟩
end Period88
