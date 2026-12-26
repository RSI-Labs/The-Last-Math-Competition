module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000053
variable {F : Type} [Field F] (s : F →+* F)

/-- A point of the affine Hermitian curve. -/
def onH (p : F × F) := p.2 + s p.2 = p.1 * s p.1

def inc (a p : F × F) := a.1 * p.1 + a.2 = p.2

lemma uniquePt {a b p r : F × F} (h : a ≠ b) (i : inc a p) (j : inc b p)
    (k : inc a r) (l : inc b r) : p = r := by
  unfold inc at *
  have e : (a.1-b.1)*(p.1-r.1) = 0 := by linear_combination i-j-k+l
  rcases mul_eq_zero.mp e with e|e
  · have E := sub_eq_zero.mp e
    rw [E] at i
    exact (h (Prod.ext E (by linear_combination i-j))).elim
  · have E := sub_eq_zero.mp e
    rw [E] at i
    exact Prod.ext E (by linear_combination k-i)

private def H (p r : F × F) := p.2 + s r.2 - p.1 * s r.1
private def t (d p : F × F) := p.2 - (d.1*p.1+d.2)

private lemma crossH (d a p r z : F × F) (ip : inc a p) (ir : inc a r)
    (iz : inc a z) (dz : inc d z) (hp : onH s p) (hr : onH s r) (hz : onH s z) :
    t d r * s (t d p) * H s p r + t d p * s (t d r) * H s r p = 0 := by
  let A := t d r
  let B := t d p
  have hx : A*p.1-B*r.1 = (A-B)*z.1 := by
    unfold inc at *
    dsimp [A,B,t]
    linear_combination -(p.1-z.1)*ir + (r.1-z.1)*ip + (p.1-r.1)*(iz-dz)
  have hy : A*p.2-B*r.2 = (A-B)*z.2 := by
    unfold inc at *
    linear_combination a.1*hx - A*ip + B*ir + (A-B)*iz
  have hx' := congrArg s hx
  have hy' := congrArg s hy
  simp only [map_sub,map_mul] at hx' hy'
  unfold onH at *
  change A*s B*H s p r + B*s A*H s r p = 0
  unfold H
  linear_combination A*s A*hp + B*s B*hr - (s A-s B)*hy - (A-B)*hy' +
    (s A*s p.1-s B*s r.1)*hx + (A-B)*z.1*hx' - (A-B)*(s A-s B)*hz

private def area (p r u : F × F) :=
  (p.1-r.1)*(u.2-r.2)-(u.1-r.1)*(p.2-r.2)

private lemma detH (p r u : F × F) (hp : onH s p) (hr : onH s r) (hu : onH s u) :
    H s p r * H s r u * H s u p + H s r p * H s u r * H s p u =
    area p r u * s (area p r u) := by
  have he (x : F × F) (h : onH s x) : s x.2 = x.1*s x.1-x.2 := by
    unfold onH at h
    linear_combination h
  simp only [H,area,map_sub,map_mul,he p hp,he r hr,he u hu]
  ring

/-- Six pairwise intersections cannot all lie on the curve without concurrency. -/
theorem noON (a b c d p r u z v w : F × F)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ap : inc a p) (bp : inc b p) (ar : inc a r) (cr : inc c r)
    (bu : inc b u) (cu : inc c u) (az : inc a z) (dz : inc d z)
    (bv : inc b v) (dv : inc d v) (cw : inc c w) (dw : inc d w)
    (hp : onH s p) (hr : onH s r) (hu : onH s u)
    (hz : onH s z) (hv : onH s v) (hw : onH s w)
    (hpr : p ≠ r) (hpu : p ≠ u) (hpz : p ≠ z) (hrz : r ≠ z) (huv : u ≠ v) : False := by
  have nt (x : F × F) (h : ¬ inc d x) : t d x ≠ 0 := fun e ↦ h (sub_eq_zero.mp e).symm
  have tp := nt p (fun e ↦ hpz (uniquePt had ap e az dz))
  have tr := nt r (fun e ↦ hrz (uniquePt had ar e az dz))
  have tu := nt u (fun e ↦ huv (uniquePt hbd bu e bv dv))
  have na : area p r u ≠ 0 := by
    intro e
    have ne : p.1-r.1 ≠ 0 := by
      intro E
      have eq := sub_eq_zero.mp E
      unfold inc at ap ar
      rw [eq] at ap
      exact hpr (Prod.ext eq (by linear_combination ar-ap))
    apply hpu
    apply uniquePt hab ap bp _ bu
    unfold inc at ap ar ⊢
    unfold area at e
    apply mul_left_cancel₀ ne
    linear_combination -e + (u.1-r.1)*ap - (u.1-p.1)*ar
  have e1 := eq_neg_of_add_eq_zero_left (crossH s d a p r z ap ar az dz hp hr hz)
  have e2 := eq_neg_of_add_eq_zero_left (crossH s d c r u w cr cu cw dw hr hu hw)
  have e3 := eq_neg_of_add_eq_zero_left (crossH s d b u p v bu bp bv dv hu hp hv)
  have e := congrArg₂ (· * ·) (congrArg₂ (· * ·) e1 e2) e3
  have bad : t d p*t d r*t d u*s (t d p)*s (t d r)*s (t d u)*
      (area p r u * s (area p r u)) = 0 := by
    rw [← detH s p r u hp hr hu]
    linear_combination e
  simp [tp,tr,tu,na] at bad

end TLMC.P00000000053
