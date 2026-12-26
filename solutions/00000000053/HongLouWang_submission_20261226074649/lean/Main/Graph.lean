module

public import Main.Geometry

@[expose] public section

namespace TLMC.P00000000053
open Finset
open scoped Classical

/-- The cut at each point joins the two parts of its pencil. -/
def edge {V P : Type} (I : V → P → Prop) (c : V → P → Bool) (a b : V) :=
  ∃ p, I a p ∧ I b p ∧ c a p ≠ c b p

lemma edgeSym {V P : Type} {I : V → P → Prop} {c : V → P → Bool} {a b : V} :
    edge I c a b → edge I c b a
  | ⟨p, ha, hb, h⟩ => ⟨p, hb, ha, h.symm⟩

lemma edgeNe {V P : Type} {I : V → P → Prop} {c : V → P → Bool} {a b : V}
    (h : edge I c a b) : a ≠ b := by
  obtain ⟨p, _, _, e⟩ := h
  exact fun he ↦ e (congrArg (fun x ↦ c x p) he)

private lemma diffPts {V P : Type} {I : V → P → Prop} {c : V → P → Bool}
    (uniq : ∀ {a b p r}, a ≠ b → I a p → I b p → I a r → I b r → p = r)
    {a b d : V} {p r : P} (bp : I b p) (dr : I d r)
    (ab : c a p ≠ c b p) (ad : c a r ≠ c d r) (bd : edge I c b d) : p ≠ r := by
  rintro rfl
  have ne := edgeNe bd
  obtain ⟨u,bu,du,h⟩ := bd
  obtain rfl := uniq ne bp dr bu du
  cases ha : c a p <;> cases hb : c b p <;> cases hd : c d p <;> simp_all

variable {F : Type} [Field F] {V P : Finset (F × F)}

def lineInc (a : V) (p : P) := inc a.val p.val

lemma uniqueInc {a b : V} {p r : P} (h : a ≠ b) (i : lineInc a p) (j : lineInc b p)
    (k : lineInc a r) (l : lineInc b r) : p = r :=
  Subtype.ext (uniquePt (mt Subtype.ext h) i j k l)

theorem freeFour (s : F →+* F) (hp : ∀ p ∈ P, onH s p) (c : V → P → Bool)
    (a b g d : V) (ab : edge lineInc c a b) (ag : edge lineInc c a g)
    (ad : edge lineInc c a d) (bg : edge lineInc c b g) (bd : edge lineInc c b d)
    (gd : edge lineInc c g d) : False := by
  have hab := edgeNe ab
  have had := edgeNe ad
  have hbd := edgeNe bd
  obtain ⟨p, ap, bp, ep⟩ := ab
  obtain ⟨r, ar, gr, er⟩ := ag
  obtain ⟨z, az, dz, ez⟩ := ad
  have hpr := diffPts uniqueInc bp gr ep er bg
  have hpz := diffPts uniqueInc bp dz ep ez bd
  have hrz := diffPts uniqueInc gr dz er ez gd
  obtain ⟨u, bu, gu, eu⟩ := bg
  obtain ⟨v, bv, dv, ev⟩ := bd
  have hpu := diffPts uniqueInc ap gu ep.symm eu (show edge lineInc c a g from ⟨r,ar,gr,er⟩)
  have huv := diffPts uniqueInc gu dv eu ev gd
  obtain ⟨w, gw, dw, _⟩ := gd
  exact noON s a b g d p r u z v w (mt Subtype.ext hab) (mt Subtype.ext had)
    (mt Subtype.ext hbd) ap bp ar gr bu gu az dz bv dv gw dw (hp p p.prop) (hp r r.prop)
    (hp u u.prop) (hp z z.prop) (hp v v.prop) (hp w w.prop) (mt Subtype.ext hpr)
    (mt Subtype.ext hpu) (mt Subtype.ext hpz) (mt Subtype.ext hrz) (mt Subtype.ext huv)

/-- The small sides of the cuts give a lower bound on the sum of degrees. -/
theorem dense {X Y : Type} [Fintype Y] (I : X → Y → Prop) [∀ a p, Decidable (I a p)]
    (uniq : ∀ {a b p r}, a ≠ b → I a p → I b p → I a r → I b r → p = r)
    (c : X → Y → Bool) (q : ℕ) (hq : 0 < q) (hy : Fintype.card Y ≤ q^3)
    (S : Finset X) (hs : 8*q^2 ≤ S.card)
    (hb : ∀ b : Y → Bool, q*S.card ≤ 8 * ∑ p : Y, (S.filter fun v ↦ I v p ∧ c v p ≠ b p).card) :
    ∃ v ∈ S, S.card ≤ 64*q*(S.filter (edge I c v)).card := by
  let L (p : Y) (j : Bool) := S.filter fun a ↦ I a p ∧ c a p ≠ j
  let b (p : Y) := decide ((L p true).card ≤ (L p false).card)
  let f (p : Y) := (L p (b p)).card
  let E (p : Y) := L p (b p) ×ˢ L p (!(b p))
  have ec (p : Y) : f p ^ 2 ≤ (E p).card := by
    rw [show E p = _ ×ˢ _ from rfl, card_product, sq]
    apply Nat.mul_le_mul_left
    by_cases h : (L p true).card ≤ (L p false).card
    · simp [f,b,h]
    · simpa [f,b,h] using le_of_not_ge h
  have eh {p : Y} {x : X × X} (h : x ∈ E p) :
      x.1 ∈ S ∧ x.2 ∈ S ∧ I x.1 p ∧ I x.2 p ∧ c x.1 p ≠ c x.2 p := by
    simp only [E,L,mem_product,mem_filter] at h
    refine ⟨h.1.1,h.2.1,h.1.2.1,h.2.2.1,?_⟩
    cases e : b p <;> cases e1 : c x.1 p <;> cases e2 : c x.2 p <;> simp_all
  have dis : (↑(univ : Finset Y) : Set Y).PairwiseDisjoint E := by
    intro p _ r _ h
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨_,_,a,d,e⟩ := eh i
    obtain ⟨_,_,a',d',_⟩ := eh j
    exact h (uniq (fun eq ↦ e (congrArg (fun v ↦ c v p) eq)) a d a' d')
  have bound : ∑ p, f p ^ 2 ≤ ∑ v ∈ S, (S.filter (edge I c v)).card := by
    have sub : univ.biUnion E ⊆ (S ×ˢ S).filter (fun x ↦ edge I c x.1 x.2) := by
      intro x hx
      obtain ⟨p,_,h⟩ := mem_biUnion.mp hx
      obtain ⟨i,j,a,d,e⟩ := eh h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨i,j⟩,p,a,d,e⟩
    have h := card_le_card sub
    simp only [card_biUnion dis,card_filter,sum_product] at h
    simp only [card_filter]
    exact (sum_le_sum fun p _ ↦ ec p).trans h
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Y ↦ (1 : ℕ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at cs
  have pos : 0 < S.card := lt_of_lt_of_le (by positivity) hs
  have aux : S.card * S.card ≤ 64*q*(∑ v ∈ S, (S.filter (edge I c v)).card) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    calc
      _ = (q*S.card)^2 := by ring
      _ ≤ (8 * ∑ p, f p)^2 := Nat.pow_le_pow_left (hb b) _
      _ = 64 * (∑ p, f p)^2 := by ring
      _ ≤ 64 * (q^3 * ∑ v ∈ S, (S.filter (edge I c v)).card) :=
        Nat.mul_le_mul_left _ (cs.trans (Nat.mul_le_mul hy bound))
      _ = _ := by ring
  by_contra! h
  have bad := sum_lt_sum_of_nonempty (card_pos.mp pos) h
  rw [← mul_sum, sum_const, smul_eq_mul] at bad
  exact bad.not_ge aux

end TLMC.P00000000053
