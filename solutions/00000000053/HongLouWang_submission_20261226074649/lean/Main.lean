module

public import Main.Ramsey
public import Main.Unital
public import Main.Geometry
public import Main.Random
public import Main.Graph
public import Main.Container
public import Main.Sample
public import Main.Growth

public section

namespace TLMC.P00000000053
open Finset Filter
open scoped Classical

/-- The sample of secants defeats the Ramsey property up to its cardinality. -/
theorem R4_lower (n q : ℕ) (hn : 1 ≤ n) (hq : q = 2^n) (hb : 64*n+8 ≤ q)
    (k : ℕ) (hk : 4096*q*n^2 ≤ k) : q^3 ≤ 2*R4 k := by
  have h := unital n hn
  dsimp only at h
  rw [← hq] at h
  obtain ⟨F,fieldF,s,V,P,_,hl,hv,hp,hcurve,hi⟩ := h
  have hl' : q^4 ≤ 2*Fintype.card V := by simpa using hl
  have hv' : Fintype.card V ≤ q^4 := by simpa using hv
  have hp' : Fintype.card P ≤ q^3 := by simpa using hp
  have hi' (a : V) : q ≤ (univ.filter (lineInc a : P → Prop)).card := by
    rw [← attach_eq_univ]
    change q ≤ (P.attach.filter fun p ↦ inc a.val p.val).card
    rw [filter_attach (inc a.val) P, card_map, card_attach]
    exact (hi a a.prop).trans (card_le_card (fun _ h ↦ mem_filter.mpr (mem_filter.mp h)))
  obtain ⟨c,good⟩ := randomBits n q hb hq hv' hp' lineInc hi'
  let R := edge lineInc c
  have pos : 0 < q := by omega
  obtain ⟨C,hc,ht,cover⟩ := containers R n q pos hq hv' fun S hs ↦
    dense lineInc uniqueInc c q pos hp' S hs (good S hs)
  obtain ⟨S,hs,small⟩ := sample n q hn hq hb hl' hv' C hc ht
  have lt : S.card < R4 k := by
    by_contra! big
    obtain ⟨A,sub,ha,ind⟩ := R4_spec k V S R big (fun _ _ ↦ edgeSym)
      (fun _ e ↦ edgeNe e rfl) (freeFour s hcurve c)
    obtain ⟨T,hT,hAT⟩ := cover A ind
    exact (small T hT).not_ge (hk.trans (ha.trans (card_le_card (subset_inter sub hAT))))
  exact hs.trans (Nat.mul_le_mul_left 2 lt.le)

/-- The cubic-power asymptotic and the failure of every smaller fixed exponent. -/
theorem main :
    Tendsto (fun k : ℕ ↦ Real.log (R4 k) / Real.log k) atTop (nhds 3) ∧
    (∀ a C : ℝ, a < 3 → ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ a < R4 k) :=
  growth R4 (fun k _ ↦ R4_upper k) R4_lower

end TLMC.P00000000053
