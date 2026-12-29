module

public import Logic
public import Table

@[expose] public section

/-! Definability of the table lookup relation using addition and the two valuations. -/

namespace TLMC.P00000000103

variable {n : ℕ} {α : Type} {e : α → Fin n → ℕ} {B s t u i j : α → ℕ}
variable {x y a b z : α → ℕ} {p : ℕ}

/-- On a power `q` of `p`, this tests `q ∣ x`, including the case `x = 0`. -/
private def DivF (p q x : ℕ) : Prop := x = 0 ∨ q ≤ val p x

private lemma divF_iff (hp : p.Prime) {q : ℕ} (hq : ∃ k : ℕ, q = p ^ k) (x : ℕ) :
    DivF p q x ↔ q ∣ x := by
  obtain ⟨k, rfl⟩ := hq
  exact (divPow_iff hp k x).symm

private lemma dDivF (hp : p.Prime) (ha : T e a) (hx : T e x) :
    D e (fun r ↦ DivF p (a r) (x r)) :=
  hx.zero.or (ha.le (hx.vp hp))

private def BitF (p x z : ℕ) : Prop :=
  ∃ r d : ℕ, x = r + d ∧ z ≤ r ∧ r < p * z ∧ DivF p (p * z) d

private lemma bitF_iff (hp : p.Prime) (x z : ℕ) (hz : ∃ k : ℕ, z = p ^ k) :
    BitF p x z ↔ Bit p x z := by
  obtain ⟨k, rfl⟩ := hz
  have hq : ∃ l : ℕ, p * p ^ k = p ^ l := ⟨k + 1, (pow_succ' p k).symm⟩
  simp only [BitF, Bit, divF_iff hp hq]

private lemma dBitF (hp : p.Prime) (hx : T e x) (hz : T e z)
    (hm : T e (fun r ↦ p * z r)) : D e (fun r ↦ BitF p (x r) (z r)) := by
  unfold BitF
  apply dex
  apply dex
  exact (hx.w.w.eq (here.w.add here)).and ((hz.w.w.le here.w).and
    ((here.w.lt hm.w.w).and (dDivF hp hm.w.w here)))

private def LeastF (a b x : ℕ) : Prop :=
  0 < x ∧ DivF 2 a x ∧ DivF 3 b x ∧
    ∀ y : ℕ, 0 < y → DivF 2 a y → DivF 3 b y → x ≤ y

private lemma leastF_iff {a b : ℕ} (ha : ∃ k : ℕ, a = 2 ^ k) (hb : ∃ k : ℕ, b = 3 ^ k)
    (x : ℕ) : LeastF a b x ↔ LeastMultiple a b x := by
  simp only [LeastF, LeastMultiple, divF_iff Nat.prime_two ha, divF_iff Nat.prime_three hb]

private lemma dLeastF (ha : T e a) (hb : T e b) (hx : T e x) :
    D e (fun r ↦ LeastF (a r) (b r) (x r)) := by
  unfold LeastF
  refine hx.pos.and ((dDivF Nat.prime_two ha hx).and ((dDivF Nat.prime_three hb hx).and ?_))
  apply dall
  exact here.pos.imp ((dDivF Nat.prime_two ha.w here).imp
    ((dDivF Nat.prime_three hb.w here).imp (hx.w.le here)))

private lemma dLargest (hz : T e z) (hx : T e x) :
    D e (fun r ↦ LargestPowTwo (z r) (x r)) := by
  unfold LargestPowTwo
  refine (hz.power Nat.prime_two).and ((hz.le hx).and ?_)
  apply dall
  exact (here.power Nat.prime_two).imp ((here.le hx.w).imp (here.le hz.w))

private def CellF (a b z : ℕ) : Prop :=
  ∃ x : ℕ, LeastF a b x ∧ LargestPowTwo z x

private lemma cellF_iff {a b : ℕ} (ha : ∃ k : ℕ, a = 2 ^ k) (hb : ∃ k : ℕ, b = 3 ^ k)
    (z : ℕ) : CellF a b z ↔ Cell a b z :=
  exists_congr fun x ↦ and_congr (leastF_iff ha hb x) Iff.rfl

private lemma dCellF (ha : T e a) (hb : T e b) (hz : T e z) :
    D e (fun r ↦ CellF (a r) (b r) (z r)) := by
  unfold CellF
  apply dex
  exact (dLeastF ha.w hb.w here).and (dLargest hz.w here)

private lemma twiceT (hx : T e x) : T e (fun r ↦ 2 * x r) := by
  simpa only [two_mul] using hx.add hx

private lemma thriceT (hx : T e x) : T e (fun r ↦ 3 * x r) := by
  simpa only [Nat.succ_mul 2] using (twiceT hx).add hx

private def RowF (a b t : ℕ) : Prop := ∃ z, CellF a b z ∧ BitF 2 t z

private lemma rowF_iff {a b : ℕ} (ha : ∃ k : ℕ, a = 2 ^ k) (hb : ∃ k : ℕ, b = 3 ^ k)
    (t : ℕ) : RowF a b t ↔ ∃ z, Cell a b z ∧ Bit 2 t z := by
  unfold RowF
  apply exists_congr
  intro z
  rw [cellF_iff ha hb z]
  apply and_congr_right
  rintro ⟨_, _, hz⟩
  exact bitF_iff Nat.prime_two t z hz.1

private lemma dRowF (ha : T e a) (hb : T e b) (ht : T e t) :
    D e (fun r ↦ RowF (a r) (b r) (t r)) := by
  unfold RowF
  apply dex
  exact (dCellF ha.w hb.w here).and (dBitF Nat.prime_two ht.w here (twiceT here))

/-- The table lookup predicate is definable with raw bounds and markers and encoded indices. -/
lemma dEntry (hB : T e B) (hs : T e s) (ht : T e t) (hu : T e u) (hi : E e i) (hj : E e j) :
    D e (fun r ↦ Entry (B r) (s r) (t r) (u r) (i r) (j r)) := by
  unfold E at hi hj
  unfold Entry
  apply D.and (hj.le hB)
  apply dex
  refine ((here.power Nat.prime_three).and ((dBitF Nat.prime_three hs.w here (thriceT here)).and
    ((dRowF hi.w here ht.w).and (dRowF hj.w here hu.w)))).iff ?_
  intro r
  apply and_congr_right
  intro hb
  exact and_congr (bitF_iff Nat.prime_three _ _ hb)
    (and_congr (rowF_iff ⟨i r.1, rfl⟩ hb _) (rowF_iff ⟨j r.1, rfl⟩ hb _))

end TLMC.P00000000103
