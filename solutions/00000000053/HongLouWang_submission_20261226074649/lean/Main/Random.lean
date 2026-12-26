module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000053

open Finset

/-- Union bound in a form where no division is needed, even when `s` is empty. -/
private lemma unionBudget {ι X : Type} [DecidableEq X] (s : Finset ι) (A : ι → Finset X)
    (d B : ℕ) (h : ∀ i ∈ s, (A i).card * (d * s.card) ≤ B) :
    (s.biUnion A).card * d ≤ B := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hs)
  calc
    _ ≤ ((∑ i ∈ s, (A i).card) * d) * s.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)
    _ = ∑ i ∈ s, (A i).card * (d * s.card) := by rw [mul_assoc, sum_mul]
    _ ≤ ∑ _i ∈ s, B := sum_le_sum h
    _ = B * s.card := by simp [mul_comm]

/-- The fourth power comparison underlying the exponential moment bound. -/
private lemma weightBound (k m r a : ℕ) (hk : 4 * k ≤ m) (ha : 7 * m ≤ 8 * a) :
    2 ^ k * (5 ^ m * 2 ^ r) ≤ 4 ^ a * 2 ^ (m + r) := by
  by_contra! hc
  apply (Nat.pow_lt_pow_left hc (by decide : 4 ≠ 0)).not_ge
  calc
    _ = (2 ^ (k * 4)) * ((5 ^ 4) ^ m * 2 ^ (r * 4)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m 4, pow_mul 5]
    _ ≤ (2 ^ (k * 4)) * ((2 ^ 10) ^ m * 2 ^ (r * 4)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by decide : 5 ^ 4 ≤ 2 ^ 10) _))
    _ = 2 ^ (k * 4 + (10 * m + r * 4)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (2 * (a * 4) + (m + r) * 4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by
      rw [pow_add, pow_mul 2 2, pow_mul 2 (m + r), show (2 : ℕ)^2 = 4 by decide,
        pow_mul 4 a, mul_pow]

/-- Sum the weight `4 ^ matches` over the Boolean cube by multiplying the local sums. -/
private lemma weightSum {X : Type} [Fintype X] [DecidableEq X] (E : Finset X) (b : X → Bool) :
    (∑ c : X → Bool, 4 ^ (E.filter fun x ↦ c x = b x).card) =
      (5 : ℕ) ^ E.card * 2 ^ (Fintype.card X - E.card) := by
  let w : X → Bool → ℕ := fun x t ↦ if x ∈ E ∧ t = b x then 4 else 1
  calc
    _ = ∑ c : X → Bool, ∏ x, w x (c x) := by
      apply sum_congr rfl
      intro c _
      have hf : univ.filter (fun x ↦ x ∈ E ∧ c x = b x) = E.filter (fun x ↦ c x = b x) := by
        ext x; simp
      unfold w
      rw [← prod_filter, prod_const, hf]
    _ = ∏ x, ∑ t : Bool, w x t := (Fintype.prod_sum w).symm
    _ = ∏ x, if x ∈ E then 5 else 2 := by
      apply prod_congr rfl
      intro x _
      by_cases hx : x ∈ E <;> cases hb : b x <;> simp [w, hx, hb]
    _ = _ := by
      have h : univ.filter (fun x ↦ x ∈ E) = E := by ext; simp
      have hn := card_filter_add_card_filter_not (s := univ) (fun x ↦ x ∈ E)
      rw [h, card_univ] at hn
      rw [prod_ite, prod_const, prod_const, h, show Fintype.card X - E.card =
        (univ.filter fun x ↦ x ∉ E).card by omega]

/-- At most a fraction `2⁻ᵏ` of bit strings disagree in fewer than one eighth of `E`. -/
private lemma fewBad {X : Type} [Fintype X] [DecidableEq X] (E : Finset X) (b : X → Bool)
    (k : ℕ) (hk : 4 * k ≤ E.card) (C : Finset (X → Bool))
    (hC : ∀ c ∈ C, 8 * (E.filter fun x ↦ c x ≠ b x).card < E.card) :
    C.card * 2 ^ k ≤ 2 ^ Fintype.card X := by
  let r := Fintype.card X - E.card
  let W := 5 ^ E.card * 2 ^ r
  let w : (X → Bool) → ℕ := fun c ↦ 4 ^ (E.filter fun x ↦ c x = b x).card
  have hw : ∑ c, w c = W := weightSum E b
  have hsize : E.card + r = Fintype.card X := Nat.add_sub_of_le (card_le_univ E)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < W by unfold W; positivity)
  calc
    _ = ∑ _c ∈ C, 2 ^ k * W := by rw [mul_assoc, sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ C, w c * 2 ^ Fintype.card X := by
      apply sum_le_sum
      intro c hc
      have ha := card_filter_add_card_filter_not (s := E) (fun x ↦ c x = b x)
      change (E.filter fun x ↦ c x = b x).card + (E.filter fun x ↦ c x ≠ b x).card =
        E.card at ha
      have hd := hC c hc
      rw [← hsize]
      exact weightBound k E.card r _ hk (by omega)
    _ ≤ ∑ c, w c * 2 ^ Fintype.card X := sum_le_sum_of_subset (subset_univ C)
    _ = _ := by rw [← sum_mul, hw, mul_comm]

private lemma incCard {V P : Type} [Fintype V] [Fintype P] [DecidableEq V] (S : Finset V)
    (I : V → P → Prop) [∀ v p, Decidable (I v p)] :
    (univ.filter (fun x : V × P ↦ x.1 ∈ S ∧ I x.1 x.2)).card =
      ∑ v ∈ S, (univ.filter (I v)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  conv_rhs =>
    rw [← show univ.filter (fun x ↦ x ∈ S) = S by ext; simp, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ S <;> simp [hv]

/-- Existence of incidence bits far from every point coloring on every large vertex set. -/
theorem randomBits {V P : Type} [Fintype V] [Fintype P] (n q : ℕ) (hn : 64*n+8 ≤ q)
    (hq : q = 2^n) (hv : Fintype.card V ≤ q^4) (hp : Fintype.card P ≤ q^3)
    (I : V → P → Prop) [∀ v p, Decidable (I v p)]
    (hi : ∀ v, q ≤ (univ.filter (I v)).card) :
    ∃ c : V → P → Bool, ∀ S : Finset V, 8*q^2 ≤ S.card → ∀ b : P → Bool,
      q*S.card ≤ 8 * ∑ p : P, (S.filter fun v ↦ I v p ∧ c v p ≠ b p).card := by
  classical
  let E (S : Finset V) := univ.filter fun x : V × P ↦ x.1 ∈ S ∧ I x.1 x.2
  let bad (S : Finset V) (b : P → Bool) := univ.filter fun c : V × P → Bool ↦
    8 * ((E S).filter fun x ↦ c x ≠ b x.2).card < q*S.card
  let sizes := (range (q^4+1)).filter fun s ↦ 8*q^2 ≤ s
  let sets (s : ℕ) := powersetCard s (univ : Finset V)
  let cols := (univ : Finset (P → Bool))
  let allBad := sizes.biUnion fun s ↦ (sets s).biUnion fun S ↦ cols.biUnion (bad S)
  have hbound : allBad.card * 2 ≤ 2 ^ Fintype.card (V × P) := by
    apply unionBudget
    intro s hs
    have hs0 := (mem_filter.mp hs).2
    have hs2 : 2 ≤ s := by nlinarith [show 8 ≤ q by omega]
    apply unionBudget
    intro S hS
    have heq : S.card = s := (mem_powersetCard.mp hS).2
    have hE : q*S.card ≤ (E S).card := by
      unfold E
      rw [incCard]
      calc
        _ = ∑ _v ∈ S, q := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v _ ↦ hi v
    apply unionBudget
    intro b _
    let k := 2 + n*4 + n*4*s + q^3
    have hk : 4*k ≤ (E S).card := by
      apply le_trans _ hE
      rw [heq]
      unfold k
      nlinarith only [Nat.mul_le_mul_right s hn, Nat.mul_le_mul_left q hs0,
        Nat.mul_le_mul_left n hs2, hs2]
    have hsz : sizes.card ≤ 2^(1+n*4) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_range, pow_add, pow_one, pow_mul, ← hq]
      have hpos : 0 < q := by omega
      have : 0 < q^4 := by positivity
      omega
    have hset : (sets s).card ≤ 2^(n*4*s) := by
      unfold sets
      rw [card_powersetCard, card_univ, pow_mul, pow_mul, ← hq]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hv s)
    have hcol : cols.card ≤ 2^(q^3) := by
      unfold cols
      rw [card_univ, Fintype.card_fun, Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) hp
    have hcost : 2 * sizes.card * (sets s).card * cols.card ≤ 2^k := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsz) hset) hcol).trans ?_
      norm_num [k, pow_add, ← mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ hcost)
    apply fewBad (E S) (fun x ↦ b x.2) k hk
    exact fun c hc ↦ lt_of_lt_of_le (mem_filter.mp hc).2 hE
  have hlt : allBad.card < (univ : Finset (V × P → Bool)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    have : 0 < 2 ^ Fintype.card (V × P) := by positivity
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun v p ↦ c (v, p), ?_⟩
  intro S hs b
  have hnot : c ∉ bad S b := by
    intro h
    apply hc
    refine mem_biUnion.mpr ⟨S.card, mem_filter.mpr ⟨?_, hs⟩, ?_⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ S).trans hv))
    · exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
        mem_biUnion.mpr ⟨b, mem_univ _, h⟩⟩
  have hgood : q*S.card ≤ 8 * ((E S).filter fun x ↦ c x ≠ b x.2).card :=
    le_of_not_gt fun h ↦ hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
  unfold E at hgood
  simp only [filter_filter, and_assoc] at hgood
  rw [incCard S (fun v p ↦ I v p ∧ c (v,p) ≠ b p)] at hgood
  simpa only [card_filter, sum_comm (s := S)] using hgood

end TLMC.P00000000053
