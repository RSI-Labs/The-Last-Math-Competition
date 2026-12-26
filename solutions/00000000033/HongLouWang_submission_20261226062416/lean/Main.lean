module

public import Indep
public import Roots
public import Jets

public section
noncomputable section
namespace TLMC.P00000000033
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- The subgroup as a finite subset of the underlying field. -/
@[expose] def elements (H : Subgroup (ZMod p)ˣ) : Finset (ZMod p) := by
  classical
  exact univ.image (fun u : H ↦ (u.val : ZMod p))

@[expose] def sumset (S : Finset (ZMod p)) := image₂ (· + ·) S S

private lemma memElements {H : Subgroup (ZMod p)ˣ} {x : ZMod p} :
    x ∈ elements H ↔ ∃ u : H, (u.val : ZMod p) = x := by
  classical
  simp [elements]

lemma cardElements (H : Subgroup (ZMod p)ˣ) : (elements H).card = Nat.card H := by
  classical
  unfold elements
  rw [card_image_of_injective _ (fun u v h ↦ Subtype.ext (Units.ext h)), card_univ,
    Nat.card_eq_fintype_card]

private lemma powerOne (H : Subgroup (ZMod p)ˣ) :
    ∀ x ∈ elements H, x ≠ 0 ∧ x ^ (elements H).card = 1 := by
  intro x hx
  obtain ⟨u, rfl⟩ := memElements.mp hx
  rw [cardElements]
  refine ⟨u.val.ne_zero, ?_⟩
  exact congrArg (fun v : H ↦ (v.val : ZMod p)) (pow_card_eq_one' (x := u))

private lemma closedMul (H : Subgroup (ZMod p)ˣ) :
    ∀ x ∈ elements H, ∀ y ∈ elements H, x*y ∈ elements H := by
  intro x hx y hy
  obtain ⟨u, rfl⟩ := memElements.mp hx
  obtain ⟨v, rfl⟩ := memElements.mp hy
  exact memElements.mpr ⟨u*v, rfl⟩

private def labels (S : Finset (ZMod p)) :=
  (S.erase (-1)).image fun x ↦ (x + 1) ^ S.card

/-- A separate family of `S.card` sums for every label. -/
private lemma pack (S : Finset (ZMod p)) (hn : ∀ x ∈ S, x ≠ 0 ∧ x ^ S.card = 1)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) :
    (labels S).card * S.card ≤ (sumset S).card := by
  have reps (z : ↥(labels S)) : ∃ x, x ∈ S ∧ x + 1 ≠ 0 ∧ (x + 1) ^ S.card = z.val := by
    obtain ⟨x, hx, h⟩ := mem_image.mp z.property
    exact ⟨x, (mem_erase.mp hx).2, mt add_eq_zero_iff_eq_neg.mp (mem_erase.mp hx).1, h⟩
  choose a ha hne he using reps
  let f (t : ↥(labels S) × ↥S) := t.2.val * (a t.1 + 1)
  have hf (t) : f t ^ S.card = t.1.val := by
    unfold f
    rw [mul_pow, (hn _ t.2.property).2, one_mul, he]
  have hi : Function.Injective f := by
    rintro ⟨z,u⟩ ⟨w,v⟩ h
    have hzw : z = w := Subtype.ext ((hf (z,u)).symm.trans
      ((congrArg (· ^ S.card) h).trans (hf (w,v))))
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (hne z) h))
  have hs : univ.image f ⊆ sumset S := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact mem_image₂.mpr ⟨_, hm _ t.2.property _ (ha t.1), _, t.2.property,
      by simp [f, mul_add]⟩
  simpa [card_image_of_injective _ hi] using card_le_card hs

private lemma manyLabels (S : Finset (ZMod p)) (hn : ∀ x ∈ S, x ≠ 0 ∧ x ^ S.card = 1)
    (hlarge : 5 ≤ S.card) (hp : S.card ^ 3 ≤ p ^ 2) :
    S.card.sqrt ≤ 36 * (labels S).card := by
  let b := S.card.sqrt
  have hb : 0 < b := Nat.sqrt_pos.mpr (by omega)
  have hsq : b*b ≤ S.card := Nat.sqrt_le _
  have hbn : b*S.card ≤ p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = b*b * S.card^2 := by ring
      _ ≤ S.card * S.card^2 := Nat.mul_le_mul_right _ hsq
      _ = S.card ^ 3 := by ring
      _ ≤ _ := hp
  have hd : 4*b ≤ p := (by nlinarith : 4*b ≤ b*S.card).trans hbn
  by_contra! h
  have hdim : (labels S).card * (4*b) * (b + 2*(4*b)) < b * (b*b) := by
    calc
      _ = (36*(labels S).card) * (b*b) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right h (by positivity)
  obtain ⟨c,hc,hz⟩ := construct S.card b (4*b) (labels S) hdim
  have hf : auxPoly S.card c ≠ 0 := indep hb hsq hbn c hc
  have hroots := rootBound hd (S.erase (-1)) (auxPoly S.card c) hf (by
    intro x hx
    obtain ⟨hx0,hxpow⟩ := hn x (mem_erase.mp hx).2
    exact hz x hx0 (mt add_eq_zero_iff_eq_neg.mp (mem_erase.mp hx).1) hxpow
      (mem_image_of_mem _ hx))
  have hl : S.card ≤ (S.erase (-1)).card + 1 := by
    by_cases hm : -1 ∈ S
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  have hu := hroots.trans (auxDegree (by omega) c)
  nlinarith only [hu, Nat.mul_lt_mul_of_pos_right
    (show 3*S.card < (S.erase (-1)).card * 4 by omega) hb]

lemma integerBound (H : Subgroup (ZMod p)ˣ) (hp : (elements H).card ^ 3 ≤ p ^ 2) :
    (elements H).card.sqrt * (elements H).card ≤ 36 * (sumset (elements H)).card := by
  by_cases h : 5 ≤ (elements H).card
  · calc
      _ ≤ 36 * (labels (elements H)).card * (elements H).card :=
        Nat.mul_le_mul_right _ (manyLabels _ (powerOne H) h hp)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (pack _ (powerOne H) (closedMul H))
  · have h1 : (1 : ZMod p) ∈ elements H := memElements.mpr ⟨1,rfl⟩
    have hs : 0 < (sumset (elements H)).card :=
      card_pos.mpr ⟨_, mem_image₂.mpr ⟨_,h1,_,h1,rfl⟩⟩
    have hb : (elements H).card.sqrt < 3 := Nat.sqrt_lt.mpr (by omega)
    exact (Nat.mul_le_mul hb.le (show (elements H).card ≤ 4 by omega)).trans (by omega)

private lemma sizeBound {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : (n : ℝ) ≤ (p : ℝ) ^ ((2:ℝ)/3 - ε)) : n ^ 3 ≤ p ^ 2 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h' := h.trans (Real.rpow_le_rpow_of_exponent_le hp (sub_le_self _ hε.le))
  have hc := pow_le_pow_left₀ (by positivity) h' 3
  rw [← Real.rpow_mul_natCast (by positivity), show (2:ℝ)/3 * (↑(3:ℕ) : ℝ) = ↑(2:ℕ) by
    norm_num, Real.rpow_natCast] at hc
  exact_mod_cast hc

private lemma realBound {n m : ℕ} (hn : 1 ≤ n) (h : n.sqrt * n ≤ 36 * m) :
    (1 / 72 : ℝ) * (n : ℝ) ^ ((3:ℝ) / 2) ≤ m := by
  have hb : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have ht : n ≤ (2 * n.sqrt)^2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul (by omega) (by omega))
  have hs : Real.sqrt n ≤ 2 * (n.sqrt : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast ht⟩
  have hh : (n.sqrt : ℝ) * n ≤ 36 * (m : ℝ) := by exact_mod_cast h
  rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)]

/-- One positive constant works simultaneously for all exponents and prime fields. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ (p : ℕ) [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ), 1 ≤ Nat.card H →
    (Nat.card H : ℝ) ≤ (p : ℝ) ^ ((2:ℝ)/3 - ε) →
    c * (Nat.card H : ℝ) ^ ((3:ℝ)/2) ≤ ((sumset (elements H)).card : ℝ) := by
  refine ⟨1/72, by norm_num, ?_⟩
  intro ε hε p inst H hn hp
  rw [← cardElements H] at hn hp ⊢
  exact realBound hn (integerBound H (sizeBound hε hp))

end TLMC.P00000000033

#print axioms TLMC.P00000000033.main
