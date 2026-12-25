/-
Cap sets in `F₃ⁿ`: the definition, equivalent formulations, and supermultiplicativity
of the cap-set numbers `cap (F₃ⁿ)`.
-/
import Mathlib

namespace TLMC.P00000000029

open scoped BigOperators

/-- The vector space `F₃ⁿ`. -/
abbrev G (n : ℕ) := Fin n → ZMod 3

/-- In `F₃ⁿ`, three times any vector is zero. -/
lemma three_add_eq_zero {n : ℕ} (y : G n) : y + y + y = 0 := by
  have h3 : ((1 : ZMod 3) + 1 + 1) = 0 := by decide
  calc
    y + y + y = ((1 : ZMod 3) + 1 + 1) • y := by simp [add_smul, one_smul]
    _ = 0 := by rw [h3, zero_smul]

/-- A subset `A ⊆ F₃ⁿ` is a *cap set* if it contains no three-term arithmetic
progression: there is no `a` and no common difference `d ≠ 0` with
`a, a + d, a + d + d ∈ A`. -/
def IsCapSet {n : ℕ} (A : Finset (G n)) : Prop :=
  ∀ a d : G n, d ≠ 0 → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + d + d ∈ A)

instance {n : ℕ} : DecidablePred (IsCapSet (n := n)) := fun _ => by
  unfold IsCapSet; infer_instance

/-- Being a cap set is equivalent to: the only solutions of `x + y + z = 0` with
`x, y, z ∈ A` are the trivial ones `x = y = z`. -/
lemma isCapSet_iff_sum {n : ℕ} (A : Finset (G n)) :
    IsCapSet A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z := by
  constructor
  · intro h x hx y hy z hz hs
    by_contra hne
    rcases not_and_or.mp hne with hxy | hyz
    · refine h x (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) ⟨hx, by simpa using hy, ?_⟩
      have key : x + (y - x) + (y - x) = z + (y + y + y) - (x + y + z) := by ring
      rw [key, hs, sub_zero, three_add_eq_zero, add_zero]
      exact hz
    · refine h y (z - y) (sub_ne_zero.mpr (Ne.symm hyz)) ⟨hy, by simpa using hz, ?_⟩
      have key : y + (z - y) + (z - y) = x + (z + z + z) - (x + y + z) := by ring
      rw [key, hs, sub_zero, three_add_eq_zero, add_zero]
      exact hx
  · intro h a d hd ⟨ha, h1, h2⟩
    apply hd
    have hs : a + (a + d) + (a + d + d) = 0 := by
      have key : a + (a + d) + (a + d + d) = (a + a + a) + (d + d + d) := by ring
      rw [key, three_add_eq_zero, three_add_eq_zero, add_zero]
    obtain ⟨r1, -⟩ := h a ha (a + d) h1 (a + d + d) h2 hs
    exact add_left_cancel (show a + d = a + 0 from r1.symm.trans (by simp))

/-- The family of all cap sets in `F₃ⁿ`. -/
def capSets (n : ℕ) : Finset (Finset (G n)) := Finset.univ.powerset.filter IsCapSet

/-- The cap-set number `cap (F₃ⁿ)`: the maximal size of a subset of `F₃ⁿ` containing no
three-term arithmetic progression. -/
def cap (n : ℕ) : ℕ := (capSets n).sup Finset.card

/-- The elements of `capSets n` are exactly the cap sets. -/
lemma mem_capSets {n : ℕ} {A : Finset (G n)} : A ∈ capSets n ↔ IsCapSet A := by
  simp [capSets]

/-- Every cap set has at most `cap n` elements. -/
lemma le_cap {n : ℕ} {A : Finset (G n)} (hA : IsCapSet A) : A.card ≤ cap n :=
  Finset.le_sup (mem_capSets.mpr hA)

/-- A singleton is a cap set. -/
lemma isCapSet_singleton {n : ℕ} (a : G n) : IsCapSet ({a} : Finset (G n)) := by
  rw [isCapSet_iff_sum]
  simp

/-- There is always a cap set. -/
lemma capSets_nonempty (n : ℕ) : (capSets n).Nonempty := ⟨{0}, mem_capSets.mpr (isCapSet_singleton 0)⟩

/-- There is a cap set of maximal size. -/
lemma exists_capSet (n : ℕ) : ∃ A : Finset (G n), IsCapSet A ∧ A.card = cap n := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup (capSets n) (capSets_nonempty n) Finset.card
  exact ⟨A, mem_capSets.mp hA, hcard.symm⟩

/-- `cap (F₃ⁿ) ≥ 1`. -/
lemma one_le_cap (n : ℕ) : 1 ≤ cap n := by
  simpa using le_cap (n := n) (A := ({0} : Finset (G n))) (isCapSet_singleton 0)

/-- The trivial bound `cap (F₃ⁿ) ≤ 3ⁿ`. -/
lemma cap_le_pow (n : ℕ) : cap n ≤ 3 ^ n := by
  apply Finset.sup_le
  intro A hA
  refine A.card_le_univ.trans ?_
  simp

/-- The embedding `F₃ᵐ × F₃ⁿ → F₃ᵐ⁺ⁿ` concatenating coordinates. -/
def emb {m n : ℕ} (p : G m × G n) : G (m + n) := Fin.append p.1 p.2

lemma emb_zero (m n : ℕ) : emb (0 : G m × G n) = (0 : G (m + n)) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [emb, Fin.append_left]
  | right i => simp [emb, Fin.append_right]

lemma emb_injective (m n : ℕ) : Function.Injective (@emb m n) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have h1 : u = u' := by
    funext i
    have := congrFun h (Fin.castAdd n i)
    rwa [show emb (u, v) (Fin.castAdd n i) = u i from Fin.append_left u v i,
      show emb (u', v') (Fin.castAdd n i) = u' i from Fin.append_left u' v' i] at this
  have h2 : v = v' := by
    funext i
    have := congrFun h (Fin.natAdd m i)
    rwa [show emb (u, v) (Fin.natAdd m i) = v i from Fin.append_right u v i,
      show emb (u', v') (Fin.natAdd m i) = v' i from Fin.append_right u' v' i] at this
  simp [h1, h2]

lemma emb_add {m n : ℕ} (p q : G m × G n) : emb (p + q) = emb p + emb q := by
  rcases p with ⟨u, v⟩
  rcases q with ⟨u', v'⟩
  funext i
  induction i using Fin.addCases with
  | left i => simp [emb, Fin.append_left]
  | right i => simp [emb, Fin.append_right]

/-- The product of two cap sets (embedded into `F₃ᵐ⁺ⁿ`) is a cap set. -/
lemma isCapSet_prod {m n : ℕ} {A : Finset (G m)} {B : Finset (G n)} (hA : IsCapSet A)
    (hB : IsCapSet B) :
    IsCapSet (Finset.map (Function.Embedding.mk (@emb m n) (emb_injective m n)) (A ×ˢ B)) := by
  have hA' := (isCapSet_iff_sum A).mp hA
  have hB' := (isCapSet_iff_sum B).mp hB
  rw [isCapSet_iff_sum]
  intro x hx y hy z hz hs
  obtain ⟨p, hp, hpx⟩ := Finset.mem_map.mp hx
  obtain ⟨q, hq, hqy⟩ := Finset.mem_map.mp hy
  obtain ⟨r, hr, hrz⟩ := Finset.mem_map.mp hz
  have hpx' : emb p = x := hpx
  have hqy' : emb q = y := hqy
  have hrz' : emb r = z := hrz
  rw [← hpx', ← hqy', ← hrz']
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨r1, r2⟩ := r
  have hzero : emb ((p1, p2) + (q1, q2) + (r1, r2)) = emb (0, 0) := by
    rw [emb_add, emb_add, hpx', hqy', hrz', hs, ← emb_zero]
    rfl
  have hpq := emb_injective m n hzero
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hpq
  obtain ⟨e1, e2⟩ := hpq
  obtain ⟨a1, b1⟩ := hA' p1 (Finset.mem_product.mp hp).1 q1 (Finset.mem_product.mp hq).1 r1
    (Finset.mem_product.mp hr).1 e1
  obtain ⟨a2, b2⟩ := hB' p2 (Finset.mem_product.mp hp).2 q2 (Finset.mem_product.mp hq).2 r2
    (Finset.mem_product.mp hr).2 e2
  exact ⟨by rw [a1, a2], by rw [b1, b2]⟩

/-- The cap-set numbers are supermultiplicative. -/
lemma cap_mul_le (m n : ℕ) : cap m * cap n ≤ cap (m + n) := by
  obtain ⟨A, hA, hAc⟩ := exists_capSet m
  obtain ⟨B, hB, hBc⟩ := exists_capSet n
  calc
    cap m * cap n = (A ×ˢ B).card := by rw [← hAc, ← hBc, Finset.card_product]
    _ = (Finset.map (Function.Embedding.mk (@emb m n) (emb_injective m n)) (A ×ˢ B)).card :=
      (Finset.card_map _).symm
    _ ≤ cap (m + n) := le_cap (isCapSet_prod hA hB)

/-- Sanity check of the definitions: `F₃` itself has largest cap set `{0, 1}` of size `2`. -/
lemma isCapSet_pair_one : IsCapSet ({0, 1} : Finset (G 1)) := by
  decide

lemma cap_one : cap 1 = 2 := by
  apply le_antisymm
  · by_contra h
    obtain ⟨A, hA, hAc⟩ := exists_capSet 1
    have h3 : Fintype.card (G 1) = 3 := by simp
    have hle := cap_le_pow 1
    simp only [pow_one] at hle
    have hA' : A = (Finset.univ : Finset (G 1)) := by
      refine A.eq_univ_of_card ?_
      rw [hAc, h3]
      omega
    exact hA 0 1 (by decide) (by simp [hA'])
  · simpa using le_cap (n := 1) (A := ({0, 1} : Finset (G 1))) isCapSet_pair_one

/-- Sanity check of the definitions: the four points `{0,1}² ⊆ F₃²` form a cap set. -/
lemma four_le_cap_two : 4 ≤ cap 2 := by
  have hcard : ({(0 : G 2), 1, (fun i => if i = 0 then 1 else 0), (fun i => if i = 0 then 0 else 1)} :
      Finset (G 2)).card = 4 := by decide
  rw [← hcard]
  exact le_cap (by decide)

/-- Iterated form: `cap (F₃ⁿᵏ) ≥ cap (F₃ⁿ) ^ k`. -/
lemma cap_pow_le (n k : ℕ) : cap n ^ k ≤ cap (n * k) := by
  induction k with
  | zero => simpa using one_le_cap 0
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul ih (le_refl _)).trans (cap_mul_le (n * k) n)

end TLMC.P00000000029
