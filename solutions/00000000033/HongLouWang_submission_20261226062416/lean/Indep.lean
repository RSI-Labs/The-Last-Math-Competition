module

public import Mathlib

public section

open Polynomial

namespace TLMC.P00000000033
noncomputable section

private theorem eulerMonomial {p : ℕ} (a r : ZMod p) (m : ℕ) :
    X * derivative (C a * X ^ m) - C r * (C a * X ^ m) = C (a * (m - r)) * X ^ m := by
  rw [derivative_C_mul_X_pow]
  cases m <;> simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, map_zero, zero_mul,
    map_mul, map_sub, pow_succ] <;> ring

private theorem eulerSum {p : ℕ} {ι : Type} (s : Finset ι) (m : ι → ℕ) (a : ι → ZMod p)
    (r : ZMod p) :
    X * derivative (∑ i ∈ s, C (a i) * X ^ m i) - C r * (∑ i ∈ s, C (a i) * X ^ m i) =
      ∑ i ∈ s, C (a i * (m i - r)) * X ^ m i := by
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, eulerMonomial]

/-- A sparse polynomial with distinct exponents modulo `p` cannot vanish to order
at least the number of its terms at `-1`, unless all coefficients vanish. -/
private theorem sparseZero {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]
    (m : ι → ℕ) (hm : Function.Injective fun i ↦ (m i : ZMod p)) (s : Finset ι) :
    ∀ a : ι → ZMod p, (X + 1) ^ s.card ∣ ∑ i ∈ s, C (a i) * X ^ m i → ∀ i ∈ s, a i = 0 :=
  Finset.induction_on s (by simp) fun j t hj ih a h ↦
    have hd : (X + 1) ^ (t.card + 1) ∣ ∑ i ∈ insert j t, C (a i) * X ^ m i := by
      simpa only [Finset.card_insert_of_notMem hj] using h
    -- The operator X d/dX - m j removes the term indexed by j.
    have he : (X + 1) ^ t.card ∣ ∑ i ∈ t, C (a i * ((m i : ZMod p) - m j)) * X ^ m i := by
      simpa only [Nat.add_sub_cancel, ↓eulerSum, Finset.sum_insert hj, sub_self, mul_zero,
        map_zero, zero_mul, zero_add] using
        dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hd) X)
          (dvd_mul_of_dvd_right ((pow_dvd_pow (X + 1) (Nat.sub_le (t.card + 1) 1)).trans hd)
            (C (m j : ZMod p)))
    have hz : ∀ i ∈ t, a i = 0 := fun i hi ↦
      (mul_eq_zero.mp (ih _ he i hi)).resolve_right
        (sub_ne_zero.mpr (hm.ne (fun hij ↦ hj (hij ▸ hi))))
    have ht : ∑ i ∈ t, C (a i) * X ^ m i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
    have hjd : X - C (-1 : ZMod p) ∣ C (a j) * X ^ m j := by
      simpa only [Finset.sum_insert hj, ht, add_zero, map_neg, map_one, sub_neg_eq_add, pow_one]
        using (pow_dvd_pow (X + 1) (Nat.succ_pos t.card)).trans hd
    have hjz : a j = 0 := by
      simpa [IsRoot.def] using dvd_iff_isRoot.mp hjd
    fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun hij ↦ hij.symm ▸ hjz) (hz i)

private def gridExp {b : ℕ} (n : ℕ) (i : Fin b × Fin b) := i.1.val * n + i.2.val

private theorem gridInjective {p n b : ℕ} (hb : 0 < b) (hn : b * b ≤ n) (hp : b * n ≤ p) :
    Function.Injective fun i : Fin b × Fin b ↦ (gridExp n i : ZMod p) :=
  have hbn : b ≤ n := (Nat.le_mul_of_pos_right b hb).trans hn
  have hlt (i : Fin b × Fin b) : gridExp n i < p :=
    calc
      gridExp n i < i.1.val * n + n := Nat.add_lt_add_left (i.2.isLt.trans_le hbn) _
      _ = (i.1.val + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ b * n := Nat.mul_le_mul_right n i.1.isLt
      _ ≤ p := hp
  fun i j hij ↦
    have he : gridExp n i = gridExp n j := by
      simpa only [ZMod.val_natCast_of_lt (hlt i), ZMod.val_natCast_of_lt (hlt j)] using
        congrArg ZMod.val hij
    have h₂ : i.2.val = j.2.val := by
      simpa only [gridExp, Nat.mul_comm _ n, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (i.2.isLt.trans_le hbn), Nat.mod_eq_of_lt (j.2.isLt.trans_le hbn)] using
        congrArg (fun v ↦ v % n) he
    have h₁ : i.1.val = j.1.val := by
      simpa only [gridExp, Nat.mul_comm _ n, Nat.mul_add_div (hb.trans_le hbn),
        Nat.div_eq_of_lt (i.2.isLt.trans_le hbn), Nat.div_eq_of_lt (j.2.isLt.trans_le hbn),
        add_zero] using congrArg (fun v ↦ v / n) he
    Prod.ext (Fin.ext h₁) (Fin.ext h₂)

private theorem blockDvd {p n b : ℕ} [Fact p.Prime] (B : Fin b → (ZMod p)[X]) (k : Fin b)
    (hlo : ∀ j < k, B j = 0) (hs : ∑ j, B j * (X + 1) ^ (j.val * n) = 0) :
    (X + 1) ^ n ∣ B k :=
  let f := fun j : Fin b ↦ B j * (X + 1) ^ (j.val * n)
  have htail : (X + 1) ^ (n + k.val * n) ∣ ∑ j ∈ Finset.univ.erase k, f j :=
    Finset.dvd_sum fun j hj ↦
      (lt_or_gt_of_ne (Finset.mem_erase.mp hj).1).elim
        (fun hlt ↦ by simp [f, hlo j hlt])
        (fun hgt ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X + 1) (by
          simpa only [Nat.succ_mul, Nat.add_comm] using Nat.mul_le_mul_right n
            (show k.val + 1 ≤ j.val from hgt))) (B j))
  have hsum : f k + ∑ j ∈ Finset.univ.erase k, f j = 0 :=
    (Finset.add_sum_erase _ f (Finset.mem_univ k)).trans hs
  have hdiv : (X + 1) ^ (n + k.val * n) ∣ f k :=
    (dvd_add_left htail).mp (hsum.symm ▸ dvd_zero _)
  have hx : (X + 1 : (ZMod p)[X]) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ZMod p)
  (mul_dvd_mul_iff_right (pow_ne_zero (k.val * n) hx)).mp (by
    simpa only [pow_add, f] using hdiv)

theorem indep {p n b : ℕ} [Fact p.Prime] (hb : 0 < b) (hn : b*b ≤ n) (hp : b*n ≤ p)
    (c : Fin b × Fin b × Fin b → ZMod p) (hc : c ≠ 0) :
    (∑ t : Fin b × Fin b × Fin b, C (c t) * X ^ (t.2.1.val * n + t.2.2.val) *
      (X + 1) ^ (t.1.val * n)) ≠ 0 := fun h ↦
  let B := fun k : Fin b ↦ ∑ i : Fin b × Fin b, C (c (k, i)) * X ^ gridExp n i
  have hs : ∑ k, B k * (X + 1) ^ (k.val * n) = 0 := by
    rw [Fintype.sum_prod_type] at h
    simpa only [B, gridExp, Finset.sum_mul] using h
  -- Select the first block with a nonzero coefficient.
  let s := Finset.univ.filter fun t ↦ c t ≠ 0
  have hsne : s.Nonempty :=
    (Function.ne_iff.mp hc).elim fun t ht ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  (s.exists_min_image Prod.fst hsne).elim fun t ht ↦
    have hlo : ∀ j < t.1, B j = 0 := fun j hj ↦
      Finset.sum_eq_zero fun i _ ↦
        have hz : c (j, i) = 0 := by
          exact of_not_not fun hne ↦ hj.not_ge (ht.2 (j, i)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        by simp [hz]
    have hcard : (Finset.univ : Finset (Fin b × Fin b)).card ≤ n := by simpa using hn
    have hdiv := (pow_dvd_pow (X + 1) hcard).trans (blockDvd B t.1 hlo hs)
    (Finset.mem_filter.mp ht.1).2 (sparseZero (gridExp n) (gridInjective hb hn hp)
      Finset.univ (fun i ↦ c (t.1, i)) hdiv t.2 (Finset.mem_univ _))

end
end TLMC.P00000000033
