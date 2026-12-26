import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Sparse1207

def D : Set ℕ := {x | ∃ i j, i < j ∧ x = 2 ^ (j ^ 2) - 2 ^ (i ^ 2)}

noncomputable def dWithin (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun x => x ∈ D)

lemma exponent_bound {n i j : ℕ} (hij : i < j)
    (hval : 2 ^ (j ^ 2) - 2 ^ (i ^ 2) ≤ n) :
    j ^ 2 ≤ Nat.log 2 n + 1 := by
  have hj0 : 0 < j := lt_of_le_of_lt (Nat.zero_le _) hij
  have hsq : i ^ 2 < j ^ 2 := by
    simpa [pow_two] using Nat.mul_self_lt_mul_self hij
  have hik : i ^ 2 ≤ j ^ 2 - 1 := by omega
  let k := j ^ 2 - 1
  have hkadd : k + 1 = j ^ 2 := by simp [k, Nat.sub_add_cancel (by omega : 1 ≤ j ^ 2)]
  have hpowI : 2 ^ (i ^ 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hik
  have hpowJ : 2 ^ (j ^ 2) = 2 ^ k * 2 := by rw [← hkadd, pow_succ]
  have hpowle : 2 ^ k ≤ 2 ^ (j ^ 2) - 2 ^ (i ^ 2) := by
    rw [hpowJ]
    have hadd : 2 ^ k + 2 ^ (i ^ 2) ≤ 2 ^ k * 2 := by omega
    exact Nat.le_sub_of_add_le hadd
  have hkn : 2 ^ k ≤ n := hpowle.trans hval
  have hkl : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hkn
  dsimp [k] at hkl
  omega

theorem card_DWithin_le (n : ℕ) :
    (dWithin n).card ≤ 4 * (Nat.log 2 n + 1) := by
  classical
  let K := Nat.log 2 n + 1
  let J := Nat.sqrt K
  let P : Finset (ℕ × ℕ) := (Finset.range (J + 1)).product (Finset.range (J + 1))
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ (p.2 ^ 2) - 2 ^ (p.1 ^ 2)
  have hsub : dWithin n ⊆ P.image f := by
    intro x hx
    simp only [dWithin, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx.2 with ⟨i, j, hij, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(i,j), ?_, rfl⟩
    have hjK : j ^ 2 ≤ K := by
      simpa [K] using exponent_bound hij (by simpa using hx.1)
    have hjJ : j ≤ J := (Nat.le_sqrt').2 hjK
    have hiJ : i ≤ J := le_trans (Nat.le_of_lt hij) hjJ
    simp [P, Finset.mem_product, Finset.mem_range, hiJ, hjJ]
  have hcard : (dWithin n).card ≤ P.card := by
    calc
      (dWithin n).card ≤ (P.image f).card := Finset.card_le_card hsub
      _ ≤ P.card := Finset.card_image_le
  have hJ : J ^ 2 ≤ K := by simpa [J, pow_two] using Nat.sqrt_le K
  have hJle : J ≤ K := Nat.sqrt_le_self K
  have hK : 1 ≤ K := by dsimp [K]; omega
  calc
    (dWithin n).card ≤ P.card := hcard
    _ = (J + 1) ^ 2 := by simp [P, pow_two]
    _ ≤ 4 * K := by nlinarith [hJ, hJle, hK]

end Sparse1207
