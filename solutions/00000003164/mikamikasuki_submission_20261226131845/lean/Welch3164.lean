import Base3164
namespace Frames3164
open Finset
noncomputable section

lemma total_gram_sq (d : Dict) (hu : UnitCols d) (ht : Tight d) :
    (∑ i : Fin 6, ∑ j : Fin 6, (gram d i j) ^ 2) = 12 := by
  classical
  calc
    (∑ i : Fin 6, ∑ j : Fin 6, (gram d i j) ^ 2)
        = ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 3, ∑ l : Fin 3,
            d i k * d j k * (d i l * d j l) := by
          simp_rw [gram, pow_two, Finset.sum_mul_sum]
    _ = ∑ i : Fin 6, ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 6,
            d i k * d i l * (d j k * d j l) := by
          congr 1
          funext i
          rw [Finset.sum_comm (s := (univ : Finset (Fin 6)))
            (t := (univ : Finset (Fin 3)))
            (f := fun j k => ∑ l : Fin 3, d i k * d j k * (d i l * d j l))]
          congr 1
          funext k
          rw [Finset.sum_comm (s := (univ : Finset (Fin 6)))
            (t := (univ : Finset (Fin 3)))
            (f := fun j l => d i k * d j k * (d i l * d j l))]
          congr 1
          funext l
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = ∑ i : Fin 6, ∑ k : Fin 3, ∑ l : Fin 3,
            d i k * d i l * (if k = l then 2 else 0) := by
          congr 1
          funext i
          congr 1
          funext k
          congr 1
          funext l
          rw [← Finset.mul_sum]
          rw [ht k l]
    _ = ∑ i : Fin 6, 2 * (∑ k : Fin 3, d i k * d i k) := by
          congr 1
          funext i
          have hinner : ∀ k : Fin 3, ∑ l : Fin 3,
              d i k * d i l * (if k = l then 2 else 0) =
                2 * (d i k * d i k) := by
            intro k
            simp [mul_assoc]; ring
          simp_rw [hinner]
          rw [Finset.mul_sum]
    _ = 12 := by
          have hsq : ∀ i : Fin 6, (∑ k : Fin 3, d i k * d i k) = 1 := by
            intro i
            simpa [gram, pow_two] using hu i
          simp [hsq]; norm_num

end

lemma welch {d : Dict} (h : ETF d) {i j : Fin 6} (hne : i ≠ j) :
    |gram d i j| ^ 2 = 1 / 5 := by
  classical
  obtain ⟨c, hc⟩ := h.2.2
  have hcross : ∀ a b : Fin 6, a ≠ b → (gram d a b) ^ 2 = c ^ 2 := by
    intro a b hab
    rw [← sq_abs, hc a b hab]
  have htotal := total_gram_sq d h.1 h.2.1
  have hrow (a : Fin 6) : (∑ b : Fin 6, (gram d a b)^2) = 1 + 5 * c^2 := by
    rw [← Finset.sum_erase_add (univ : Finset (Fin 6))
      (fun b : Fin 6 => (gram d a b)^2) (Finset.mem_univ a)]
    have hoff : ∑ b ∈ (univ : Finset (Fin 6)).erase a, (gram d a b)^2 =
        ∑ b ∈ (univ : Finset (Fin 6)).erase a, c^2 := by
      apply Finset.sum_congr rfl
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      exact hcross a b hba.symm
    rw [hoff]
    have hdiag : gram d a a = 1 := h.1 a
    rw [hdiag]
    simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_univ]
    ring
  have hsplit : (∑ a : Fin 6, ∑ b : Fin 6, (gram d a b)^2) = 6 + 30 * c^2 := by
    simp_rw [hrow]
    norm_num
    ring
  have hc2 : c^2 = 1 / 5 := by
    rw [hsplit] at htotal
    linarith
  rw [hc i j hne, hc2]

end Frames3164
