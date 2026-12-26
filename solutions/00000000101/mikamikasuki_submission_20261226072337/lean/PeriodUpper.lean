import Residue
import Splice

namespace Window101

theorem least_mem {S : Set ℕ} {x : ℤ → Bool} {n : ℕ}
    (hx : Good S x) (hl : Least x n) : n = 1 ∨ n ∈ S := by
  obtain ⟨hn, per, minimal⟩ := hl
  by_cases occupied : ∃ a, x a = true
  · obtain ⟨a, ha⟩ := occupied
    have hp : (0 : ℤ) < n := by omega
    have hz : x (a + 3 * (n : ℤ)) = true := by
      rw [show a + 3 * (n : ℤ) = a + n + n + n by ring, per, per, per, ha]
    obtain ⟨s, hs, hs1, ht⟩ := hx a (a+3*n) n hp (by omega) ha hz
      (fun i _ _ => TLMC101.nextOne x a n hp per ha i)
    have divn : (s : ℤ) ∣ n := by
      have h := (ht (a+n) (by omega) (by omega)).mp ((per a).trans ha)
      simpa using h
    have le : (s : ℤ) ≤ n := Int.le_of_dvd hp divn
    have phase : ∀ i : ℤ, x i = true ↔ (s : ℤ) ∣ i-a := by
      intro i
      let r := (i-a) % (n : ℤ)
      let k := (i-a) / (n : ℤ)
      have lo : 0 ≤ r := Int.emod_nonneg _ hp.ne'
      have hi : r < n := Int.emod_lt_of_pos _ hp
      have eq : r + (n : ℤ)*k = i-a := Int.emod_add_mul_ediv _ _
      have repeatAt : x (a+r+(n : ℤ)*k) = x (a+r) := by
        have hper : Function.Periodic x (n : ℤ) := per
        simpa [zsmul_eq_mul, mul_comm] using hper.zsmul k (a+r)
      have same : x i = x (a+r) := by
        rw [show i = a+r+(n : ℤ)*k by omega]
        exact repeatAt
      rw [same, ht (a+r) (by omega) (by omega), add_sub_cancel_left]
      have d := dvd_mul_of_dvd_left divn k
      constructor
      · intro dr
        rw [← eq]
        exact dvd_add dr d
      · intro di
        rw [show r = i-a-(n : ℤ)*k by omega]
        exact dvd_sub di d
    have ps : ∀ i : ℤ, x (i+s) = x i := by
      intro i
      have heq : x (i+s) = true ↔ x i = true := by
        rw [phase, phase, show i+(s : ℤ)-a = i-a+s by omega]
        constructor
        · intro h
          simpa using dvd_sub h (dvd_refl (s : ℤ))
        · intro h
          exact dvd_add h (dvd_refl _)
      cases e : x (i+s) <;> cases f : x i <;> simp [e, f] at heq ⊢
    have ns := minimal s (by omega) ps
    right
    rwa [show n = s by omega]
  · have zero : ∀ i, x i = false := by
      intro i
      cases e : x i with
      | false => rfl
      | true => exact (occupied ⟨i,e⟩).elim
    have := minimal 1 (by decide) (by intro i; rw [zero, zero])
    exact Or.inl (by omega)

end Window101
#print axioms Window101.least_mem
