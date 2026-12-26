import Mathlib

namespace TLMC.P00000000068

open Polynomial

/-- A univariate polynomial with too many roots counted with multiplicity is zero. -/
theorem zero_of_jets {F : Type} [Field F] [Fintype F] (p : Polynomial F) (r : ℕ)
    (hd : p.natDegree < Fintype.card F * r)
    (hz : ∀ t : F, ∀ j < r, (p.comp (X + C t)).coeff j = 0) : p = 0 := by
  classical
  by_contra hp
  have hm (t : F) : r ≤ p.rootMultiplicity t :=
    (le_rootMultiplicity_iff hp).2 ((X_sub_C_pow_dvd_iff).2 (X_pow_dvd_iff.2 (hz t)))
  have hs : Fintype.card F * r ≤ ∑ t : F, p.roots.count t := by
    simpa [count_roots] using (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hm t)
  rw [Multiset.sum_count_eq_card (s := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)] at hs
  exact (not_le_of_gt hd) (hs.trans p.card_roots')

end TLMC.P00000000068
