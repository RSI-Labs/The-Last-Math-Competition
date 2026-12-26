module

public import Mathlib

public section

open Polynomial

noncomputable section

namespace TLMC.P00000000033

/-- Vanishing through derivative order `d - 1` gives at least `d` roots counted with
multiplicity at each point, since every factorial of order below `d` is nonzero. -/
theorem rootBound {p d : ℕ} [Fact p.Prime] (hd : d ≤ p) (s : Finset (ZMod p))
    (f : Polynomial (ZMod p)) (hf : f ≠ 0)
    (hz : ∀ x ∈ s, ∀ r : ℕ, r < d → eval x ((derivative^[r]) f) = 0) :
    s.card * d ≤ f.natDegree :=
  have hmult (x : ZMod p) (hx : x ∈ s) : d ≤ f.rootMultiplicity x :=
    le_of_not_gt fun h ↦
      lt_irrefl (f.rootMultiplicity x) <|
        lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hf
          (fun r hr ↦ hz x hx r (hr.trans_lt h))
          (mem_nonZeroDivisors_of_ne_zero fun he ↦
            (h.trans_le hd).not_ge <| (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp <|
              (CharP.cast_eq_zero_iff (ZMod p) p _).mp he)
  calc
    s.card * d = ∑ _x ∈ s, d := ((Finset.sum_const d).trans (Nat.nsmul_eq_mul _ _)).symm
    _ ≤ ∑ x ∈ s, f.roots.count x :=
      Finset.sum_le_sum fun x hx ↦ (hmult x hx).trans_eq (count_roots f).symm
    _ ≤ ∑ x : ZMod p, f.roots.count x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = f.roots.card := Multiset.sum_count_eq_card fun x _ ↦ Finset.mem_univ x
    _ ≤ f.natDegree := card_roots' f

end TLMC.P00000000033
