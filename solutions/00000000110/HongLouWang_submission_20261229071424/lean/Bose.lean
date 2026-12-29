module

public import Mathlib

public section

namespace TLMC.P00000000110

open scoped Polynomial
open Polynomial

theorem poly_unique {F K : Type} [Field F] [Field K] [Algebra F K] {θ : K}
    (hi : IsIntegral F θ) (s t : Multiset F)
    (hs : s.card = (minpoly F θ).natDegree)
    (ht : t.card = (minpoly F θ).natDegree)
    (he : (s.map (fun a ↦ θ - algebraMap F K a)).prod =
      (t.map (fun a ↦ θ - algebraMap F K a)).prod) : s = t := by
  let p : F[X] := (s.map fun a ↦ X - C a).prod
  let q : F[X] := (t.map fun a ↦ X - C a).prod
  have hp : p.Monic := by
    exact monic_multisetProd_X_sub_C s
  have hq : q.Monic := by
    exact monic_multisetProd_X_sub_C t
  have hdp : p.natDegree = s.card := by
    dsimp [p]
    exact natDegree_multiset_prod_X_sub_C_eq_card s
  have hdq : q.natDegree = t.card := by
    dsimp [q]
    exact natDegree_multiset_prod_X_sub_C_eq_card t
  have hdeg : p.natDegree = q.natDegree := by
    rw [hdp, hdq, hs, ht]
  have heval : Polynomial.aeval θ p = Polynomial.aeval θ q := by
    dsimp [p, q, Polynomial.aeval_def]
    simpa only [eval₂_multiset_prod, Multiset.map_map, Function.comp_apply,
      eval₂_sub, eval₂_X, eval₂_C, RingHom.id_apply] using he
  have hdiff : p - q = 0 := by
    by_contra hn
    have hltq : (p - q).natDegree < q.natDegree := by
      apply IsMonicOfDegree.natDegree_sub_lt (p := p) (q := q) (n := q.natDegree)
      · rw [hdq, ht]
        exact (minpoly.natDegree_pos hi).ne'
      · exact ⟨hdeg, hp⟩
      · exact ⟨rfl, hq⟩
    have hlt : (p - q).natDegree < p.natDegree := by
      exact hdeg.symm ▸ hltq
    have hroot : Polynomial.aeval θ (p - q) = 0 := by
      rw [aeval_sub, heval, sub_self]
    have hdvd : minpoly F θ ∣ p - q := minpoly.dvd F θ hroot
    have hmin : (minpoly F θ).natDegree ≤ (p - q).natDegree :=
      (minpoly.monic hi).natDegree_le_of_dvd hn hdvd
    have hpdeg : p.natDegree = (minpoly F θ).natDegree := hdp.trans hs
    exact (Nat.not_le_of_gt hlt) (hpdeg ▸ hmin)
  have hpq : p = q := sub_eq_zero.mp hdiff
  have hroots : (s.map fun a ↦ X - C a).prod.roots =
      (t.map fun a ↦ X - C a).prod.roots := by
    simpa [p, q] using congrArg Polynomial.roots hpq
  rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
  exact hroots

end TLMC.P00000000110
