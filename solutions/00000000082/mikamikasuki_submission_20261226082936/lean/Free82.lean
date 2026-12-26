import Level82
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.ConstMulAction
open scoped UpperHalfPlane
namespace Length82

theorem free_of_prime {G : Type*} [Group G] [MulAction G ℍ]
    [ProperlyDiscontinuousSMul G ℍ]
    (no : ∀ g : G, ∀ p : ℕ, p.Prime → g^p = 1 → g = 1)
    (g : G) (x : ℍ) (h : g • x = x) : g = 1 := by
  have hf := ProperlyDiscontinuousSMul.finite_stabilizer (Γ := G) x
  let H := MulAction.stabilizer G x
  have : Finite H := hf
  let a : H := ⟨g,h⟩
  suffices a = 1 from congrArg Subtype.val this
  by_contra ha
  have ho : orderOf a ≠ 1 := by simpa using ha
  obtain ⟨p,hp,t,ht⟩ := Nat.ne_one_iff_exists_prime_dvd.mp ho
  have hpos := orderOf_pos a
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro e; rw [e, Nat.mul_zero] at ht; exact (ne_of_gt hpos) ht)
  have he : (a^t)^p = 1 := by rw [← pow_mul, Nat.mul_comm, ← ht, pow_orderOf_eq_one]
  have he' : a^t = 1 := by
    apply Subtype.ext
    exact no ((a^t : H) : G) p hp (congrArg (fun u : H => (u : G)) he)
  have hlo := orderOf_le_of_pow_eq_one ht0 he'
  nlinarith [hp.two_le]
end Length82
