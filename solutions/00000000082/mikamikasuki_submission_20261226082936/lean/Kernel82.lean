import Proper82
import Free82

open scoped UpperHalfPlane
namespace Length82

def rep : Gamma →* Mat where
  toFun g := g.val.val.1.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem level_three (g : Gamma) : ∃ M : Mat, rep g = 1 + (3 : ℤ) • M := by
  have h : level g.val = 1 := g.property
  have hred : (Int.castRingHom (ZMod 3)).mapMatrix (rep g) = 1 :=
    congrArg Units.val h
  have e : (Int.castRingHom (ZMod 3)).mapMatrix (rep g - 1) = 0 := by
    rw [map_sub,hred,map_one,sub_self]
  have hd (i j : Fin 3) : (3 : ℤ) ∣ (rep g - 1) i j := by
    have he : (((rep g - 1) i j : ℤ) : ZMod 3) = 0 :=
      congrArg (fun A : LevelRing => A i j) e
    exact (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mp he
  choose f hf using hd
  refine ⟨Matrix.of f,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  ext i j
  exact hf i j

theorem free_kernel
    (lemma3 : ∀ {A : Mat} {p : ℕ}, (∃ M : Mat, A = 1 + (3 : ℤ) • M) →
      p.Prime → A^p = 1 → A = 1)
    (g : Gamma) (x : ℍ) (h : g • x = x) : g = 1 := by
  refine free_of_prime ?_ g x h
  intro a p hp he
  have ht : rep a ^ p = 1 := by rw [← map_pow, he,map_one]
  exact Subtype.ext (deck_ext (lemma3 (level_three a) hp ht))

end Length82
#print axioms Length82.free_kernel
