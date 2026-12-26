import Index82
import Generators82
import Compact82

open scoped UpperHalfPlane

namespace Length82

abbrev LevelRing := Matrix (Fin 3) (Fin 3) (ZMod 3)
abbrev LevelGroup := LevelRingˣ

/-- Reduction modulo three of the integral Lorentz matrix part of a deck map. -/
def level : Deck →* LevelGroup where
  toFun g := Units.map (RingHom.mapMatrix (Int.castRingHom (ZMod 3))).toMonoidHom g.val.1
  map_one' := by simp
  map_mul' g h := by simp

theorem compact_fundamental_for_level_kernel :
    ∃ L : Set ℍ, IsCompact L ∧
      ∀ w : ℍ, ∃ g : level.ker, (g : Deck) • w ∈ L := by
  have hcont : ∀ g : Deck, Continuous (fun w : ℍ => g • w) := by
    intro g
    exact (deck_iso g).continuous
  have hcocompact : ∀ w : ℍ, ∃ g : Deck, g • w ∈ {z : ℍ | Z z ≤ 2} := by
    intro w
    obtain ⟨g, hg⟩ := reduce_orbit w
    exact ⟨g, hg⟩
  exact Index82.compact_cocompact_for_finite_quotient_kernel level
    {z : ℍ | Z z ≤ 2} compact_low hcont hcocompact

end Length82
