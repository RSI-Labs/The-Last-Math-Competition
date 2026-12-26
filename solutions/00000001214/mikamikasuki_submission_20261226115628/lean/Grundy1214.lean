import Diagonal1214
import Tape1214

namespace Game1214
open Tape1214

abbrev Description := Machine × ℕ × Bool × List ℕ

def test (d : Description) (h : ℕ) : Bool :=
  accepts d.1 (numeral d.2.1 d.2.2.1 h) d.2.2.2

def rule := diagonal test

theorem no_one_fiber (m : Machine) (b : ℕ) (r : Bool) (w : List ℕ) :
    ¬ ∀ h, accepts m (numeral b r h) w = true ↔ grundy rule h = 1 := by
  intro hg
  exact mismatch test (m,b,r,w) (hg _)

theorem disproof :
    (∀ h, ∀ k ∈ options rule h, k < h) ∧
    (∀ h, IsMex ((options rule h).image (grundy rule)) (grundy rule h)) ∧
    ∀ (m : Machine) (b : ℕ) (r : Bool) (out : ℕ → List ℕ),
      ¬ ∀ h k, accepts m (numeral b r h) (out k) = true ↔ grundy rule h = k := by
  refine ⟨options_strictly_decrease rule, grundy_isMex_of_options rule, ?_⟩
  intro m b r out hg
  exact no_one_fiber m b r (out 1) (fun h => hg h 1)

theorem no_graph (m : Machine) (b : ℕ) (r : Bool) (out : ℕ → List ℕ) :
    ¬ ∀ h k, Run m ⟨m.start, numeral b r h, out k⟩ ↔ grundy rule h = k := by
  intro hg
  apply disproof.2.2 m b r out
  intro h k
  exact (accepts_iff_run m _ _).trans (hg h k)

#print axioms disproof
#print axioms no_graph
#print axioms countable_obstruction
end Game1214
