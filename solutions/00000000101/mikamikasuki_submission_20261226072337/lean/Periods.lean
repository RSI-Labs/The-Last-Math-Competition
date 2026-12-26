import PeriodUpper
import Join
import Transitive

namespace Window101

def PeriodSpectrum (X : Set Config) : Set ℕ :=
  {n | ∃ x ∈ X, Least x n}

theorem spectrum (S : Set ℕ) (hs : ∀ n ∈ S, 1 < n) :
    PeriodSpectrum {x | Good S x} = {1} ∪ S := by
  ext n
  constructor
  · rintro ⟨x, hx, hl⟩
    exact least_mem hx hl
  · intro h
    change n = 1 ∨ n ∈ S at h
    rcases h with rfl | hn
    · exact ⟨zeroIndicator, zeroIndicator_good S, zeroIndicator_least⟩
    · exact ⟨residueIndicator n, residueIndicator_good hn (hs n hn),
        residueIndicator_least (hs n hn)⟩

def IsTransitiveSubshift (X : Set Config) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ step '' X = X ∧ TransitiveOn X

theorem prescribed (S : Set ℕ) (hs : ∀ p ∈ S, 1 < p) :
    ∃ X : Set Config, IsTransitiveSubshift X ∧ PeriodSpectrum X = {1} ∪ S := by
  refine ⟨{x | Good S x}, ?_, spectrum S hs⟩
  refine ⟨⟨zeroIndicator, zeroIndicator_good S⟩, ?_, ?_, ?_⟩
  · apply isOpen_compl_iff.mp
    exact isOpen_not_good S
  · exact shift_image_good S
  · apply from_windows
    intro x hx y hy r n hr hn
    obtain ⟨z, hleft, hright, hz⟩ := join_good (S := S) (x := x) (y := y) hx hy hr hn
    exact ⟨z, hz, fun i hi hj => ⟨hleft i hi hj, hright i hi hj⟩⟩

theorem conjecture101 :
    ∃ X : Set Config, IsTransitiveSubshift X ∧
      PeriodSpectrum X = {1} ∪ {p : ℕ | Nat.Prime p} :=
  prescribed {p : ℕ | Nat.Prime p} (fun _ hp => Nat.Prime.one_lt hp)

end Window101
#print axioms Window101.prescribed
#print axioms Window101.conjecture101
