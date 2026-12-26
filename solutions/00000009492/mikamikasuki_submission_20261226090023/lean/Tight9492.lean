import Delta9492
import Mathlib.Data.Fintype.BigOperators

namespace Grid9492

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [DecidableEq K]

/-- Indices for the coordinate hyperplanes in the sharp all-but-one cover. -/
noncomputable def CoordIndex (S : σ → Finset K) (u : σ → K) :=
  Σ i : σ, {b : K // b ∈ (S i).erase (u i)}


noncomputable instance coordIndexFintype (S : σ → Finset K) (u : σ → K) :
    Fintype (CoordIndex S u) := by
  change Fintype (Σ i : σ, {b : K // b ∈ (S i).erase (u i)})
  letI : ∀ i : σ, Fintype {b : K // b ∈ (S i).erase (u i)} :=
    fun i => Finset.Subtype.fintype ((S i).erase (u i))
  exact Sigma.instFintype

def coordHyperplane (S : σ → Finset K) (u : σ → K)
    (p : CoordIndex S u) : Set (σ → K) :=
  {x | x p.1 = p.2.1}

noncomputable def coordCover (S : σ → Finset K) (u : σ → K) : Set (σ → K) :=
  ⋃ p : CoordIndex S u, coordHyperplane S u p

omit [Fintype σ] in
theorem target_avoids_coordHyperplanes (S : σ → Finset K) (u : σ → K)
    (p : CoordIndex S u) : u ∉ coordHyperplane S u p := by
  change u p.1 ≠ p.2.1
  exact (Finset.mem_erase.mp p.2.2).1.symm

omit [Fintype σ] in
theorem coordCover_iff_ne_target (S : σ → Finset K) (u x : σ → K)
    (_hu : ∀ i, u i ∈ S i) (hx : ∀ i, x i ∈ S i) :
    x ∈ coordCover S u ↔ x ≠ u := by
  classical
  constructor
  · intro hxcover heq
    subst x
    rcases Set.mem_iUnion.mp hxcover with ⟨p, hp⟩
    exact target_avoids_coordHyperplanes S u p hp
  · intro hxne
    have hnot : ¬ ∀ i, x i = u i := fun hall => hxne (funext hall)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    let p : CoordIndex S u := ⟨i, ⟨x i, Finset.mem_erase.mpr ⟨hi, hx i⟩⟩⟩
    exact Set.mem_iUnion.mpr ⟨p, show x ∈ coordHyperplane S u p from rfl⟩

theorem card_coordIndex (S : σ → Finset K) (u : σ → K)
    (hu : ∀ i, u i ∈ S i) :
    Fintype.card (CoordIndex S u) = ∑ i : σ, ((S i).card - 1) := by
  classical
  simp [CoordIndex, Fintype.card_coe, Finset.card_erase_of_mem, hu]

end Grid9492
