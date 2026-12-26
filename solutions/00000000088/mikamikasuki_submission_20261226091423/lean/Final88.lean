import Prongs88
import Disk88
namespace Period88
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {P : Set Y}

theorem PseudoAnosov.measures {g : MappingClass Y P} {p : ℝ}
    (h : PseudoAnosov g p) : HasMeasuredFoliations g p := by
  obtain ⟨hp,f,hg,S,I,n,⟨C⟩⟩ := h
  obtain ⟨J,hJ⟩ := C.refineAtlas shrink_disk
  exact ⟨hp,f,hg,S,J,n,hJ⟩

theorem no_integer_pseudoAnosov [CompactSpace Y] (g : MappingClass Y P)
    (p : ℕ) (hp : 2 ≤ p) : ¬ PseudoAnosov g p := by
  intro h
  exact mapping_class_obstruction g p hp h.measures.toFlatClass.toSigned.toDilatation

theorem conjecture88 : ¬ ∀ p : ℕ, Nat.Prime p →
    ∃ (Y : Type) (_t : TopologicalSpace Y) (_h : T2Space Y) (_k : CompactSpace Y)
      (P : Set Y) (g : MappingClass Y P), PseudoAnosov g p := by
  intro h
  obtain ⟨Y,t,haus,k,P,g,hg⟩ := h 2 Nat.prime_two
  exact no_integer_pseudoAnosov g 2 le_rfl hg
end Period88
#print axioms Period88.conjecture88
