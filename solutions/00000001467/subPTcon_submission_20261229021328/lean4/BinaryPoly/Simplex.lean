import BinaryPoly.Dimension
import Mathlib.Data.Fintype.Option

/-! The origin and the k coordinate vectors form a binary k-simplex. -/

noncomputable section
open scoped Classical
open Module Set SimpleGraph

namespace TLMC.P00000001467

def simplex (k : ℕ) : Poly (Fin k) (Option (Fin k)) where
  pt
    | none => 0
    | some i => (Pi.basisFun ℝ (Fin k)) i
  inj := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact ((Pi.basisFun ℝ (Fin k)).ne_zero j h.symm).elim
    · exact ((Pi.basisFun ℝ (Fin k)).ne_zero i h).elim
    · exact congrArg some ((Pi.basisFun ℝ (Fin k)).injective h)
  bit := by
    rintro (_ | i) j
    · exact Or.inl rfl
    · change (Pi.basisFun ℝ (Fin k)) i j = 0 ∨ (Pi.basisFun ℝ (Fin k)) i j = 1
      rw [Pi.basisFun_apply, Pi.single_apply]
      split <;> simp

theorem simplex_dim (k : ℕ) : (simplex k).dim = k := by
  let P := simplex k
  have top : (affineSpan ℝ P.hull).direction = ⊤ := by
    rw [P.direction none]
    refine top_unique ?_
    rw [← (Pi.basisFun ℝ (Fin k)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, sub_zero _⟩
  change finrank ℝ (affineSpan ℝ P.hull).direction = k
  rw [top, finrank_top, finrank_pi, Fintype.card_fin]

theorem simplex_card (k : ℕ) : Fintype.card (Option (Fin k)) = k + 1 := by
  rw [Fintype.card_option, Fintype.card_fin]

theorem simplex_diam (k : ℕ) : (simplex (k+1)).graph.diam = 1 := by
  let P := simplex (k+1)
  have h := (simplex (k+1)).diam_add_dim_le
  rw [simplex_dim, simplex_card] at h
  have ne : (none : Option (Fin (k+1))) ≠ some 0 := by simp
  have pos := P.connected.pos_dist_of_ne ne
  have fin := SimpleGraph.connected_iff_ediam_ne_top.mp P.connected
  have low : 0 < P.graph.diam :=
    lt_of_lt_of_le pos (SimpleGraph.dist_le_diam fin)
  change 0 < (simplex (k+1)).graph.diam at low
  omega

theorem simplex_sharp (k : ℕ) :
    (simplex (k+1)).graph.diam + (simplex (k+1)).dim =
      Fintype.card (Option (Fin (k+1))) := by
  rw [simplex_diam, simplex_dim, simplex_card, Nat.add_comm 1]

end TLMC.P00000001467
