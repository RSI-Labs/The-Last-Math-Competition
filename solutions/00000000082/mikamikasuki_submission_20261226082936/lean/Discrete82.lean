import Generators82
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
open scoped UpperHalfPlane
open Matrix
namespace Length82

theorem finite_matrices (S : Set Deck) (R : ℝ)
    (h : ∀ g ∈ S, ∀ i j, |(g.val.1.val i j : ℝ)| ≤ R) : S.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let f : S → Fin 3 → Fin 3 → ↥(Finset.Icc (-(n : ℤ)) n) :=
    fun g i j => ⟨g.val.val.1.val i j, by
      have ht := abs_le.mp ((h g.val g.property i j).trans hn.le)
      rw [Finset.mem_Icc]
      exact_mod_cast ht⟩
  have hi : Function.Injective f := by
    intro g t e
    apply Subtype.ext
    apply deck_ext
    ext i j
    exact congrArg Subtype.val (congrFun (congrFun e i) j)
  exact Finite.of_injective f hi

theorem finite_hits (S : Set Deck)
    (h : ∀ w : ℍ, ∃ R : ℝ, ∀ g ∈ S, ∀ i, |vec (g • w) i| ≤ R) : S.Finite := by
  obtain ⟨o,ox,oy,oz⟩ := sheet_surj 0 0 1 (by norm_num [Sheet])
  obtain ⟨a,ax,ay,az⟩ := sheet_surj 3 0 2 (by norm_num [Sheet])
  obtain ⟨b,bx,by',bz⟩ := sheet_surj 0 3 2 (by norm_num [Sheet])
  obtain ⟨r,hr⟩ := h o
  obtain ⟨s,hs⟩ := h a
  obtain ⟨t,ht⟩ := h b
  apply finite_matrices S (r+s+t)
  intro g hg i j
  have eo := hr g hg i
  have ea := hs g hg i
  have eb := ht g hg i
  have rs := (abs_nonneg _).trans ea
  have rt := (abs_nonneg _).trans eb
  simp only [deck_vec] at eo ea eb
  simp [act,vec,mulVec,dotProduct,Fin.sum_univ_succ,ox,oy,oz,ax,ay,az,bx,by',bz] at eo ea eb
  rw [abs_le] at eo ea eb ⊢
  fin_cases j <;> norm_num <;> constructor <;> linarith!
end Length82
#print axioms Length82.finite_hits
