import Lift2390
import Dim2390
import Strip2390
import Survivor2390
import Perfect2390

open MeasureTheory Set Survivor2390 Dim2390
open scoped ENNReal
namespace Fractal2390

theorem construction :
    ∃ U : Set C, IsOpen U ∧ Dense U ∧ volume U < 1 / 4 ∧
    ∃ A : Set ℝ, A ⊆ liftSet (survivor U) ∧ Perfect A ∧ IsCompact A ∧
    IsTotallyDisconnected A ∧ 0 < volume A ∧
    IsCompact (strip A) ∧ interior (strip A) = ∅ ∧
    ¬ IsTotallyDisconnected (strip A) ∧ dimH (strip A) = 2 ∧
    ∀ f : Plane → ℝ, dimH (f '' strip A) < dimH (strip A) := by
  obtain ⟨U,ho,hd,hu⟩ := exists_dense_open_small
  have hc := survivor_closed ho
  have hp : 0 < volume (survivor U) :=
    lt_trans (by norm_num) (survivor_measure_gt_half ho hu)
  obtain ⟨A,ha,hperf,hsub,hpos⟩ :=
    Brown2390.exists_compact_perfect_pos_volume (liftSet_compact hc) (liftSet_pos hc hp)
  have hi : interior A = ∅ := by
    apply thin_double hd
    intro x hx h2
    exact (hsub hx).2 (Or.inl h2)
  have he := positive_volume_dimH _ (strip_volume_pos A hpos)
  refine ⟨U,ho,hd,hu,A,hsub,hperf,ha,thin hi,hpos,strip_compact A ha,
    strip_empty_interior A hi,?_,he,?_⟩
  · obtain ⟨a,ha'⟩ := nonempty_of_measure_ne_zero hpos.ne'
    apply vertical a
    intro x hx hy
    exact ⟨hx.symm ▸ ha',hy⟩
  · intro f
    exact (real_image_dimH_le_one _ f).trans_lt (by rw [he]; norm_num)

#print axioms construction
end Fractal2390
