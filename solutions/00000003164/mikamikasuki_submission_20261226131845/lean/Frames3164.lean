import Bases3164
import Ico3164
import Welch3164
namespace Frames3164

theorem separation {d : Dict} (h : ETF d) : cumulative bases < cumulative d := by
  obtain ⟨c,hc⟩ := h.2.2
  have hv := welch h (show (0:Fin 6) ≠ 1 by decide)
  have hp := abs_nonneg (gram d 0 1)
  rw [hc 0 1 (by decide)] at hv hp
  have hl : (5:ℝ)/3 < 4*c := by nlinarith
  have he : score d sample = 4*c := by
    unfold score
    rw [Finset.sum_congr (s₂ := sample.val.2) (g := fun _ => c) rfl (by
      intro j hj
      exact hc _ j (by intro e; exact sample.property.2 (e.symm ▸ hj)))]
    simp [sample.property.1]
  exact lt_of_le_of_lt bases_bound (hl.trans_le (he ▸ le_cumulative d sample))

theorem disproof : (∃ d : Dict, ETF d) ∧ UnitCols bases ∧ Tight bases ∧
    ∀ d : Dict, ETF d → cumulative bases < cumulative d :=
  ⟨⟨ico,icoETF⟩,bases_unit,bases_tight,fun _ h => separation h⟩
#print axioms disproof
end Frames3164
