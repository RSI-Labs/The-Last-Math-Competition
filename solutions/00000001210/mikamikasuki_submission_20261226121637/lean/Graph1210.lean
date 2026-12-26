import Box1210
import Octal47
import Window1210

open Filter Topology Game1210
namespace Graph1210

theorem bounded (n : ℕ) : grundy n ≤ 2 := by
  unfold grundy
  split_ifs <;> decide

theorem compact_window (N : ℕ) : IsCompact (windowPoints grundy N) := by
  let f : ℕ → ℝ × ℝ := fun n =>
    (((n-N : ℕ) : ℝ) / N, (grundy n : ℝ) / Real.sqrt N)
  apply Set.Finite.isCompact
  apply ((Set.finite_Icc N (2*N)).image f).subset
  rintro _ ⟨n,h1,h2,_,rfl⟩
  exact ⟨n,⟨h1,h2⟩,rfl⟩

theorem nonempty_window (N : ℕ) (hn : 4 ≤ N) : (windowPoints grundy N).Nonempty := by
  have h : (2:ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact_mod_cast hn
  exact ⟨_,N,le_rfl,by omega,le_trans (by exact_mod_cast bounded N) h,rfl⟩

theorem disproof :
    (∀ N, 4 ≤ N → IsCompact (windowPoints grundy N) ∧ (windowPoints grundy N).Nonempty) ∧
    (∀ n, IsMex (options n) (grundy n)) ∧
    Tendsto (fun N => Metric.hausdorffDist (windowPoints grundy N) segment) atTop (𝓝 0) ∧
    Tendsto logRatio atTop (𝓝 1) ∧ ¬ Tendsto logRatio atTop (𝓝 (1/2)) := by
  refine ⟨fun N hn => ⟨compact_window N,nonempty_window N hn⟩, grundy_isMex, windowHausdorff_tendsto_zero grundy bounded, tendsto_logRatio, ?_⟩
  intro h
  have := tendsto_nhds_unique tendsto_logRatio h
  norm_num at this

#print axioms disproof
end Graph1210
