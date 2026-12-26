import NoCLT142
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Data.Nat.Prime.Infinite
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace Prime142

theorem escape_no_gaussian {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (x : ℕ → ℝ) (hx : ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < x n)
    (Y : Ω' → ℝ) (m : ℝ) (v : ℝ≥0) (hY : HasLaw Y (gaussianReal m v) Q) :
    ¬ TendstoInDistribution (fun n (_ : Ω) => x n) atTop Y (fun _ => P) Q := by
  rcases eq_or_lt_of_le (show 0 ≤ v from bot_le) with hv|hv
  · subst v
    intro h
    have ht : Tendsto (fun n => diracProba (x n)) atTop (𝓝 (diracProba m)) := by
      have hh := h.tendsto
      have he : Q.map Y = Measure.dirac m := hY.map_eq.trans (gaussianReal_zero_var _)
      simpa [he,Measure.map_const,diracProba] using hh
    have hm : Tendsto x atTop (𝓝 m) := by
      have hh := (tendsto_diracProba_iff_tendsto (x := m) (map x atTop)).mp
        (tendsto_map'_iff.mpr ht)
      exact tendsto_map'_iff.mp hh
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.eventually (gt_mem_nhds (show m < m+1 by linarith)))
    obtain ⟨n,hn,hb⟩ := hx (m+1) N
    exact hb.not_ge (hN n hn).le
  · exact deterministic_no_clt P Q x Y m v hv hY

theorem prime_escape (x : ℕ → ℝ)
    (h : ∀ p : ℕ, p.Prime → 7 ≤ p → (((p-1)/3 : ℕ) : ℝ) ≤ x (p-1)) :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < x n := by
  intro B N
  obtain ⟨k,hk⟩ := exists_nat_gt B
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (N + 3*k + 7)
  refine ⟨p-1,by omega,hk.trans_le (le_trans ?_ (h p prime (by omega)))⟩
  exact_mod_cast (show k ≤ (p-1)/3 by omega)
end Prime142
