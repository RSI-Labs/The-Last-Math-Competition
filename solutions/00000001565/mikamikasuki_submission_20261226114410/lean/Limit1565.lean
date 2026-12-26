import Poly1565
import Mean1565
open Filter Topology
namespace Brown1565
open Classical
noncomputable def avg {d n : ℕ} (f : Sample d n → ℝ) :=
  (∑ s, f s) / Fintype.card (Sample d n)

noncomputable def draws (d : ℕ) := (sample_size d).choose

theorem avg_limit (f : (d : ℕ) → Sample d (draws d) → ℝ)
    (hf : ∀ d s, 0 ≤ f d s) (hu : ∀ d s, f d s ≤ 1)
    (hg : ∀ d s, Function.Surjective s → f d s = 1) :
    Tendsto (fun d => avg (f d)) atTop (𝓝 1) := by
  have ht : Tendsto (fun d : ℕ => 1 / ((d:ℝ)+2)) atTop (𝓝 0) := by
    simp only [one_div]
    apply Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_mono (fun d => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun d : ℕ => 1 - 1 / ((d:ℝ)+2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro d
    have h := Mean1565.mean_lower_bound (f d) (fun s => ¬ Function.Surjective s)
      (hf d) (fun s hs => hg d s (not_not.mp hs))
    exact (sub_le_sub_left (sample_size d).choose_spec.2.le 1).trans h
  · intro d
    unfold avg
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun s _ => hu d s)

theorem mean_limit : Tendsto (fun d => avg (d := d) (n := draws d) ratio) atTop (𝓝 1) :=
  avg_limit (fun _ => ratio) (by intros; unfold ratio; positivity)
    (fun _ => ratio_le) (fun _ _ h => ratio_full h)

theorem full_probability :
    Tendsto (fun d => avg (d := d) (n := draws d)
      (fun s => if ratio s = 1 then (1:ℝ) else 0)) atTop (𝓝 1) := by
  apply avg_limit
  · intros; split <;> norm_num
  · intros; split <;> norm_num
  · intro d s h; simp [ratio_full h]
end Brown1565
